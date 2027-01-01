import DarkTower.WarMachine.SituatedSplitRow
import DarkTower.WarMachine.PatternUse
import DarkTower.WarMachine.LifecyclePartRefuted

/-!
# Retyping one row after a diagnosed fault

Items 20(b,d,e) and 72(e). The plan sees the old statement until it
chooses a different judged statement. Use the final fill, not a second
reading of a rebuttal. The selected typing withdraws the old statement
before the ordinary write. The ordinary breadcrumb starts at 1/2.
Only a successful replacement resets the attempt prior. The forecast
reads the saved typing belief before withdrawal, as for a request:
1/4 after the first statement fault, 9/100 after two. The write
still starts at 1/2 (LifecycleFirstFit.entryFor).

A typing spends one finding, not the fit. After a new fault on the
second statement the first can be a candidate again. This file leaves
item 90(b) to its own ruling.

This file supplies the rule, the forecast and the key comparison. It
does not add an action, a new fit request, a score or a click ending.
-/
namespace DarkTower.WarMachine.LifecycleRetype
open LifecycleClick (SavedOn ViewOn EntryOn VerdictOn Action typingBelief heldFit
  judgments single only key finish settled missing)
open LifecycleFirstFit (EligibleIndex)
open LifecycleHoleRows (Row Available)
open LifecycleHole (HoleTyping TypingVerdict)
open LifecyclePatternInput (FittedPattern)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurn (ObservationValue HoleObservation)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

section Finding
variable (c : ViewOn V) (s : SavedOn V) (r : Row)

/-- See the last typing or fill on this row. A later fill without a
diagnosis supersedes the earlier finding too. A worker's report, a
rejected submission and an operator's answer are not fill judgments. -/
def concerns (id : String) : EntryOn V → Bool
  | .typing b .. => b.before.id == id
  | .fill _ o .. => o.holeId == id
  | _ => false

def latest (s : SavedOn V) (id : String) :=
  s.trail.zipIdx.reverse.find? fun e => concerns id e.1

def finding (c : ViewOn V) (s : SavedOn V) (r : Row) : Option ℕ :=
  match latest s r.hole.id with
  | some (.fill q o _ _ _ (some audit),i) =>
    if r.hole.typing = .typed q ∧ o.value = .recordedMismatch ∧
        audit.textHash = c.textHash ∧ ∃ d, audit.review.diagnosis = some d ∧ d.fault = .statement
    then some i else none
  | _ => none

def openFor (old : String) (i : ℕ) :=
  Available s.mission.rows r ∧ r.hole.resolver ≠ .operator ∧ ¬ settled s r ∧
  r.hole.place.reading.contentHash = c.textHash ∧
  r.hole.typing = .typed old ∧ finding c s r = some i ∧
  ∀ t ∈ s.mission.rows, t.hole.id = r.hole.id → t = r

theorem lastOnRow (e : EntryOn V) (h : concerns r.hole.id e = true) :
    latest {s with trail := s.trail ++ [e]} r.hole.id = some (e,s.trail.length) := by
  simp [latest,List.zipIdx_append,h]

theorem silent (e : EntryOn V) (h : concerns r.hole.id e = false) :
    finding c {s with trail := s.trail ++ [e]} r = finding c s r := by
  simp [finding,latest,List.zipIdx_append,h]

theorem closesTyping (b : LifecycleHole.TypingBreadcrumb) (omitted found covered : Finset V)
    (said : TypingVerdict) (words : String) (h : b.before.id = r.hole.id) :
    finding c {s with trail := s.trail ++ [.typing b omitted said found covered words]} r = none := by
  rw [finding,lastOnRow _ _ _ (by simp [concerns,h])]

theorem closesFill (q : String) (o : HoleObservation) (b next : ℚ) (ids : List String)
    (a : Option LifecycleClick.FillAudit) (h : o.holeId = r.hole.id)
    (no : o.value = .passingWitness ∨
      ∀ audit, a = some audit → ∀ d, audit.review.diagnosis = some d → d.fault ≠ .statement) :
    finding c {s with trail := s.trail ++ [.fill q o b next ids a]} r = none := by
  rw [finding,lastOnRow _ _ _ (by simp [concerns,h])]
  cases a with
  | none => rfl
  | some audit =>
    dsimp only
    rw [if_neg]
    rintro ⟨_,bad,_,d,e,f⟩
    exact no.elim (fun pass => by rw [pass] at bad; contradiction) (fun u => u audit rfl d e f)

theorem findingAt {i : ℕ} (h : finding c s r = some i) :
    ∃ q o b next ids a d, s.trail[i]? = some (.fill q o b next ids (some a)) ∧
      o.holeId = r.hole.id ∧ r.hole.typing = .typed q ∧ o.value = .recordedMismatch ∧
      a.textHash = c.textHash ∧ a.review.diagnosis = some d ∧ d.fault = .statement := by
  unfold finding at h
  split at h <;> try contradiction
  rename_i q o b next ids a j eq
  split at h <;> try contradiction
  rename_i good
  cases h
  obtain ⟨typed,bad,text,d,diagnosis,fault⟩ := good
  have mem := List.mem_of_find?_eq_some eq
  have id := List.find?_some eq
  rw [List.mem_reverse] at mem
  exact ⟨q,o,b,next,ids,a,d,List.mk_mem_zipIdx_iff_getElem?.mp mem,by simpa [concerns] using id,
    typed,bad,text,diagnosis,fault⟩

theorem changed (old : String) (i : ℕ) (h : r.hole.place.reading.contentHash ≠ c.textHash) :
    ¬ openFor c s r old i := fun ok => h ok.2.2.2.1

theorem sameStatement {old : String} {i : ℕ} (h : openFor c s r old i)
    {q : String} {j : ℕ} (other : openFor c s r q j) :
    q = old ∧ j = i := by
  have a := h.2.2.2.2
  have b := other.2.2.2.2
  exact ⟨HoleTyping.typed.inj (b.1.symm.trans a.1),Option.some.inj (b.2.1.symm.trans a.2.1)⟩

/-- The parent of a standing split is absent. Its return leaves the
entry in the history and makes that absence false. -/
theorem onTable (p : LifecycleSplit.Proposal V) (listed : r ∈ s.mission.rows)
    (id : r.hole.id = p.parent.hole.id) : ¬ LifecycleSplit.absent s p :=
  fun absent => absent r listed id

theorem current {old : String} {i : ℕ} (h : openFor c s r old i) :
    r.hole.place.reading.contentHash = c.textHash ∧ r.hole.typing = .typed old ∧
    ¬ settled s r ∧ r.hole.resolver ≠ .operator :=
  ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.1,h.2.1⟩

end Finding

section Withdraw
variable (s : SavedOn V) (id : String)

/-- The row's prior remains on the withdrawn row. There is no new
observation, no change to the goal and no deletion from the trail. -/
def clear (id : String) (r : Row) :=
  if r.hole.id = id then {r with hole := {r.hole with typing := .untyped}} else r

def withdraw (s : SavedOn V) (id : String) :=
  {s with mission := {s.mission with rows := s.mission.rows.map (clear id)}}

theorem fields (r : Row) :
    (clear id r).hole.id = r.hole.id ∧ (clear id r).hole.place = r.hole.place ∧
    (clear id r).hole.resolver = r.hole.resolver ∧ (clear id r).scope = r.scope ∧
    (clear id r).needs = r.needs ∧ (clear id r).belief = r.belief := by
  unfold clear
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem kept :
    (withdraw s id).mission.entry = s.mission.entry ∧
    (withdraw s id).mission.wantOf = s.mission.wantOf ∧
    (withdraw s id).mission.stated = s.mission.stated ∧
    (withdraw s id).trail = s.trail ∧ (withdraw s id).splits = s.splits ∧
    (withdraw s id).mission.rows.map (·.hole.id) = s.mission.rows.map (·.hole.id) :=
  ⟨rfl,rfl,rfl,rfl,rfl,by simp [withdraw,Function.comp_def,fun r => (fields id r).1]⟩

theorem untyped (r : Row) (h : r ∈ s.mission.rows) (eq : r.hole.id = id) :
    clear id r ∈ (withdraw s id).mission.rows ∧ (clear id r).hole.typing = .untyped :=
  ⟨List.mem_map_of_mem h,by simp [clear,eq]⟩

theorem sameRow (r : Row) (ne : r.hole.id ≠ id) : clear id r = r := if_neg ne

theorem priorKept (i : String) :
    LifecycleClick.prior (withdraw s id) (.attemptFill i) = LifecycleClick.prior s (.attemptFill i) := by
  have h (l : List Row) :
      (l.map (clear id)).find? (fun r => r.hole.id == i) =
        (l.find? (fun r => r.hole.id == i)).map (clear id) := by
    induction l with
    | nil => rfl
    | cons r rs ih => simp [List.find?_cons,(fields id r).1,ih]; split <;> rfl
  simp only [LifecycleClick.prior,withdraw,h]
  cases s.mission.rows.find? _ with
  | none => rfl
  | some r => simp [(fields id r).2.2.2.2.2]

open LifecyclePlanBoundary (credited creditFilled supports)
open LifecycleHoleContext (Filled)

/-- Credit depends on the filled rows and their needs. On the typed
row we change neither. Transport the least credit rule in both directions. -/
theorem creditKept (typed : ∀ t ∈ s.mission.rows, t.hole.id = id → ¬ Filled t)
    (r : Row) (hr : r ∈ s.mission.rows) :
    credited (withdraw s id).mission (clear id r) ↔ credited s.mission r := by
  let m := (withdraw s id).mission
  have fill (t : Row) (ht : t ∈ s.mission.rows) : Filled (clear id t) ↔ Filled t := by
    by_cases e : t.hole.id = id
    · exact iff_of_false (by simp [clear,e,Filled]) (typed t ht e)
    · rw [sameRow _ _ e]
  constructor
  · intro h p rule
    let pred := fun u => ∀ t ∈ s.mission.rows, clear id t = u → p t
    apply h pred _ r hr rfl
    intro u f ok t ht eq
    subst u
    apply rule t ((fill t ht).mp f)
    intro i hi
    obtain ⟨v,hv,eq,d⟩ := ok i (by rw [(fields id t).2.2.2.2.1]; exact hi)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    refine ⟨y,hy,(fields id y).1.symm.trans eq,?_⟩
    rcases d with d|⟨ne,all⟩
    · exact .inl (d y hy rfl)
    · refine .inr ⟨ne,fun a ha => ?_⟩
      rcases all a ha with old|⟨v,hv,got,holds⟩
      · exact .inl old
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact .inr ⟨x,hx,got x hx rfl,by rw [← (fields id x).1]; exact holds⟩
  · intro h p rule
    let pred := fun t => t ∈ s.mission.rows → p (clear id t)
    apply h pred _ hr
    intro t f ok ht
    apply rule _ ((fill t ht).mpr f)
    intro i hi
    obtain ⟨y,hy,eq,d⟩ := ok i (by rw [← (fields id t).2.2.2.2.1]; exact hi)
    refine ⟨clear id y,List.mem_map_of_mem hy,(fields id y).1.trans eq,?_⟩
    rcases d with d|⟨ne,all⟩
    · exact .inl (d hy)
    · refine .inr ⟨ne,fun a ha => ?_⟩
      rcases all a ha with old|⟨v,hv,got,holds⟩
      · exact .inl old
      · exact .inr ⟨clear id v,List.mem_map_of_mem hv,got hv,by
          rw [(fields id v).1]; exact holds⟩

theorem held (typed : ∀ t ∈ s.mission.rows, t.hole.id = id → ¬ Filled t) :
    finish (withdraw s id) = finish s := by
  ext a
  rw [finish,finish,LifecycleFirstFit.factsHeld,LifecycleFirstFit.factsHeld]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,ok,goal⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact ⟨t,ht,(creditKept s id typed t ht).mp ok,by rw [← (fields id t).1]; exact goal⟩
  · rintro ⟨t,ht,ok,goal⟩
    exact ⟨clear id t,List.mem_map_of_mem ht,(creditKept s id typed t ht).mpr ok,by
      rw [(fields id t).1]; exact goal⟩

theorem sameMissing (p : FittedPattern V) (typed : ∀ t ∈ s.mission.rows, t.hole.id = id → ¬ Filled t) :
    missing (withdraw s id) id p = missing s id p := by
  rw [missing,missing,held s id typed]
  rfl

end Withdraw

/-- Evidence attached to the chosen replacement. Position is an index
in the old trail, before the next breadcrumb. No entry is inserted here. -/
structure Withdrawal where
  row : String
  old : String
  position : ℕ
  fit : String × String
  statement : String
  deriving DecidableEq

section Replacement
variable (c : ViewOn V) (s : SavedOn V) (r : Row)
  (p : FittedPattern V) (q : String)

def eligible (c : ViewOn V) (s : SavedOn V) (r : Row) (p : FittedPattern V) :=
  EligibleIndex c.text (withdraw s r.hole.id).mission (judgments s.trail)
    (single p) (only p) (clear r.hole.id r)

/-- A positive fit already in the trail has been answered. The test
against answered belongs to a new fit request, not to the use of
that answer. heldFit checks refusal, library and the actual judge. -/
def judged :=
  (∃ old i, openFor c s r old i ∧ q ≠ old) ∧ heldFit c s r.hole.id p q ∧ eligible c s r p

/-- Use the same key filter as the ordinary typing menu. A positive
note in hand can cover only part of the outstanding goal. -/
def candidate :=
  judged c s r p q ∧
  LifecycleClick.coversKey c (withdraw s r.hole.id) (clear r.hole.id r) (key p)

def candidates (ps : List (FittedPattern V)) :=
  ps.flatMap fun p => s.trail.filterMap fun
    | .fitted f .fits _ =>
      if candidate c s r p f.statement then some (p,f.statement) else none
    | _ => none

theorem listed (ps : List (FittedPattern V)) :
    (p,q) ∈ candidates c s r ps ↔ p ∈ ps ∧ candidate c s r p q := by
  constructor
  · intro h
    obtain ⟨u,mem,here⟩ := List.mem_flatMap.mp h
    obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp here
    cases e with
    | fitted f v a =>
      cases v with
      | fits =>
        by_cases ok : candidate c s r u f.statement
        · simp [ok] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact ⟨mem,ok⟩
        · simp [ok] at eq
      | _ => contradiction
    | _ => contradiction
  · rintro ⟨mem,ok⟩
    obtain ⟨j,d,a,h,_⟩ := ok.1.2.1.2.1
    exact List.mem_flatMap.mpr ⟨p,mem,List.mem_filterMap.mpr
      ⟨_,h,by simp [LifecycleClick.note,ok]⟩⟩

theorem noQuestion {old : String} {i : ℕ} (h : openFor c s r old i) :
    ¬ LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id q) ∧
    Action.fitRow r.hole.id ∉ LifecycleClick.actions c s := by
  have typed := (current c s r h).2.1
  refine ⟨fun work => by have u := work.2.2.2; rw [typed] at u; contradiction,?_⟩
  intro mem
  simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
    List.mem_toFinset,List.mem_flatMap] at mem
  obtain ⟨t,ht,offer⟩ := mem
  split at offer
  · contradiction
  rcases List.mem_append.mp offer with left|right
  · split at left
    · rename_i work
      obtain ⟨id,_,_,_⟩ := (LifecycleClick.offersFitting _ _ _ _).mp left
      have same := h.2.2.2.2.2.2 t ht id.symm
      subst t
      have u := work.2.2.2
      rw [typed] at u
      contradiction
    · contradiction
  · split at right <;> simp at right

theorem atChoice (h : judged c s r p q) :
    ¬ EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r ∧
    ¬ LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id q) ∧
    LifecycleHoleWork.CanWork (withdraw s r.hole.id).mission.rows (clear r.hole.id r)
      (.typeHole r.hole.id q) ∧
    key p ∈ LifecycleClick.fitsInHand c (withdraw s r.hole.id) (clear r.hole.id r) := by
  obtain ⟨old,i,ok,_⟩ := h.1
  have typed := (current c s r ok).2.1
  have e := h.2.2
  have named : heldFit c (withdraw s r.hole.id) (clear r.hole.id r).hole.id p q := by
    rw [(fields _ _).1]
    exact h.2.1
  refine ⟨fun a => by have u := a.untyped; rw [typed] at u; contradiction,?_,
    by have w := e.work q; rw [(fields _ _).1] at w; exact w,
    LifecycleClick.inHand c named e⟩
  intro w
  have u := w.2.2.2
  rw [typed] at u
  contradiction

/-- An eligible supplied note fixes the predicates and statement that
a key alone cannot identify. For such a note, the ordinary menu on the
withdrawn table is exactly the additional test for retyping. -/
theorem ordinaryOffer (h : judged c s r p q) :
    candidate c s r p q ↔
      Action.typeHole r.hole.id (key p) ∈ LifecycleClick.actions c (withdraw s r.hole.id) := by
  obtain ⟨old,i,openRow,_⟩ := h.1
  let a := withdraw s r.hole.id
  let u := clear r.hole.id r
  have id : u.hole.id = r.hole.id := (fields _ _).1
  have typed (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :
      ¬ LifecycleHoleContext.Filled t := by
    rw [openRow.2.2.2.2.2.2 t ht eq]
    simp [LifecycleHoleContext.Filled,(current c s r openRow).2.1]
  have work := h.2.2.work ""
  have openAfter : ¬ settled a u := by
    intro done
    apply (current c s r openRow).2.2.1
    rcases done with credit|⟨goal,sub⟩
    · exact .inl ((creditKept s _ typed r openRow.1.1).mp credit)
    · rw [id] at goal sub
      change _ ⊆ finish a at sub
      rw [held s _ typed] at sub
      exact .inr ⟨goal,sub⟩
  have inHand := (atChoice c s r p q h).2.2.2
  constructor
  · intro ok
    have offer := (LifecycleClick.offersTyping c a u r.hole.id (key p)).mpr
      ⟨id.symm,List.mem_filter.mpr ⟨inHand,decide_eq_true ok.2⟩⟩
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
    exact .inr ⟨u,h.2.2.listed,by
      change _ ∈ (if settled a u then [] else (if LifecycleHoleWork.CanWork a.mission.rows u
        (.typeHole u.hole.id "") then LifecycleClick.offer c a u else []) ++ _)
      rw [if_neg openAfter,if_pos work]
      exact List.mem_append_left _ offer⟩
  · intro mem
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
      List.mem_toFinset,List.mem_flatMap] at mem
    obtain ⟨t,ht,offered⟩ := mem
    split at offered
    · contradiction
    rcases List.mem_append.mp offered with left|right
    · split at left
      · obtain ⟨eq,hit⟩ := (LifecycleClick.offersTyping c a t _ _).mp left
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
        have same := openRow.2.2.2.2.2.2 v hv (eq.trans (fields r.hole.id v).1).symm
        subst v
        exact ⟨h,of_decide_eq_true (List.mem_filter.mp hit).2⟩
      · contradiction
    · split at right <;> simp at right

theorem candidateIff :
    candidate c s r p q ↔
      (∃ old i, openFor c s r old i ∧ q ≠ old) ∧ heldFit c s r.hole.id p q ∧
      eligible c s r p ∧
      Action.typeHole r.hole.id (key p) ∈ LifecycleClick.actions c (withdraw s r.hole.id) :=
  ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,(ordinaryOffer _ _ _ _ _ h.1).mp h⟩,
   fun h => (ordinaryOffer _ _ _ _ _ ⟨h.1,h.2.1,h.2.2.1⟩).mpr h.2.2.2⟩

theorem different {old : String} {i : ℕ} (ok : openFor c s r old i) :
    ¬ candidate c s r p old := by
  rintro ⟨⟨⟨q,j,h,ne⟩,_⟩,_⟩
  exact ne (sameStatement _ _ _ ok h).1.symm

theorem usedFit (h : candidate c s r p q) :
    p.patternHash ∈ LifecycleClick.answered r.hole.id c.textHash s ∧
    ¬ LifecycleClick.askable c s r.hole.id p := by
  obtain ⟨named,⟨j,d,a,mem,yes,_⟩,_⟩ := h.1.2.1
  have done : p.patternHash ∈ LifecycleClick.answered r.hole.id c.textHash s := by
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨_,mem,?_⟩
    dsimp only
    rw [if_pos (show (LifecycleClick.note p q j d).cited.row = r.hole.id ∧
        (LifecycleClick.note p q j d).cited.textHash = c.textHash ∧ (LifecycleClick.note p q j d).positive from
        ⟨named.1,named.2.1,yes⟩)]
    rfl
  exact ⟨done,fun req => req.2 done⟩

/-- Only the accepted new statement gets a fresh attempt. This preserves
the ordinary write, including its effective verdict and its coverage. -/
def reset (id : String) (t : Row) :=
  if t.hole.id = id ∧ ∃ q, t.hole.typing = .typed q then {t with belief := some provisional.adequacy}
  else t

def replace (s : SavedOn V) (id : String) :=
  {s with mission := {s.mission with rows := s.mission.rows.map (reset id)}}

def retype (c : ViewOn V) (s : SavedOn V) (w : Withdrawal) (v : VerdictOn V) :=
  replace (LifecycleClick.apply c (withdraw s w.row) (.typeHole w.row w.fit) v) w.row

def record (r : Row) (old : String) (i : ℕ) (p : FittedPattern V) (q : String) : Withdrawal :=
  ⟨r.hole.id,old,i,key p,q⟩

theorem write (old : String) (i : ℕ) (h : judged c s r p q)
    (receipt : String) (d : TypingVerdict) (omitted : Finset V) (words : String)
    (ok : omitted ⊆ s.mission.wantOf r.hole.id) :
    let a := withdraw s r.hole.id
    let effective := (LifecycleClick.typingRead d (omitted ∪ missing s r.hole.id p)).1
    let result := LifecycleFirstFit.write h.2.2 (fun _ => q) receipt effective
    retype c s (record r old i p q) (.typing p q receipt d omitted words) =
      replace ⟨result.1, s.trail ++ result.2.map fun b => .typing b omitted d
        (missing s r.hole.id p) (LifecycleClick.partFacts a r.hole.id p omitted) words,s.splits,s.current⟩ r.hole.id := by
  dsimp only [retype,record]
  have named : heldFit c (withdraw s r.hole.id) (clear r.hole.id r).hole.id p q := by
    rw [(fields _ _).1]
    exact h.2.1
  have e := LifecycleClick.applyTypingWith c q receipt d omitted named h.2.2 words
  dsimp only at e
  rw [(fields _ _).1,if_pos (show omitted ⊆ (withdraw s r.hole.id).mission.wantOf r.hole.id from ok)] at e
  obtain ⟨a,j,openRow,_⟩ := h.1
  have typed (t : Row) (ht : t ∈ s.mission.rows) (id : t.hole.id = r.hole.id) :
      ¬ LifecycleHoleContext.Filled t := by
    rw [openRow.2.2.2.2.2.2 t ht id]
    simp [LifecycleHoleContext.Filled,(current c s r openRow).2.1]
  rw [e,sameMissing _ _ _ typed]
  rfl

end Replacement

section Decision
variable (c : ViewOn V) (s : SavedOn V) (r : Row)
  (p : FittedPattern V) (q : String) (h : candidate c s r p q)

/-- Attach the actual finding and the chosen note to the step. The
joining unit can keep this beside the move, or add EntryOn.withdrawal
as a silent entry immediately before the new typing. -/
def chosen (ok : candidate c s r p q) (receipt : String) (d : TypingVerdict)
    (omitted : Finset V) (words : String) :=
  let w := record r ok.1.1.choose ok.1.1.choose_spec.choose p q
  (w,retype c s w (.typing p q receipt d omitted words))

theorem chosenAt (ok : candidate c s r p q) (receipt : String) (d : TypingVerdict)
    (omitted : Finset V) (words : String) :
    let w := (chosen c s r p q ok receipt d omitted words).1
    openFor c s r w.old w.position ∧ w.statement ≠ w.old ∧ w.fit = key p :=
  ⟨ok.1.1.choose_spec.choose_spec.1,ok.1.1.choose_spec.choose_spec.2,rfl⟩

theorem spentByTyping (old : String) (i : ℕ) (ok : candidate c s r p q)
    (receipt : String) (d : TypingVerdict) (omitted : Finset V) (words : String)
    (valid : omitted ⊆ s.mission.wantOf r.hole.id) :
    finding c (retype c s (record r old i p q) (.typing p q receipt d omitted words)) r = none := by
  rw [write c s r p q old i ok.1 receipt d omitted words valid]
  let verdict := (LifecycleClick.typingRead d (omitted ∪ missing s r.hole.id p)).1
  let b := LifecycleFirstFit.breadcrumb (clear r.hole.id r) p (fun _ => q) receipt verdict
  let t : SavedOn V := {s with mission := (LifecycleFirstFit.write ok.1.2.2 (fun _ => q) receipt verdict).1}
  have close := closesTyping c t r b omitted (missing s r.hole.id p)
    (LifecycleClick.partFacts (withdraw s r.hole.id) r.hole.id p omitted) d words (fields _ _).1
  exact close

theorem trailKept (w : Withdrawal) (v : VerdictOn V) :
    s.trail <+: (retype c s w v).trail ∧ (retype c s w v).splits = s.splits := by
  refine ⟨LifecycleClick.applyPrefix c (withdraw s w.row) (.typeHole w.row w.fit) v,?_⟩
  exact LifecycleClick.applySplits c (withdraw s w.row) (.typeHole w.row w.fit) v (by simp [LifecycleClick.reviewMove])

theorem rejected (old : String) (i : ℕ) (ok : judged c s r p q)
    (receipt : String) (d : TypingVerdict) (omitted : Finset V) (words : String)
    (valid : omitted ⊆ s.mission.wantOf r.hole.id)
    (bad : (LifecycleClick.typingRead d (omitted ∪ missing s r.hole.id p)).1 = .inadequate) :
    let t := retype c s (record r old i p q) (.typing p q receipt d omitted words)
    t.mission = (withdraw s r.hole.id).mission ∧
    (clear r.hole.id r) ∈ t.mission.rows ∧ (clear r.hole.id r).hole.typing = .untyped ∧
    p.patternHash ∈ LifecycleClick.refused r.hole.id c.textHash t := by
  dsimp only
  rw [write c s r p q old i ok receipt d omitted words valid,bad]
  have present := (untyped s r.hole.id r ok.1.choose_spec.choose_spec.1.1.1 rfl)
  refine ⟨?_,?_,present.2,?_⟩
  · have eq : (withdraw s r.hole.id).mission.rows.map (reset r.hole.id) =
        (withdraw s r.hole.id).mission.rows := by
      conv => rhs; rw [← List.map_id (l := (withdraw s r.hole.id).mission.rows)]
      apply List.map_congr_left
      intro t ht
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      by_cases id : u.hole.id = r.hole.id
      · simp [clear,id,reset]
      · simp [clear,id,reset]
    change ({ (withdraw s r.hole.id).mission with rows := (withdraw s r.hole.id).mission.rows.map (reset r.hole.id) }) = _
    rw [eq]
  · change clear r.hole.id r ∈ (withdraw s r.hole.id).mission.rows.map (reset r.hole.id)
    exact List.mem_map.mpr ⟨_,present.1,by simp [reset,present.2]⟩
  · have text := ok.2.1.1.2.1
    simp [LifecycleClick.refused,replace,LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,single,only,text,clear]

/-- A direct write with a narrow note stays defensive. Normal offers
filter this key before reaching the write. -/
theorem narrow (old : String) (i : ℕ) (ok : judged c s r p q) (receipt : String)
    (bad : missing s r.hole.id p ≠ ∅) :
    let t := retype c s (record r old i p q) (.typing p q receipt .adequate)
    t.mission = (withdraw s r.hole.id).mission ∧
    p.patternHash ∈ LifecycleClick.refused r.hole.id c.textHash t :=
  let result := rejected c s r p q old i ok receipt .adequate ∅ "" (Finset.empty_subset _)
    (by simp [LifecycleClick.typingRead,bad])
  ⟨result.1,result.2.2.2⟩

theorem accepted (old : String) (i : ℕ) (ok : candidate c s r p q)
    (receipt : String) (full : missing s r.hole.id p = ∅) :
    let t := retype c s (record r old i p q) (.typing p q receipt .adequate)
    {r with hole := {r.hole with typing := .typed q}, belief := some provisional.adequacy} ∈
        t.mission.rows ∧ t.mission.wantOf r.hole.id = p.square.thenYields ∧
    typingBelief t r.hole.id = 9/10 := by
  dsimp only
  rw [write c s r p q old i ok.1 receipt .adequate ∅ "" (Finset.empty_subset _),
    show (LifecycleClick.typingRead .adequate (∅ ∪ missing s r.hole.id p)).1 = .adequate by
      simp [full,LifecycleClick.typingRead]]
  have a := LifecycleFirstFit.acceptedWrite ok.1.2.2 (fun _ => q) receipt
  dsimp only at a
  refine ⟨List.mem_map.mpr ⟨_,a.1,?_⟩,?_,?_⟩
  · simp [reset,clear]
  · simp [replace,LifecycleFirstFit.write,clear,only,single]
  · let row' := {r with hole := {r.hole with typing := .typed q}, belief := some provisional.adequacy}
    let b := LifecycleFirstFit.breadcrumb (clear r.hole.id r) p (fun _ => q) receipt .adequate
    let t := replace ⟨(LifecycleFirstFit.write ok.1.2.2 (fun _ => q) receipt .adequate).1,
      s.trail ++ [.typing b ∅ .adequate (missing s r.hole.id p)
        (LifecycleClick.partFacts (withdraw s r.hole.id) r.hole.id p ∅) ""],s.splits,s.current⟩ r.hole.id
    have hrow : row' ∈ t.mission.rows := List.mem_map.mpr ⟨_,a.1,by simp [reset,clear,row']⟩
    have hash := ok.1.1.choose_spec.choose_spec.1.2.2.2.1
    have text := ok.1.2.1.1.2.1
    have pass : t.mission.rows.any (fun u => u.hole.id == r.hole.id &&
        b.observation.evidence.artifactRevision == u.hole.place.reading.contentHash) = true :=
      List.any_eq_true.mpr ⟨row',hrow,by simp [row',b,hash,text,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]⟩
    change typingBelief t _ = _
    unfold typingBelief
    rw [show t.trail.reverse = _ :: s.trail.reverse from List.reverse_append]
    simp only [List.findSome?_cons, if_pos (show b.before.id = r.hole.id ∧ _ from ⟨(fields _ _).1,pass⟩)]
    norm_num [b,clear,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      provisional,LifecycleTurn.Examples.instrument]

theorem resetHeld (t : SavedOn V) (id : String) : finish (replace t id) = finish t := by
  have shape (u : Row) : (reset id u).hole.id = u.hole.id ∧
      (reset id u).hole.typing = u.hole.typing ∧ (reset id u).scope = u.scope ∧
      (reset id u).needs = u.needs := by
    unfold reset
    split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have credit := LifecycleClick.creditMap t (replace t id) (reset id) rfl rfl rfl shape
  ext a
  rw [finish,finish,LifecycleFirstFit.factsHeld,LifecycleFirstFit.factsHeld]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,ok,goal⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨v,hv,(credit v).mp ok,by rw [← (shape v).1]; exact goal⟩
  · rintro ⟨u,hu,ok,goal⟩
    exact ⟨reset id u,List.mem_map_of_mem hu,(credit u).mpr ok,by rw [(shape u).1]; exact goal⟩

theorem freshAttempt (old : String) (i : ℕ) (ok : candidate c s r p q)
    (receipt : String) (full : missing s r.hole.id p = ∅) :
    let t := retype c s (record r old i p q) (.typing p q receipt .adequate)
    LifecycleClick.prior t (.attemptFill r.hole.id) = 1/2 ∧ finish s ⊆ finish t := by
  dsimp only
  rw [write c s r p q old i ok.1 receipt .adequate ∅ "" (Finset.empty_subset _),
    show (LifecycleClick.typingRead .adequate (∅ ∪ missing s r.hole.id p)).1 = .adequate by
      simp [full,LifecycleClick.typingRead],resetHeld]
  constructor
  · let row := clear r.hole.id r
    let b := LifecycleFirstFit.breadcrumb row p (fun _ => q) receipt .adequate
    let f := fun u => reset r.hole.id (LifecycleFirstFit.replaceRow row b u)
    have h (l : List Row) :
        ((l.map f).find? (fun v => v.hole.id == r.hole.id) |>.bind Row.belief).getD provisional.adequacy =
          provisional.adequacy := by
      induction l with
      | nil => rfl
      | cons u us ih =>
        rw [List.map_cons,List.find?_cons]
        by_cases e : u.hole.id = r.hole.id
        · simp [f,row,b,reset,clear,LifecycleFirstFit.replaceRow,e,LifecycleFirstFit.breadcrumb,
            LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
        · have out : (f u).hole.id ≠ r.hole.id := by
            simp [f,row,b,reset,clear,LifecycleFirstFit.replaceRow,e]
          simp only [show ((f u).hole.id == r.hole.id) = false from by simp [out]]
          exact ih
    change (((((withdraw s r.hole.id).mission.rows.map (LifecycleFirstFit.replaceRow row b)).map
      (reset r.hole.id)).find? (fun v => v.hole.id == r.hole.id)).bind Row.belief).getD provisional.adequacy = _
    rw [List.map_map]
    exact (h _).trans rfl
  · have typed (t : Row) (ht : t ∈ s.mission.rows) (id : t.hole.id = r.hole.id) :
        ¬ LifecycleHoleContext.Filled t := by
      have openRow := ok.1.1.choose_spec.choose_spec.1
      rw [openRow.2.2.2.2.2.2 t ht id]
      simp [LifecycleHoleContext.Filled,(current c s r openRow).2.1]
    rw [← held s r.hole.id typed]
    exact LifecycleClick.holdsAfterTyping c ok.1.2.2 q receipt

end Decision

section Forecast
open DarkTower.AIF.CascadeBuild
open SituatedHandOver (attempts requestChance rate)
open SituatedTypingChoice.Forecast (chance mix)
variable (c : ViewOn V) (s : SavedOn V)

/-- The first statement fault returns the example's typing belief to
1/2. Further faults can lower it. The forecast uses the actual saved
belief, not the fixed prior used by the next write. -/
theorem chanceAtFault (id : String) (h : typingBelief s id = 1/2) :
    requestChance s id = 1/4 := by
  rw [SituatedHandOver.requestChance,h]
  norm_num [SituatedHandOver.bound,chance,SituatedTypingChoice.Forecast.adequateValue,
    SituatedTypingChoice.Forecast.passing]

/-- Index the chosen supply, as in SituatedFitRow. No function in the
pattern is used as an identity. The old row and the note's own statement
travel together. -/
abbrev Supply (V : Type) [Fintype V] [DecidableEq V] := List (Row × FittedPattern V × String)
variable (l : Supply V)
abbrev Index (l : Supply V) := Fin l.length

def owner (i : Index l) := (l.get i).1.hole.id
def yields (i : Index l) := SituatedMissionTrial.credit s (l.get i).2.1
def prob (i : Index l) := requestChance s (owner l i)

def available (i : Index l) :=
  candidate c s (l.get i).1 (l.get i).2.1 (l.get i).2.2

def allowed (sq : Finset (Index l)) (_ : Finset Empty) :=
  (∀ i ∈ sq, available c s l i) ∧
  ∀ i ∈ sq, ∀ j ∈ sq, owner l i = owner l j ∨ yields s l i = yields s l j → i = j

def remaining (d : Partial (Index l) Empty) :=
  attempts c s \ d.squares.image (owner l)

theorem replaces (d : Partial (Index l) Empty) (i : Index l) (h : i ∈ d.squares) :
    owner l i ∉ remaining c s l d :=
  fun mem => (Finset.mem_sdiff.mp mem).2 (Finset.mem_image_of_mem _ h)

theorem others (d : Partial (Index l) Empty) (j : String)
    (h : ∀ i ∈ d.squares, owner l i ≠ j) : j ∈ remaining c s l d ↔ j ∈ attempts c s := by
  simp [remaining,Finset.mem_image]
  exact fun _ => h

def ordinary (d : Partial (Index l) Empty) :=
  SituatedHandOver.predict (remaining c s l d) s.mission.wantOf (rate s)
    (yields s l) (prob s l) (SituatedHandOver.rateBounds s)
    (fun i => SituatedHandOver.requestBounds s (owner l i))
    (SituatedHandOver.context s (owner l))

/-- As in SituatedSplitRow.remaining, the exclusion is specific to
the current build. An unchosen replacement changes no other forecast. -/
def prediction : EndPrediction V (Index l) Empty where
  mass d x z := (ordinary c s l d).mass d x z
  nonneg d x z := (ordinary c s l d).nonneg d x z
  rowsum d x := (ordinary c s l d).rowsum d x

theorem single (d : Partial (Index l) Empty) (i : Index l) (x z : Finset V)
    (free : SituatedHandOver.free s) (h : d.phase = .justHanded)
    (one : d.squares = {i}) (none : remaining c s l d = ∅) :
    (prediction c s l).mass d x z = mix (prob s l i) x (yields s l i) z := by
  simp only [prediction,ordinary,SituatedHandOver.predict,if_pos h,
    SituatedHandOver.contextFree _ _ free,SituatedHandOver.units,none,one,
    Finset.image_empty,Finset.empty_union,Finset.image_singleton,SituatedHandOver.one,Sum.elim_inr]

theorem chanceAfterTwo (id : String) (h : typingBelief s id = 1/10) :
    requestChance s id = 9/100 := by
  rw [SituatedHandOver.requestChance,h]
  norm_num [SituatedHandOver.bound,chance,SituatedTypingChoice.Forecast.adequateValue,
    SituatedTypingChoice.Forecast.passing]

theorem gain (i : Index l) (h : typingBelief s (owner l i) = 1/2)
    (full : missing s (l.get i).2.1.rowId (l.get i).2.1 = ∅) :
    prob s l i = 1/4 ∧ yields s l i = (l.get i).2.1.square.thenYields :=
  ⟨chanceAtFault s _ h,SituatedMissionTrial.full _ _ full⟩

theorem tooNarrow (i : Index l)
    (bad : (missing s (l.get i).2.1.rowId (l.get i).2.1).Nonempty) :
    yields s l i = ∅ :=
  (SituatedMissionTrial.refused _ _ bad).1

def trial {T : ℕ} (ht : 2 ≤ T) :=
  SituatedFitRow.buildTrial s (prediction c s l) (allowed c s l) ht

end Forecast

section Keys
open SelectionFeasibility (Attempt observation keep)
open PatternUse (Work Event Witness)

/-- The hole's seenFill test already has all three fields. Reports keep
the other key, which names a worker and a receipt. -/
inductive Key where
  | fill (row statement revision : String)
  | report (row worker receipt : String)
  deriving DecidableEq

def Key.old : Key → Attempt
  | .fill id _ rev => .fill id rev
  | .report id w recpt => .report id w recpt

def workKey (w : Work) : Key :=
  match w.result with
  | .fill _ rev => .fill w.row w.statement rev
  | .notDone who recpt => .report w.row who recpt

theorem workOld (w : Work) : (workKey w).old = w.key := by
  cases w with
  | mk _ _ x => cases x <;> rfl

def reading (e : EntryOn V) : Option (Option Key × ObservationValue) :=
  match e with
  | .fill q o .. => some (some (.fill o.holeId q o.artifactRevision),o.value)
  | .notDone id _ w _ recpt .. => some (some (.report id w recpt),.recordedMismatch)
  | _ => (observation e).map fun t => (none,t.2)

theorem readOld (e : EntryOn V) :
    (reading e).map (fun t => (t.1.map Key.old,t.2)) = observation e := by
  cases e <;> simp [reading,observation,Key.old,Function.comp_def]
  case returned => rename_i b; cases b <;> rfl
  case lengthReached =>
    rename_i n a b k t
    cases a <;> cases b <;> simp
    split <;> rfl

def scan (seen : List Key) : List (EntryOn V) → List ObservationValue
  | [] => []
  | e :: es => match reading e with
    | none => scan seen es
    | some (none,v) => keep es v (scan seen es)
    | some (some k,v) => if k ∈ seen then scan seen es else keep es v (scan (k :: seen) es)

def readings (s : SavedOn V) := scan [] s.trail

def witnesses (us : List PatternUse.Use) (seen : List Key) : List Event → List Witness
  | [] => []
  | .inl u :: es => witnesses (us ++ [u]) seen es
  | .inr w :: es =>
    (if workKey w ∈ seen then [] else [⟨w,PatternUse.owner us w⟩]) ++
      witnesses us (seen ++ [workKey w]) es

def ledger (s : SavedOn V) : PatternUse.Ledger :=
  ⟨(PatternUse.events s).filterMap PatternUse.claim,witnesses [] [] (PatternUse.events s)⟩

/-- This condition includes every history with a single statement per row.
It also permits different statements if their work revisions differ. -/
def separate (ks : List Key) := ∀ a ∈ ks, ∀ b ∈ ks, a.old = b.old → a = b

theorem sameMember (ks : List Key) (k : Key) (ok : separate (k :: ks)) :
    k.old ∈ ks.map Key.old ↔ k ∈ ks := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    exact (ok a (by simp [ha]) k (by simp) e) ▸ ha
  · exact fun h => List.mem_map_of_mem h

def entryKey (e : EntryOn V) := (reading e).bind Prod.fst

theorem sameScan (es : List (EntryOn V)) (seen : List Key)
    (ok : separate (seen ++ es.filterMap entryKey)) :
    scan seen es = SelectionFeasibility.scan (seen.map Key.old) es := by
  induction es generalizing seen with
  | nil => rfl
  | cons e es ih =>
    have old := readOld e
    rw [scan,SelectionFeasibility.scan,← old]
    cases h : reading e with
    | none =>
      exact ih seen (by simpa [entryKey,h] using ok)
    | some t =>
      rcases t with ⟨_ | k,v⟩
      · simp only [Option.map_some,Option.map_none]
        rw [ih seen (by simpa [entryKey,h] using ok)]
      · have all : separate (seen ++ k :: es.filterMap entryKey) := by
          simpa [entryKey,h] using ok
        have small : separate (k :: seen) := by
          intro a ha b hb
          exact all a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)
        have tail : separate (seen ++ es.filterMap entryKey) := by
          intro a ha b hb
          exact all a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)
        have next : separate (k :: seen ++ es.filterMap entryKey) := by
          intro a ha b hb
          exact all a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)
        simp only [Option.map_some,sameMember _ _ small,ih seen tail,ih (k :: seen) next,List.map_cons]

theorem sameReadings (s : SavedOn V) (ok : separate (s.trail.filterMap entryKey)) :
    readings s = SelectionFeasibility.readings s := sameScan _ [] (by simpa using ok)

def eventKey : Event → Option Key
  | .inl _ => none
  | .inr w => some (workKey w)

theorem sameWitnesses (es : List Event) (us : List PatternUse.Use) (seen : List Key)
    (ok : separate (seen ++ es.filterMap eventKey)) :
    witnesses us seen es = PatternUse.scan us (seen.map Key.old) es := by
  induction es generalizing seen us with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | inl a => exact ih _ _ (by simpa [eventKey] using ok)
    | inr w =>
      let k := workKey w
      have all : separate (seen ++ k :: es.filterMap eventKey) := by
        simpa [eventKey,k] using ok
      have small : separate (k :: seen) := by
        intro a ha b hb
        exact all a (by simp at ha ⊢; tauto) b (by simp at hb ⊢; tauto)
      have next : separate ((seen ++ [k]) ++ es.filterMap eventKey) := by
        simpa using all
      rw [witnesses,PatternUse.scan,ih us (seen ++ [k]) next,List.map_append,List.map_singleton]
      rw [← workOld w]
      have e := sameMember _ _ small
      change (workKey w).old ∈ seen.map Key.old ↔ workKey w ∈ seen at e
      simp only [e]
      rfl

theorem sameLedger (s : SavedOn V) (ok : separate ((PatternUse.events s).filterMap eventKey)) :
    ledger s = PatternUse.read s := by
  unfold ledger PatternUse.read
  rw [sameWitnesses _ _ [] (by simpa using ok)]
  rfl

theorem scopeKey (ks : List Key)
    (same : ∀ i q q' a b, Key.fill i q a ∈ ks → Key.fill i q' b ∈ ks → q = q') :
    separate ks := by
  intro u hu v hv e
  cases u <;> cases v <;> simp [Key.old] at e
  · obtain ⟨rfl,rfl⟩ := e
    exact congrArg (fun q => Key.fill _ q _) (same _ _ _ _ _ hu hv)
  · obtain ⟨rfl,rfl,rfl⟩ := e
    rfl

theorem matchesSeen (s : SavedOn V) (id q rev : String) :
    LifecycleClick.seenFill s id q rev = true ↔ Key.fill id q rev ∈ s.trail.filterMap entryKey := by
  simp only [LifecycleClick.seenFill,List.any_eq_true,List.mem_filterMap]
  apply exists_congr
  intro e
  apply and_congr Iff.rfl
  cases e <;> simp [entryKey,reading,observation,and_assoc,Function.comp_def]
  all_goals simp [Option.bind_eq_some_iff]

end Keys

namespace Example
open LifecycleClick (state pattern alternative enlarged judge note altNote)
open LifecycleStart (row)

open SelectionFeasibility (chance belief)
open SituatedHandOver (requestChance)

/-- LifecycleStart.Example.single with the two LifecycleClick fit keys.
The worker, review and statement follow SelectionFeasibility.Clicks.DiagnosisExamples. -/
def x := LifecycleStart.Example.single
def q := "The checker rejects empty names and accepts x"
def fail := LifecycleClick.evidence .recordedMismatch
def pass : HoleObservation := {fail with value := .passingWitness}
def claim (fault : LifecycleClick.Fault) : LifecycleClick.FillReview :=
  {diagnosis := some ⟨fault,"judge","second receipt","The wrong thing was checked."⟩}
def new := q ++ "!"
def c := enlarged x
def firstFit := LifecycleClick.apply c (LifecycleClick.resume x none) (.fitRow "initial")
  (.fit [(pattern x,q,.fits),(alternative x,new,.fits)])
def firstTyping := LifecycleClick.apply c firstFit (.typeHole "initial" (key (pattern x)))
  (LifecycleClick.proposal x q .adequate)
def tried (fault : LifecycleClick.Fault) :=
  LifecycleClick.apply c firstTyping (.attemptFill "initial") (.fill q fail [] (some (claim fault)))
def oldTrail : List (EntryOn Unit) :=
  [.fitted (note (pattern x) q) .fits (some ∅),altNote x new,.typing (judge x q .adequate)]
def faultEntry (fault : LifecycleClick.Fault) : EntryOn Unit :=
  .fill q fail (1/2) (1/10) [] (some ⟨fail,claim fault,x.text.contentHash,
    if fault = .statement then some (1/2) else none⟩)
def failed := tried .statement
def target := {row x with hole := {(row x).hole with typing := .typed q}, belief := some (1/10)}
def choice := record target q 3 (alternative x) new
def result (d : TypingVerdict) := retype c failed choice
  (.typing (alternative x) new "adequacy-review" d)
def completed := LifecycleClick.apply c (result .adequate) (.attemptFill "initial") (.fill new pass)

theorem fits : firstFit = state x .untyped (1/2)
    [.fitted (note (pattern x) q) .fits (some ∅),altNote x new] := by
  simp [firstFit,c,LifecycleClick.apply,LifecycleClick.recordFit,LifecycleClick.resume,
    LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleClick.answered,
    LifecycleClick.refused,LifecycleClick.listedPattern,LifecycleClick.note,LifecycleClick.citation,
    LifecycleClick.FitNote.independent,LifecycleClick.FitNote.positive,LifecycleClick.keys,
    LifecycleClick.key,LifecycleClick.missing,LifecycleClick.finish,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,
    LifecycleStart.start,row,pattern,alternative,LifecycleClick.patternOn,altNote,enlarged,
    LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.seen,LifecycleClick.samples,state]

theorem typed : firstTyping = state x (.typed q) (1/2) oldTrail := by
  let l := [.fitted (note (pattern x) q) .fits (some ∅),altNote x new]
  have e := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,judgments,l,altNote])
  have ok : EligibleIndex c.text (state x .untyped (1/2) l).mission
      (judgments l) (LifecycleClick.single (pattern x)) (only (pattern x)) (row x) := by
    have same : (state x .untyped (1/2) l).mission = LifecycleStart.start x := by
      simp [state,LifecycleStart.start,row]
    rw [same]
    exact e
  have named : heldFit c (state x .untyped (1/2) l) (row x).hole.id (pattern x) q := by
    refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,List.mem_cons_self,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · simp [c,enlarged,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.keys]
    · simp [state,l,altNote,LifecycleClick.refused]
  rw [firstTyping,fits,LifecycleClick.proposal]
  exact (LifecycleClick.applyTyping c q "adequacy-review" .adequate named ok
    (LifecycleClick.oneComparison ok)).trans rfl

theorem diagnosed (fault : LifecycleClick.Fault) :
    tried fault = state x (.typed q) (1/10) (oldTrail ++ [faultEntry fault]) := by
  rw [tried,typed]
  cases fault <;> simp [LifecycleClick.apply,claim,fail,LifecycleClick.validReview,
    LifecycleClick.finalVerdict,LifecycleClick.writeFill,LifecycleClick.state,LifecycleClick.canFill,
    LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
    LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
    LifecycleClick.auditOf,LifecycleClick.update,LifecycleTurn.Examples.instrument,
    LifecycleClick.typingBelief,oldTrail,altNote,judge,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,LifecycleClick.patternOn,faultEntry,q]
  all_goals norm_num

theorem openHere : openFor c failed target q 3 := by
  rw [failed,diagnosed]
  refine ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [target,row],?_,rfl,rfl,?_,?_⟩
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,target]
  · simp [finding,latest,concerns,state,oldTrail,faultEntry,claim,fail,LifecycleClick.evidence,target,row,c,enlarged,LifecycleClick.seen]
  · intro t h _
    exact List.mem_singleton.mp h

theorem withdrawn : withdraw failed "initial" =
    state x .untyped (1/10) (oldTrail ++ [faultEntry .statement]) := by
  rw [failed,diagnosed]
  simp [withdraw,clear,state,row,LifecycleStart.start]

theorem approved : candidate c failed target (alternative x) new := by
  refine ⟨⟨⟨q,3,openHere,by simp [new]⟩,?_,?_⟩,?_⟩
  · rw [failed,diagnosed]
    refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [c,enlarged,LifecycleClick.draft,LifecycleClick.key]
    · simp [state,oldTrail,altNote,faultEntry,alternative,pattern,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.patternOn]
    · simp [c,enlarged,LifecycleClick.Draft.listing,LifecycleClick.draft,LifecycleClick.seen,LifecycleClick.samples,state,oldTrail,altNote,faultEntry,LifecycleClick.key,LifecycleClick.note,LifecycleClick.citation,alternative,pattern,LifecycleClick.patternOn]
    · simp [LifecycleClick.refused,state,oldTrail,altNote,judge,faultEntry,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,alternative,LifecycleClick.patternOn]
  · unfold eligible
    rw [show target.hole.id = "initial" from rfl,withdrawn,failed,diagnosed]
    let t := oldTrail ++ [faultEntry .statement]
    have ok := LifecycleClick.alternate x t (by
      simp [LifecycleFirstFit.openQuestion,t,oldTrail,altNote,judgments,judge,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        LifecycleFirstFit.asked,LifecycleFirstFit.question,pattern,alternative,LifecycleClick.patternOn,faultEntry])
    refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,?_,?_,?_,ok.fresh,?_⟩
    · exact ⟨ok.fit.1,ok.fit.2.1,ok.fit.2.2.1,ok.fit.2.2.2.1,by
        simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,clear,target],ok.fit.2.2.2.2.2⟩
    · exact fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [clear,target,row],rfl,rfl⟩
    · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,
        LifecycleClick.single,alternative,pattern,LifecycleClick.patternOn]
    · intro u hu _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hu))).elim

  · rw [failed,diagnosed]
    refine ⟨note (alternative x) new,some ∅,?_,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · simp [LifecycleClick.owed,withdraw,state,target,row,clear,LifecycleStart.start,
        note,alternative,pattern,LifecycleClick.patternOn,LifecycleClick.finish,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled]

theorem beliefs :
    typingBelief firstTyping "initial" = 9/10 ∧ typingBelief failed "initial" = 1/2 ∧
    LifecycleClick.prior failed (.attemptFill "initial") = 1/10 ∧
    typingBelief (withdraw failed "initial") "initial" = 9/10 ∧
    requestChance failed "initial" = 1/4 ∧
    requestChance (withdraw failed "initial") "initial" = 41/100 := by
  rw [typed,failed,diagnosed]
  refine ⟨rfl,rfl,rfl,rfl,chanceAtFault _ _ rfl,?_⟩
  rw [SituatedHandOver.requestChance,show typingBelief _ _ = 9/10 from rfl]
  norm_num [SituatedHandOver.bound,SituatedTypingChoice.Forecast.chance,
    SituatedTypingChoice.Forecast.adequateValue,SituatedTypingChoice.Forecast.passing]

theorem alternativeReady :
    (alternative x,new) ∈ candidates c failed target [pattern x,alternative x] ∧
    LifecycleSplit.askNow c failed target ∧
    Action.attemptFill "initial" ∈ LifecycleClick.actions c failed ∧
    Action.fitRow "initial" ∉ LifecycleClick.actions c failed := by
  refine ⟨(listed _ _ _ _ _ _).mpr ⟨by simp,approved⟩,?_,?_,(noQuestion _ _ _ new openHere).2⟩
  · rw [failed,diagnosed]
    simp [LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,
      LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.finish,
      state,row,target,LifecycleStart.start,oldTrail,altNote,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,faultEntry,claim,fail,LifecycleClick.evidence,
      LifecycleSplit.pending,LifecycleClick.needsWrite,LifecycleClick.closed,c,enlarged,LifecycleClick.seen,
      LifecycleHoleContext.contextOf]
  · rw [failed,diagnosed]
    simp [LifecycleHoleContext.held,LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,
      LifecycleHoleWork.CanWork]

theorem workFault :
    candidates c (tried .work) target [pattern x,alternative x] = [] ∧
    typingBelief (tried .work) "initial" = 9/10 := by
  rw [diagnosed]
  refine ⟨?_,rfl⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨p,w⟩ mem
  obtain ⟨_,⟨⟨⟨old,i,h,_⟩,_⟩,_⟩⟩ := (listed _ _ _ _ _ _).mp mem
  have no := h.2.2.2.2.2.1
  simp [finding,latest,concerns,state,oldTrail,faultEntry,claim,fail,LifecycleClick.evidence,target,row] at no

def breadcrumb (d : TypingVerdict) :=
  LifecycleFirstFit.breadcrumb (row x) (alternative x) (fun _ => new) "adequacy-review" d

theorem written (d : TypingVerdict) :
    result d = state x (if d = .adequate then .typed new else .untyped)
      (if d = .adequate then 1/2 else 1/10)
      (oldTrail ++ [faultEntry .statement,.typing (breadcrumb d)]) := by
  have full : missing failed target.hole.id (alternative x) = ∅ := by
    rw [failed,diagnosed]
    simp [missing,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,state,target,row,alternative,pattern,
      LifecycleClick.patternOn,LifecycleStart.start]
  rw [result,choice,write _ _ _ _ _ _ _ approved.1 _ _ _ _ (Finset.empty_subset _),
    show (LifecycleClick.typingRead d (∅ ∪ missing failed target.hole.id (alternative x))).1 =
      d by simp [full,LifecycleClick.typingRead]]
  have empty : LifecycleClick.partFacts (withdraw failed target.hole.id) target.hole.id (alternative x) ∅ = ∅ := by
    have e : missing (withdraw failed target.hole.id) target.hole.id (alternative x) = ∅ := by
      rw [show target.hole.id = "initial" from rfl,withdrawn]
      simp [missing,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,state,row,alternative,pattern,
        LifecycleClick.patternOn,LifecycleStart.start]
    simp [LifecycleClick.partFacts,e]
  rw [full,empty]
  cases d <;> simp [replace,reset,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    LifecycleClick.single,only,clear,withdraw,failed,diagnosed,state,target,row,LifecycleStart.start,
    breadcrumb,alternative,pattern,LifecycleClick.patternOn,provisional]

theorem workerRecords :
    LifecycleClick.workerHistory failed target = [faultEntry .statement] ∧
    LifecycleClick.workerHistory (result .adequate) {target with hole := {target.hole with typing := .typed new}} = [] ∧
    LifecycleClick.workerHistory (result .inadequate) (row x) = [] := by
  rw [written,written,failed,diagnosed]
  -- The old failure remains in the trail even when the new worker cannot see it.
  exact ⟨rfl,rfl,rfl⟩

theorem acceptedAgain :
    (result .adequate).mission.rows = [{row x with hole := {(row x).hole with typing := .typed new}}] ∧
    LifecycleClick.prior (result .adequate) (.attemptFill "initial") = 1/2 ∧
    typingBelief (result .adequate) "initial" = 9/10 ∧
    chance (belief (readings (result .adequate))) = 2/11 := by
  rw [written]
  exact ⟨rfl,rfl,rfl,SelectionFeasibility.mismatch⟩

theorem refusedAgain :
    (result .inadequate).mission.rows = [{row x with belief := some (1/10)}] ∧
    typingBelief (result .inadequate) "initial" = 1/10 ∧
    chance (belief (readings (result .inadequate))) = 2/11 ∧
    Action.typeHole "initial" (key (pattern x)) ∈ LifecycleClick.actions c (result .inadequate) ∧
    Action.typeHole "initial" (key (alternative x)) ∉ LifecycleClick.actions c (result .inadequate) := by
  rw [written]
  let st := state x .untyped (1/10) (oldTrail ++ [faultEntry .statement,.typing (breadcrumb .inadequate)])
  let t := {row x with belief := some (1/10)}
  refine ⟨rfl,by norm_num [typingBelief,state,oldTrail,faultEntry,breadcrumb,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,alternative,pattern,LifecycleClick.patternOn,
    provisional,LifecycleTurn.Examples.instrument,row]; decide,SelectionFeasibility.mismatch,?_,?_⟩
  · have ok : EligibleIndex c.text st.mission (judgments st.trail) (LifecycleClick.single (pattern x))
        (only (pattern x)) t := by
      let l := oldTrail ++ [faultEntry .statement,.typing (breadcrumb .inadequate)]
      have e := LifecycleClick.eligible x l (by
        simp [judgments,l,oldTrail,judge,breadcrumb,altNote,faultEntry,LifecycleFirstFit.openQuestion,
          LifecycleFirstFit.question,LifecycleFirstFit.asked,LifecycleFirstFit.breadcrumb,
          LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,alternative,pattern,LifecycleClick.patternOn])
      refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,?_,
        fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [t,row],rfl,rfl⟩,?_,e.fresh,
        fun y h _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp h))).elim⟩
      · exact ⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,e.fit.2.2.2.1,by
          simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,st,state,row,LifecycleStart.start,t],e.fit.2.2.2.2.2⟩
      · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,st,state,row,LifecycleStart.start,
          LifecycleClick.single,pattern,LifecycleClick.patternOn]
    have named : heldFit c st t.hole.id (pattern x) q := by
      refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
      · simp [c,enlarged,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.keys]
      · exact List.mem_append_left _ List.mem_cons_self
      · rfl
      · simp [st,state,t,row,oldTrail,altNote,breadcrumb,judge,faultEntry,LifecycleClick.refused,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,alternative,
          pattern,LifecycleClick.patternOn,c,enlarged,LifecycleClick.seen]
    have offered := LifecycleClick.restoredTyping c named ok (LifecycleClick.oneComparison ok)
    change Action.typeHole t.hole.id (key (pattern x)) ∈ LifecycleClick.actions c st
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
    exact .inr ⟨t,ok.listed,by simp [show ¬ settled st t by
      simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,st,state,t,row,LifecycleStart.start],ok.work,offered]⟩
  · have banned : (alternative x).patternHash ∈ LifecycleClick.refused "initial" c.textHash st := by
      simp [st,state,oldTrail,altNote,breadcrumb,judge,faultEntry,LifecycleClick.refused,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        alternative,pattern,LifecycleClick.patternOn,c,enlarged,LifecycleClick.seen,row]
    change Action.typeHole "initial" (key (alternative x)) ∉ LifecycleClick.actions c st
    intro mem
    simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
      List.mem_toFinset,List.mem_flatMap] at mem
    obtain ⟨u,_,m⟩ := mem
    split at m
    · contradiction
    rcases List.mem_append.mp m with a|b
    · split at a
      · obtain ⟨id,hit⟩ := (LifecycleClick.offersTyping c st u _ _).mp a
        obtain ⟨held,_⟩ := List.mem_filter.mp hit
        obtain ⟨f,_,yes⟩ := List.mem_filterMap.mp held
        cases f with
        | fitted f v a =>
          cases v with
          | fits =>
            dsimp only at yes
            split at yes
            · rename_i h
              obtain ⟨p,eq,_,no,_⟩ := h
              split at yes
              · have hash : p.patternHash = (alternative x).patternHash := by
                  have a := congrArg (·.2) (Option.some.inj yes)
                  exact (congrArg (fun n => n.cited.hash) eq).trans a
                rw [← id,hash] at no
                exact no banned
              · contradiction
            · contradiction
          | _ => contradiction
        | _ => contradiction
      · contradiction
    · split at b <;> simp at b

theorem differentKey :
    LifecycleClick.seenFill (result .adequate) "initial" q pass.artifactRevision = true ∧
    LifecycleClick.seenFill (result .adequate) "initial" new pass.artifactRevision = false ∧
    (workKey (PatternUse.fill q fail)).old = (workKey (PatternUse.fill new pass)).old ∧
    workKey (PatternUse.fill q fail) ≠ workKey (PatternUse.fill new pass) := by
  rw [written]
  exact ⟨rfl,rfl,rfl,by simp [workKey,PatternUse.fill,new,q]⟩

theorem delivery :
    LifecycleClick.delivered completed = true ∧
    LifecycleClick.prior completed (.attemptFill "initial") = 9/10 ∧
    SelectionFeasibility.readings completed = [.recordedMismatch] ∧
    readings completed = [.recordedMismatch,.passingWitness] ∧
    chance (belief (SelectionFeasibility.readings completed)) = 2/11 ∧
    chance (belief (readings completed)) = 2/3 := by
  have endState : completed = state x (.filled new) (9/10)
      (oldTrail ++ [faultEntry .statement,.typing (breadcrumb .adequate),.fill new pass (1/2) (9/10)]) := by
    rw [completed,written]
    simp [LifecycleClick.apply,pass,fail,LifecycleClick.writeFill,LifecycleClick.state,LifecycleClick.canFill,
      LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
      LifecycleSplit.restoreCompleted,LifecycleClick.auditOf,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      oldTrail,altNote,judge,faultEntry,new,q]
    norm_num
  rw [endState]
  refine ⟨?_,rfl,rfl,rfl,SelectionFeasibility.mismatch,?_⟩
  · simp [LifecycleClick.delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  · change chance (belief [.recordedMismatch,.passingWitness]) = 2/3
    simp (disch := decide) [chance,belief,DarkTower.AIF.SlowUpdate.update,DarkTower.AIF.SlowUpdate.post,
      DarkTower.AIF.SlowUpdate.evid,SelectionFeasibility.prior,SelectionFeasibility.states,Finset.sum_insert,
      DarkTower.AIF.SlowUpdate.lik,SelectionFeasibility.channel,CascadeEFE.finiteKernel,
      SelectionFeasibility.likelihood,LifecycleTurn.instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument]
    norm_num


/-- The same failure with only the first pattern ever judged. -/
def alone := state x (.typed q) (1/10)
  [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate),faultEntry .statement]

theorem aloneOffers :
    candidates c alone target [pattern x,alternative x] = [] ∧
    LifecycleSplit.askNow c alone target ∧
    Action.fitRow "initial" ∉ LifecycleClick.actions c alone := by
  have openRow : openFor c alone target q 2 := by
    refine ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [target,row],?_,
      rfl,rfl,rfl,fun _ h _ => List.mem_singleton.mp h⟩
    simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,alone,state,target,row,
      LifecycleStart.start]
  refine ⟨?_,?_,(noQuestion _ _ _ new openRow).2⟩
  · apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨p,w⟩ h
    obtain ⟨_,ok⟩ := (listed _ _ _ _ _ _).mp h
    obtain ⟨j,d,a,named,_⟩ := ok.1.2.1.2.1
    simp [alone,state,faultEntry,note,LifecycleClick.citation] at named
    have eq : w = q := by tauto
    exact different _ _ _ _ openRow (eq ▸ ok)
  · simp [LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,
      LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.finish,
      alone,state,row,target,LifecycleStart.start,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,faultEntry,claim,fail,LifecycleClick.evidence,
      LifecycleSplit.pending,LifecycleClick.needsWrite,LifecycleClick.closed,c,enlarged,LifecycleClick.seen,
      LifecycleHoleContext.contextOf]

theorem missingFit :
    candidates c failed target [pattern x] = [] ∧
    LifecycleSplit.askNow c failed target ∧ Action.fitRow "initial" ∉ LifecycleClick.actions c failed := by
  refine ⟨?_,alternativeReady.2.1,alternativeReady.2.2.2⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨p,w⟩ h
  obtain ⟨mem,ok⟩ := (listed _ _ _ _ _ _).mp h
  rw [List.mem_singleton.mp mem] at ok
  obtain ⟨old,i,openRow,ne⟩ := ok.1.1
  have eq : old = q := by
    have typed := (current _ _ _ openRow).2.1
    exact HoleTyping.typed.inj typed.symm
  obtain ⟨j,d,a,named,_⟩ := ok.1.2.1.2.1
  rw [failed,diagnosed] at named
  simp [state,oldTrail,altNote,faultEntry,alternative,pattern,LifecycleClick.patternOn,
    note,LifecycleClick.citation] at named
  exact ne (by rw [eq]; exact named.1.2.1)

theorem spent (d : TypingVerdict) :
    finding c (result d) target = none := by
  rw [written]
  exact closesTyping c (state x (if d = .adequate then .typed new else .untyped)
    (if d = .adequate then 1/2 else 1/10) (oldTrail ++ [faultEntry .statement]))
    target (breadcrumb d) ∅ ∅ ∅ d "" rfl

theorem ledgerChange :
    (PatternUse.read completed).witnesses.length = 1 ∧
    (ledger completed).witnesses.length = 2 := by
  have endState : completed = state x (.filled new) (9/10)
      (oldTrail ++ [faultEntry .statement,.typing (breadcrumb .adequate),.fill new pass (1/2) (9/10)]) := by
    rw [completed,written]
    simp [LifecycleClick.apply,pass,fail,LifecycleClick.writeFill,LifecycleClick.state,LifecycleClick.canFill,
      LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
      LifecycleSplit.restoreCompleted,LifecycleClick.auditOf,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      oldTrail,altNote,judge,faultEntry,new,q]
    norm_num
  rw [endState]
  exact ⟨rfl,rfl⟩


open DarkTower.AIF.CascadeBuild

def supply : Supply Unit := [(target,alternative x,new)]
def slot : Index supply := ⟨0,by decide⟩

theorem forecast :
    available c failed supply slot ∧
    prob failed supply slot = 1/4 ∧
    yields failed supply slot = {()} ∧
    SituatedSplitRow.chanceFor c failed (.inl "initial") =
      SituatedTypingChoice.Forecast.mix (1/4) ∅ {()} := by
  refine ⟨approved,beliefs.2.2.2.2.1,?_,?_⟩
  · have full : missing failed (alternative x).rowId (alternative x) = ∅ := by
      rw [failed,diagnosed]
      simp [missing,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,state,row,alternative,pattern,
        LifecycleClick.patternOn,LifecycleStart.start]
    exact SituatedMissionTrial.full _ _ full
  · rw [SituatedSplitRow.chanceFor,SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]
    rw [failed,diagnosed]
    rfl

def twice := LifecycleClick.apply c failed (.attemptFill "initial")
  (.fill q {fail with artifactRevision := "other work"} [] (some (claim .statement)))

theorem twiceOpen :
    typingBelief twice "initial" = 1/10 ∧ prob twice supply slot = 9/100 := by
  have low : typingBelief twice "initial" = 1/10 := by
    rw [twice,failed,diagnosed]
    simp [LifecycleClick.apply,claim,fail,LifecycleClick.validReview,
      LifecycleClick.finalVerdict,LifecycleClick.writeFill,LifecycleClick.state,LifecycleClick.canFill,
      LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
      LifecycleClick.auditOf,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      LifecycleClick.typingBelief,oldTrail,altNote,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,LifecycleClick.patternOn,faultEntry,q]
    norm_num
  exact ⟨low,chanceAfterTwo _ _ low⟩

theorem workLoses :
    SituatedHandOver.attempts c failed = ∅ ∧
    (LifecycleClick.direct (LifecycleClick.prior failed (.attemptFill "initial"))).expectedFreeEnergy
      LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 = ↑LifecycleClick.retryG ∧
    ¬ LifecycleClick.beats failed "initial" := by
  have low := beliefs.2.2.1
  have no : ¬ LifecycleClick.beats failed "initial" := by
    intro win
    exact SituatedHandOver.retryOut c failed (by rw [failed,diagnosed]; rfl) "initial" low
      ((SituatedHandOver.offered _ _ _).mpr ⟨alternativeReady.2.2.1,win⟩)
  refine ⟨?_,by rw [low,LifecycleClick.retryScore],no⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨mem,win⟩ := (SituatedHandOver.offered _ _ _).mp hi
  rw [failed,diagnosed] at mem
  simp [LifecycleHoleContext.held,LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
    LifecycleHoleRows.Available] at mem
  subst i
  exact no win

end Example

namespace NarrowCase
open Example (x q new fail claim)
open LifecycleClick (note patternOn oneView)
open LifecycleClick.OmissionExample (startTwo)
open LifecycleStart (row)

def p := patternOn x true
def c := oneView x true
def r := Example.target
def fault : EntryOn Bool := .fill q fail (1/2) (1/10) []
  (some ⟨fail,claim .statement,x.text.contentHash,some (1/2)⟩)
def s : SavedOn Bool :=
  {startTwo x with
    mission := {(startTwo x).mission with rows := [r]}
    trail := [.fitted (note p new) .fits (some {false}),fault]}

theorem openHere : openFor c s r q 1 := by
  refine ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [r,Example.target,row],?_,rfl,rfl,rfl,
    fun _ h _ => List.mem_singleton.mp h⟩
  simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,s,r,Example.target,
    startTwo,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,row]

theorem inHand : judged c s r p new := by
  refine ⟨⟨q,1,openHere,by simp [new]⟩,?_,?_⟩
  · refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some {false},List.mem_cons_self,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · simp [c,p,oneView,LifecycleClick.samples,LifecycleClick.keys]
    · simp [s,fault,LifecycleClick.refused]
  · have e := LifecycleClick.oneEligible x true
    refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,
      ⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,?_,?_,?_,?_⟩
    · simp [s,r,Example.target,startTwo,withdraw,clear,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · exact fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [r,Example.target,clear,row],rfl,rfl⟩
    · simp [s,r,Example.target,startTwo,withdraw,clear,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,p,patternOn]
    · simp [s,judgments,fault,LifecycleFirstFit.openQuestion]
    · intro t h _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp h))).elim

theorem notOffered :
    key p ∈ LifecycleClick.fitsInHand c (withdraw s r.hole.id) (clear r.hole.id r) ∧
    ¬ candidate c s r p new ∧
    Action.typeHole r.hole.id (key p) ∉ LifecycleClick.actions c (withdraw s r.hole.id) := by
  have no : ¬ candidate c s r p new := by
    rintro ⟨_,f,k,mem,_,_,_,_,covers⟩
    simp [withdraw,s,fault] at mem
    obtain ⟨rfl,rfl⟩ := mem
    have bad : false ∈ LifecycleClick.owed (withdraw s r.hole.id) (clear r.hole.id r) := by
      simp [LifecycleClick.owed,withdraw,s,r,Example.target,clear,startTwo,LifecycleClick.fresh,
        LifecycleClick.freshFor,LifecycleStart.start,row,LifecycleClick.finish,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled]
    exact (by simp [note,p,patternOn] : false ∉ (note p new).thenFacts) (covers bad)
  exact ⟨(atChoice _ _ _ _ _ inHand).2.2.2,no,fun m => no ((ordinaryOffer _ _ _ _ _ inHand).mpr m)⟩

theorem narrowRefusal :
    let t := retype c s (record r q 1 p new) (.typing p new "review" .adequate)
    t.mission = (withdraw s r.hole.id).mission ∧ p.patternHash ∈ LifecycleClick.refused r.hole.id c.textHash t := by
  apply narrow _ _ _ _ _ _ _ inHand
  have empty : finish s = ∅ := by
    ext z
    simp [finish,LifecycleFirstFit.factsHeld,s,r,Example.target,startTwo,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleStart.start,row,LifecycleHoleContext.Filled]
  rw [missing,empty]
  exact (by decide : SDiff.sdiff (SDiff.sdiff ({true,false} : Finset Bool) ∅) {true} ≠ ∅)

end NarrowCase

namespace Reopened
open LifecycleSplit.Refuted.Cases.Again (backA r keptB newFit typed backTyped reopens beforeB)
open LifecycleSplit.Refuted.Cases (outerEntry)
open LifecycleSplit.Nested (F)
open LifecycleClick (note)
open Example (claim fail)

def other := {newFit with patternId := "next", patternHash := "next-v1"}
def view : ViewOn F :=
  ⟨"Both",r.hole.place.reading.contentHash,LifecycleClick.samples [key newFit,key other]⟩
def fits := LifecycleClick.apply view backA (.fitRow "initial")
  (.fit [(newFit,"Combination",.fits),(other,"Another combination",.fits)])
def first := LifecycleClick.apply view fits (.typeHole "initial" (key newFit))
  (.typing newFit "Combination" "new" .adequate)
def bad := LifecycleClick.apply view first (.attemptFill "initial")
  (.fill "Combination" fail [] (some (claim .statement)))
def target := {typed with belief := some (1/12)}

theorem supplied :
    fits.mission = backA.mission ∧ fits.splits = [outerEntry] ∧
    fits.trail = backA.trail ++ [.fitted (note newFit "Combination") .fits (some ∅),
      .fitted (note other "Another combination") .fits (some ∅)] := by
  simp [fits,LifecycleClick.apply,LifecycleClick.recordFit,LifecycleClick.answered,
    LifecycleClick.listedPattern,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.key,
    LifecycleClick.FitNote.independent,view,LifecycleClick.samples,reopens.2.2.2.2.1,
    LifecycleClick.refused,reopens.2.2.2.2.2.1,beforeB.2.2.2.2,newFit,other,LifecycleSplit.Example.pattern,
    show r.hole.id = "initial" from rfl,missing]

theorem typedFirst :
    first.mission = backTyped.saved.mission ∧ first.splits = [outerEntry] ∧
    first.trail = fits.trail ++ [.typing (LifecycleFirstFit.breadcrumb r newFit
      (fun _ => "Combination") "new" .adequate)] := by
  obtain ⟨h,done⟩ := LifecycleSplit.Refuted.Cases.Again.typing
  have e : EligibleIndex view.text fits.mission (judgments fits.trail) (LifecycleClick.single newFit) (only newFit) r := by
    rw [supplied.1,supplied.2.2]
    simpa [judgments,view] using h
  have named : heldFit view fits r.hole.id newFit "Combination" := by
    refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [view,LifecycleClick.samples,LifecycleClick.key]
    · rw [supplied.2.2]
      exact List.mem_append_right _ List.mem_cons_self
    · simp [view,LifecycleClick.samples,supplied.2.2,reopens.2.2.2.2.2.1,beforeB.2.2.2.2]
    · simp [LifecycleClick.refused,supplied.2.2,reopens.2.2.2.2.2.1,beforeB.2.2.2.2]
  have full : missing fits r.hole.id newFit = ∅ := by
    rw [missing,supplied.1,show r.hole.id = "initial" from rfl,reopens.2.1]
    simp [newFit,LifecycleSplit.Example.pattern]
  have eq := LifecycleClick.applyTyping view "Combination" "new" .adequate named e full
  dsimp only at eq
  unfold first
  rw [show "initial" = r.hole.id from rfl,eq]
  refine ⟨?_,supplied.2.1,rfl⟩
  simp only [LifecycleFirstFit.write,supplied.1] at done ⊢
  exact done

theorem diagnosedAgain :
    bad.mission.rows = [target,keptB] ∧ bad.mission.wantOf = backA.mission.wantOf ∧
    bad.mission.stated = backA.mission.stated ∧ bad.splits = [outerEntry] ∧
    bad.trail = first.trail ++ [.fill "Combination" fail (9/20) (1/12) []
      (some ⟨fail,claim .statement,view.textHash,some (1/2)⟩)] := by
  have rows : first.mission.rows = [typed,keptB] := by rw [typedFirst.1]; rfl
  have prior : typed.belief = some (9/20) := reopens.2.2.2.2.2.2.1
  have work : LifecycleClick.canFill first typed "initial" :=
    ⟨⟨by rw [rows]; simp,rfl⟩,by decide,rfl,⟨_,rfl⟩,by simp [LifecycleClick.waitingNeed,show typed.needs = some [] from rfl]⟩
  have fresh : ¬ LifecycleSplit.repeatedRevision first "initial" fail := by
    simp [LifecycleSplit.repeatedRevision,typedFirst.2.1,outerEntry,LifecycleSplit.Nested.outer,
      LifecycleSplit.Nested.plan,LifecycleSplit.Nested.a,LifecycleSplit.Nested.b,
      LifecycleSplit.Nested.part,LifecycleSplit.Example.reading,fail,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs]
  have before : typingBelief first "initial" = 9/10 := by
    rw [typingBelief,typedFirst.2.2,rows,List.reverse_append]
    rfl
  have seen : LifecycleClick.seenFill first "initial" "Combination" fail.artifactRevision = false := by
    simp [LifecycleClick.seenFill,typedFirst.2.2,supplied.2.2,reopens.2.2.2.2.2.1,beforeB.2.2.2.2,LifecycleSplit.Nested.b,LifecycleSplit.Nested.part]
  unfold bad
  simp only [LifecycleClick.apply,if_neg (show ¬ (fail.holeId = "initial" ∧
    (LifecycleSplit.repeatedRevision first "initial" fail ∨
      LifecycleClick.seenFill first "initial" "Combination" fail.artifactRevision = true)) from
    fun h => h.2.elim fresh (fun eq => Bool.false_ne_true (seen.symm.trans eq))),rows]
  rw [show [typed,keptB].find? (fun t => t.hole.id == "initial") = some typed from rfl]
  dsimp only
  rw [if_pos (by simp [work,LifecycleClick.assumedEmpty,show typed.needs = some [] from rfl,claim,fail,LifecycleClick.validReview,
    LifecycleClick.finalVerdict,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
    LifecycleTurn.JudgeIndependent,provisional]; rfl)]
  simp [LifecycleClick.finalVerdict,claim,fail,LifecycleClick.evidence,LifecycleClick.writeFill,prior,target,
    LifecycleClick.auditOf,before,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,
    typedFirst.2.1,typedFirst.1,show typed.hole.id = "initial" from rfl]
  norm_num
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem again :
    bad.splits = [outerEntry] ∧ ¬ LifecycleSplit.absent bad outerEntry.proposal ∧
    candidate view bad target other "Another combination" := by
  have row : target ∈ bad.mission.rows := by rw [diagnosedAgain.1]; simp
  have finishBad : finish bad = {2} := by
    ext z
    simp [finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,diagnosedAgain.1,diagnosedAgain.2.1,diagnosedAgain.2.2.1,
      reopens.2.2.1,reopens.2.2.2.1,target,typed,r,LifecycleSplit.Refuted.parentBack,
      LifecycleSplit.Nested.outer,LifecycleSplit.Nested.plan,LifecycleSplit.Nested.root,
      LifecycleSplit.Example.whole,LifecycleStart.row,keptB,LifecycleSplit.Nested.filled,
      LifecycleHoleContext.fill,LifecycleSplit.child,LifecycleSplit.Nested.b,LifecycleSplit.Nested.part]
  have openRow : openFor view bad target "Combination" 4 := by
    refine ⟨⟨row,rfl⟩,by decide,?_,rfl,rfl,?_,?_⟩
    · rintro (credit|⟨_,sub⟩)
      · have no := LifecyclePlanBoundary.creditFilled _ _ credit
        simp [LifecycleHoleContext.Filled,target,typed] at no
      · change _ ⊆ finish bad at sub
        rw [finishBad,diagnosedAgain.2.1,show target.hole.id = "initial" from rfl,reopens.2.1] at sub
        exact (by decide : ¬ (Finset.univ : Finset F) ⊆ {2}) sub
    · rw [finding,latest,diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2,
        reopens.2.2.2.2.2.1,beforeB.2.2.2.2]
      rfl
    · intro u hu id
      rw [diagnosedAgain.1] at hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · rfl
      · contradiction
  refine ⟨diagnosedAgain.2.2.2.1,onTable _ _ _ row rfl,⟨⟨⟨"Combination",4,openRow,by decide⟩,?_,?_⟩,?_⟩⟩
  · refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [view,LifecycleClick.samples,LifecycleClick.key]
    · rw [diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · simp [view,LifecycleClick.samples,diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2,
        reopens.2.2.2.2.2.1,beforeB.2.2.2.2]
    · simp [diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2,
        reopens.2.2.2.2.2.1,beforeB.2.2.2.2,LifecycleClick.refused,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,other,newFit,LifecycleSplit.Example.pattern]
  · have rows : (withdraw bad target.hole.id).mission.rows = [clear target.hole.id target,keptB] := by
      rw [withdraw,diagnosedAgain.1]
      exact congrArg (fun t => [clear target.hole.id target,t]) (sameRow _ _ (by decide))
    have heldNow : (LifecycleFirstFit.facts (withdraw bad target.hole.id).mission).holds = {2} := by
      change finish _ = _
      rw [held _ _ (by
        intro u hu id
        rw [openRow.2.2.2.2.2.2 u hu id]
        simp [LifecycleHoleContext.Filled,target,typed])]
      exact finishBad
    obtain ⟨e,_⟩ := LifecycleSplit.Refuted.Cases.Again.typing
    refine ⟨by rw [rows]; simp,?_,rfl,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,?_,?_,?_,?_⟩
    · intro u hu id
      rw [rows] at hu
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl
      · rfl
      · contradiction
    · rw [heldNow,show (withdraw bad target.hole.id).mission.wantOf = backA.mission.wantOf from
        diagnosedAgain.2.1,show (clear target.hole.id target).hole.id = "initial" from rfl,reopens.2.1]
      decide +kernel
    · exact fun _ => ⟨⟨by rw [rows]; simp,rfl⟩,by decide,rfl,rfl⟩
    · rw [heldNow]
      exact (by decide +kernel : ¬ (Finset.univ : Finset F) ⊆ {2})
    · rw [diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2,
        reopens.2.2.2.2.2.1,beforeB.2.2.2.2]
      simp [judgments,LifecycleFirstFit.openQuestion,LifecycleFirstFit.asked,LifecycleFirstFit.question,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        LifecycleClick.single,only,other,newFit,LifecycleSplit.Example.pattern,show r.hole.id = "initial" from rfl]
    · intro t ht _ id
      rw [rows] at ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · contradiction
      · rw [show (withdraw bad target.hole.id).mission.wantOf = backA.mission.wantOf from
          diagnosedAgain.2.1, show keptB.hole.id = "B" from rfl,reopens.2.2.1]
        exact (by decide +kernel : (Finset.univ : Finset F) ≠ {2})
  · refine ⟨note other "Another combination",some ∅,?_,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
    · change _ ∈ bad.trail
      rw [diagnosedAgain.2.2.2.2,typedFirst.2.2,supplied.2.2]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact Finset.subset_univ _

end Reopened

end
end DarkTower.WarMachine.LifecycleRetype
