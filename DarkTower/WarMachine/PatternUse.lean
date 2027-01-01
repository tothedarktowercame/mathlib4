import DarkTower.WarMachine.PatternTheta
import DarkTower.WarMachine.LifecycleSplit
import DarkTower.WarMachine.SelectionFeasibilityTrail

/-!
Read the mission's own `EntryOn` and `SplitEntry` in order. A fit alone
supplies no use. A typing keeps both the judge's word and the effective
verdict. A division keeps the review and the acceptance separately.
Only an accepted division installs statements and contributes built work.
A use without results says nothing about whether the row is still open.

A fill is keyed by row, statement and revision, a report by row, worker and receipt.
The same artifact judged for a parent and later for a part is two judgments
on two claims. Keep both. A matching installation may lack a pattern key.
No installation means the attempt is listed separately.

`PatternTheta.witnessedOutcomes` needs a witnessed Boolean for an actual
fire. This reader supplies the recorded outcomes, without choosing that
Boolean, learning anything or changing `clickReading`.
-/

namespace DarkTower.WarMachine.PatternUse
open LifecycleClick (SavedOn EntryOn SplitEntry)
open LifecycleHole (TypingVerdict TypingBreadcrumb)
open LifecycleTurn (ObservationValue HoleObservation EvidenceProvenance)
open SelectionFeasibility (Attempt)
open scoped Classical List
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

inductive Purpose where
  | typing (statement : String) (said effective : TypingVerdict) (receipt : EvidenceProvenance)
  | split (name : String) (accepted : Bool) (review : Option TypingVerdict)
      (parts : List (String × String))
  deriving DecidableEq

/-- The position is local to the trail for a typing and to the split
ledger for a division. The two kinds have separate positions. -/
structure Use where
  mission : String
  row : String
  pattern : Option (String × String)
  place : Nat
  purpose : Purpose
  deriving DecidableEq

def typing (mission : String) (n : Nat) (b : TypingBreadcrumb) (said : TypingVerdict) : Use :=
  ⟨mission,b.before.id,b.observation.pattern,n,
    .typing b.observation.proposal said b.observation.verdict b.observation.evidence.evidence⟩

def division (mission : String) (n : Nat) (s : SplitEntry V) : Use :=
  let p := s.proposal
  ⟨mission,p.parent.hole.id,LifecycleSplit.patternName p,n,
    .split p.name s.accepted (p.review.map (·.verdict)) (p.parts.map fun a => (a.id,a.statement))⟩

inductive Result where
  | fill (value : ObservationValue) (revision : String)
  | notDone (worker receipt : String)
  deriving DecidableEq

structure Work where
  row : String
  statement : String
  result : Result
  deriving DecidableEq

def Work.key (w : Work) : Attempt :=
  match w.result with
  | .fill _ revision => .fill w.row w.statement revision
  | .notDone worker receipt => .report w.row worker receipt

def fill (q : String) (o : HoleObservation) : Work :=
  ⟨o.holeId,q,.fill o.value o.artifactRevision⟩

def Use.accepted (u : Use) : Bool :=
  match u.purpose with
  | .typing _ _ effective _ => decide (effective = .adequate)
  | .split _ accepted .. => accepted

def Use.matches (u : Use) (w : Work) : Bool :=
  u.accepted && match u.purpose with
  | .typing q .. => decide (u.row = w.row ∧ q = w.statement)
  | .split _ _ _ parts => parts.contains (w.row,w.statement)

def owner (uses : List Use) (w : Work) :=
  uses.reverse.find? (fun u => u.matches w)

abbrev Event := Use ⊕ Work

def step (mission : String) (x : EntryOn V × Nat) : List Event :=
  match x.1 with
  | .naming _ => []
  | .typing b _ said .. => [.inl (typing mission x.2 b said)]
  | .fill q o .. => [.inr (fill q o)]
  | .notDone id q worker _ receipt .. => [.inr ⟨id,q,.notDone worker receipt⟩]
  | _ => []

/-- A built part is an attempt immediately after its installation.
Feasibility is separate. A refused submission stays in the proposal. -/
def splitStep (mission : String) (x : SplitEntry V × Nat) : List Event :=
  .inl (division mission x.2 x.1) ::
    if x.1.accepted then x.1.proposal.parts.filterMap fun a =>
      a.built.map fun (q,o) => .inr (fill q o)
    else []

/-- A split at trail length i precedes entry i. At equal lengths keep
ledger order. A supplied length beyond the trail leaves the split in
the final group. Never read an original's entries a second time. -/
def weave (mission : String) : List (EntryOn V × Nat) → List (SplitEntry V × Nat) → List Event
  | [], ds => ds.flatMap (splitStep mission)
  | e :: es, ds =>
    let here := fun d : SplitEntry V × Nat => decide (d.1.original.trail.length ≤ e.2)
    (ds.filter here).flatMap (splitStep mission) ++ step mission e ++
      weave mission es (ds.filter fun d => !here d)

def events (s : SavedOn V) :=
  weave s.mission.entry.id s.trail.zipIdx s.splits.zipIdx

/-- Every entry contributes exactly its own events. This statement
does not require a well-formed save. -/
theorem weavePerm (m : String) (ts : List (EntryOn V × Nat)) (ds : List (SplitEntry V × Nat)) :
    weave m ts ds ~ ts.flatMap (step m) ++ ds.flatMap (splitStep m) := by
  induction ts generalizing ds with
  | nil => exact List.Perm.refl _
  | cons e es ih =>
    let here := fun d : SplitEntry V × Nat => decide (d.1.original.trail.length ≤ e.2)
    have parts := (List.filter_append_perm here ds).flatMap_right (splitStep m)
    rw [List.flatMap_append] at parts
    rw [weave,List.flatMap_cons]
    refine ((ih _).append_left _).trans ?_
    simp only [List.append_assoc]
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    refine (List.perm_append_comm_assoc _ _ _).append_left _ |>.trans ?_
    simpa only [List.append_assoc] using parts.append_left (step m e ++ es.flatMap (step m))

private theorem restoreId (s : SavedOn V) :
    (LifecycleSplit.restoreCompleted s).mission.entry.id = s.mission.entry.id := by
  unfold LifecycleSplit.restoreCompleted
  induction s.splits with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons]
    split
    · unfold LifecycleSplit.restoreRows
      split <;> exact ih
    · exact ih

theorem splitPosition (l : LifecycleSplit.Ledger V) (p : LifecycleSplit.Proposal V) :
    let t := (LifecycleSplit.split l p).saved
    t.trail = l.saved.trail ∧
    t.splits = l.saved.splits ++ [⟨{l.saved with current := none},p,decide (LifecycleSplit.accepts l p),
      if p.review.isSome then p.parts.map LifecycleSplit.Part.posterior else p.parts.map LifecycleSplit.Part.share,false⟩] := by
  unfold LifecycleSplit.split
  dsimp only
  split <;> simp [LifecycleSplit.install]

theorem appendDivision (m : String) (ts : List (EntryOn V × Nat)) (ds : List (SplitEntry V × Nat))
    (d : SplitEntry V × Nat) (h : ∀ e ∈ ts, e.2 < d.1.original.trail.length) :
    weave m ts (ds ++ [d]) = weave m ts ds ++ splitStep m d := by
  induction ts generalizing ds with
  | nil => simp [weave]
  | cons e es ih =>
    have ne := Nat.not_le.mpr (h e (by simp))
    rw [weave,weave,List.filter_append,List.filter_append]
    simp only [List.filter_cons,decide_eq_false ne,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,List.filter_nil,List.append_nil]
    rw [ih _ (fun x hx => h x (by simp [hx]))]
    simp only [List.append_assoc]

theorem appendSplitAt (s : SavedOn V) (d : SplitEntry V) (h : d.original.trail = s.trail) :
    events {s with splits := s.splits ++ [d]} =
      events s ++ splitStep s.mission.entry.id (d,s.splits.length) := by
  simp only [events,List.zipIdx_append,List.zipIdx_cons,List.zipIdx_nil,zero_add]
  apply appendDivision
  intro e he
  rw [h]
  exact (List.mem_zipIdx' he).1

theorem appendSplit (s : SavedOn V) (d : SplitEntry V) (h : d.original = s) :
    events {s with splits := s.splits ++ [d]} =
      events s ++ splitStep s.mission.entry.id (d,s.splits.length) :=
  appendSplitAt s d (congrArg SavedOn.trail h)

/-- Existing positions must be inside the old trail, as on append-only
histories. A supplied future position can change order when the trail grows. -/
theorem appendEntry (s : SavedOn V) (e : EntryOn V)
    (h : ∀ d ∈ s.splits, d.original.trail.length ≤ s.trail.length) :
    events {s with trail := s.trail ++ [e]} =
      events s ++ step s.mission.entry.id (e,s.trail.length) := by
  have aux (ts : List (EntryOn V × Nat)) (ds : List (SplitEntry V × Nat))
      (bound : ∀ d ∈ ds, d.1.original.trail.length ≤ s.trail.length) :
      weave s.mission.entry.id (ts ++ [(e,s.trail.length)]) ds =
        weave s.mission.entry.id ts ds ++ step s.mission.entry.id (e,s.trail.length) := by
    induction ts generalizing ds with
    | nil =>
      simp only [List.nil_append,weave]
      have same : ds.filter (fun d => decide (d.1.original.trail.length ≤ s.trail.length)) = ds :=
        List.filter_eq_self.mpr fun d hd => decide_eq_true (bound d hd)
      have empty : ds.filter (fun d => !decide (d.1.original.trail.length ≤ s.trail.length)) = [] :=
        List.filter_eq_nil_iff.mpr fun d hd => by simp [bound d hd]
      simp only [same,empty,List.flatMap_nil,List.append_nil]
    | cons t ts ih =>
      rw [List.cons_append,weave,weave,ih _ (fun d hd => bound d (List.mem_filter.mp hd).1)]
      simp only [List.append_assoc]
  simp only [events,List.zipIdx_append,List.zipIdx_cons,List.zipIdx_nil,zero_add]
  exact aux _ _ (fun d hd => h _ (List.fst_mem_of_mem_zipIdx hd))

def claim : Event → Option Use
  | .inl u => some u
  | .inr _ => none

def attempt : Event → Option Attempt
  | .inl _ => none
  | .inr w => some w.key

structure Witness where
  work : Work
  source : Option Use
  deriving DecidableEq

/-- Only the prefix can supply the owner. Every occurrence enters the
seen list, but only its first occurrence emits a witness. -/
def scan (us : List Use) (seen : List Attempt) : List Event → List Witness
  | [] => []
  | .inl u :: es => scan (us ++ [u]) seen es
  | .inr w :: es =>
    (if w.key ∈ seen then [] else [⟨w,owner us w⟩]) ++ scan us (seen ++ [w.key]) es

structure Ledger where
  uses : List Use
  witnesses : List Witness

def read (s : SavedOn V) : Ledger :=
  ⟨(events s).filterMap claim,scan [] [] (events s)⟩

def Ledger.keys (l : Ledger) := l.witnesses.map (·.work.key)

def Ledger.results (l : Ledger) (u : Option Use) :=
  (l.witnesses.filter fun e => e.source == u).map Witness.work

inductive Status where
  | refused
  | acceptedWithoutResult
  | withResults (first : Work) (rest : List Work)
  deriving DecidableEq

def Ledger.status (l : Ledger) (u : Use) : Status :=
  match l.results (some u) with
  | w :: ws => .withResults w ws
  | [] => if u.accepted then .acceptedWithoutResult else .refused

def Status.results : Status → List Work
  | .withResults w ws => w :: ws
  | _ => []

structure Report where
  uses : List (Use × Status)
  unlinked : List Work

def uses (s : SavedOn V) : Report :=
  let l := read s
  ⟨l.uses.map fun u => (u,l.status u),l.results none⟩

def Report.listed (r : Report) :=
  r.unlinked ++ r.uses.flatMap fun a => a.2.results

theorem scanAppend (us : List Use) (seen : List Attempt) (xs ys : List Event) :
    scan us seen (xs ++ ys) =
      scan us seen xs ++ scan (us ++ xs.filterMap claim) (seen ++ xs.filterMap attempt) ys := by
  induction xs generalizing us seen with
  | nil => simp [scan]
  | cons e xs ih =>
    cases e <;> simp [scan,claim,attempt,ih,List.append_assoc]

theorem scanFirst (us : List Use) (seen : List Attempt) (es : List Event) (w : Witness) :
    w ∈ scan us seen es ↔
      ∃ pre post, es = pre ++ [.inr w.work] ++ post ∧
        w.work.key ∉ seen ++ pre.filterMap attempt ∧
        w.source = owner (us ++ pre.filterMap claim) w.work := by
  induction es generalizing us seen with
  | nil => simp [scan]
  | cons e es ih =>
    cases e with
    | inl u =>
      rw [scan,ih]
      constructor
      · rintro ⟨pre,post,eq,fresh,src⟩
        exact ⟨.inl u :: pre,post,by simp [eq],by simpa [attempt] using fresh,
          by simpa [claim] using src⟩
      · rintro ⟨_ | ⟨a,pre⟩,post,eq,fresh,src⟩
        · simp at eq
        · simp only [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact ⟨pre,post,rfl,by simpa [attempt] using fresh,by simpa [claim] using src⟩
    | inr v =>
      rw [scan,List.mem_append,ih]
      constructor
      · rintro (head | ⟨pre,post,eq,fresh,src⟩)
        · by_cases old : v.key ∈ seen
          · simp [old] at head
          · simp [old] at head
            subst w
            exact ⟨[],es,by simp,by simpa using old,by simp⟩
        · exact ⟨.inr v :: pre,post,by simp [eq],by simpa [attempt] using fresh,
            by simpa [claim] using src⟩
      · rintro ⟨_ | ⟨a,pre⟩,post,eq,fresh,src⟩
        · simp at eq
          obtain ⟨rfl,rfl⟩ := eq
          left
          simp only [List.filterMap_nil,List.append_nil] at fresh src
          simp [fresh,← src]
        · simp only [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact Or.inr ⟨pre,post,rfl,by simpa [attempt] using fresh,by simpa [claim] using src⟩

theorem firstOccurrence (s : SavedOn V) (w : Witness) :
    w ∈ (read s).witnesses ↔
      ∃ pre post, events s = pre ++ [.inr w.work] ++ post ∧
        w.work.key ∉ pre.filterMap attempt ∧ w.source = owner (pre.filterMap claim) w.work := by
  simp [read,scanFirst]

theorem matched (us : List Use) (w : Work) (u : Use) (h : owner us w = some u) :
    u ∈ us ∧ u.matches w = true :=
  ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),List.find?_some (p := fun t : Use => t.matches w) h⟩

theorem latestOwner (us : List Use) (w : Work) (u : Use) (h : u.matches w = true)
    (earlier : List Use) (after : List Use) (later : ∀ t ∈ after, ¬ t.matches w)
    (eq : us = earlier ++ [u] ++ after) : owner us w = some u := by
  rw [owner,eq,List.reverse_append,List.reverse_append,List.find?_append]
  have no : after.reverse.find? (fun t => t.matches w) = none :=
    List.find?_eq_none.mpr (fun t ht => later t (List.mem_reverse.mp ht))
  simp [no,h]

theorem latest (us : List Use) (w : Work) (u : Use) :
    owner us w = some u ↔ ∃ earlier after, us = earlier ++ [u] ++ after ∧
      u.matches w = true ∧ ∀ t ∈ after, ¬ t.matches w := by
  constructor
  · intro h
    induction us using List.reverseRecOn with
    | nil => simp [owner] at h
    | append_singleton xs x ih =>
      by_cases good : x.matches w
      · simp [owner,good] at h
        subst x
        exact ⟨xs,[],by simp,good,by simp⟩
      · have old : owner xs w = some u := by simpa [owner,good] using h
        obtain ⟨p,q,eq,matchQ,no⟩ := ih old
        exact ⟨p,q ++ [x],by simp [eq],matchQ,by
          intro t ht
          rcases List.mem_append.mp ht with hq|hx
          · exact no t hq
          · rw [List.mem_singleton.mp hx]; exact good⟩
  · rintro ⟨p,q,eq,good,no⟩
    exact latestOwner us w u good p q no eq

theorem attribution (s : SavedOn V) (u : Use) (w : Work) :
    w ∈ (read s).results (some u) ↔
      ∃ pre post earlier after, events s = pre ++ [.inr w] ++ post ∧
        w.key ∉ pre.filterMap attempt ∧ pre.filterMap claim = earlier ++ [u] ++ after ∧
        u.matches w = true ∧ ∀ t ∈ after, ¬ t.matches w := by
  have eq : w ∈ (read s).results (some u) ↔ (⟨w,some u⟩ : Witness) ∈ (read s).witnesses := by
    simp [Ledger.results,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,rfl⟩,rfl⟩
      exact h
    · intro h
      exact ⟨_,⟨h,rfl⟩,rfl⟩
  rw [eq,firstOccurrence]
  constructor
  · rintro ⟨pre,post,eq,fresh,own⟩
    obtain ⟨earlier,after,h,good,later⟩ := (latest _ _ _).mp own.symm
    exact ⟨pre,post,earlier,after,eq,fresh,h,good,later⟩
  · rintro ⟨pre,post,earlier,after,eq,fresh,h,good,later⟩
    exact ⟨pre,post,eq,fresh,(latestOwner _ _ _ good earlier after later h).symm⟩

theorem unowned (s : SavedOn V) (w : Work) :
    w ∈ (uses s).unlinked ↔ ∃ pre post, events s = pre ++ [.inr w] ++ post ∧
      w.key ∉ pre.filterMap attempt ∧ ∀ u ∈ pre.filterMap claim, ¬ u.matches w := by
  have eq : w ∈ (uses s).unlinked ↔ (⟨w,none⟩ : Witness) ∈ (read s).witnesses := by
    simp [uses,Ledger.results,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,⟨h,rfl⟩,rfl⟩
      exact h
    · intro h
      exact ⟨_,⟨h,rfl⟩,rfl⟩
  rw [eq,firstOccurrence]
  simp [eq_comm (a := none),owner,List.find?_eq_none]

theorem scanUnique (us : List Use) (seen : List Attempt) (es : List Event) :
    ((scan us seen es).map (·.work.key)).Nodup := by
  induction es generalizing us seen with
  | nil => simp [scan]
  | cons e es ih =>
    cases e with
    | inl u => exact ih _ _
    | inr w =>
      by_cases old : w.key ∈ seen
      · simpa [scan,old] using ih us (seen ++ [w.key])
      · simp only [scan,if_neg old,List.singleton_append,List.map_cons,List.nodup_cons]
        refine ⟨?_,ih _ _⟩
        intro h
        obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
        obtain ⟨pre,post,_,fresh,_⟩ := (scanFirst ..).mp hv
        simp [eq] at fresh

theorem readUnique (s : SavedOn V) : (read s).keys.Nodup := scanUnique ..

theorem scanKeys (us : List Use) (seen : List Attempt) (es : List Event) (k : Attempt) :
    k ∈ (scan us seen es).map (·.work.key) ↔ k ∉ seen ∧ k ∈ es.filterMap attempt := by
  induction es generalizing us seen with
  | nil => simp [scan]
  | cons e es ih =>
    cases e with
    | inl u => exact ih _ _
    | inr w =>
      by_cases h : w.key ∈ seen <;> simp [scan,attempt,h,ih] <;> grind

theorem keys (s : SavedOn V) (k : Attempt) :
    k ∈ (read s).keys ↔ k ∈ (s.trail.zipIdx.flatMap (step s.mission.entry.id) ++
      s.splits.zipIdx.flatMap (splitStep s.mission.entry.id)).filterMap attempt := by
  rw [← ((weavePerm s.mission.entry.id s.trail.zipIdx s.splits.zipIdx).filterMap attempt).mem_iff]
  simp [read,Ledger.keys,scanKeys,events]

private theorem trailUses (m : String) (ts : List (EntryOn V × Nat)) :
    ((ts.flatMap (step m)).filterMap claim).map Use.place <+ ts.map Prod.snd := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨e,i⟩
    cases e <;> simp [step,claim,typing] <;> first | exact ih | exact ih.cons_cons _ | exact ih.cons _

private theorem splitUses (m : String) (ds : List (SplitEntry V × Nat)) :
    ((ds.flatMap (splitStep m)).filterMap claim).map Use.place = ds.map Prod.snd := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have empty (ps : List (LifecycleSplit.Part V)) :
        (ps.filterMap fun a => a.built.map fun (q,o) => (Sum.inr (fill q o) : Event)).filterMap claim = [] := by
      induction ps with
      | nil => rfl
      | cons a ps hp =>
        cases h : a.built <;> simp [h,claim]
    rw [List.flatMap_cons,List.filterMap_append,List.map_append,ih]
    simp only [splitStep,List.filterMap_cons,claim,division]
    split <;> simp

theorem uniqueUses (s : SavedOn V) : (read s).uses.Nodup := by
  let m := s.mission.entry.id
  have p := (weavePerm m s.trail.zipIdx s.splits.zipIdx).filterMap claim
  rw [List.filterMap_append] at p
  apply p.nodup_iff.mpr
  apply List.nodup_append.mpr
  refine ⟨List.Nodup.of_map Use.place ?_,List.Nodup.of_map Use.place ?_,?_⟩
  · exact (show (s.trail.zipIdx.map Prod.snd).Nodup by simp [List.nodup_range']).sublist
      (trailUses _ _)
  · rw [splitUses]
    simp [List.nodup_range']
  · intro a ha b hb eq
    obtain ⟨x,hx,hx'⟩ := List.mem_filterMap.mp ha
    obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp hb
    obtain ⟨⟨e,i⟩,_,he⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨d,j⟩,_,hd⟩ := List.mem_flatMap.mp hy
    cases e <;> simp [step] at he
    all_goals subst x
    all_goals simp [claim] at hx'
    simp [splitStep] at hd
    rcases hd with rfl|⟨_,part,_,q,o,_,rfl⟩
    · simp [claim] at hy'
      rw [← hx',← hy'] at eq
      exact Purpose.noConfusion (congrArg Use.purpose eq)
    · simp [claim] at hy'

theorem statusResults (l : Ledger) (u : Use) :
    (l.status u).results = l.results (some u) := by
  unfold Ledger.status
  cases h : l.results (some u) <;> simp [Status.results]
  by_cases a : u.accepted <;> simp [a]

theorem reported (s : SavedOn V) (u : Use) (w : Work) :
    (∃ state, (u,state) ∈ (uses s).uses ∧ w ∈ state.results) ↔
      w ∈ (read s).results (some u) := by
  constructor
  · rintro ⟨state,h,hw⟩
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    cases eq
    simpa [statusResults] using hw
  · intro hw
    have mem : u ∈ (read s).uses := by
      obtain ⟨pre,post,earlier,after,eq,_,usesAt,_,_⟩ := (attribution s u w).mp hw
      simp only [read,eq,List.filterMap_append,usesAt]
      simp
    exact ⟨_,List.mem_map_of_mem mem,by simpa [statusResults] using hw⟩

theorem acceptedSource (s : SavedOn V) (u : Use) (w : Work) (st : Status)
    (row : (u,st) ∈ (uses s).uses) (result : w ∈ st.results) :
    u.accepted = true ∧ u.matches w = true := by
  obtain ⟨_,_,_,_,_,_,_,matchQ,_⟩ :=
    (attribution s u w).mp ((reported s u w).mp ⟨st,row,result⟩)
  exact ⟨(Bool.and_eq_true _ _ |>.mp matchQ).1,matchQ⟩

theorem refused (l : Ledger) (u : Use) (h : u.accepted = false)
    (ok : ∀ w ∈ l.witnesses, w.source = some u → u.matches w.work = true) :
    l.status u = .refused := by
  have empty : l.results (some u) = [] := by
    unfold Ledger.results
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro w hw
      simp only [beq_iff_eq]
      intro eq
      simpa [Use.matches,h] using ok w hw eq
  simp [Ledger.status,empty,h]

theorem refusedUse (s : SavedOn V) (u : Use) (h : u.accepted = false) :
    (read s).status u = .refused := by
  apply refused _ _ h
  intro w hw eq
  obtain ⟨pre,_,_,_,src⟩ := (firstOccurrence s w).mp hw
  exact (matched _ _ _ (src.symm.trans eq)).2

private theorem group (xs : List (Option Use)) (ws : List Witness) (distinct : xs.Nodup)
    (sources : ∀ w ∈ ws, w.source ∈ xs) :
    (xs.flatMap fun u => ws.filter fun w => w.source == u) ~ ws := by
  induction xs generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w ws => exact False.elim (List.not_mem_nil (sources w (by simp)))
  | cons x xs ih =>
    rw [List.flatMap_cons]
    let f := fun w : Witness => w.source == x
    let tail := ws.filter fun w => !f w
    have ok : ∀ w ∈ tail, w.source ∈ xs := by
      intro w hw
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hw
      exact (List.mem_cons.mp (sources w mem)).resolve_left (by simpa [f] using ne)
    have rest := ih tail (List.nodup_cons.mp distinct).2 ok
    have same : ∀ y ∈ xs, (tail.filter fun w => w.source == y) =
        ws.filter fun w => w.source == y := by
      intro y hy
      have ne : y ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ hy)
      unfold tail
      rw [List.filter_filter]
      congr 1
      funext w
      by_cases h : w.source = y <;> simp [f,h,ne]
    rw [← List.flatMap_congr same]
    exact (rest.append_left _).trans (List.filter_append_perm f ws)

/-- The displayed groups and the separate unmatched list together contain
the entire witness list, with its multiplicities. -/
theorem listed (s : SavedOn V) :
    (uses s).listed ~ (read s).witnesses.map Witness.work := by
  let l := read s
  have ok : ∀ w ∈ l.witnesses, w.source ∈ none :: l.uses.map some := by
    intro w hw
    obtain ⟨pre,post,eq,_,src⟩ := (firstOccurrence s w).mp hw
    cases h : w.source with
    | none => simp
    | some u =>
      have mem := (matched _ _ _ (src.symm.trans h)).1
      have all : u ∈ l.uses := by simp [l,read,eq,mem]
      simp [all]
  have distinct : (none :: l.uses.map some).Nodup := by
    exact List.nodup_cons.mpr ⟨by simp,(uniqueUses s).map (fun _ _ h => Option.some.inj h)⟩
  have p := (group _ _ distinct ok).map Witness.work
  simp only [List.flatMap_cons,List.map_append,List.map_flatMap,List.flatMap_map] at p
  simpa only [Report.listed,uses,List.flatMap_map,Function.comp_def,statusResults,Ledger.results] using p

theorem exactlyOnce (s : SavedOn V) (k : Attempt) :
    ((uses s).listed.map Work.key).count k =
      if k ∈ (s.trail.zipIdx.flatMap (step s.mission.entry.id) ++
          s.splits.zipIdx.flatMap (splitStep s.mission.entry.id)).filterMap attempt then 1 else 0 := by
  rw [((listed s).map Work.key).count_eq,List.map_map]
  exact (readUnique s).count.trans (by simp [keys])

theorem extension (s t : SavedOn V) (es : List Event) (h : events t = events s ++ es) :
    (read t).uses = (read s).uses ++ es.filterMap claim ∧
    (read t).witnesses = (read s).witnesses ++
      scan (read s).uses ((events s).filterMap attempt) es := by
  simp [read,h,scanAppend]

theorem afterEntry (s : SavedOn V) (e : EntryOn V)
    (h : ∀ d ∈ s.splits, d.original.trail.length ≤ s.trail.length) :
    let t := read {s with trail := s.trail ++ [e]}
    let es := step s.mission.entry.id (e,s.trail.length)
    t.uses = (read s).uses ++ es.filterMap claim ∧
    t.witnesses = (read s).witnesses ++ scan (read s).uses ((events s).filterMap attempt) es :=
  extension _ _ _ (appendEntry s e h)

theorem namingRead (s : SavedOn V) (a : LifecycleClick.NamingAnswer)
    (h : ∀ d ∈ s.splits, d.original.trail.length ≤ s.trail.length) :
    let t := LifecycleClick.appendPassive s (.naming a)
    (read t).uses = (read s).uses ∧ (read t).witnesses = (read s).witnesses := by
  simpa [LifecycleClick.appendPassive,step,scan] using afterEntry s (.naming a) h

theorem afterSplit (s : SavedOn V) (d : SplitEntry V) (h : d.original = s) :
    let t := read {s with splits := s.splits ++ [d]}
    let es := splitStep s.mission.entry.id (d,s.splits.length)
    t.uses = (read s).uses ++ es.filterMap claim ∧
    t.witnesses = (read s).witnesses ++ scan (read s).uses ((events s).filterMap attempt) es :=
  extension _ _ _ (appendSplit s d h)

/-- The actual split extends the previous read in either branch,
including when restoration brings back more than one parent. -/
theorem splitRead (l : LifecycleSplit.Ledger V) (p : LifecycleSplit.Proposal V) :
    let t := (LifecycleSplit.split l p).saved
    let d : SplitEntry V := ⟨{l.saved with current := none},p,decide (LifecycleSplit.accepts l p),
      if p.review.isSome then p.parts.map LifecycleSplit.Part.posterior else p.parts.map LifecycleSplit.Part.share,false⟩
    let es := splitStep l.saved.mission.entry.id (d,l.saved.splits.length)
    (read t).uses = (read l.saved).uses ++ es.filterMap claim ∧
    (read t).witnesses = (read l.saved).witnesses ++
      scan (read l.saved).uses ((events l.saved).filterMap attempt) es := by
  dsimp only
  apply extension
  have id : (LifecycleSplit.split l p).saved.mission.entry.id = l.saved.mission.entry.id := by
    by_cases ok : LifecycleSplit.accepts l p
    · simp only [LifecycleSplit.split,if_pos ok,restoreId]
      rfl
    · simp only [LifecycleSplit.split,if_neg ok]
  have pos := splitPosition l p
  dsimp only at pos
  unfold events
  rw [pos.1,pos.2,id]
  exact appendSplitAt l.saved _ rfl

theorem fitAlone (s : SavedOn V) (f : LifecycleClick.FitNote V) (v : DarkTower.AIF.CascadeBuild.Verdict)
    (h : ∀ d ∈ s.splits, d.original.trail.length ≤ s.trail.length) :
    read {s with trail := s.trail ++ [.fitted f v]} = read s := by
  simp [read,appendEntry s _ h,step]

def forPattern (k : String × String) (s : SavedOn V) :=
  (uses s).uses.filter fun a => a.1.pattern == some k

theorem joined (k : String × String) (s t : SavedOn V) :
    (((uses s).uses ++ (uses t).uses).filter fun a => a.1.pattern == some k) =
      forPattern k s ++ forPattern k t := List.filter_append _ _

namespace Example
open LifecycleClick (pattern alternative evidence)
open LifecycleStart (row)

def start := LifecycleStart.Example.single
def first := LifecycleClick.judge start "first" .adequate
def second := LifecycleFirstFit.breadcrumb (row start) (alternative start) (fun _ => "second")
  "another judgment" .adequate
def failure := {evidence .recordedMismatch with artifactRevision := "r1"}
def success := {evidence .passingWitness with artifactRevision := "r2"}
/-- A reader fixture only. LifecycleHoleWork.second_typing_refused
prevents two accepted typings in this order on the live path. -/
def history : SavedOn Unit :=
  {LifecycleClick.fresh start () with trail :=
    [.typing first,.fill "first" failure (1/2) (1/10),
     .typing second,.fill "second" success (1/2) (9/10)]}

def summary (s : SavedOn V) :=
  (uses s).uses.map fun a => (a.1.pattern,a.2.results.map Work.result)

theorem retyped : summary history =
    [(some ("name","name-v1"),[.fill .recordedMismatch "r1"]),
     (some ("name-alt","name-v2"),[.fill .passingWitness "r2"])] := by
  rfl

theorem sameRevision :
    let s := {history with trail := [.typing first,.fill "first" failure (1/2) (1/10),
      .typing second,.fill "second" {success with artifactRevision := "r1"} (1/2) (9/10),
      .fill "second" {success with artifactRevision := "r1"} (1/2) (9/10)]}
    (read s).keys = [.fill "initial" "first" "r1",.fill "initial" "second" "r1"] ∧
    summary s = [(some ("name","name-v1"),[.fill .recordedMismatch "r1"]),
      (some ("name-alt","name-v2"),[.fill .passingWitness "r1"])] := ⟨rfl,rfl⟩

theorem openUse :
    (uses {history with trail := [.typing first]}).uses.map (fun a => a.2) =
      [.acceptedWithoutResult] := by
  rfl

theorem divided :
    summary LifecycleSplit.Example.openParts = [(some ("split","split-v1"),[])] := by
  unfold LifecycleSplit.Example.openParts LifecycleSplit.split
  rw [if_pos LifecycleSplit.Example.acceptedPlan,decide_eq_true LifecycleSplit.Example.acceptedPlan]
  simp only [summary,uses,read,events,LifecycleSplit.restoreTrail,LifecycleSplit.restoreSplits,restoreId]
  rfl

open LifecycleSplit.Example (initial partialPlan acceptedCases a b readyPart)

/-- Supplied history on the parent of the existing partial pass.
The split is the example's own accepted proposal. This does not claim
that the planner asks for it on the strength of a mismatch alone. -/
def beforeSplit : LifecycleSplit.Ledger Bool :=
  ⟨{initial.saved with trail :=
    [.typing (LifecycleClick.judge start "Show both facts" .adequate),
     .fill "Show both facts" failure (1/12) (1/100)]}⟩

theorem partialAccepted : LifecycleSplit.accepts beforeSplit (partialPlan .passingWitness) := by
  have good := acceptedCases.1
  refine ⟨{good.1 with available := ?_, parts := ?_, fitted := ?_},good.2⟩
  · exact LifecycleSplit.typedParent _ _ ⟨by simp [beforeSplit,initial,partialPlan,LifecycleSplit.Example.plan],rfl⟩
      (by simp [LifecycleSplit.namesPresent,beforeSplit,initial,LifecycleSplit.Example.whole,LifecycleStart.row])
  · simp [partialPlan,readyPart,LifecycleSplit.Example.plan,a,b,LifecycleSplit.used,
      beforeSplit,initial,LifecycleSplit.Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      LifecycleSplit.Example.base,LifecycleClick.fresh,LifecycleSplit.mentioned,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,failure,evidence]
    norm_num
    decide
  · refine LifecycleSplit.Example.exampleFit _ _ true Finset.univ rfl rfl rfl rfl
      (by simp [partialPlan,LifecycleSplit.Example.plan,LifecycleSplit.Example.whole,LifecycleHoleContext.Filled]) ?_ ?_ rfl
    · simp [beforeSplit,initial,partialPlan,LifecycleSplit.Example.plan,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,Finset.subset_iff,
        LifecycleSplit.Example.whole,LifecycleHoleContext.Filled,LifecycleSplit.Example.base,LifecycleClick.fresh]
    · exact good.1.covers

def afterFailure := (LifecycleSplit.split beforeSplit (partialPlan .passingWitness)).saved

theorem partialPass :
    summary afterFailure =
      [(some ("name","name-v1"),[.fill .recordedMismatch "r1"]),
       (some ("split","split-v1"),[.fill .passingWitness "built"])] ∧
    (uses afterFailure).unlinked = [] := by
  unfold afterFailure LifecycleSplit.split
  rw [if_pos partialAccepted,decide_eq_true partialAccepted]
  simp only [summary,uses,read,events,LifecycleSplit.restoreTrail,LifecycleSplit.restoreSplits,restoreId]
  exact ⟨rfl,rfl⟩

/-- A supplied parent and its part can share the artifact revision. -/
theorem sharedRevision :
    let prior := {beforeSplit.saved with trail :=
      [.typing (LifecycleClick.judge start "Show both facts" .adequate),
       .fill "Show both facts" {failure with artifactRevision := "built"} (1/12) (1/100)]}
    let d : SplitEntry Bool := ⟨prior,partialPlan .passingWitness,true,[],false⟩
    (uses {prior with splits := [d]}).listed.map Work.key =
      [.fill "initial" "Show both facts" "built",.fill "A" a.statement "built"] := by
  rfl

theorem rejected :
    let s := (LifecycleSplit.split initial (partialPlan .recordedMismatch)).saved
    (uses s).uses.map Prod.snd = [.refused] ∧ (uses s).listed = [] := by
  have bad : ¬ LifecycleSplit.accepts initial (partialPlan .recordedMismatch) :=
    (LifecycleSplit.badBuild _ (List.mem_cons_self ..) _ _ rfl rfl).1
  simp only [LifecycleSplit.split,if_neg bad,decide_eq_false bad]
  exact ⟨rfl,rfl⟩

/-- A supplied old fill for A precedes the split which introduces A.
The supplied history has no earlier installation for it. -/
def earlierPart : LifecycleSplit.Ledger Bool :=
  ⟨{initial.saved with trail :=
    [.fill a.statement {failure with holeId := a.id} (1/2) (1/10)]}⟩

theorem noRetroactiveSource :
    let d : SplitEntry Bool := ⟨earlierPart.saved,LifecycleSplit.Example.plan,true,[],false⟩
    let s := {earlierPart.saved with splits := [d]}
    (uses s).unlinked = [fill a.statement {failure with holeId := a.id}] ∧
    (uses s).uses.map Prod.snd = [.acceptedWithoutResult] := by
  exact ⟨rfl,rfl⟩

theorem noSource :
    (uses {history with trail := [.fill "first" failure (1/2) (1/10)]}).unlinked =
      [fill "first" failure] := by
  rfl

end Example
end
end DarkTower.WarMachine.PatternUse
