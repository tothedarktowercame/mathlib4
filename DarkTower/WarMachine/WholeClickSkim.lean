import DarkTower.WarMachine.WholeClickNaming
import DarkTower.WarMachine.SelectionFeasibilityClicks

/-!
The question is SelectionSkim.question. Reprice the scored menu on each
new store. A remaining tie is a finding, then ordinary choice, so this
does not call SelectionSkim.handoff. A tie in work at that point has no
draw. Rank only orders questions. No question has a cost here.
-/
namespace DarkTower.WarMachine.WholeClickSkim
open WholeClick (ClickInputOn StoreOn ReplyOn ClickRecordOn MissionId)
open SelectionRunRecord (Account RunRecord dispose menu selected)
open SelectionBenefitUnrealised (intake)
open SelectionMissionField (Row atTarget rankKey)
open LifecycleClick (SavedOn EntryOn SkimNote SkimReply)
open R20Step (Target)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- SelectionRunRecord.run checks publication, decoding, stop and budget.
The missing draw is the one work tie the question can resolve. A missing
or refused score cannot enter SelectionSkim.cost as a zero. -/
def admitted (r : RunRecord) (noDraw : Bool) : Bool :=
  match r with
  | .finished _ _ _ _ e =>
    match e.outcome with
    | .ok _ => true
    | .error (.inr (.decision .draw)) => noDraw
    | _ => false
  | _ => false

def account (i : ClickInputOn V) : Option Account :=
  match dispose i.fed with
  | .error _ => none
  | .ok a =>
    if admitted (SelectionRunRecord.run i.fed) i.fed.draw.isNone ∧
        SelectionCascadeTrial.Admitted (SelectionSurvivors.expand (menu i.fed a)) then
      match WholeClick.decide i with
      | .error .. => none
      | _ => some a
    else none

theorem selectedAdmitted (r : RunRecord) (draw : Bool) (t : Target)
    (h : selected r = some t) : admitted r draw = true := by
  cases r with
  | finished _ _ _ _ e =>
    simp only [selected] at h
    cases z : e.outcome with
    | ok o => simp only [admitted,z]
    | error err => rw [z] at h; contradiction
  | _ => contradiction


theorem allowed (i : ClickInputOn V) (a : Account) (h : dispose i.fed = .ok a)
    (hc : SelectionRunRecord.failure i.fed a = none)
    (hw : SelectionSurvivors.work (menu i.fed a) (SelectionRunRecord.code a) ≤ i.fed.budget)
    (nz : SelectionSurvivors.N (menu i.fed a) ≠ 0)
    (ok : SelectionCascadeTrial.Admitted (SelectionSurvivors.expand (menu i.fed a)))
    (draw : i.fed.draw = none) :
    admitted (SelectionRunRecord.run i.fed) i.fed.draw.isNone = true := by
  have hs : SelectionRunRecord.stop i.fed a = .ok SelectionFeasibility.stop :=
    (SelectionFeasibility.stops _).1
  rw [(SelectionRunRecord.finishValid _ _ h hc hs).1]
  simp only [SelectionRunRecord.finish, admitted, SelectionExpandedExplanation.explain,
    SelectionExpandedExplanation.write, SelectionExpandedExplanation.run]
  dsimp only [SelectionExplanation.m,SelectionRunRecord.input,SelectionRunRecord.full]
  rw [SelectionSurvivors.sameWithin _ _ _ _ _ hw hs,SelectionDecision.run,
    dif_neg nz,dif_pos ok,SelectionDecision.decide,draw]
  split_ifs <;> try rfl
  let m := menu i.fed a
  let E := DarkTower.AIF.Habit.uniform (DarkTower.AIF.Policy (Fin (SelectionSurvivors.N m)) 1)
  letI : NeZero (SelectionSurvivors.N m) := ⟨nz⟩
  cases e : SelectionDecision.drawAt (SelectionDecision.tied (SelectionSurvivors.expand m)
      (SelectionSurvivors.keys m) ok E i.fed.β SelectionFeasibility.stop) none with
  | none => rfl
  | some _ => rfl

def matching (i : ClickInputOn V) (r : Row String) (p : LiveField.SourcePin) :=
  (i.text r.id).source = p ∧ (i.text r.id).contentHash = p.sha256 ∧
    (i.view r.id).textHash = p.sha256

def available (i : ClickInputOn V) (a : Account) :=
  (WholeClick.skimAvailable i a).filter fun t =>
    ∃ r p, atTarget (intake a) t = some r ∧ r.pin = some p ∧ matching i r p

def names (i : ClickInputOn V) (a : Account) :=
  (available i a).biUnion fun t =>
    match atTarget (intake a) t with
    | none => ∅
    | some r => {r.id}

def pool (i : ClickInputOn V) (a : Account) (left : Finset String) :=
  (available i a).filter fun t => ∃ r, atTarget (intake a) t = some r ∧ r.id ∈ left

def initial (i : ClickInputOn V) :=
  match account i with
  | none => ∅
  | some a => names i a

def skipped (i : ClickInputOn V) (a : Account) :=
  a.filterMap fun e =>
    match e.status, e.row.pin with
    | .old (.old .unpinned), _ => some (WholeClick.Failure.missingPin e.row.id)
    | .old (.old .candidate), some p =>
      if matching i e.row p then none else some (.staleReading e.row.id)
    | _, _ => none

abbrev Citation (V : Type) [Fintype V] [DecidableEq V] := ℕ × EntryOn V

def cite (s : SavedOn V) (j : Option ℕ) : Option (Citation V) :=
  j.bind fun n => s.trail[n]?.map fun e => (n,e)

/-- Give the same question, pinned text and saved entries to reader and
judge. Include the active row positions before the reader names a row. -/
structure Request (V : Type) [Fintype V] [DecidableEq V] where
  key : String × (SelectionGOverCascades.SelectionPattern × String) × String
  text : String
  failure : Option (Citation V)
  rows : List (String × Citation V)

def request (i : ClickInputOn V) (r : Row String) (p : LiveField.SourcePin)
    (h : r.kind ≠ .set []) : Request V :=
  let s := WholeClick.readBase i r h
  ⟨SelectionSkim.key r p, (i.view r.id).text, cite s (WholeClick.lastFailure s),
    s.mission.rows.filterMap fun row =>
      (cite s (WholeClick.rowFailure s row.hole.id)).map fun e => (row.hole.id,e)⟩

abbrev Reader (V : Type) [Fintype V] [DecidableEq V] := Request V → SkimReply

structure Bid where
  id : String
  price : ℝ
  rank : ℕ

def bids (i : ClickInputOn V) (a : Account) (ts : Finset Target) : List Bid :=
  let m := menu i.fed a
  ts.toList.filterMap fun t =>
    (atTarget (intake a) t).map fun r =>
      ⟨r.id, SelectionSkim.price m m.feasible t, rankKey (intake a) t⟩

structure Asking (V : Type) [Fintype V] [DecidableEq V] where
  id : String
  question : Request V
  note : SkimNote
  after : ℝ
  best : ℝ
  leaders : List Bid
  byRank : Bool

structure Offer (V : Type) [Fintype V] [DecidableEq V] where
  id : String
  take : Reader V → Asking V × StoreOn V
  same : ∀ read, (take read).1.id = id

def offer (i : ClickInputOn V) (a : Account) (ts : Finset Target) (t : Target)
    (r : Row String) (p : LiveField.SourcePin) (h : r.kind ≠ .set []) : Offer V :=
  let m := menu i.fed a
  let qs := SelectionSkim.leaders m m.feasible ts
  ⟨r.id, fun read =>
    let q := request i r p h
    let answer := read q
    let st := WholeClick.skimStore i t answer
    let note := WholeClick.skimNote i a t r p h answer
    (⟨r.id,q,note,(SelectionFeasibility.fromSave (st r.id)).val,
      SelectionSkim.best (SelectionSkim.cost m m.feasible), bids i a qs, decide (1 < qs.card)⟩,st), fun _ => rfl⟩

/-- No target number survives a read. Only the id is erased. -/
def next (i : ClickInputOn V) (left : Finset String) : Option (Offer V) × List Bid :=
  match account i with
  | none => (none, [])
  | some a =>
    let m := menu i.fed a
    let ts := pool i a left
    let w := SelectionSkim.ranked m (rankKey (intake a)) m.feasible ts
    if one : ∃ t, w = {t} then
      let t := one.choose
      match atTarget (intake a) t with
      | none => (none, [])
      | some r => match r.pin with
        | none => (none, [])
        | some p => if h : r.kind = .set [] then (none, [])
          else (some (offer i a ts t r p h), [])
    else (none, bids i a w)

theorem member (i : ClickInputOn V) (left : Finset String) (o : Offer V)
    (h : (next i left).1 = some o) : o.id ∈ left := by
  unfold next at h
  cases a : account i with
  | none => rw [a] at h; contradiction
  | some field =>
    rw [a] at h
    dsimp only at h
    split at h
    · rename_i one
      have win := (SelectionSkim.rankedBest _ _ _ _ one.choose).mp
        (one.choose_spec.symm ▸ Finset.mem_singleton_self _)
      obtain ⟨r, hr, mem⟩ := (Finset.mem_filter.mp win.1).2
      rw [hr] at h
      dsimp only at h
      cases p : r.pin with
      | none => rw [p] at h; contradiction
      | some pin =>
        rw [p] at h
        dsimp only at h
        split at h
        · contradiction
        · cases h; exact mem
    · contradiction

/-- A singleton winner can be recovered without a list-order convention.
This is the positive part of next. -/
theorem oneLeader {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)
    (rank : Target → ℕ) (p : SelectionSkim.Chances) (ts : Finset Target) (t : Target)
    (mem : t ∈ ts) (yes : SelectionSkim.price m p t < SelectionSkim.best (SelectionSkim.cost m p))
    (low : ∀ u ∈ ts, u ≠ t → SelectionSkim.price m p t < SelectionSkim.price m p u) :
    SelectionSkim.ranked m rank p ts = {t} := by
  ext u
  rw [SelectionSkim.rankedBest,Finset.mem_singleton]
  constructor
  · intro h
    by_contra ne
    exact (low u h.1 ne).not_ge (h.2.2.1 t mem)
  · intro eq
    subst u
    refine ⟨mem,yes,?_,?_⟩
    · intro u hu
      by_cases ne : u = t
      · rw [ne]
      exact (low u hu ne).le
    · intro u hu eq
      by_cases ne : u = t
      · rw [ne]
      exact ((low u hu ne).ne eq.symm).elim


theorem singleton (i : ClickInputOn V) (left : Finset String) (a : Account)
    (ok : account i = some a) (t : Target) (r : Row String) (p : LiveField.SourcePin)
    (row : atTarget (intake a) t = some r) (pin : r.pin = some p)
    (h : r.kind ≠ .set []) (best : SelectionSkim.ranked (menu i.fed a) (rankKey (intake a))
      (menu i.fed a).feasible (pool i a left) = {t}) :
    (next i left).1 = some (offer i a (pool i a left) t r p h) := by
  unfold next
  rw [ok]
  dsimp only
  have one : ∃ t, SelectionSkim.ranked (menu i.fed a) (rankKey (intake a))
      (menu i.fed a).feasible (pool i a left) = {t} := ⟨_,best⟩
  rw [dif_pos one]
  have target : one.choose = t := by
    have e : one.choose ∈ ({t} : Finset Target) := by
      exact (congrArg (fun s : Finset Target => one.choose ∈ s) (one.choose_spec.symm.trans best)).mp (Finset.mem_singleton_self _)
    exact Finset.mem_singleton.mp e
  rw [target,row]
  dsimp only
  rw [pin]
  simp [h]

theorem unresolved (i : ClickInputOn V) (left : Finset String) (a : Account)
    (ok : account i = some a) (h : 1 < (SelectionSkim.ranked (menu i.fed a)
      (rankKey (intake a)) (menu i.fed a).feasible (pool i a left)).card) :
    next i left = (none, bids i a (SelectionSkim.ranked (menu i.fed a)
      (rankKey (intake a)) (menu i.fed a).feasible (pool i a left))) := by
  unfold next
  rw [ok]
  dsimp only
  split
  · rename_i one
    obtain ⟨t,e⟩ := one
    rw [e,Finset.card_singleton] at h
    omega
  · rfl

structure Search (V : Type) [Fintype V] [DecidableEq V] where
  last : ClickInputOn V
  history : List (Asking V)
  tie : List Bid

def drive (read : Reader V) (i : ClickInputOn V) (left : Finset String) : Search V :=
  match _h : next i left with
  | (none, tied) => ⟨i, [], tied⟩
  | (some o, _) =>
    let pair := o.take read
    let rest := drive read {i with saved := pair.2} (left.erase o.id)
    {rest with history := pair.1 :: rest.history}
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem (member i left o (congrArg Prod.fst _h))

def Search.ids (s : Search V) := s.history.map Asking.id
def Search.count (s : Search V) := s.history.length
def Search.refusals (s : Search V) (id : String) :=
  s.history.countP fun e => e.id == id && e.note.refusal.isSome

theorem bounded (read : Reader V) (i : ClickInputOn V) (left : Finset String) :
    let s := drive read i left
    s.ids.Nodup ∧ (∀ id ∈ s.ids, id ∈ left) ∧ s.count ≤ left.card := by
  rw [drive]
  cases h : next i left with
  | mk candidate tie =>
    cases candidate with
    | none => simp [Search.ids, Search.count]
    | some o =>
      have mem := member i left o (congrArg Prod.fst h)
      have ih := bounded read {i with saved := (o.take read).2} (left.erase o.id)
      simp only [Search.ids, Search.count, List.map_cons, List.nodup_cons,
        List.mem_cons, List.length_cons, o.same] at ih ⊢
      refine ⟨⟨fun e => (Finset.mem_erase.mp (ih.2.1 o.id e)).1 rfl,ih.1⟩,?_,?_⟩
      · rintro id (rfl | e)
        · exact mem
        · exact (Finset.mem_erase.mp (ih.2.1 id e)).2
      · exact (Nat.succ_le_succ ih.2.2).trans (Finset.card_erase_lt_of_mem mem)
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem mem

def skim (i : ClickInputOn V) (read : Reader V) := drive read i (initial i)

/-- The work choice sees the actual saved answers. In the case of a
remaining reading tie, do not draw to resolve a second tie in work. -/
theorem onePerMission (i : ClickInputOn V) (read : Reader V) :
    (skim i read).ids.Nodup ∧ (skim i read).count ≤ (initial i).card :=
  ⟨(bounded read i (initial i)).1,(bounded read i (initial i)).2.2⟩


def handoff (s : Search V) :=
  if s.tie.isEmpty then s.last else {s.last with raw := {s.last.raw with draw := none}}

def worked (i : ClickInputOn V) : Option (String × ℝ) := do
  let .work _ _ r .. := WholeClick.decide i | none
  let a ← account i
  let m := menu i.fed a
  return (r.id, (SelectionSkim.best (SelectionSkim.cost m m.feasible)))

structure Record (V : Type) [Fintype V] [DecidableEq V] where
  search : Search V
  skipped : List WholeClick.Failure
  chosen : Option (String × ℝ)
  work : ClickRecordOn V

def click (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V) : Record V :=
  let s := skim i read
  let j := handoff s
  ⟨s, ((dispose i.fed).toOption.map (skipped i)).getD [], worked j, WholeClick.click j reply⟩

def store' (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V) :=
  let r := click i read reply
  WholeClick.storeAt r.search.last.saved r.work WholeClick.plannedLength

theorem tieDraw (p : Finset SelectionDecision.Alternative) (h : 1 < p.card) :
    SelectionDecision.drawAt p none = none := by
  simp [SelectionDecision.drawAt,show p.card ≠ 1 by omega]

/-- At a price tie of any size the new click runs ordinary selection
on the reading store. In a further work tie there is no usable draw. -/
theorem tiedWork (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (a : Account) (h : account i = some a)
    (tie : 1 < (SelectionSkim.ranked (menu i.fed a) (rankKey (intake a))
      (menu i.fed a).feasible (pool i a (initial i))).card) :
    let s := (click i read reply).search
    s.history = [] ∧ s.last = i ∧ s.tie = bids i a (SelectionSkim.ranked (menu i.fed a)
      (rankKey (intake a)) (menu i.fed a).feasible (pool i a (initial i))) ∧
    (click i read reply).work = WholeClick.click (handoff s) reply := by
  have e := unresolved _ _ _ h tie
  have s : skim i read = ⟨i, [], (next i (initial i)).2⟩ := by
    rw [skim,drive,e]
  simp only [click,s,e]
  exact ⟨trivial,trivial,trivial,trivial⟩


theorem same (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (h : next i (initial i) = (none,[])) :
    (click i read reply).work = WholeClick.click i reply ∧
    store' i read reply = WholeClick.store' i reply := by
  have e : skim i read = ⟨i, [], []⟩ := by rw [skim,drive,h]
  simp only [store',click,e,handoff,List.isEmpty_nil,if_true,WholeClick.store']
  exact ⟨trivial,trivial⟩

theorem refused (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (h : account i = none) :
    (click i read reply).work = WholeClick.click i reply ∧
    (skim i read).history = [] := by
  have e : next i (initial i) = (none,[]) := by simp [next,h]
  exact ⟨(same i read reply e).1,by rw [skim,drive,e]⟩

theorem missingScore (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (a : Account) (h : dispose i.fed = .ok a)
    (bad : ¬ SelectionCascadeTrial.Admitted (SelectionSurvivors.expand (menu i.fed a))) :
    (click i read reply).work = WholeClick.click i reply ∧ (skim i read).history = [] :=
  refused i read reply (by simp [account,h,bad])

theorem invalid (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (why : WholeClick.Failure) (r : RunRecord) (h : WholeClick.decide i = .error r why) :
    (click i read reply).work = WholeClick.click i reply ∧ (skim i read).history = [] := by
  apply refused
  unfold account
  cases dispose i.fed <;> simp [h]


theorem noQuestion (i : ClickInputOn V)
    (a : Account) (h : account i = some a)
    (noneBetter : ∀ t ∈ pool i a (initial i),
      SelectionSkim.best (SelectionSkim.cost (menu i.fed a) (menu i.fed a).feasible) ≤
        SelectionSkim.price (menu i.fed a) (menu i.fed a).feasible t) :
    next i (initial i) = (none,[]) := by
  have empty : SelectionSkim.ranked (menu i.fed a) (rankKey (intake a))
      (menu i.fed a).feasible (pool i a (initial i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨mem,lt,_⟩ := (SelectionSkim.rankedBest ..).mp ht
    exact (noneBetter t mem).not_gt lt
  simp [next,h,empty,bids]

theorem noGain (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (a : Account) (h : account i = some a)
    (noneBetter : ∀ t ∈ pool i a (initial i),
      SelectionSkim.best (SelectionSkim.cost (menu i.fed a) (menu i.fed a).feasible) ≤
        SelectionSkim.price (menu i.fed a) (menu i.fed a).feasible t) :
    (click i read reply).work = WholeClick.click i reply ∧
    store' i read reply = WholeClick.store' i reply := by
  exact same _ _ _ (noQuestion i a h noneBetter)

theorem nobody (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (h : initial i = ∅) :
    (click i read reply).work = WholeClick.click i reply ∧
    store' i read reply = WholeClick.store' i reply := by
  cases a : account i with
  | none => exact same _ _ _ (by simp [next,a])
  | some x => exact noGain _ _ _ x a (by simp [pool,h])

/-- The selected unnamed mission takes its naming turn before any work.
The naming caller uses the existing WholeClickNaming decision on the
store after reading, and keeps the separate naming answer. -/
def naming (i : WholeClick.ClickInput) (read : Reader Unit) (answer : WholeClickNaming.Answer) :=
  WholeClickNaming.naming (handoff (skim i read)) answer

/-- Keep the naming turn ahead of work on the widened field. A naming
turn returns its own store and answer. Ordinary work, if reached, uses
the existing click. This dispatcher is for the Unit caller of naming. -/
def dispatch (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Answer) (reply : WholeClick.Reply) :
    Search Unit × Sum (WholeClick.Store × WholeClickNaming.Answer) (Record Unit) :=
  let s := skim i read
  match WholeClickNaming.naming (handoff s) name with
  | some t => (s,.inl t)
  | none => (s,.inr (click i read reply))

theorem nameFirst (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Answer) (reply : WholeClick.Reply) (t : WholeClick.Store × WholeClickNaming.Answer)
    (h : naming i read name = some t) : dispatch i read name reply = (skim i read,.inl t) := by
  unfold naming at h
  simp only [dispatch,h]


theorem beforeStart (x : LifecycleStart.StartInput) (v : V) (n : SkimNote) (h : n.raised = none) :
    let s := WholeClick.saveReading (LifecycleClick.fresh x v) n
    LifecycleClick.begun (some s) = false ∧
    LifecycleClick.resumeOn x v (some s) none = WholeClick.saveReading (LifecycleClick.resumeOn x v none) n ∧
    ∀ l : LifecycleClick.JudgedList V, l.issue x.text.contentHash = none →
      (LifecycleClick.resumeOn x v (some s) (some l)).mission =
        (LifecycleClick.resumeOn x v none (some l)).mission :=
  WholeClick.beforeStart x v n h

/-- The guarded write is exactly the one WholeClick exposes. -/
theorem written (i : ClickInputOn V) (a : Account) (h : dispose i.fed = .ok a)
    (t : Target) (r : Row String) (p : LiveField.SourcePin)
    (row : atTarget (intake a) t = some r) (pin : r.pin = some p)
    (ok : matching i r p) (kind : r.kind ≠ .set []) (answer : SkimReply) :
    WholeClick.skimStore i t answer r.id = some (WholeClick.saveReading (WholeClick.readBase i r kind)
      (WholeClick.skimNote i a t r p kind answer)) := by
  simp [WholeClick.skimStore,h,row,pin,kind,ok.1,ok.2.1,ok.2.2]

theorem refusedReading (s : SavedOn V) (n : SkimNote) (h : n.refusal ≠ none) :
    let t := WholeClick.saveReading s (WholeClick.skimChecked s n)
    (SelectionFeasibility.fromSave (some t)).val = (SelectionFeasibility.fromSave (some s)).val ∧
    ∀ k, WholeClick.canRead t k ↔ WholeClick.canRead s k := by
  have yes : n.refusal.isSome = true := Option.isSome_iff_ne_none.mpr h
  have refused : (WholeClick.skimChecked s n).refusal ≠ none := by simp [WholeClick.skimChecked,yes,h]
  have clear : (WholeClick.skimChecked s n).raised = none := by simp [WholeClick.skimChecked,yes]
  dsimp only
  constructor
  · simp only [SelectionFeasibility.fromSave, Option.elim_some,
      WholeClick.silentRefusal _ _ refused]
  · intro k
    unfold WholeClick.saveReading
    rw [clear]
    unfold WholeClick.canRead
    rw [WholeClick.lastFailureSkim]
    simp [WholeClick.consumed,LifecycleClick.appendPassive,LifecycleClick.SkimNote.used,refused]

theorem unanswered (s : SavedOn V) (n : SkimNote) (h : n.refusal = none)
    (e : n.reply.answer = .cannotTell) :
    (SelectionFeasibility.fromSave (some (WholeClick.saveReading s n))).val =
      (SelectionFeasibility.fromSave (some s)).val ∧
    WholeClick.consumed (WholeClick.saveReading s n) n.key n.failure.isSome :=
  ⟨by rw [WholeClick.skimChance _ _ h, e]; rfl, WholeClick.oneReading _ _ h⟩

namespace Example
open SelectionFeasibility (preference stop focusScore)
open SelectionLumped (I)
open SelectionSurvivors (N expand)
open SelectionSkim (cost price best target)
open SelectionRunRecord (run)
open WholeClick.Example (i₁ input3 misses pendingRaw pairs3 pendingScore disposed3 cost3)
open SelectionFeasibility.Clicks.Answer
open SelectionMissionField.Example (pin)
open CTauClassPreference (EndingClass)

theorem minimum {X : Type} [Fintype X] (g : X → ℝ) (x : X) (h : ∀ i, g i = g x) :
    best g = min stop (g x) := by
  apply le_antisymm
  · exact le_min (SelectionSkim.bestLe _ none) (SelectionSkim.bestLe _ (some x))
  · refine Finset.le_min' (s := insert stop (Finset.univ.image g)) _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      rw [h i]
      exact min_le_right stop (g x)

/-- A sole surviving target. The same scores are used when repricing the
answer by SelectionSkim.step and when reading the saved chance. -/
theorem one {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)
    (p : SelectionSkim.Chances) (j : I m) (t : Target)
    (only : ∀ i, i = j) (id : target m j = t) :
    best (cost m p) = min stop (SelectionLumped.value
      (SelectionLumped.evaluate m.C (SelectionLumped.label m j) (p t).val)) := by
  rw [minimum _ j (fun i => congrArg _ (only i)),cost,id]

def start := input3 (WholeClick.store' i₁ misses)
abbrev field := WholeClick.Example.account
abbrev m := menu start.fed field
def first : I m := ⟨0,by
  change 0 < (SelectionSurvivors.pairs WholeClick.Example.m).length
  have n := congrArg List.length pairs3
  rw [List.length_map] at n
  exact n.symm ▸ Nat.zero_lt_one⟩

theorem single (j : I m) : j = first := by
  have n := congrArg List.length pairs3
  rw [List.length_map] at n
  apply Fin.ext
  have h : j.val < (SelectionSurvivors.pairs WholeClick.Example.m).length := j.isLt
  change j.val = 0
  rw [n] at h
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

theorem point : target m first = 1 := by
  have e := List.mem_map_of_mem (f := fun z : Fin (SelectionRunRecord.cs field).length × Target =>
    (z.1.val,z.2)) (List.get_mem (SelectionSurvivors.pairs WholeClick.Example.m) first)
  rw [pairs3,List.mem_singleton] at e
  exact (Prod.mk.inj e).2

theorem key : SelectionLumped.label m first = some (5/7,.focused,true,1) := by
  rw [show SelectionLumped.label m first =
    SelectionLumped.label (menu {pendingRaw with pending := (· == "a")} field) first from by
      unfold m
      rw [show start = WholeClick.Example.atSave afterFailure from afterClick,failedFeed]
      rfl]
  exact (SelectionFeasibility.Example.focusedReading first).2

theorem priceAt (p : SelectionSkim.Chances) :
    best (cost m p) = min stop (SelectionLumped.value
      (SelectionFeasibility.score preference (p 1).val (5/7) .focused true 1)) := by
  rw [one m p first 1 single point,key]
  rfl

theorem prior : (m.feasible 1).val = 2/11 := by
  change (start.fed.feasible "a").val = _
  rw [show start = WholeClick.Example.atSave afterFailure from afterClick,failedFeed]
  exact SelectionFeasibility.Example.failedOnce.2.2

theorem better : price m m.feasible 1 < best (cost m m.feasible) := by
  obtain ⟨g,bad,hi⟩ := SelectionFeasibility.failedAny (5/7) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at bad
  have y := SelectionFeasibility.focusWins (5/7) (by norm_num) le_rfl
  have yes : (SelectionSkim.step m.feasible 1 .yes 1).val = 2/3 := by
    norm_num [SelectionSkim.step, SelectionSkim.move, prior, SelectionSkim.after]
  have n : best (cost m (SelectionSkim.step m.feasible 1 .no)) ≤ stop :=
    SelectionSkim.bestLe _ none
  rw [price,priceAt m.feasible,priceAt (SelectionSkim.step m.feasible 1 .yes),yes,
    SelectionFeasibility.focusValue _ (by norm_num) (by norm_num),prior,bad]
  simp only [SelectionLumped.value,Except.toOption,Option.bind_some,Option.getD_some,
    min_eq_right y.le,min_eq_left hi.le,SelectionSkim.r]
  linarith

theorem ready : account start = some field := by
  have fed : start.fed = {pendingRaw with feasible := fun id => if id = "a" then SelectionFeasibility.fromSave (some afterFailure) else SelectionFeasibility.fromSave (V := Unit) none} := by
    rw [show start = WholeClick.Example.atSave afterFailure from afterClick,failedFeed]
  have d : dispose start.fed = .ok field := by rw [fed]; exact disposed3
  have hc : SelectionRunRecord.failure start.fed field = none := by rw [fed]; decide +kernel
  have hs : SelectionRunRecord.stop start.fed field = .ok stop := (SelectionFeasibility.stops _).1
  have hw : SelectionSurvivors.work m (SelectionRunRecord.code field) ≤ start.fed.budget := by
    rw [fed]
    exact cost3.le
  obtain ⟨g,bad,hi⟩ := SelectionFeasibility.failedAny (5/7) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at bad
  have all (j : I m) : SelectionCascadeTrial.score (expand m) j = some (.ok g) := by
    rw [single j,SelectionLumped.scoredBy, key, SelectionLumped.chanceAt,show ((SelectionSurvivors.pairs m).get first).2 = 1 from point,prior]
    exact bad
  have scores : SelectionCascadeTrial.Admitted (expand m) := fun j => ⟨g,all j⟩
  have result := SelectionRunRecord.FeasibilityExample.outcome start.fed field d hc rfl hw
    (List.cons_ne_nil _ _) (Nat.ne_of_gt first.isLt) (fun _ => g) all
  have none : selected (run start.fed) = none := by
    rcases result with ⟨_,eq⟩|⟨j,lt,_⟩|⟨j,k,ne,_⟩
    · exact eq
    · exact (hi.not_gt lt).elim
    · exact (ne ((single j).trans (single k).symm)).elim
  have accepted := allowed start field d hc hw (Nat.ne_of_gt first.isLt) scores rfl
  simp only [account,d,if_pos (And.intro accepted scores),WholeClick.decide,none]

theorem can : WholeClick.canRead (WholeClick.readBase start SelectionMissionField.Example.a (by decide))
    (SelectionSkim.key SelectionMissionField.Example.a pin) := by
  rw [show start = WholeClick.Example.atSave afterFailure from afterClick]
  change WholeClick.canRead afterFailure _
  unfold afterFailure WholeClick.Example.tried WholeClick.Example.bad
  rw [(LifecycleClick.run_failed_fill WholeClick.Example.x WholeClick.Example.q).1]
  simp [WholeClick.canRead,WholeClick.consumed,LifecycleClick.state,LifecycleClick.appendReturn]

theorem offered : available start field = {1} := by
  have found : atTarget (intake field) 1 = some SelectionMissionField.Example.a := rfl
  have ok : matching start SelectionMissionField.Example.a pin := ⟨rfl,rfl,rfl⟩
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    rw [single j,point]
    simp
  · intro h
    rw [Finset.mem_singleton.mp h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨first,Finset.mem_univ _,point⟩,?_⟩,?_⟩,?_⟩
    · exact ⟨_,_,found,rfl,by simp⟩
    · exact ⟨_,_,by decide,found,rfl,can⟩
    · exact ⟨_,_,found,rfl,ok⟩

theorem poolFirst : pool start field (initial start) = {1} := by
  rw [initial,ready]
  change pool start field (names start field) = _
  unfold pool names
  rw [offered]
  simp [show atTarget (intake field) 1 = some SelectionMissionField.Example.a from rfl]

theorem rankedFirst : SelectionSkim.ranked m (rankKey (intake field)) m.feasible
    (pool start field (initial start)) = {1} := by
  rw [poolFirst]
  exact oneLeader _ _ _ _ _ (by simp) better (by simp)

def answer (_ : Request Unit) := reading

theorem firstRead :
    let a := SelectionMissionField.Example.a
    (next start (initial start)).1 =
      some (offer start field (pool start field (initial start)) 1 a pin (by decide)) := by
  exact singleton _ _ _ ready 1 _ _ rfl rfl _ rankedFirst

theorem once (read : Reader Unit) :
    let a := SelectionMissionField.Example.a
    let o := offer start field (pool start field (initial start)) 1 a pin (by decide)
    skim start read = ⟨{start with saved := (o.take read).2}, [(o.take read).1], []⟩ := by
  let a := SelectionMissionField.Example.a
  let o := offer start field (pool start field (initial start)) 1 a pin (by decide)
  have pick : (next start (initial start)).1 = some o := firstRead
  have empty : (initial start).erase o.id = ∅ := by
    rw [initial,ready]
    change (names start field).erase "a" = _
    simp [names,offered,show atTarget (intake field) 1 = some a from rfl,show a.id = "a" from rfl]
  let j := {start with saved := (o.take read).2}
  have last : next j ∅ = (none,[]) := by
    cases e : account j <;> simp [next,e,pool,SelectionSkim.ranked,SelectionSkim.leaders,
      SelectionSkim.lowest,SelectionSkim.bids,bids]
  have loop : skim start read = { (drive read j ∅) with
      history := (o.take read).1 :: (drive read j ∅).history } := by
    rw [skim,drive]
    cases h : next start (initial start) with
    | mk x y =>
      rw [h] at pick
      cases pick
      dsimp only
      rw [empty]
  have endLoop : drive read j ∅ = ⟨j, [], []⟩ := by rw [drive,last]
  rw [endLoop] at loop
  exact loop

theorem badHash :
    let read : Reader Unit := fun _ => {reading with textHash := ""}
    let r := click start read (result .recordedMismatch)
    r.search.refusals "a" = 1 ∧ r.search.count = 1 ∧
    (r.search.last.fed.feasible "a").val = 2/11 ∧
    r.work = WholeClick.click r.search.last (result .recordedMismatch) := by
  intro read r
  let a := SelectionMissionField.Example.a
  have q : read (request start a pin (by decide)) = {reading with textHash := ""} := rfl
  have bad : (WholeClick.skimNote start field 1 a pin (by decide) (read (request start a pin (by decide)))).refusal =
      some .wrongHash := by
    rw [q]
    simp [WholeClick.skimNote,WholeClick.skimChecked,WholeClick.skimRefusal,SelectionSkim.key,
      SelectionMissionField.Example.pin]
  have saved := written start field (show dispose start.fed = .ok field from by
    rw [show start = WholeClick.Example.atSave afterFailure from afterClick,failedFeed]
    exact disposed3) 1 a pin rfl rfl ⟨rfl,rfl,rfl⟩ (by decide) (read (request start a pin (by decide)))
  have readEq : WholeClick.readBase start a (by decide) = afterFailure := by
    rw [show start = WholeClick.Example.atSave afterFailure from afterClick]
    rfl
  simp only [r,click,once,Search.refusals,Search.count,handoff,List.isEmpty_nil,if_true,
    List.length_cons,List.length_nil,offer,List.countP_cons,List.countP_nil]
  refine ⟨?_,trivial,?_,trivial⟩
  · rw [bad]
    rfl
  change (SelectionFeasibility.fromSave (WholeClick.skimStore start 1 (read (request start a pin (by decide))) a.id)).val = _
  rw [saved, readEq]
  simp only [SelectionFeasibility.fromSave, Option.elim_some,
    WholeClick.silentRefusal _ _ (by rw [bad]; simp)]
  exact SelectionFeasibility.Example.failedOnce.2.2

theorem pickedAgain :
    let r := click start answer (result .recordedMismatch)
    r.search.count = 1 ∧ r.search.ids = ["a"] ∧
    r.search.last.saved = WholeClick.skimStore start 1 reading ∧
    r.work = WholeClick.click (input3 (WholeClick.skimStore start 1 reading)) (result .recordedMismatch) ∧
    (r.search.last.fed.feasible "a").val = 2/3 ∧
    LifecycleClick.prior ((r.search.last.saved "a").getD recovered) (.attemptFill "initial") = 1/2 ∧
    ((input3 (store' start answer (result .recordedMismatch))).fed.feasible "a").val = 2/11 := by
  let a := SelectionMissionField.Example.a
  let o := offer start field (pool start field (initial start)) 1 a pin (by decide)
  let j := {start with saved := (o.take answer).2}
  have loop : skim start answer = ⟨j,[(o.take answer).1],[]⟩ := once _
  have eq : j = input3 (WholeClick.skimStore start 1 reading) := rfl
  have next := recoveredNext
  dsimp only at next
  have change := recoveredStore
  dsimp only at change
  simp only [click,store',loop,Search.count,Search.ids,handoff,List.isEmpty_nil,if_true,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,o.same]
  rw [eq]
  refine ⟨trivial,rfl,rfl,rfl,next.2.2.1,?_,next.2.2.2⟩
  change LifecycleClick.prior ((WholeClick.skimStore start 1 reading "a").getD recovered) _ = _
  rw [show WholeClick.skimStore start 1 reading "a" = some recovered from change.1]
  exact change.2.1

namespace Peers
open SelectionFeasibility (preference stop)
open SelectionSkim (cost price best target step ranked)
open SelectionSkim.Example (U expect)
open SelectionRunRecord.FeasibilityExample (pair row both pairOk)
open SelectionFeasibility.Clicks.Pair (m₂ bothFresh index ix length labelAt nextRaw)
open SelectionLumped (I)
open SelectionSurvivors (N expand)
open WholeClick.Example (input3 i₁ misses)
open SelectionMissionField.Example (pin)
open CTauClassPreference (EndingClass)

abbrev pairInput := SelectionFeasibility.Clicks.Pair.start
def f (p : ℝ) := SelectionLumped.value (SelectionFeasibility.one p)
def yes := f (18/19)
def no := f (2/11)
def now := f (2/3)

theorem labels (i : I m₂) : SelectionLumped.label m₂ i = some (3/5,.notYetEvaluated,true,1) := by
  have f : SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
      .notYetEvaluated (3/5) = some (3/5,.notYetEvaluated,true,1) := by
    have g : SelectionLumped.firing SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} = {0} := by
      ext j; fin_cases j; decide
    simp [SelectionLumped.shape,g,SelectionBenefitScore.pat,SelectionBenefitScore.policy,
      SelectionGOverCascades.interpret,SelectionGOverCascades.mkPattern]
  have pol : m₂.policies ((SelectionSurvivors.pairs m₂).get i).1 = SelectionBenefitScore.policy :=
    congrFun (SelectionRunRecord.Example.polEq pair SelectionRunRecord.FeasibilityExample.pairShape) _
  unfold SelectionLumped.label
  dsimp only
  rw [pol,index i]
  have lt := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 by omega with hi|hi
  · rw [hi]
    rw [show m₂.link (0+1) = some ("a",.inl "x") from rfl]
    dsimp only
    rw [show m₂.reading ("a",.inl "x") = some R1ThreeAxesWitness.uniform from rfl]
    rw [Option.bind_some,SelectionMissionReading.priorQ]
    exact f
  · rw [hi]
    rw [show m₂.link (1+1) = some ("b",.inl "x") from rfl]
    dsimp only
    rw [show m₂.reading ("b",.inl "x") = some R1ThreeAxesWitness.uniform from rfl]
    rw [Option.bind_some,SelectionMissionReading.priorQ]
    exact f

theorem val (p : SelectionSkim.Chances) (i : I m₂) :
    cost m₂ p i = f (p (i.val+1)).val := by
  rw [cost, labels, target,index]
  change _ = SelectionLumped.value (SelectionFeasibility.one _)
  rw [SelectionFeasibility.one,SelectionMissionReading.priorQ]
  rfl

theorem two (p : SelectionSkim.Chances) :
    best (cost m₂ p) = min stop (min (f (p 1).val) (f (p 2).val)) := by
  apply le_antisymm
  · have a := SelectionSkim.bestLe (cost m₂ p) (some (ix 0))
    have b := SelectionSkim.bestLe (cost m₂ p) (some (ix 1))
    simp only [Option.elim_some,val] at a b
    exact le_min (SelectionSkim.bestLe _ none) (le_min a b)
  · refine Finset.le_min' (s := insert stop (Finset.univ.image (cost m₂ p))) _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      rw [val]
      have h := i.isLt.trans_eq length
      rcases show i.val = 0 ∨ i.val = 1 by omega with hi|hi
      · rw [hi]; exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [hi]; exact (min_le_right _ _).trans (min_le_right _ _)

theorem improves : yes < now := by
  unfold yes now f
  rw [SelectionFeasibility.compared (by norm_num) (by norm_num),
    SelectionFeasibility.compared (by norm_num) (by norm_num)]
  simp only [SelectionLumped.value,Option.bind_some,Except.toOption,Option.getD_some]
  have a := Real.log_lt_log (by norm_num : (0:ℝ) < 2/5) (by norm_num : (2:ℝ)/5 < 2⁻¹)
  have b := Real.log_lt_log (by norm_num : (0:ℝ) < 4/5) (by norm_num : (4:ℝ)/5 < 1)
  have c := Real.log_lt_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 < (10/3)^2)
  have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 27/19)
  have e := Real.log_lt_log (by norm_num : (0:ℝ) < 3/19) (by norm_num : (3:ℝ)/19 < (2^2)⁻¹)
  rw [Real.log_inv] at a
  rw [Real.log_one] at b
  rw [Real.log_pow,Real.log_pow] at c
  rw [Real.log_inv,Real.log_pow] at e
  norm_num at c e
  rw [show (18:ℝ)/19 * (3/5) = (2/5)*(27/19) by norm_num,
      show (18:ℝ)/19 * (6/5) = (4/5)*(27/19) by norm_num,
      show (1-(18:ℝ)/19)*10 = (10/3)*(3/19) by norm_num,
      show (2:ℝ)/3 * (3/5) = 2/5 by norm_num,
      show (2:ℝ)/3 * (6/5) = 4/5 by norm_num,
      show (1-(2:ℝ)/3)*10 = 10/3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9]


theorem prices :
    let p := m₂.feasible
    best (cost m₂ p) = now ∧ price m₂ p 1 = expect (2/3) yes now ∧
    price m₂ p 2 = expect (2/3) yes now ∧ price m₂ p 1 < best (cost m₂ p) := by
  have v (t : Target) (h : t = 1 ∨ t = 2) : (m₂.feasible t).val = 2/3 := by
    rcases h with rfl|rfl <;> exact SelectionFeasibility.noSave
  have y : yes < now := improves
  have s : now < stop := by
    obtain ⟨g,e,h⟩ := SelectionFeasibility.freshWins
    rw [SelectionFeasibility.initial] at e
    simp [now,f,e,SelectionLumped.value,Except.toOption,h]
  have n : stop < no := by
    obtain ⟨g,e,h⟩ := SelectionFeasibility.failedLoses
    rw [SelectionFeasibility.mismatch] at e
    simp [no,f,e,SelectionLumped.value,Except.toOption,h]
  have a : best (cost m₂ m₂.feasible) = now := by
    rw [two,v 1 (.inl rfl),v 2 (.inr rfl),min_self,min_eq_right (show f (2/3) ≤ stop from s.le)]
    rfl
  have p (t : Target) (h : t = 1 ∨ t = 2) : price m₂ m₂.feasible t = expect (2/3) yes now := by
    rcases h with rfl|rfl <;>
      simp [price,two,step,SelectionSkim.move,v 1 (.inl rfl),v 2 (.inr rfl),SelectionSkim.after,
        expect,show (9:ℝ)*(2/3)/(1+8*(2/3)) = 18/19 by norm_num,
        show (2:ℝ)/3/(9-8*(2/3)) = 2/11 by norm_num,← show yes = f (18/19) from rfl,
        ← show now = f (2/3) from rfl,← show no = f (2/11) from rfl,
        min_eq_left y.le,min_eq_right y.le,min_eq_left (s.trans n).le,min_eq_right (s.trans n).le,
        min_eq_right s.le,min_eq_right (y.trans s).le]
  refine ⟨a,p 1 (.inl rfl),p 2 (.inr rfl),?_⟩
  rw [p 1 (.inl rfl),a]
  unfold expect SelectionSkim.r
  linarith

/-- The two readings tie before rank. V-LEAN-116's prepared pair has
equal priority, so no reply is used. -/
theorem tied :
    ranked m₂ (rankKey (intake pair)) m₂.feasible {1,2} = {1,2} := by
  ext t
  rw [SelectionSkim.rankedBest]
  have h := prices
  have same := h.2.1.trans h.2.2.1.symm
  have e : rankKey (intake pair) 1 = rankKey (intake pair) 2 := by decide
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl|rfl)
    · refine ⟨.inl rfl,h.2.2.2,?_,?_⟩
      · rintro u (rfl|rfl); exact le_rfl; exact same.le
      · rintro u (rfl|rfl) _; exact le_rfl; exact e.le
    · refine ⟨.inr rfl,same ▸ h.2.2.2,?_,?_⟩
      · rintro u (rfl|rfl); exact same.ge; exact le_rfl
      · rintro u (rfl|rfl) _; exact e.ge; exact le_rfl

theorem rankedFirst (rank : Target → ℕ) (h : rank 1 < rank 2) :
    ranked m₂ rank m₂.feasible {1,2} = {1} := by
  ext t
  rw [SelectionSkim.rankedBest]
  have same := prices.2.1.trans prices.2.2.1.symm
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨rfl|rfl,_,_,best⟩
    · rfl
    · exact (h.not_ge (best 1 (.inl rfl) same)).elim
  · rintro rfl
    refine ⟨.inl rfl,prices.2.2.2,?_,?_⟩
    · rintro u (rfl|rfl); exact le_rfl; exact same.le
    · rintro u (rfl|rfl) _; exact le_rfl; exact h.le

theorem twoCandidates : available pairInput pair = {1,2} := by
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    change target m₂ j ∈ ({1,2} : Finset Target)
    rw [target,index]
    have h := j.isLt.trans_eq length
    simp
    omega
  · intro h
    have w (u : Target) (r : Row String) (j : I m₂) (targetEq : target m₂ j = u)
        (hr : atTarget (intake pair) u = some r) (pinEq : r.pin = some pin)
        (kind : r.kind ≠ .set []) (ok : matching pairInput r pin)
        (read : WholeClick.canRead (WholeClick.readBase pairInput r kind) (SelectionSkim.key r pin)) :
        u ∈ available pairInput pair := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,targetEq⟩,r,pin,hr,pinEq,by simp⟩,
          r,pin,kind,hr,pinEq,read⟩,r,pin,hr,pinEq,ok⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact w _ (row "a" true) (ix 0) (by rw [target,index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,
          pairInput,SelectionFeasibility.Clicks.Pair.start,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure])
    · exact w _ (row "b" true) (ix 1) (by rw [target,index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,
          pairInput,SelectionFeasibility.Clicks.Pair.start,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure])

theorem admission : account pairInput = some pair := by
  have d : dispose pairInput.fed = .ok pair := pairOk
  obtain ⟨g,e,lo⟩ := SelectionFeasibility.freshWins
  rw [SelectionFeasibility.initial] at e
  have scores (i : I m₂) : SelectionCascadeTrial.score (expand m₂) i = some (.ok g) := by
    rw [labelAt bothFresh i rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (by split <;> rfl)]
    change SelectionFeasibility.one (SelectionFeasibility.fromSave (V := Unit) none).val = _
    rw [SelectionFeasibility.noSave]
    exact e
  have ok : SelectionCascadeTrial.Admitted (expand m₂) := fun i => ⟨g,scores i⟩
  have accepted := selectedAdmitted _ pairInput.fed.draw.isNone 1 SelectionFeasibility.Clicks.Pair.first
  have ok' : SelectionCascadeTrial.Admitted (expand (menu pairInput.fed pair)) := ok
  have h : selected (run pairInput.fed) = some 1 := SelectionFeasibility.Clicks.Pair.first
  simp only [account,d,if_pos (And.intro accepted ok'),WholeClick.decide,h,WholeClick.lookup]
  rfl

theorem noReading (read : Reader Unit) :
    (skim pairInput read).history = [] ∧
    (skim pairInput read).tie = bids pairInput pair {1,2} ∧
    (handoff (skim pairInput read)).raw.draw = none := by
  have h : pool pairInput pair (initial pairInput) = {1,2} := by
    rw [initial,admission]
    dsimp only
    unfold pool names
    rw [twoCandidates]
    simp only [Finset.biUnion_insert]
    simp [show atTarget (intake pair) 1 = some (row "a" true) from rfl,
      show atTarget (intake pair) 2 = some (row "b" true) from rfl]
  have e : next pairInput (initial pairInput) = (none,bids pairInput pair {1,2}) := by
    have t : ranked (menu pairInput.fed pair) (rankKey (intake pair)) (menu pairInput.fed pair).feasible
        (pool pairInput pair (initial pairInput)) = {1,2} := by rw [h]; exact tied
    rw [unresolved _ _ _ admission (by rw [t]; simp),t]
  rw [skim,drive,e]
  refine ⟨rfl,rfl,?_⟩
  unfold handoff
  have empty : (bids pairInput pair {1,2}).isEmpty = false := by
    simp [bids,show atTarget (intake pair) 1 = some (row "a" true) from rfl]
  simp [empty]

end Peers
namespace Three
open SelectionRunRecord.FeasibilityExample (accounts row)
open SelectionLumped (I)
open SelectionSurvivors (N expand pairs)
open SelectionSkim (cost price best target step ranked)
open SelectionSkim.Example (U expect peer)
open SelectionFeasibility (preference stop)
open CTauClassPreference (EndingClass)
open SelectionMissionField.Example (pin)

/-- The three one-firing missions of the independent check. A's pending
report moves q to 5/7. Its key can be spent or still available. -/
def rows := [row "a" true,row "b" true,row "c" true]
def field := accounts rows
def raw := {SelectionFeasibility.Clicks.Pair.bothFresh with
  pub := {SelectionFeasibility.Clicks.Pair.bothFresh.pub with candidates := ["a","b","c"], sources := [("a",pin),("b",pin),("c",pin)]}
  roster := rows
  pending := (· == "a")
  draw := none }
def fresh : WholeClick.ClickInput := {i₁ with raw := {raw with budget := SelectionSurvivors.work (menu raw field) (SelectionRunRecord.code field)}}
abbrev m := menu fresh.fed field
theorem disposed : dispose fresh.fed = .ok field := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    fresh,WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    i₁,input3,raw,rows,SelectionFeasibility.Clicks.Pair.bothFresh,SelectionRunRecord.FeasibilityExample.both,
    SelectionRunRecord.FeasibilityExample.single,row,SelectionMissionField.Example.row,
    SelectionMissionField.Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,
    List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl
theorem shape : (SelectionRunRecord.cs field).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  decide +kernel
theorem indices : (pairs m).map (fun u => (u.1.val,u.2)) = [(0,1),(0,2),(0,3)] := by
  let i : Fin (SelectionRunRecord.cs field).length := ⟨0,by
    have e := congrArg List.length shape
    rw [List.length_map] at e
    exact e.symm ▸ Nat.zero_lt_one⟩
  have pol : m.policies i = SelectionBenefitScore.policy :=
    congrFun (SelectionRunRecord.Example.polEq field shape) i
  have e : SelectionSurvivors.survivors m i = [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩] := by
    unfold SelectionSurvivors.survivors
    rw [pol]
    rfl
  have k : SelectionSurvivors.lastKey m i = fun _ _ => True := by
    unfold SelectionSurvivors.lastKey
    rw [pol]
    rfl
  have h : SelectionSurvivors.bestTied m i = [1,2,3] := by
    simp [SelectionSurvivors.bestTied,e,k,Finset.sort_insert,Finset.sort_singleton]
  have size : (SelectionRunRecord.cs field).length = 1 := by simpa using congrArg List.length shape
  unfold pairs
  rw [show List.finRange (SelectionRunRecord.cs field).length = [i] by
    apply List.ext_getElem <;> simp [size]; intros; apply Fin.ext; simp [i]; omega]
  simp [h,i]
theorem length : N m = 3 := by
  have e := congrArg List.length indices
  rw [List.length_map] at e
  exact e
def ix (j : Fin 3) : I m := ⟨j.val,j.isLt.trans_eq length.symm⟩
theorem index (i : I m) : target m i = i.val + 1 := by
  have e := congrArg (fun l => l[i.val]?) indices
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
  have bound : i.val < 3 := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with h|h|h <;>
    simp [h,target] at e ⊢ <;> exact e.2

theorem label (i : I m) :
    SelectionLumped.label m i = some (if i.val = 0 then 5/7 else 3/5,.notYetEvaluated,true,1) := by
  have pol := congrFun (SelectionRunRecord.Example.polEq field shape) ((pairs m).get i).1
  have p : m.policies ((pairs m).get i).1 = SelectionBenefitScore.policy := pol
  have e : SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
      .notYetEvaluated (3/5) = some (3/5,.notYetEvaluated,true,1) := by
    have f : SelectionLumped.firing SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} = {0} := by
      ext j; fin_cases j; decide
    simp [SelectionLumped.shape,f,SelectionBenefitScore.pat,SelectionBenefitScore.policy,
      SelectionGOverCascades.interpret,SelectionGOverCascades.mkPattern]
  have eq : ((pairs m).get i).2 = i.val + 1 := index i
  unfold SelectionLumped.label
  dsimp only
  rw [p,eq]
  have lt := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with h|h|h
  · rw [h,if_pos rfl]
    change ((m.reading ("a",.inl "x")).bind fun v =>
      SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
        .notYetEvaluated (SelectionR1.belowMass v)) = _
    change ((SelectionMissionEvidence.readFor fresh.fed.store (SelectionRunRecord.obs fresh.fed)
      R1ThreeAxesWitness.pendingReading fresh.fed.promised "a" (.single "x")).toOption.bind
      SelectionMissionReading.Read.belief).bind _ = _
    rw [SelectionMissionEvidence.singlePending _ _ _ _ _ rfl rfl rfl,
      Option.bind_some,SelectionMissionReading.pendingQ]
    have f : SelectionLumped.firing SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} = {0} := by
      ext j; fin_cases j; decide
    simp [SelectionLumped.shape,f,SelectionBenefitScore.pat,SelectionBenefitScore.policy,
      SelectionGOverCascades.interpret,SelectionGOverCascades.mkPattern]
  · rw [h,if_neg (by decide : (1:ℕ) ≠ 0)]
    change (some R1ThreeAxesWitness.uniform).bind (fun v =>
      SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
        .notYetEvaluated (SelectionR1.belowMass v)) = _
    rw [Option.bind_some,SelectionMissionReading.priorQ]
    exact e
  · rw [h,if_neg (by decide : (2:ℕ) ≠ 0)]
    change (some R1ThreeAxesWitness.uniform).bind (fun v =>
      SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
        .notYetEvaluated (SelectionR1.belowMass v)) = _
    rw [Option.bind_some,SelectionMissionReading.priorQ]
    exact e
def a (p : ℝ) := U p + 1/4
def b (p : ℝ) := Peers.f p
def n := (2:ℝ)/3
def y := (18:ℝ)/19
def d := (2:ℝ)/11

theorem costAt (p : SelectionSkim.Chances) (i : I m) :
    cost m p i = if i.val = 0 then a (p 1).val else b (p (i.val+1)).val := by
  rw [cost,label,index]
  by_cases h : i.val = 0
  · rw [if_pos h,if_pos h,h]
    change SelectionLumped.value (SelectionFeasibility.score preference (p 1).val
      (5/7) .notYetEvaluated true 1) = _
    rw [a,U,SelectionFeasibility.admissible,SelectionFeasibility.admissible]
    simp [SelectionLumped.value,Except.toOption]
    ring
  · rw [if_neg h,if_neg h,b,Peers.f,SelectionFeasibility.one,SelectionMissionReading.priorQ]
    rfl

theorem minimumAt (p : SelectionSkim.Chances) :
    best (cost m p) = min stop (min (a (p 1).val) (min (b (p 2).val) (b (p 3).val))) := by
  apply le_antisymm
  · have x := SelectionSkim.bestLe (cost m p) (some (ix 0))
    have z := SelectionSkim.bestLe (cost m p) (some (ix 1))
    have w := SelectionSkim.bestLe (cost m p) (some (ix 2))
    simp [ix,costAt] at x z w
    exact le_min (SelectionSkim.bestLe _ none) (le_min x (le_min z w))
  · refine Finset.le_min' (s := insert stop (Finset.univ.image (cost m p))) _ _ ?_
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact min_le_left _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      rw [costAt]
      have h := i.isLt.trans_eq length
      rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with hi|hi|hi
      · rw [hi,if_pos rfl]; exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [hi,if_neg (by decide : (1:ℕ) ≠ 0)]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · rw [hi,if_neg (by decide : (2:ℕ) ≠ 0)]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem scores :
    a y < a n ∧ a n < b n ∧ b n < stop ∧ stop < a d ∧
    b y < a n ∧ stop < b d := by
  have e := SelectionSkim.Example.examples
  have p : b n = peer + 1/4 := by
    rw [b,Peers.f,SelectionFeasibility.one,SelectionMissionReading.priorQ,peer,
      SelectionFeasibility.admissible,SelectionFeasibility.admissible]
    simp [SelectionLumped.value,Except.toOption,n]
    ring
  have now : b n < stop := by
    obtain ⟨g,h,l⟩ := SelectionFeasibility.freshWins
    rw [SelectionFeasibility.initial] at h
    simp [b,Peers.f,n,h,SelectionLumped.value,Except.toOption,l]
  have no : stop < b d := by
    obtain ⟨g,h,l⟩ := SelectionFeasibility.failedLoses
    rw [SelectionFeasibility.mismatch] at h
    simp [b,Peers.f,d,h,SelectionLumped.value,Except.toOption,l]
  have want : b y < a n := by
    have e : b y = SelectionLumped.value (SelectionFeasibility.score preference y
        (3/5) .notYetEvaluated true 2) + 1/4 := by
      rw [b,Peers.f,SelectionFeasibility.one,SelectionMissionReading.priorQ,
        SelectionFeasibility.admissible,SelectionFeasibility.admissible]
      simp [SelectionLumped.value,Except.toOption]
      ring
    rw [e,a]
    apply add_lt_add_left
    have h : SelectionLumped.value (SelectionFeasibility.score preference y
        (3/5) .notYetEvaluated true 2) < U n := by
      rw [SelectionFeasibility.admissible,U,SelectionFeasibility.admissible]
      simp (disch := decide) [SelectionLumped.value,Except.toOption,SelectionFeasibility.endings,
        SelectionFeasibility.forecast,SelectionFeasibility.mix,SelectionLumped.predictMass,
        CascadeEFE.klTerm,SelectionFeasibility.mass,SelectionFeasibility.scale,
        SelectionFeasibility.nowhere,SelectionBenefitScore.pref,
        CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,
        CTauClassPreference.terminalPreference,y,n]
      norm_num
      have l1 := Real.log_lt_log (by norm_num : (0:ℝ) < 2^9) (by norm_num : (2:ℝ)^9 < (223/63)^5)
      have l2 := Real.log_lt_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 < 446/105)
      have l3 := Real.log_lt_log (by norm_num : (0:ℝ) < 2^9) (by norm_num : (2:ℝ)^9 < (223/9)^2)
      have l4 := Real.log_lt_log (by norm_num : (0:ℝ) < ((2007:ℝ)/475)^4) (by norm_num : ((2007:ℝ)/475)^4 < 2^9)
      have l5 := Real.log_lt_log (by norm_num : (0:ℝ) < ((4014:ℝ)/475)^5) (by norm_num : ((4014:ℝ)/475)^5 < 2^16)
      have l6 := Real.log_lt_log (by norm_num : (0:ℝ) < (223:ℝ)/57) (by norm_num : (223:ℝ)/57 < 2^2)
      simp only [Real.log_pow] at l1 l2 l3 l4 l5 l6
      norm_num at l1 l2 l3 l4 l5 l6
      linarith only [l1,l2,l3,l4,l5,l6,Real.log_two_gt_d9]
    exact h
  exact ⟨add_lt_add_left e.1 _,p.symm ▸ add_lt_add_left e.2.1 _,now,
    e.2.2.2.1.trans (lt_add_of_pos_right _ (by norm_num)),want,no⟩

theorem readAt (p : SelectionSkim.Chances) (h : ∀ t, t = 1 ∨ t = 2 ∨ t = 3 → (p t).val = n) :
    best (cost m p) = a n ∧ price m p 1 = expect n (a y) (b n) ∧
    price m p 2 = expect n (b y) (a n) ∧ price m p 3 = expect n (b y) (a n) := by
  obtain ⟨ya,ab,bs,sd,byes,bno⟩ := scores
  have x := h 1 (.inl rfl)
  have z := h 2 (.inr (.inl rfl))
  have w := h 3 (.inr (.inr rfl))
  have y' : SelectionSkim.after n .yes = y := SelectionSkim.readings.2.1
  have d' : SelectionSkim.after n .no = d := SelectionSkim.readings.2.2.1
  simp [price,minimumAt,step,SelectionSkim.move,x,z,w,y',d',expect,min_eq_right bs.le,
    min_eq_right (ab.trans bs).le,min_eq_right ((ya.trans ab).trans bs).le,
    min_eq_right ((byes.trans ab).trans bs).le,min_eq_left ab.le,min_eq_left (ya.trans ab).le,
    min_eq_right byes.le,min_eq_right (bs.trans sd).le,min_eq_left (bs.trans bno).le,
    min_eq_right (bs.trans bno).le,min_eq_left (byes.trans ab).le,min_eq_right (byes.trans ab).le]

theorem peerTie (p : SelectionSkim.Chances) (h : ∀ t, t = 1 ∨ t = 2 ∨ t = 3 → (p t).val = n) :
    ranked m (rankKey (intake field)) p {2,3} = {2,3} := by
  obtain ⟨base,_,left,right⟩ := readAt p h
  have gain : price m p 2 < best (cost m p) := by
    rw [base,left]
    unfold expect SelectionSkim.r
    have e := scores.2.2.2.2.1
    norm_num [n] at e ⊢
    linarith
  have same := left.trans right.symm
  have e : rankKey (intake field) 2 = rankKey (intake field) 3 := by decide
  ext t
  rw [SelectionSkim.rankedBest]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl|rfl)
    · refine ⟨.inl rfl,gain,?_,?_⟩
      · rintro u (rfl|rfl); exact le_rfl; exact same.le
      · rintro u (rfl|rfl) _; exact le_rfl; exact e.le
    · refine ⟨.inr rfl,same ▸ gain,?_,?_⟩
      · rintro u (rfl|rfl); exact same.ge; exact le_rfl
      · rintro u (rfl|rfl) _; exact e.ge; exact le_rfl

theorem peerAfterNo (p : SelectionSkim.Chances)
    (h : ∀ t, t = 1 ∨ t = 2 ∨ t = 3 → (p t).val = n) :
    let q := step p 1 .no
    best (cost m q) = b n ∧ price m q 2 = price m q 3 ∧ price m q 2 < best (cost m q) := by
  obtain ⟨_,_,bs,sd,byes,bno⟩ := scores
  have x := h 1 (.inl rfl)
  have z := h 2 (.inr (.inl rfl))
  have w := h 3 (.inr (.inr rfl))
  have y' : SelectionSkim.after n .yes = y := SelectionSkim.readings.2.1
  have d' : SelectionSkim.after n .no = d := SelectionSkim.readings.2.2.1
  have lower := byes.trans scores.2.1
  simp [price,minimumAt,step,SelectionSkim.move,x,z,w,y',d',min_eq_right bs.le,
    min_eq_right (lower.trans bs).le,min_eq_right (bs.trans sd).le,
    min_eq_right ((lower.trans bs).trans sd).le,min_eq_left lower.le,min_eq_right lower.le,
    min_eq_left (bs.trans bno).le,min_eq_right (bs.trans bno).le]
  unfold SelectionSkim.r
  norm_num [n] at lower ⊢
  linarith

theorem freshChance (t : Target) (h : t = 1 ∨ t = 2 ∨ t = 3) : (m.feasible t).val = n := by
  rcases h with rfl|rfl|rfl <;> exact SelectionFeasibility.noSave

theorem chooseA (z : WholeClick.ClickInput) (dis : dispose z.fed = .ok field)
    (hc : SelectionRunRecord.failure z.fed field = none)
    (hw : SelectionSurvivors.work (menu z.fed field) (SelectionRunRecord.code field) ≤ z.fed.budget)
    (ok : SelectionCascadeTrial.Admitted (expand (menu z.fed field)))
    (nonempty : (expand (menu z.fed field)).field ≠ [])
    (j : I (menu z.fed field)) (targetEq : target (menu z.fed field) j = 1)
    (win : cost (menu z.fed field) (menu z.fed field).feasible j < stop)
    (be : ∀ i, i ≠ j → cost (menu z.fed field) (menu z.fed field).feasible j <
      cost (menu z.fed field) (menu z.fed field).feasible i) :
    selected (run z.fed) = some 1 := by
    let m := menu z.fed field
    have hs : SelectionRunRecord.stop z.fed field = .ok stop := (SelectionFeasibility.stops _).1
    rw [(SelectionRunRecord.finishValid _ _ dis hc hs).1]
    change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun m (SelectionRunRecord.code field)
      z.fed.β z.fed.draw z.fed.budget) = _
    rw [SelectionSurvivors.sameWithin _ _ _ _ _ hw hs]
    let E := DarkTower.AIF.Habit.uniform (DarkTower.AIF.Policy (Fin (N m)) 1)
    letI : NeZero (N m) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt j.isLt)⟩
    have eligible : SelectionDecision.eligible (expand m) stop j :=
      ⟨by rw [SelectionSurvivors.forced]; rfl,_,SelectionSkim.scored m _ j rfl ok,win⟩
    have top : Finset.univ.filter (SelectionDecision.best (expand m) ok E z.fed.β stop) = {j} := by
      ext i
      rw [Finset.mem_filter,Finset.mem_singleton]
      have mass (i j : I m) :
          SelectionCascadeTrial.mass (expand m) ok E z.fed.β j ≤
          SelectionCascadeTrial.mass (expand m) ok E z.fed.β i ↔ cost m m.feasible i ≤ cost m m.feasible j := by
        have eq (k : I m) : SelectionLumped.g m (SelectionLumped.classOf m k) = cost m m.feasible k :=
          Except.ok.inj (Option.some.inj ((SelectionLumped.valid m ok k).symm.trans (SelectionSkim.scored m _ k rfl ok)))
        rw [SelectionLumped.prefers,eq,eq]
      constructor
      · rintro ⟨_,_,hi⟩
        by_contra he
        have lo := hi j eligible
        rw [mass] at lo
        exact (be i he).not_ge lo
      · intro same
        subst i
        refine ⟨Finset.mem_univ _,eligible,fun k _ => ?_⟩
        by_cases he : k = j
        · rw [he]
        rw [mass]
        exact (be k he).le
    rw [SelectionDecision.run,dif_neg (Nat.ne_of_gt ((Nat.zero_le _).trans_lt j.isLt)),dif_pos ok,SelectionDecision.decide,
      if_neg nonempty,if_neg (not_not.mpr ⟨j,eligible⟩),
      SelectionDecision.tied,top,Finset.image_singleton]
    rw [SelectionDecision.drawAt,if_pos (Finset.card_singleton _)]
    simp only [Finset.sort_singleton]
    change SelectionCascadeTrial.pick (expand m) j = _
    rw [SelectionSurvivors.forced,show ((pairs m).get j).2 = 1 from targetEq]

theorem accepted : account fresh = some field := by
  have hc : SelectionRunRecord.failure fresh.fed field = none := by decide +kernel
  have hw : SelectionSurvivors.work m (SelectionRunRecord.code field) ≤ fresh.fed.budget := by
    change SelectionSurvivors.work m (SelectionRunRecord.code field) ≤
      SelectionSurvivors.work (menu raw field) (SelectionRunRecord.code field)
    have hw' : (pairs (menu raw field)).length = 3 := length
    rw [SelectionSurvivors.work,SelectionSurvivors.work,show (pairs m).length = 3 from length,hw']
    exact le_rfl
  have ok : SelectionCascadeTrial.Admitted (expand m) := by
    intro i
    rw [SelectionLumped.scoredBy,label]
    exact ⟨_,SelectionFeasibility.admissible _ _ _ _ _⟩
  have valid := allowed fresh field disposed hc hw (show N m ≠ 0 by rw [length]; decide) ok rfl
  have winner : selected (run fresh.fed) = some 1 := by
    let j := ix 0
    apply chooseA fresh disposed hc hw ok (List.cons_ne_nil _ _) j (index j)
    · rw [costAt,if_pos (show j.val = 0 from rfl),freshChance 1 (.inl rfl)]
      exact scores.2.1.trans scores.2.2.1
    · intro i ne
      rw [costAt,if_pos (show j.val = 0 from rfl),freshChance 1 (.inl rfl),
        costAt,if_neg (show i.val ≠ 0 from fun e => ne (Fin.ext e))]
      have bound : i.val < 3 := i.isLt.trans_eq length
      rw [freshChance (i.val+1) (by omega : i.val+1 = 1 ∨ i.val+1 = 2 ∨ i.val+1 = 3)]
      exact scores.2.1
  simp only [account,disposed,if_pos (And.intro valid ok),WholeClick.decide,winner,WholeClick.lookup]
  rfl

theorem gains : expect n (a y) (b n) < expect n (b y) (a n) := by
  have cmp (p : ℝ) (hp : 0 < p) (hi : p < 1) :
      a p - b p = p * (5/7 * Real.log (25/21) + 2/7 * Real.log (5/7) -
        4/35 * Real.log 2) := by
    rw [a,b,U,Peers.f,SelectionFeasibility.one,SelectionMissionReading.priorQ,
      SelectionFeasibility.admissible,SelectionFeasibility.admissible]
    simp (disch := decide) [SelectionLumped.value,Except.toOption,SelectionFeasibility.endings,
      SelectionFeasibility.forecast,SelectionFeasibility.mix,SelectionLumped.predictMass,
      CascadeEFE.klTerm,SelectionFeasibility.mass,SelectionFeasibility.scale,
      SelectionFeasibility.nowhere,SelectionBenefitScore.pref,
      CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,
      CTauClassPreference.terminalPreference,hp.ne',(sub_pos.mpr hi).ne']
    norm_num
    have h1 : Real.log (p * (5/7) / (30/223)) =
        Real.log (p * (3/5) / (30/223)) + Real.log (25/21) := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h2 : Real.log (p * (2/7) / (10/223)) =
        Real.log (p * (2/5) / (10/223)) + Real.log (5/7) := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h3 : Real.log (p * (2/5) / (10/223)) =
        Real.log (p * (3/5) / (30/223)) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    rw [h1,h2,h3]
    ring
  have n' := cmp n (by norm_num [n]) (by norm_num [n])
  have y' := cmp y (by norm_num [y]) (by norm_num [y])
  have h : 0 < b n - a n := sub_pos.mpr scores.2.1
  unfold expect SelectionSkim.r
  norm_num [n,y] at n' y' h ⊢
  linarith

theorem availability : available fresh field = {1,2,3} := by
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    rw [index]
    have h := j.isLt.trans_eq length
    simp
    omega
  · intro h
    have w (u : Target) (r : Row String) (j : I m) (targetEq : target m j = u)
        (hr : atTarget (intake field) u = some r) (pinEq : r.pin = some pin)
        (kind : r.kind ≠ .set []) (ok : matching fresh r pin)
        (read : WholeClick.canRead (WholeClick.readBase fresh r kind) (SelectionSkim.key r pin)) :
        u ∈ available fresh field := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,targetEq⟩,r,pin,hr,pinEq,by simp⟩,
          r,pin,kind,hr,pinEq,read⟩,r,pin,hr,pinEq,ok⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact w _ (row "a" true) (ix 0) (by rw [index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,
          fresh,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure])
    · exact w _ (row "b" true) (ix 1) (by rw [index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,
          fresh,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure])
    · exact w _ (row "c" true) (ix 2) (by rw [index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,
          fresh,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure])

theorem ids : names fresh field = {"a","b","c"} := by
  unfold names
  rw [availability]
  simp [show atTarget (intake field) 1 = some (row "a" true) from rfl,
    show atTarget (intake field) 2 = some (row "b" true) from rfl,
    show atTarget (intake field) 3 = some (row "c" true) from rfl]
  exact Finset.ext (by intro x; simp [show (row "a" true).id = "a" from rfl,
    show (row "b" true).id = "b" from rfl,show (row "c" true).id = "c" from rfl,or_left_comm])

theorem fullPool : pool fresh field (initial fresh) = {1,2,3} := by
  rw [initial,accepted]
  dsimp only
  unfold pool names
  rw [availability]
  simp only [Finset.biUnion_insert]
  simp [show atTarget (intake field) 1 = some (row "a" true) from rfl,
    show atTarget (intake field) 2 = some (row "b" true) from rfl,
    show atTarget (intake field) 3 = some (row "c" true) from rfl]

theorem firstRead :
    (next fresh (initial fresh)).1 =
      some (offer fresh field (pool fresh field (initial fresh)) 1 (row "a" true) pin (by decide)) := by
  apply singleton _ _ _ accepted 1 _ _ rfl rfl _
  rw [fullPool]
  obtain ⟨before,one,two,three⟩ := readAt m.feasible freshChance
  apply oneLeader _ _ _ _ _ (by simp)
  · rw [one,before]
    have h : expect n (b y) (a n) < a n := by
      unfold expect SelectionSkim.r
      have e := scores.2.2.2.2.1
      norm_num [n] at e ⊢
      linarith
    exact gains.trans h
  · intro u hu ne
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · contradiction
    · rw [one,two]; exact gains
    · rw [one,three]; exact gains

theorem yesAfter :
    let p := step m.feasible 1 .yes
    best (cost m p) = a y ∧
    price m p 2 = a y ∧ price m p 3 = a y := by
  obtain ⟨ya,ab,bs,_,byes,bno⟩ := scores
  have above : a y < b y := by
    have s := gains
    unfold expect SelectionSkim.r at s
    norm_num [n] at s ab
    linarith
  have y' : SelectionSkim.after n .yes = y := SelectionSkim.readings.2.1
  have d' : SelectionSkim.after n .no = d := SelectionSkim.readings.2.2.1
  simp [price,minimumAt,step,SelectionSkim.move,freshChance 1 (.inl rfl),
    freshChance 2 (.inr (.inl rfl)),freshChance 3 (.inr (.inr rfl)),y',d',
    min_eq_right ((ya.trans ab).trans bs).le,
    min_eq_left (ya.trans ab).le,min_eq_left above.le,
    min_eq_left (byes.trans ab).le,min_eq_right (byes.trans ab).le,
    min_eq_left (bs.trans bno).le,min_eq_right (bs.trans bno).le]
  all_goals ring

theorem noAfter :
    let p := step m.feasible 1 .no
    ranked m (rankKey (intake field)) p {2,3} = {2,3} := by
  intro p
  have h := peerAfterNo m.feasible freshChance
  have eq : price m p 2 = price m p 3 := h.2.1
  have e : rankKey (intake field) 2 = rankKey (intake field) 3 := by decide
  ext t
  rw [SelectionSkim.rankedBest]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl|rfl)
    · refine ⟨.inl rfl,h.2.2,?_,?_⟩
      · rintro u (rfl|rfl); exact le_rfl; exact eq.le
      · rintro u (rfl|rfl) _; exact le_rfl; exact e.le
    · refine ⟨.inr rfl,eq ▸ h.2.2,?_,?_⟩
      · rintro u (rfl|rfl); exact eq.ge; exact le_rfl
      · rintro u (rfl|rfl) _; exact e.ge; exact le_rfl

def initialAnswer (a : SelectionSkim.Answer) : Reader Unit := fun _ =>
  {WholeClick.SkimExample.reply with answer := a}

def readOne (a : SelectionSkim.Answer) :=
  {fresh with saved := WholeClick.skimStore fresh 1 (initialAnswer a
    (request fresh (row "a" true) pin (by decide)))}

theorem storeAfter (a : SelectionSkim.Answer) :
    ((readOne a).fed.feasible "a").val = SelectionSkim.after n a := by
  let r := row "a" true
  let ans := initialAnswer a (request fresh r pin (by decide))
  have ok : (WholeClick.skimNote fresh field 1 r pin (by decide) ans).refusal = none := by
    have can : WholeClick.canRead (WholeClick.readBase fresh r (by decide)) (SelectionSkim.key r pin) := by
      simp [WholeClick.canRead,WholeClick.consumed,WholeClick.readBase,fresh,i₁,input3,
        LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure]
    simp [WholeClick.skimNote,WholeClick.skimChecked,WholeClick.skimRefusal,ans,
      initialAnswer,WholeClick.SkimExample.reply,SelectionSkim.key,WholeClick.Example.fixtureView,
      LifecycleClick.seen,LifecycleClick.passage,fresh,i₁,input3,r,row,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,SelectionMissionField.Example.pin]
    exact if_pos can
  have saved := written fresh field disposed 1 r pin rfl rfl ⟨rfl,rfl,rfl⟩ (by decide) ans
  change (SelectionFeasibility.fromSave (WholeClick.skimStore fresh 1 ans r.id)).val = _
  rw [saved,WholeClick.skimChance _ _ ok]
  rw [show (WholeClick.skimNote fresh field 1 r pin (by decide) ans).reply.answer = a from by
    simp [WholeClick.skimNote,WholeClick.skimChecked,ans,initialAnswer,WholeClick.SkimExample.reply]
    ]
  rw [show (SelectionFeasibility.fromSave (some (WholeClick.readBase fresh r (by decide)))).val = n from SelectionFeasibility.initial]

theorem oneTurn (v : SelectionSkim.Answer) :
    let read := initialAnswer v
    let j := readOne v
    let r := click fresh read misses
    let rest := drive read j ((initial fresh).erase "a")
    r.search.history = (offer fresh field (pool fresh field (initial fresh)) 1
      (row "a" true) pin (by decide) |>.take read).1 :: rest.history ∧
    r.search.last = rest.last ∧ r.work = WholeClick.click (handoff rest) misses ∧
    (r.search.history.head?.map Asking.after) = some (SelectionSkim.after n v) := by
  intro read j r rest
  have pick := firstRead
  have loop : skim fresh read = { rest with history := (offer fresh field
      (pool fresh field (initial fresh)) 1 (row "a" true) pin (by decide) |>.take read).1 ::
        rest.history } := by
    rw [skim,drive]
    cases h : next fresh (initial fresh) with
    | mk x y =>
      rw [h] at pick
      cases pick
      rfl
  simp only [r,click,loop,handoff,List.head?_cons,Option.map_some]
  refine ⟨trivial,trivial,trivial,?_⟩
  exact congrArg some (storeAfter v)

theorem atMostThree (read : Reader Unit) : (skim fresh read).count ≤ 3 := by
  have h := (onePerMission fresh read).2
  rw [initial,accepted] at h
  change (skim fresh read).count ≤ (names fresh field).card at h
  rw [ids] at h
  exact h.trans (by decide)

theorem unchangedTargets (v : SelectionSkim.Answer) :
    (readOne v).fed = {fresh.fed with feasible := (readOne v).fed.feasible} := by
  let r := row "a" true
  let ans := initialAnswer v (request fresh r pin (by decide))
  let note := WholeClick.skimNote fresh field 1 r pin (by decide) ans
  have clear : note.raised = none := by
    unfold note WholeClick.skimNote WholeClick.skimChecked
    simp [ans,initialAnswer,WholeClick.SkimExample.reply]
  have saved := written fresh field disposed 1 r pin rfl rfl ⟨rfl,rfl,rfl⟩ (by decide) ans
  let s := WholeClick.saveReading (WholeClick.readBase fresh r (by decide)) note
  have eq : (readOne v).saved = Function.update fresh.saved "a" (some s) := by
    funext id
    by_cases h : id = "a"
    · subst id
      rw [Function.update_self]
      exact saved
    · rw [Function.update_of_ne h]
      apply WholeClick.otherSkim
      intro q atOne
      rw [WholeClick.lookup,disposed] at atOne
      have e : atTarget (intake field) 1 = some r := rfl
      simp only [Except.toOption,Option.bind_some,e] at atOne
      cases atOne
      exact h
  have stable : LifecycleClick.delivered s = false ∧ WholeClickDelivered.pending s = false := by
    unfold s WholeClick.saveReading
    rw [clear]
    constructor
    · change LifecycleClick.delivered (WholeClick.readBase fresh r (by decide)) = false
      simp [WholeClick.readBase,fresh,i₁,input3,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleStart.start,LifecycleStart.row]
    · rfl
  have st : (readOne v).raw = fresh.raw := rfl
  unfold WholeClick.ClickInputOn.fed
  rw [st,eq]
  have same : (fresh.raw.roster.map (WholeClickDelivered.markOn (Function.update fresh.saved "a" (some s)))) =
      fresh.raw.roster.map (WholeClickDelivered.markOn fresh.saved) := by
    change rows.map _ = rows.map _
    simp [rows,WholeClickDelivered.markOn,row,SelectionMissionField.Example.row,
      SelectionMissionField.Row.id,stable.1,show fresh.saved = fun _ => none from rfl]
  have pending : (fun id => fresh.raw.pending id ||
      (Function.update fresh.saved "a" (some s) id).any WholeClickDelivered.pending) =
      fun id => fresh.raw.pending id || (fresh.saved id).any WholeClickDelivered.pending := by
    funext id
    by_cases h : id = "a" <;> simp [h,stable.2,show fresh.saved = fun _ => none from rfl]
  unfold WholeClickDelivered.feedOn
  rw [same,pending]

theorem samePrices (v : SelectionSkim.Answer) :
    menu (readOne v).fed field = {m with feasible := step m.feasible 1 v} := by
  rw [unchangedTargets]
  have e : SelectionRunRecord.numberedChance {fresh.fed with feasible := (readOne v).fed.feasible}
      field = step m.feasible 1 v := by
    funext t
    apply Subtype.ext
    unfold SelectionRunRecord.numberedChance
    by_cases h : t = 1
    · subst t
      change ((readOne v).fed.feasible "a").val = _
      rw [storeAfter]
      simp [step,SelectionSkim.move,freshChance 1 (.inl rfl)]
    · rw [show step m.feasible 1 v t = m.feasible t from if_neg h]
      change _ = (SelectionRunRecord.numberedChance fresh.fed field t).val
      unfold SelectionRunRecord.numberedChance
      cases found : atTarget (intake field) t with
      | none => rfl
      | some r =>
        have sid : r.id ≠ "a" := by
          have b : t ≠ 0 := by intro z; subst t; contradiction
          rw [atTarget,if_neg b] at found
          change [row "a" true,row "b" true,row "c" true][t-1]? = some r at found
          have l := List.getElem?_eq_some_iff.mp found
          have bound : t-1 < 3 := l.1
          have h' (z : ℕ) (u : z ≠ 0) (e : z ≠ 1) (l : z - 1 < 3) : z = 2 ∨ z = 3 := by omega
          rcases h' t b h bound with ht|ht <;> rw [ht] at found <;> cases found <;> decide
        have same : (readOne v).saved r.id = fresh.saved r.id := by
          apply WholeClick.otherSkim
          intro q atOne
          rw [WholeClick.lookup,disposed] at atOne
          have one : atTarget (intake field) 1 = some (row "a" true) := rfl
          simp only [Except.toOption,Option.bind_some,one] at atOne
          cases atOne
          exact sid
        change (SelectionFeasibility.fromSave ((readOne v).saved r.id)).val =
          (SelectionFeasibility.fromSave (fresh.saved r.id)).val
        rw [same]
  unfold menu
  rw [e]
  rfl

theorem afterIndex (v : SelectionSkim.Answer) :
    ∀ j : I (menu (readOne v).fed field), target (menu (readOne v).fed field) j = j.val + 1 := by
  rw [samePrices]
  exact index

theorem afterCost (v : SelectionSkim.Answer) :
    let u := menu (readOne v).fed field
    ∀ j : I u, cost u u.feasible j =
      if j.val = 0 then a (SelectionSkim.after n v) else b n := by
  rw [samePrices]
  dsimp only
  intro j
  change cost m (step m.feasible 1 v) j = _
  rw [costAt]
  by_cases h : j.val = 0
  · rw [if_pos h,if_pos h]
    simp [step,SelectionSkim.move,freshChance 1 (.inl rfl)]
  · rw [if_neg h,if_neg h]
    have bound : j.val < 3 := j.isLt.trans_eq length
    rw [show step m.feasible 1 v (j.val+1) = m.feasible (j.val+1) from if_neg (Nat.succ_ne_succ_iff.mpr h),
      freshChance (j.val+1) (by omega : j.val+1 = 1 ∨ j.val+1 = 2 ∨ j.val+1 = 3)]

theorem nextPool (v : SelectionSkim.Answer) :
    pool (readOne v) field ((initial fresh).erase "a") = {2,3} := by
  have two : (initial fresh).erase "a" = {"b","c"} := by
    rw [initial,accepted]
    change (names fresh field).erase "a" = _
    rw [ids]
    simp
  rw [two]
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    have m' := (Finset.mem_filter.mp mem).2
    have t := afterIndex v j
    rw [t] at m' ⊢
    have h : j.val < 3 := j.isLt.trans_eq (by rw [samePrices v]; exact length)
    rcases show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega with hi|hi|hi
    · rw [hi] at m'
      obtain ⟨r,h,u⟩ := m'
      have f : atTarget (intake field) (0+1) = some (row "a" true) := rfl
      cases h.symm.trans f
      exact ((by decide : (row "a" true).id ∉ ({"b","c"} : Finset String)) u).elim
    · rw [hi]; simp
    · rw [hi]; simp
  · intro h
    have w (u : Target) (r : Row String) (j : I m) (targetEq : target m j = u)
        (hr : atTarget (intake field) u = some r) (pinEq : r.pin = some pin)
        (kind : r.kind ≠ .set []) (ok : matching (readOne v) r pin)
        (id : r.id ∈ ({"b","c"} : Finset String)) :
        u ∈ pool (readOne v) field {"b","c"} := by
      have sid : r.id ≠ "a" := by simp at id; rcases id with h|h <;> simp [h]
      have same : (readOne v).saved r.id = fresh.saved r.id := by
        apply WholeClick.otherSkim
        intro q atOne
        rw [WholeClick.lookup,disposed] at atOne
        have one : atTarget (intake field) 1 = some (row "a" true) := rfl
        simp only [Except.toOption,Option.bind_some,one] at atOne
        cases atOne
        exact sid
      have read : WholeClick.canRead (WholeClick.readBase (readOne v) r kind)
          (SelectionSkim.key r pin) := by
        unfold WholeClick.readBase
        rw [same]
        simp [WholeClick.canRead,WholeClick.consumed,fresh,i₁,input3,
          LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.lastFailure]
      have hit : u ∈ Finset.univ.image (target (menu (readOne v).fed field)) := by
        rw [samePrices v]
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,targetEq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hit,r,pin,hr,pinEq,by simp⟩,r,pin,kind,hr,pinEq,read⟩,
          r,pin,hr,pinEq,ok⟩,r,hr,id⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact w _ (row "b" true) (ix 1) (by rw [index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by decide)
    · exact w _ (row "c" true) (ix 2) (by rw [index]; rfl) rfl rfl (by decide)
        ⟨rfl,rfl,rfl⟩ (by decide)

theorem readValid (v : SelectionSkim.Answer) :
    let i := readOne v
    dispose i.fed = .ok field ∧ SelectionRunRecord.failure i.fed field = none ∧
    SelectionSurvivors.work (menu i.fed field) (SelectionRunRecord.code field) ≤ i.fed.budget ∧
    SelectionCascadeTrial.Admitted (expand (menu i.fed field)) := by
  intro i
  have eq := unchangedTargets v
  have d : dispose i.fed = .ok field := by
    rw [eq]
    exact disposed
  have hc : SelectionRunRecord.failure i.fed field = none := by
    rw [eq]
    exact (show SelectionRunRecord.failure fresh.fed field = none by decide +kernel)
  have w : SelectionSurvivors.work (menu i.fed field) (SelectionRunRecord.code field) ≤ i.fed.budget := by
    rw [samePrices v]
    change SelectionSurvivors.work m (SelectionRunRecord.code field) ≤ fresh.fed.budget
    change SelectionSurvivors.work m (SelectionRunRecord.code field) ≤
      SelectionSurvivors.work (menu raw field) (SelectionRunRecord.code field)
    have hw' : (pairs (menu raw field)).length = 3 := length
    rw [SelectionSurvivors.work,SelectionSurvivors.work,show (pairs m).length = 3 from length,hw']
    exact le_rfl
  refine ⟨d,hc,w,?_⟩
  rw [samePrices v]
  intro j
  rw [SelectionLumped.scoredBy,show SelectionLumped.label {m with feasible := step m.feasible 1 v} j =
    some (if j.val = 0 then 5/7 else 3/5,.notYetEvaluated,true,1) from label j]
  exact ⟨_,SelectionFeasibility.admissible _ _ _ _ _⟩

theorem yesWorks :
    let r := click fresh (initialAnswer .yes) misses
    r.search.count = 1 ∧ r.search.ids = ["a"] ∧ r.search.tie = [] ∧
    r.chosen = some ("a",a y) ∧ r.work = WholeClick.click (readOne .yes) misses ∧
    store' fresh (initialAnswer .yes) misses = WholeClick.store' (readOne .yes) misses := by
  let i := readOne .yes
  obtain ⟨dis,hc,hw,ok⟩ := readValid .yes
  change dispose i.fed = .ok field at dis
  change SelectionCascadeTrial.Admitted (expand (menu i.fed field)) at ok
  have winner : selected (run i.fed) = some 1 := by
    let j : I (menu i.fed field) := ⟨0,by rw [samePrices]; exact (ix 0).isLt⟩
    apply chooseA i dis hc hw ok (List.cons_ne_nil _ _) j (afterIndex .yes j)
    · rw [afterCost .yes,if_pos (show j.val = 0 from rfl),show SelectionSkim.after n .yes = y from SelectionSkim.readings.2.1]
      exact (scores.1.trans scores.2.1).trans scores.2.2.1
    · intro k ne
      rw [afterCost .yes,if_pos (show j.val = 0 from rfl),afterCost .yes,
        if_neg (show k.val ≠ 0 from fun e => ne (Fin.ext e)),
        show SelectionSkim.after n .yes = y from SelectionSkim.readings.2.1]
      exact scores.1.trans scores.2.1
  let r := row "a" true
  let ans := initialAnswer .yes (request fresh r pin (by decide))
  let note := WholeClick.skimNote fresh field 1 r pin (by decide) ans
  have clear : note.raised = none := by
    unfold note WholeClick.skimNote WholeClick.skimChecked
    simp [ans,initialAnswer,WholeClick.SkimExample.reply]
  have saved : i.saved r.id = some (WholeClick.saveReading (WholeClick.readBase fresh r (by decide)) note) :=
    written fresh field disposed 1 r pin rfl rfl ⟨rfl,rfl,rfl⟩ (by decide) ans
  have read : WholeClick.lookup i 1 = some r := by
    rw [WholeClick.lookup,dis]
    rfl
  have atRow : (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide))
      (i.fact r.id) (i.saved r.id) (i.conditions r.id)).mission.entry.id = r.id := by
    rw [saved,show i.conditions r.id = none from rfl, LifecycleClick.resumeOn,
      WholeClick.saveReading,clear]
    rfl
  have dec : WholeClick.decide i = .work (run i.fed) 1 r
      (LifecycleStart.fromRow r (i.text r.id) (by decide))
      (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide)) (i.fact r.id)
        (i.saved r.id) (i.conditions r.id)) (i.view r.id)
      (WholeClick.plan (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide))
        (i.fact r.id) (i.saved r.id) (i.conditions r.id)) (i.view r.id) (i.patterns r.id))
      (i.patterns r.id) := by
    have kind : r.kind ≠ .set [] := by decide
    have no : ¬ ((i.text r.id).source ≠ pin ∨ (i.text r.id).contentHash ≠ pin.sha256) :=
      not_or.mpr ⟨not_not.mpr rfl,not_not.mpr rfl⟩
    simp only [WholeClick.decide,winner,read,dif_neg kind,show r.pin = some pin from rfl,
      if_neg no,if_neg (not_not.mpr atRow)]
  have valid : account i = some field := by
    simp only [account,dis,if_pos (And.intro (selectedAdmitted _ _ _ winner) ok),dec]
  have rest : next i ((initial fresh).erase "a") = (none,[]) := by
    have e : ranked (menu i.fed field) (rankKey (intake field)) (menu i.fed field).feasible
        (pool i field ((initial fresh).erase "a")) = ∅ := by
      rw [nextPool,samePrices]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨mem,lt,_⟩ := (SelectionSkim.rankedBest ..).mp ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl
      · exact (yesAfter.2.1.trans yesAfter.1.symm).not_lt lt
      · exact (yesAfter.2.2.trans yesAfter.1.symm).not_lt lt
    simp [next,valid,e,bids]
  have loop : skim fresh (initialAnswer .yes) =
      ⟨i,[(offer fresh field (pool fresh field (initial fresh)) 1
        (row "a" true) pin (by decide) |>.take (initialAnswer .yes)).1],[]⟩ := by
    have pick := firstRead
    rw [skim,drive]
    cases h : next fresh (initial fresh) with
    | mk x y =>
      rw [h] at pick
      cases pick
      dsimp only
      let o := offer fresh field (pool fresh field (initial fresh)) 1 (row "a" true) pin (by decide)
      have eq : {fresh with saved := (o.take (initialAnswer .yes)).2} = i := rfl
      rw [eq,show o.id = "a" from rfl]
      rw [show drive (initialAnswer .yes) i ((initial fresh).erase "a") = ⟨i,[],[]⟩ from by rw [drive,rest]]
  simp only [click,store',loop,Search.count,Search.ids,handoff,List.isEmpty_nil,if_true,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,WholeClick.store']
  refine ⟨trivial,rfl,trivial,?_,rfl,rfl⟩
  simp only [worked,dec,valid]
  change some ("a",best (cost (menu i.fed field) (menu i.fed field).feasible)) = _
  rw [samePrices]
  exact congrArg (fun x => some ("a",x)) yesAfter.1

theorem noWorks :
    let r := click fresh (initialAnswer .no) misses
    r.search.count = 1 ∧ r.search.ids = ["a"] ∧
    r.search.tie = bids (readOne .no) field {2,3} ∧
    r.chosen = none ∧ r.work = .noMission (run (readOne .no).fed) ∧
    store' fresh (initialAnswer .no) misses = (readOne .no).saved := by
  let i := readOne .no
  obtain ⟨dis,hc,hw,ok⟩ := readValid .no
  change dispose i.fed = .ok field at dis
  change SelectionCascadeTrial.Admitted (expand (menu i.fed field)) at ok
  let u := menu i.fed field
  have hw' : N u = 3 := by unfold u; rw [samePrices]; exact length
  letI : NeZero (N u) := ⟨by rw [hw']; decide⟩
  let E := DarkTower.AIF.Habit.uniform (DarkTower.AIF.Policy (Fin (N u)) 1)
  have draw : i.fed.draw = none := rfl
  have hs : SelectionRunRecord.stop i.fed field = .ok stop := (SelectionFeasibility.stops _).1
  have selectedNone : selected (run i.fed) = none := by
    rw [(SelectionRunRecord.finishValid _ _ dis hc hs).1]
    change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun u (SelectionRunRecord.code field)
      i.fed.β i.fed.draw i.fed.budget) = _
    rw [SelectionSurvivors.sameWithin _ _ _ _ _ hw hs]
    have win (j : I u) : cost u u.feasible j = if j.val = 0 then a d else b n := by
      rw [afterCost .no,show SelectionSkim.after n .no = d from SelectionSkim.readings.2.2.1]
    have eligible (j : I u) : SelectionDecision.eligible (expand u) stop j ↔ j.val ≠ 0 := by
      have g : SelectionLumped.g u (SelectionLumped.classOf u j) = cost u u.feasible j :=
        Except.ok.inj (Option.some.inj ((SelectionLumped.valid u ok j).symm.trans (SelectionSkim.scored u _ j rfl ok)))
      rw [SelectionLumped.good u ok, g,win]
      by_cases h : j.val = 0
      · simp [h,scores.2.2.2.1.not_gt]
      · simp [h,scores.2.2.1]
    have top (j : I u) (h : j.val ≠ 0) : SelectionDecision.best (expand u) ok E i.fed.β stop j := by
      refine ⟨(eligible j).mpr h,fun k hk => ?_⟩
      have eq (z : I u) : SelectionLumped.g u (SelectionLumped.classOf u z) = cost u u.feasible z :=
        Except.ok.inj (Option.some.inj ((SelectionLumped.valid u ok z).symm.trans (SelectionSkim.scored u _ z rfl ok)))
      rw [SelectionLumped.prefers,eq,eq,win,win,if_neg h,if_neg ((eligible k).mp hk)]
    let j : I u := ⟨1,by rw [hw']; decide⟩
    let k : I u := ⟨2,by rw [hw']; decide⟩
    have e : SelectionDecision.key (expand u) (SelectionSurvivors.keys u) j ≠
        SelectionDecision.key (expand u) (SelectionSurvivors.keys u) k := by
      intro h
      have he := ((SelectionDecision.members _ _ j k).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)).1
      rw [SelectionSurvivors.forced,SelectionSurvivors.forced,
        show ((pairs u).get k).2 = 3 from afterIndex .no k,show ((pairs u).get j).2 = 2 from afterIndex .no j] at he
      contradiction
    have h : 1 < (SelectionDecision.tied (expand u) (SelectionSurvivors.keys u) ok E i.fed.β stop).card := by
      apply Finset.one_lt_card.mpr
      exact ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,top j (by change (1:ℕ) ≠ 0; decide)⟩,rfl⟩,
        _,Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,top k (by change (2:ℕ) ≠ 0; decide)⟩,rfl⟩,e⟩
    rw [SelectionDecision.run,dif_neg (NeZero.ne (N u)),dif_pos ok,SelectionDecision.decide,
      if_neg (show (expand u).field ≠ [] from List.cons_ne_nil _ _),
      if_neg (not_not.mpr ⟨j,(eligible j).mpr (by change (1:ℕ) ≠ 0; decide)⟩),draw,tieDraw _ h]
    rfl
  have valid : account i = some field := by
    have a := allowed i field dis hc hw (NeZero.ne (N u)) ok draw
    simp only [account,dis,if_pos (And.intro a ok),WholeClick.decide,selectedNone]
  have rest : next i ((initial fresh).erase "a") = (none,bids i field {2,3}) := by
    have e : ranked (menu i.fed field) (rankKey (intake field)) (menu i.fed field).feasible
        (pool i field ((initial fresh).erase "a")) = {2,3} := by
      rw [nextPool,samePrices]
      exact noAfter
    rw [unresolved _ _ _ valid (by rw [e]; simp),e]
  have loop : skim fresh (initialAnswer .no) =
      ⟨i,[(offer fresh field (pool fresh field (initial fresh)) 1
        (row "a" true) pin (by decide) |>.take (initialAnswer .no)).1],bids i field {2,3}⟩ := by
    have pick := firstRead
    rw [skim,drive]
    cases h : next fresh (initial fresh) with
    | mk x y =>
      rw [h] at pick
      cases pick
      dsimp only
      let o := offer fresh field (pool fresh field (initial fresh)) 1 (row "a" true) pin (by decide)
      have eq : {fresh with saved := (o.take (initialAnswer .no)).2} = i := rfl
      rw [eq,show o.id = "a" from rfl]
      rw [show drive (initialAnswer .no) i ((initial fresh).erase "a") =
        ⟨i,[],bids i field {2,3}⟩ from by rw [drive,rest]]
  have endEq : handoff ⟨i,[(offer fresh field (pool fresh field (initial fresh)) 1
        (row "a" true) pin (by decide) |>.take (initialAnswer .no)).1],bids i field {2,3}⟩ = i := by
    unfold handoff
    split <;> rfl
  simp only [click,store',loop,Search.count,Search.ids,List.map_cons,List.map_nil,
    List.length_cons,List.length_nil]
  rw [endEq]
  simp only [worked,WholeClick.click,WholeClick.decide,selectedNone]
  exact ⟨trivial,rfl,rfl,trivial,rfl,rfl⟩

end Three

end Example
end
end DarkTower.WarMachine.WholeClickSkim
