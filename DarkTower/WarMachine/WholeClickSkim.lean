import DarkTower.WarMachine.WholeClickNaming
import DarkTower.WarMachine.SelectionFeasibilityClicks

/-!
The question is SelectionSkim.question. Reprice the scored menu on each
new store. A remaining tie is a finding, then ordinary choice, so this
does not call SelectionSkim.handoff. A tie in work at that point has no
draw. Rank orders questions. Ordinary choice also uses rank in
SelectionRunRecord.code through SelectionStepLists.findOut.
No question has a cost here. Call dispatch with saved names, or apply
WholeClickNaming.ready before calling skim, click or store' directly.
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
  have hs : SelectionRunRecord.stop i.fed a = .ok (SelectionSkim.stopAt (menu i.fed a)) := by
    rw [SelectionRunRecord.stop,SelectionLiveInputs.stopOne,if_pos ((WholeClick.currentPreference i).2 _)]
    rfl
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
      (SelectionSurvivors.keys m) ok E i.fed.β (SelectionSkim.stopAt m)) none with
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
      SelectionSkim.best (SelectionSkim.cost m m.feasible) (SelectionSkim.stopAt m), bids i a qs, decide (1 < qs.card)⟩,st), fun _ => rfl⟩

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
    (mem : t ∈ ts) (yes : SelectionSkim.price m p t < SelectionSkim.best (SelectionSkim.cost m p) (SelectionSkim.stopAt m))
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

/-- A reading changes the mission store, never the machine's two
learned chance tables or its parked reviewer table. -/
theorem driveKeepsLearning (read : Reader V) (i : ClickInputOn V) (left : Finset String) :
    (drive read i left).last.tables = i.tables := by
  rw [drive]
  cases h : next i left with
  | mk candidate tie =>
    cases candidate with
    | none => rfl
    | some o =>
      exact
        driveKeepsLearning read {i with saved := (o.take read).2} (left.erase o.id)
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem (member i left o (congrArg Prod.fst h))

def skim (i : ClickInputOn V) (read : Reader V) := drive read i (initial i)

/-- The work choice sees the actual saved answers. In the case of a
remaining reading tie, do not draw to resolve a second tie in work. -/
theorem onePerMission (i : ClickInputOn V) (read : Reader V) :
    (skim i read).ids.Nodup ∧ (skim i read).count ≤ (initial i).card :=
  ⟨(bounded read i (initial i)).1,(bounded read i (initial i)).2.2⟩


def handoff (s : Search V) :=
  if s.tie.isEmpty then s.last else {s.last with raw := {s.last.raw with draw := none}}

theorem handoffKeepsLearning (i : ClickInputOn V) (read : Reader V) :
    (handoff (skim i read)).tables = i.tables := by
  unfold handoff
  split <;> exact driveKeepsLearning _ _ _

def worked (i : ClickInputOn V) (learnTables : Bool := false) : Option (String × ℝ) := do
  let .work _ _ r .. := WholeClick.admittedDecision i learnTables | none
  let a ← account i
  let m := menu i.fed a
  return (r.id, (SelectionSkim.best (SelectionSkim.cost m m.feasible) (SelectionSkim.stopAt m)))

structure Record (V : Type) [Fintype V] [DecidableEq V] where
  search : Search V
  skipped : List WholeClick.Failure
  chosen : Option (String × ℝ)
  work : ClickRecordOn V

private abbrev preflight (i : ClickInputOn V) (learnTables : Bool) :=
  if learnTables then WholeClick.invalidSavedBelief i else none

@[simp] private theorem preflightOff (i : ClickInputOn V) : preflight i false = none := rfl

private def blocked (i : ClickInputOn V) (reply : ReplyOn V) (id : String) : Record V :=
  ⟨⟨i,[],[]⟩,[.invalidSavedBelief id],none,WholeClick.click i reply true⟩

def click (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (learnTables : Bool := false) : Record V :=
  match preflight i learnTables with
  | some id => blocked i reply id
  | none =>
    let s := skim i read
    let j := handoff s
    ⟨s, ((dispose i.fed).toOption.map (skipped i)).getD [], worked j learnTables, WholeClick.click j reply learnTables⟩

def store' (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V) :=
  let r := click i read reply
  WholeClick.storeAt r.search.last.saved r.work WholeClick.plannedLength

/-- Skimming only changes the mission store and the choice input.
The work record includes all measured steps and the final wait. -/
def machine (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (learnTables : Bool := false) :=
  let r := click i read reply learnTables
  WholeClick.machineAt r.search.last r.work WholeClick.plannedLength

theorem machineStore (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V) :
    (machine i read reply).1 = store' i read reply := rfl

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
  simp only [click,preflightOff,s,e]
  exact ⟨trivial,trivial,trivial,trivial⟩


theorem same (i : ClickInputOn V) (read : Reader V) (reply : ReplyOn V)
    (h : next i (initial i) = (none,[])) :
    (click i read reply).work = WholeClick.click i reply ∧
    store' i read reply = WholeClick.store' i reply := by
  have e : skim i read = ⟨i, [], []⟩ := by rw [skim,drive,h]
  simp only [store',click,preflightOff,e,handoff,List.isEmpty_nil,if_true,WholeClick.store']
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
      SelectionSkim.best (SelectionSkim.cost (menu i.fed a) (menu i.fed a).feasible) (SelectionSkim.stopAt (menu i.fed a)) ≤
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
      SelectionSkim.best (SelectionSkim.cost (menu i.fed a) (menu i.fed a).feasible) (SelectionSkim.stopAt (menu i.fed a)) ≤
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
def naming (i : WholeClick.ClickInput) (read : Reader Unit) (answer : WholeClickNaming.Proposal) :=
  WholeClickNaming.naming (handoff (skim (WholeClickNaming.ready i) read)) answer

/-- Keep the naming turn ahead of work on the widened field. A naming
turn returns its own store and answer. Ordinary work, if reached, uses
the existing click. This dispatcher is for the Unit caller of naming. -/
def dispatch (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (learnTables : Bool := false) :
    Search Unit × Sum WholeClickNaming.Turn (Record Unit) :=
  match preflight i learnTables with
  | some id => (⟨i,[],[]⟩,.inr (blocked i reply id))
  | none =>
    let j := WholeClickNaming.ready i
    let s := skim j read
    match WholeClickNaming.naming (handoff s) name with
    | some t => (s,.inl t)
    | none => (s,.inr (click j read reply learnTables))

theorem invalidBeliefStopsDispatch (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (id : String) (bad : WholeClick.invalidSavedBelief i = some id) :
    dispatch i read name reply true =
      (⟨i,[],[]⟩,.inr ⟨⟨i,[],[]⟩,[.invalidSavedBelief id],none,
        .error (.savedBeliefRefusal (SelectionRunRecord.evidence i.raw) id) (.invalidSavedBelief id)⟩) := by
  simp [dispatch,preflight,bad,blocked,WholeClick.clickRefusesInvalidBelief _ _ _ bad]

/-- Recover the click's own store and count open purpose questions on
the original roster, including any question just returned. -/
def checkpoint (result : Search Unit × Sum WholeClickNaming.Turn (Record Unit)) (k : ℕ) :=
  match result.2 with
  | .inl turn => turn.storeAt k
  | .inr r => WholeClick.storeAt r.search.last.saved r.work k

/-- Each naming checkpoint uses the turn's own store and carries both tables unchanged. -/
def machineAt (i : WholeClick.ClickInput)
    (result : Search Unit × Sum WholeClickNaming.Turn (Record Unit)) (k : ℕ) :=
  match result.2 with
  | .inl turn => (turn.storeAt k, i.costs, i.preferences)
  | .inr r => WholeClick.machineAt r.search.last r.work k

def carryTo (i : WholeClick.ClickInput)
    (result : Search Unit × Sum WholeClickNaming.Turn (Record Unit))
    (frame : Option (WholeClick.Frame Unit)) (clickId : Option String := none)
    (learnTables : Bool := false) :=
  let after := machineAt i result WholeClick.plannedLength
  let tables := match result.2 with
    | .inl _ => i.tables
    | .inr r => WholeClick.liveTablesAt r.search.last r.work WholeClick.plannedLength learnTables
  {i with
    saved := after.1
    costs := after.2.1
    preferences := after.2.2
    tables := tables
    frame := frame
    clickId := clickId}

theorem namingKeepsTables (i : WholeClick.ClickInput) (s : Search Unit)
    (t : WholeClickNaming.Turn) (k : ℕ) :
    (machineAt i (s,.inl t) k).2 = (i.costs, i.preferences) := rfl

theorem namingKeepsLearning (i : WholeClick.ClickInput) (s : Search Unit)
    (t : WholeClickNaming.Turn) (frame : Option (WholeClick.Frame Unit)) (id : Option String)
    (learnTables : Bool) :
    (carryTo i (s,.inl t) frame id learnTables).tables = i.tables := rfl

theorem workMachine (i : WholeClick.ClickInput) (s : Search Unit) (r : Record Unit) (k : ℕ) :
    machineAt i (s,.inr r) k = WholeClick.machineAt r.search.last r.work k := rfl

theorem checkpointStore (i : WholeClick.ClickInput)
    (result : Search Unit × Sum WholeClickNaming.Turn (Record Unit)) (k : ℕ) :
    (machineAt i result k).1 = checkpoint result k := by
  rcases result with ⟨_, _ | _⟩ <;> rfl

theorem namingPreference (i : WholeClick.ClickInput) (s : Search Unit)
    (t : WholeClickNaming.Turn) (frame : Option (WholeClick.Frame Unit)) (id : Option String) :
    (carryTo i (s,.inl t) frame id).fed.C = i.fed.C := rfl

def waitingCount (i : WholeClick.ClickInput) (result : Search Unit × Sum WholeClickNaming.Turn (Record Unit)) :=
  WholeClickNaming.awaiting {i with saved := checkpoint result WholeClick.plannedLength}

/-- The extra count belongs to the whole click, including one that worked
another mission. Count on the file roster after the click's own writes. -/
structure DispatchRecord where
  result : Search Unit × Sum WholeClickNaming.Turn (Record Unit)
  awaitingPurpose : ℕ

def dispatchRecord (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply) : DispatchRecord :=
  let result := dispatch i read name reply
  ⟨result,waitingCount i result⟩

theorem nameFirst (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply) (t : WholeClickNaming.Turn)
    (h : naming i read name = some t) : dispatch i read name reply = (skim (WholeClickNaming.ready i) read,.inl t) := by
  unfold naming at h
  simp only [dispatch,preflightOff,h]


theorem fileDispatch (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (h : ∀ r ∈ i.raw.roster, r.kind ≠ .none) :
    dispatch i read name reply =
      match WholeClickNaming.naming (handoff (skim i read)) name with
      | some t => (skim i read,.inl t)
      | none => (skim i read,.inr (click i read reply)) := by
  simp only [dispatch,preflightOff,(WholeClickNaming.noChange i fun r hr => WholeClickNaming.fileName r _ (h r hr)).1]

theorem unchangedDispatch (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (h : ∀ r ∈ i.raw.roster, WholeClickNaming.readRow r (i.saved r.id) = r) :
    dispatch i read name reply =
      match WholeClickNaming.naming (handoff (skim i read)) name with
      | some t => (skim i read,.inl t)
      | none => (skim i read,.inr (click i read reply)) := by
  simp only [dispatch,preflightOff,(WholeClickNaming.noChange i h).1]

theorem keepsEntry (s : SavedOn V) (n : SkimNote) :
    (WholeClick.saveReading s n).mission.entry = s.mission.entry := by
  unfold WholeClick.saveReading
  cases n.raised with
  | none => rfl
  | some t => obtain ⟨_,_,_⟩ := t; rfl

theorem readAgain (i : WholeClick.ClickInput) :
    WholeClickNaming.ready (WholeClickNaming.ready i) = WholeClickNaming.ready i := by
  apply (WholeClickNaming.noChange _ ?_).1
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  have fixed := WholeClickNaming.readAgain x (i.saved x.id)
  change WholeClickNaming.readRow _ (i.saved (WholeClickNaming.readRow x (i.saved x.id)).id) = _
  rw [fixed.1]
  exact fixed.2

private theorem namedLookup (i : WholeClick.ClickInput) (t : Target) (r : Row String)
    (h : WholeClick.lookup i t = some r) :
    r.kind ≠ .none ∧ ∀ x ∈ i.raw.roster, x.id = r.id → x.kind ≠ .none := by
  have mem := (WholeClickDelivered.candidate i.fed t r h).1
  unfold WholeClick.lookup at h
  cases e : dispose i.fed with
  | error => rw [e] at h; contradiction
  | ok a =>
    rw [e] at h
    change atTarget (intake a) t = some r at h
    have hc : (r,.candidate) ∈ intake a := by
      unfold atTarget at h
      split at h
      · contradiction
      simpa [SelectionMissionField.candidates] using List.mem_of_getElem? h
    obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hc
    have eq : z.row = r ∧ z.status = .old (.old .candidate) := by
      cases hs : z.status <;> simp [hs] at he
      next d => cases d <;> simp_all
    unfold dispose SelectionBenefitUnrealised.dispose at e
    cases d : SelectionBenefitRequired.dispose i.fed.pub i.fed.roster i.fed.stated with
    | error => rw [d] at e; contradiction
    | ok xs =>
      rw [d] at e
      cases e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      have hw := (SelectionBenefitUnrealised.worthDoing _ _ _).mp eq.2
      have named : r.kind ≠ .none := by
        intro bad
        have nonempty := hw.2.2.2.1
        rw [show u.1 = r from eq.1,bad] at nonempty
        simp [SelectionBenefitUnrealised.names] at nonempty
      refine ⟨named,fun x hx id => ?_⟩
      unfold SelectionBenefitRequired.dispose at d
      cases f : SelectionMissionField.dispose i.fed.pub i.fed.roster i.fed.stated <;> rw [f] at d <;> cases d
      unfold SelectionMissionField.dispose at f
      split at f <;> try contradiction
      rename_i check
      have nd := (List.perm_insertionSort (· ≤ ·) (i.fed.roster.map Row.id)).nodup_iff.mp
        (SelectionMissionField.checked _ _ check).2.1
      have same := List.inj_on_of_nodup_map nd (List.mem_map_of_mem
        (f := WholeClickDelivered.markOn i.saved) hx) mem id
      exact fun he => named ((congrArg Row.kind same).symm.trans he)

private theorem afterRead (i : WholeClick.ClickInput) (t : Target) (answer : SkimReply)
    (h : WholeClickNaming.ready i = i) :
    let j := {i with saved := WholeClick.skimStore i t answer}
    WholeClickNaming.ready j = j := by
  apply (WholeClickNaming.noChange _ ?_).1
  intro r hr
  by_cases k : r.kind = .none
  · have other := WholeClick.otherSkim i t answer r.id fun x hx id =>
      (namedLookup i t x hx).2 r hr id k
    change WholeClickNaming.readRow r (WholeClick.skimStore i t answer r.id) = r
    rw [other]
    have rows := congrArg (fun z => z.raw.roster) h
    change i.raw.roster.map (fun x => WholeClickNaming.readRow x (i.saved x.id)) = i.raw.roster at rows
    have fix : ∀ xs : List (Row String), xs.map (fun x => WholeClickNaming.readRow x (i.saved x.id)) = xs →
        ∀ x ∈ xs, WholeClickNaming.readRow x (i.saved x.id) = x := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.cons.injEq,List.mem_cons]
        rintro ⟨first,tail⟩ y (rfl|mem)
        · exact first
        · exact ih tail y mem
    exact fix _ rows r hr
  · exact WholeClickNaming.fileName _ _ k

private theorem afterOffer (i : WholeClick.ClickInput) (left : Finset String) (o : Offer Unit)
    (h : (next i left).1 = some o) (read : Reader Unit) (fixed : WholeClickNaming.ready i = i) :
    let j := {i with saved := (o.take read).2}
    WholeClickNaming.ready j = j := by
  unfold next at h
  cases a : account i with
  | none => rw [a] at h; contradiction
  | some field =>
    rw [a] at h
    dsimp only at h
    split at h
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · cases h; exact afterRead i _ _ fixed
    · contradiction

private theorem afterDrive (i : WholeClick.ClickInput) (left : Finset String)
    (read : Reader Unit) (h : WholeClickNaming.ready i = i) :
    WholeClickNaming.ready (drive read i left).last = (drive read i left).last := by
  rw [drive]
  cases e : next i left with
  | mk candidate tie =>
    cases candidate with
    | none => exact h
    | some o =>
      have pick : (next i left).1 = some o := congrArg Prod.fst e
      exact afterDrive _ _ read (afterOffer _ _ _ pick read h)
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem (member i left o pick)

theorem afterSkim (i : WholeClick.ClickInput) (read : Reader Unit) :
    let s := skim (WholeClickNaming.ready i) read
    WholeClickNaming.ready s.last = s.last ∧ WholeClickNaming.ready (handoff s) = handoff s := by
  have fixed := afterDrive _ (initial (WholeClickNaming.ready i)) read (readAgain i)
  refine ⟨fixed,?_⟩
  unfold handoff
  split
  · exact fixed
  · exact congrArg (fun z : WholeClick.ClickInput => {z with raw := {z.raw with draw := none}}) fixed

/-- On a wholly named reading the two decisions agree, including error
and abstention. Delivery is already idempotent on this store. -/
theorem namedAgreement (i : WholeClick.ClickInput) (h : ∀ r ∈ i.raw.roster, r.kind ≠ .none) :
    WholeClickNaming.decide i = WholeClick.decide i := by
  rw [WholeClickNaming.namedField i h,WholeClickUnnamed.decide]
  dsimp only
  rw [if_pos h]
  simp only [WholeClick.decide,WholeClick.lookup,WholeClickDelivered.readyFed]
  rfl

/-- On any reading, the exact condition for work on the given mission.
The target number can change. Check the ordinary pick by id and the two
handoff checks, including the actual resume with conditions. -/
theorem worksOn (i : WholeClick.ClickInput) (reply : WholeClick.Reply) (id : String) :
    (∃ r act trace, WholeClick.click i reply = .work r id act trace) ↔
      ∃ t row pin, selected (SelectionRunRecord.run i.fed) = some t ∧
        WholeClick.lookup i t = some row ∧ row.id = id ∧ row.pin = some pin ∧
        (i.text id).source = pin ∧ (i.text id).contentHash = pin.sha256 ∧
        ∃ h : row.kind ≠ .set [], (LifecycleClick.resumeOn (LifecycleStart.fromRow row (i.text id) h)
          (i.fact id) (i.saved id) (i.conditions id)).mission.entry.id = id := by
  constructor
  · rintro ⟨r,act,trace,work⟩
    unfold WholeClick.click WholeClick.decide at work
    dsimp only at work
    split at work
    · contradiction
    · rename_i t pick
      split at work
      · contradiction
      · rename_i row found
        split at work
        · contradiction
        · rename_i h
          split at work
          · contradiction
          · rename_i pin has
            split at work
            · contradiction
            · rename_i text
              split at work
              · contradiction
              · rename_i key
                cases work
                exact ⟨t,row,pin,pick,found,rfl,has,not_ne_iff.mp (not_or.mp text).1,
                  not_ne_iff.mp (not_or.mp text).2,h,(WholeClick.workingId i _).symm.trans (not_ne_iff.mp key)⟩
  · rintro ⟨t,row,pin,pick,found,rfl,has,src,hash,h,key⟩
    unfold WholeClick.click WholeClick.decide
    dsimp only
    rw [pick]
    dsimp only
    rw [found]
    simp only [dif_neg h,has,src,hash,ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId,key]
    exact ⟨_,_,_,rfl⟩

/-- Skimming can write a save and the handoff can suppress a draw.
Neither changes the roster that was read at the start. -/
theorem driveRoster (i : WholeClick.ClickInput) (read : Reader Unit) (left : Finset String) :
    (drive read i left).last.raw.roster = i.raw.roster := by
  rw [drive]
  cases e : next i left with
  | mk candidate tie =>
    cases candidate with
    | none => rfl
    | some o =>
      have pick : (next i left).1 = some o := congrArg Prod.fst e
      exact driveRoster {i with saved := (o.take read).2} read (left.erase o.id)
termination_by left.card
decreasing_by exact Finset.card_erase_lt_of_mem (member i left o pick)

theorem noWorkWithoutName (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (w : Record Unit) (r : RunRecord) (id : String) (act : SituatedMove.Result)
    (trace : WholeClick.Trace)
    (h : (dispatch i read name reply).2 = .inr w) (work : w.work = .work r id act trace) :
    (∃ x ∈ (WholeClickNaming.ready i).raw.roster, x.id = id ∧ x.kind ≠ .none) ∧
    ∀ x ∈ (WholeClickNaming.ready i).raw.roster, x.id = id → x.kind ≠ .none := by
  simp only [dispatch,preflightOff] at h
  split at h
  · contradiction
  · cases h
    let j := WholeClickNaming.ready i
    let s := skim j read
    have result : WholeClick.click (handoff s) reply = .work r id act trace := work
    obtain ⟨_,t,row,_,found,key⟩ := WholeClick.worked _ _ result
    have rows : (handoff s).raw.roster = j.raw.roster := by
      unfold handoff
      split <;> exact driveRoster j read (initial j)
    have all : ∀ x ∈ j.raw.roster, x.id = id → x.kind ≠ .none := by
      intro x hx eq
      exact (namedLookup (handoff s) _ _ found).2 x (rows.symm ▸ hx) (eq.trans key.symm)
    have mem := (WholeClickDelivered.candidate (handoff s).fed t row found).1
    obtain ⟨x,hx,mark⟩ := List.mem_map.mp mem
    have same : x.id = id := (congrArg Row.id mark).trans key
    have onRoster : x ∈ j.raw.roster := rows ▸ hx
    exact ⟨⟨x,onRoster,same,all x onRoster same⟩,all⟩

/-- An unnamed choice takes the naming branch before any ordinary move.
This includes an unanswered question. -/
theorem onlyNaming (i : WholeClick.ClickInput) (read : Reader Unit)
    (name : WholeClickNaming.Proposal) (reply : WholeClick.Reply)
    (r : RunRecord) (t : Target) (row : Row String) (x : LifecycleStart.StartInput)
    (s : LifecycleClick.Saved) (v : LifecycleClick.View) (a : SituatedMove.Result)
    (ps : WholeClick.Supply Unit)
    (chosen : WholeClickNaming.decide (handoff (skim (WholeClickNaming.ready i) read)) =
      .work r t row x s v a ps) (unnamed : row.kind = .none) :
    (dispatch i read name reply).2 = .inl
      ⟨row.id,x,s,v,(handoff (skim (WholeClickNaming.ready i) read)).saved,name,
        WholeClickNaming.asked x s v name⟩ := by
  simp only [dispatch,preflightOff,WholeClickNaming.naming,chosen,if_pos unnamed]

namespace BudgetExample
open WholeClick.Example (i₁ raw replies)
open WholeClickUnnamed.Example (both accounts originalBudget stopG)

/-- The wider run exceeds the budget. The ordinary run still works A. -/
theorem widerStops :
    WholeClickNaming.decide i₁ = .noMission (WholeClickUnnamed.run raw) ∧
      ∃ r act trace, WholeClick.click i₁ replies = .work r "a" act trace := by
  refine ⟨?_,_,_,_,WholeClick.Example.fixture_click1.1⟩
  have empty : WholeClickNaming.ready i₁ = i₁ :=
    (WholeClickNaming.noChange i₁ fun _ _ => rfl).1
  have mixed : ¬ ∀ x ∈ i₁.raw.roster, x.kind ≠ .none :=
    fun h => h SelectionMissionField.Example.b (by simp [i₁,WholeClick.Example.input3,raw]) rfl
  rw [WholeClickNaming.decide,empty,WholeClickUnnamed.decide]
  dsimp only
  rw [if_neg mixed,WholeClickDelivered.Example.ready1]
  have no : selected (WholeClickUnnamed.run raw) = none := by
    have d : WholeClickUnnamed.dispose raw = .ok both := accounts.1
    simp only [WholeClickUnnamed.run,d,show SelectionRunRecord.failure raw both = none by decide +kernel,
      show SelectionRunRecord.stop raw both = .ok stopG from (SelectionFeasibility.stops _).1]
    change SelectionExpandedExplanation.chosen (WholeClickUnnamed.outcome raw both stopG) = none
    rw [originalBudget]
    rfl
  change (match selected (WholeClickUnnamed.run raw) with
    | none => WholeClick.DecisionOn.noMission (WholeClickUnnamed.run raw)
    | some t => match WholeClickUnnamed.lookup raw t with
      | none => WholeClick.DecisionOn.error (WholeClickUnnamed.run raw) (.missingTarget t)
      | some row => WholeClickUnnamed.hand i₁ (WholeClickUnnamed.run raw) t row) = _
  rw [no]

end BudgetExample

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

theorem minimum {X : Type} [Fintype X] (g : X → ℝ) (x : X) (h : ∀ i, g i = g x) (z : ℝ := stop) :
    best g z = min z (g x) := by
  apply le_antisymm
  · exact le_min (SelectionSkim.bestLe _ none z) (SelectionSkim.bestLe _ (some x) z)
  · refine Finset.le_min' (s := insert z (Finset.univ.image g)) _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      rw [h i]
      exact min_le_right z (g x)

/-- A sole surviving target. The same scores are used when repricing the
answer by SelectionSkim.step and when reading the saved chance. -/
theorem one {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)
    (p : SelectionSkim.Chances) (j : I m) (t : Target)
    (only : ∀ i, i = j) (id : target m j = t) :
    best (cost m p) (SelectionSkim.stopAt m) = min (SelectionSkim.stopAt m) (SelectionLumped.value
      (SelectionLumped.evaluate m.C (SelectionLumped.label m j) (p t).val)) := by
  rw [minimum _ j (fun i => congrArg _ (only i)) (SelectionSkim.stopAt m),cost,id]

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
    best (cost m p) (SelectionSkim.stopAt m) = min stop (SelectionLumped.value
      (SelectionFeasibility.score preference (p 1).val (5/7) .focused true 1)) := by
  rw [one m p first 1 single point,key,SelectionSkim.stopInitial m rfl]
  rfl

theorem prior : (m.feasible 1).val = 2/11 := by
  change (start.fed.feasible "a").val = _
  rw [show start = WholeClick.Example.atSave afterFailure from afterClick,failedFeed]
  exact SelectionFeasibility.Example.failedOnce.2.2

theorem better : price m m.feasible 1 < best (cost m m.feasible) (SelectionSkim.stopAt m) := by
  obtain ⟨g,bad,hi⟩ := SelectionFeasibility.failedAny (5/7) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at bad
  have y := SelectionFeasibility.focusWins (5/7) (by norm_num) le_rfl
  have yes : (SelectionSkim.step m.feasible 1 .yes 1).val = 2/3 := by
    norm_num [SelectionSkim.step, SelectionSkim.move, prior, SelectionSkim.after]
  have n : best (cost m (SelectionSkim.step m.feasible 1 .no)) (SelectionSkim.stopAt m) ≤ stop :=
    (SelectionSkim.stopInitial m rfl) ▸ SelectionSkim.bestLe _ none (SelectionSkim.stopAt m)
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
  simp only [r,click,preflightOff,once,Search.refusals,Search.count,handoff,List.isEmpty_nil,if_true,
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
  simp only [click,preflightOff,store',loop,Search.count,Search.ids,handoff,List.isEmpty_nil,if_true,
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
    best (cost m₂ p) (SelectionSkim.stopAt m₂) = min stop (min (f (p 1).val) (f (p 2).val)) := by
  rw [SelectionSkim.stopInitial m₂ rfl]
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
    best (cost m₂ p) (SelectionSkim.stopAt m₂) = now ∧ price m₂ p 1 = expect (2/3) yes now ∧
    price m₂ p 2 = expect (2/3) yes now ∧ price m₂ p 1 < best (cost m₂ p) (SelectionSkim.stopAt m₂) := by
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
  have a : best (cost m₂ m₂.feasible) (SelectionSkim.stopAt m₂) = now := by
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
    best (cost m p) (SelectionSkim.stopAt m) = min stop (min (a (p 1).val) (min (b (p 2).val) (b (p 3).val))) := by
  rw [SelectionSkim.stopInitial m rfl]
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
    best (cost m p) (SelectionSkim.stopAt m) = a n ∧ price m p 1 = expect n (a y) (b n) ∧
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
  have gain : price m p 2 < best (cost m p) (SelectionSkim.stopAt m) := by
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
    best (cost m q) (SelectionSkim.stopAt m) = b n ∧ price m q 2 = price m q 3 ∧ price m q 2 < best (cost m q) (SelectionSkim.stopAt m) := by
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
    (win : cost (menu z.fed field) (menu z.fed field).feasible j < SelectionSkim.stopAt (menu z.fed field))
    (be : ∀ i, i ≠ j → cost (menu z.fed field) (menu z.fed field).feasible j <
      cost (menu z.fed field) (menu z.fed field).feasible i) :
    selected (run z.fed) = some 1 := by
    let m := menu z.fed field
    have hs : SelectionRunRecord.stop z.fed field = .ok (SelectionSkim.stopAt m) := by
      rw [SelectionRunRecord.stop,SelectionLiveInputs.stopOne,if_pos ((WholeClick.currentPreference z).2 _)]
      rfl
    rw [(SelectionRunRecord.finishValid _ _ dis hc hs).1]
    change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun m (SelectionRunRecord.code field)
      z.fed.β z.fed.draw z.fed.budget) = _
    rw [SelectionSurvivors.sameWithin _ _ _ _ _ hw hs]
    let E := DarkTower.AIF.Habit.uniform (DarkTower.AIF.Policy (Fin (N m)) 1)
    letI : NeZero (N m) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt j.isLt)⟩
    have eligible : SelectionDecision.eligible (expand m) (SelectionSkim.stopAt m) j :=
      ⟨by rw [SelectionSurvivors.forced]; rfl,_,SelectionSkim.scored m _ j (WholeClick.currentPreference z).2 ok,win⟩
    have top : Finset.univ.filter (SelectionDecision.best (expand m) ok E z.fed.β (SelectionSkim.stopAt m)) = {j} := by
      ext i
      rw [Finset.mem_filter,Finset.mem_singleton]
      have mass (i j : I m) :
          SelectionCascadeTrial.mass (expand m) ok E z.fed.β j ≤
          SelectionCascadeTrial.mass (expand m) ok E z.fed.β i ↔ cost m m.feasible i ≤ cost m m.feasible j := by
        have eq (k : I m) : SelectionLumped.g m (SelectionLumped.classOf m k) = cost m m.feasible k :=
          Except.ok.inj (Option.some.inj ((SelectionLumped.valid m ok k).symm.trans (SelectionSkim.scored m _ k (WholeClick.currentPreference z).2 ok)))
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
    · rw [costAt,if_pos (show j.val = 0 from rfl),freshChance 1 (.inl rfl),
        SelectionSkim.stopInitial _ rfl]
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
    best (cost m p) (SelectionSkim.stopAt m) = a y ∧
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
  simp only [r,click,preflightOff,loop,handoff,List.head?_cons,Option.map_some]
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
  rfl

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
    · rw [afterCost .yes,if_pos (show j.val = 0 from rfl),show SelectionSkim.after n .yes = y from SelectionSkim.readings.2.1,SelectionSkim.stopInitial _ rfl]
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
  have clean : LifecycleClick.chanceReading
      (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide)) (i.fact r.id)
        (i.saved r.id) (i.conditions r.id)) = none := by
    rw [saved,show i.conditions r.id = none from rfl, LifecycleClick.resumeOn,
      WholeClick.saveReading,clear]
    rfl
  have dec : WholeClick.decide i = .work (run i.fed) 1 r
      (LifecycleStart.fromRow r (i.text r.id) (by decide))
      (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide)) (i.fact r.id)
        (i.saved r.id) (i.conditions r.id)) (i.view r.id)
      (WholeClick.plan (LifecycleClick.resumeOn (LifecycleStart.fromRow r (i.text r.id) (by decide))
        (i.fact r.id) (i.saved r.id) (i.conditions r.id)) (i.view r.id) (i.patterns r.id) i.fuel)
      (i.patterns r.id) := by
    have kind : r.kind ≠ .set [] := by decide
    have no : ¬ ((i.text r.id).source ≠ pin ∨ (i.text r.id).contentHash ≠ pin.sha256) :=
      not_or.mpr ⟨not_not.mpr rfl,not_not.mpr rfl⟩
    simp only [WholeClick.decide,WholeClick.openingPlanOff,winner,read,dif_neg kind,show r.pin = some pin from rfl,
      if_neg no,WholeClick.working,show i.costs.seen = ∅ from rfl,
      show i.preferences.lower.history.isEmpty = true from rfl,true_and,if_true,WholeClick.clearChancesClean _ clean,if_neg (not_not.mpr atRow)]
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
  simp only [click,preflightOff,store',loop,Search.count,Search.ids,handoff,List.isEmpty_nil,if_true,
    List.map_cons,List.map_nil,List.length_cons,List.length_nil,WholeClick.store']
  refine ⟨trivial,rfl,trivial,?_,rfl,rfl⟩
  simp only [worked,WholeClick.admittedDecisionOff,dec,valid]
  change some ("a",best (cost (menu i.fed field) (menu i.fed field).feasible) (SelectionSkim.stopAt (menu i.fed field))) = _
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
        Except.ok.inj (Option.some.inj ((SelectionLumped.valid u ok j).symm.trans (SelectionSkim.scored u _ j SelectionFeasibility.massPos ok)))
      rw [SelectionLumped.good u ok, g,win]
      by_cases h : j.val = 0
      · simp [h,scores.2.2.2.1.not_gt]
      · simp [h,scores.2.2.1]
    have top (j : I u) (h : j.val ≠ 0) : SelectionDecision.best (expand u) ok E i.fed.β stop j := by
      refine ⟨(eligible j).mpr h,fun k hk => ?_⟩
      have eq (z : I u) : SelectionLumped.g u (SelectionLumped.classOf u z) = cost u u.feasible z :=
        Except.ok.inj (Option.some.inj ((SelectionLumped.valid u ok z).symm.trans (SelectionSkim.scored u _ z SelectionFeasibility.massPos ok)))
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
  simp only [click,preflightOff,store',loop,Search.count,Search.ids,List.map_cons,List.map_nil,
    List.length_cons,List.length_nil]
  rw [endEq]
  simp only [worked,WholeClick.admittedDecisionOff,WholeClick.click,WholeClick.decide,selectedNone]
  exact ⟨trivial,rfl,rfl,trivial,rfl,rfl⟩

end Three

end Example

namespace NamedExample
open WholeClickNaming.Example (namedB savedB field answer namedClick)
open SelectionMissionField.Example (pin)
open SelectionRunRecord (run code)
open SelectionSurvivors (pairs N expand work)
open SelectionSkim (price best cost target)
open SelectionFeasibility (stop preference)
open WholeClickUnnamed.Example (blockedValue blockedWin)

abbrev input := WholeClickNaming.ready WholeClickNaming.Example.next
abbrev rows := WholeClickNaming.Example.account
abbrev m := menu input.fed rows
def reader : Reader Unit := fun _ => {WholeClick.SkimExample.reply with answer := .cannotTell}
def reply : WholeClick.Reply := fun _ _ _ => .nothing

private theorem fed : input.fed = field := WholeClickNaming.Example.secondField
private theorem disposed : dispose input.fed = .ok rows := by
  rw [fed]
  simp only [dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
      SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
      field,WholeClickUnnamed.Example.after,WholeClickDelivered.Example.emptyRaw,WholeClickDelivered.Example.typedRaw,
      WholeClick.Example.raw,SelectionMissionField.Example.pub,namedB,WholeClickDelivered.Example.finishedA,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,Row.id,List.map_cons,List.map_nil,List.insertionSort,
      List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

private theorem pair : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  WholeClickUnnamed.Example.onePair input.fed rows rfl rfl (by decide +kernel)

private theorem size : N m = 1 := by simpa using congrArg List.length pair
private def first : Fin (N m) := ⟨0,by rw [size]; decide⟩
private theorem only (j : Fin (N m)) : j = first :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (j.isLt.trans_eq size)))
private theorem point : target m first = 1 := by
  have pos := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) first)
  rw [pair,List.mem_singleton] at pos
  exact (Prod.mk.inj pos).2

open SelectionGOverCascades SelectionGOverCascades.SelectionToken
private theorem label : SelectionLumped.label m first = some (3/5,.focused,false,1) := by
  let p := m.policies ((pairs m).get first).1
  have pat : p.patterns = [.findOutBeforeBuilding] := by
    have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern))
      (List.get_mem (SelectionRunRecord.cs rows) ((pairs m).get first).1)
    have shape : (SelectionRunRecord.cs rows).map (fun c => c.units.image (·.pattern)) = [{3}] := by
      decide +kernel
    rw [shape,List.mem_singleton] at e
    change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code rows)) _ = _
    rw [SelectionPolicyConstruction.patterns,e]
    rfl
  rw [SelectionLumped.label]
  dsimp only
  rw [show ((pairs m).get first).2 = 1 from point,show m.link 1 = some ("b",.inl answer.benefit) from rfl]
  dsimp only
  rw [show m.reading ("b",.inl answer.benefit) = some R1ThreeAxesWitness.uniform by unfold m; rw [fed]; rfl,
    show initialTokens (m.facts 1) = {undetermined} from rfl,
    show pickEnding m.focus m.rel (some ⟨1,0⟩) = .focused from rfl]
  have fire : SelectionLumped.firing p {undetermined} = Finset.univ := by
    ext i
    simp [SelectionLumped.firing,SelectionBenefitScore.pat,pat,interpret,mkPattern,CascadeTransition.guard]
  have form : SelectionLumped.shape p {undetermined} .focused (SelectionR1.belowMass R1ThreeAxesWitness.uniform) =
      some (3/5,.focused,false,1) := by
    simp [SelectionLumped.shape,fire,pat,SelectionBenefitScore.pat,interpret,mkPattern,SelectionMissionReading.priorQ]
  rw [Option.bind_some]
  exact form

private theorem prior : (m.feasible 1).val = 2/3 := by
  change (input.fed.feasible "b").val = _
  rw [fed]
  exact SelectionFeasibility.noSave

private theorem priceOne {n : ℕ} {B : Type} (m : SelectionCascadeTrial.Menu n B)
    (first : Fin (N m)) (only : ∀ j, j = first) (point : target m first = 1)
    (label : SelectionLumped.label m first = some (3/5,.focused,false,1))
    (prior : (m.feasible 1).val = 2/3) (hc : m.C = preference) :
    price m m.feasible 1 < best (cost m m.feasible) (SelectionSkim.stopAt m) := by
  have curve (p : SelectionSkim.Chances) : best (cost m p) (SelectionSkim.stopAt m) =
      min stop (SelectionLumped.value (SelectionFeasibility.score preference (p 1).val (3/5) .focused false 1)) := by
    rw [Example.one m p first 1 only point,label,SelectionSkim.stopInitial m hc,hc]
    rfl
  have yes : (SelectionSkim.step m.feasible 1 .yes 1).val = 18/19 := by
    simp [SelectionSkim.step,SelectionSkim.move,prior,SelectionSkim.readings.2.1]
  have hi : best (cost m (SelectionSkim.step m.feasible 1 .yes)) (SelectionSkim.stopAt m) ≤ stop - 1/4 := by
    rw [curve,yes,SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    apply min_le_of_right_le
    simp only [SelectionLumped.value,Option.bind_some,Except.toOption,Option.getD_some]
    have a := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 18/19) (by norm_num)
    have b := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 10/19) (by norm_num)
    norm_num
    linarith
  have lo : stop - 19/120 < blockedValue := by
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4)
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/5)
    rw [show (3:ℝ)/4 = (2/3)⁻¹ / 2 by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_inv] at a
    rw [show (6:ℝ)/5 = 2^2 / (10/3) by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow] at b
    unfold blockedValue
    norm_num at a b ⊢
    linarith
  rw [price,curve m.feasible,prior,SelectionSkim.readings.1,
    SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
  simp only [SelectionLumped.value,Option.bind_some,Except.toOption,Option.getD_some]
  rw [Nat.cast_one,one_mul]
  change _ < min stop blockedValue
  rw [min_eq_right blockedWin.le]
  have low : best (cost m (SelectionSkim.step m.feasible 1 .no)) (SelectionSkim.stopAt m) ≤ stop :=
    (SelectionSkim.stopInitial m hc) ▸ SelectionSkim.bestLe _ none (SelectionSkim.stopAt m)
  linarith

private theorem priced : price m m.feasible 1 < best (cost m m.feasible) (SelectionSkim.stopAt m) :=
  priceOne m first only point label prior rfl

private theorem picked : selected (run input.fed) = some 1 := by
  have budget : work m (code rows) ≤ input.fed.budget := by
    rw [SelectionRunRecord.Example.workEq,work,show (pairs m).length = 1 by simpa using congrArg List.length pair]
    decide +kernel
  have scores (j : Fin (N m)) : SelectionCascadeTrial.score (expand m) j = some (.ok blockedValue) := by
    rw [only j,SelectionLumped.scoredBy,label,SelectionLumped.chanceAt,show ((pairs m).get first).2 = 1 from point,prior]
    change SelectionFeasibility.score preference (2/3) (3/5) .focused false 1 = _
    rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    simp [blockedValue]
  have result := SelectionRunRecord.FeasibilityExample.outcome _ _ disposed (by decide +kernel)
    rfl budget (List.cons_ne_nil _ _) (by rw [size]; decide) (fun _ => blockedValue) scores
  rcases result with ⟨low,_⟩ | ⟨j,_,_,_,eq⟩ | ⟨j,k,ne,_⟩
  · exact (blockedWin.not_ge (low first)).elim
  · rw [eq,only j]; exact congrArg some point
  · exact (ne ((only j).trans (only k).symm)).elim

private theorem admittedB : account input = some rows := by
  have good : SelectionCascadeTrial.Admitted (expand m) := by
    intro j
    rw [only j,SelectionLumped.scoredBy,label]
    exact ⟨_,SelectionFeasibility.admissible _ _ _ _ _⟩
  have ok := selectedAdmitted _ input.fed.draw.isNone _ picked
  simp only [account,disposed,if_pos (And.intro ok good),WholeClick.decide,picked,WholeClick.lookup,disposed]
  simp only [Except.toOption,Option.bind_some,show atTarget (intake rows) 1 = some namedB from rfl,
    show namedB.id = "b" from rfl,show input.saved "b" = some savedB from namedClick.2.2.1,
    dif_neg (show namedB.kind ≠ .set [] by decide),show namedB.pin = some pin from rfl,
    show (input.text "b").source = pin from rfl,show (input.text "b").contentHash = pin.sha256 from rfl,
    show input.conditions "b" = none from rfl,ne_eq,not_true_eq_false,or_self,if_false]
  have id := (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
  simp only [WholeClick.workingId,LifecycleClick.resumeOn,LifecycleClick.refresh,show savedB.mission.entry.id = "b" from id,
    not_true_eq_false,if_false]

private theorem offered : available input rows = {1} := by
  have can : WholeClick.canRead (WholeClick.readBase input namedB (by decide)) (SelectionSkim.key namedB pin) := by
    change WholeClick.canRead (input.saved "b" |>.getD _) _
    rw [show input.saved "b" = some savedB from namedClick.2.2.1]
    have empty := WholeClickNaming.Example.savedTrail
    simp [WholeClick.canRead,WholeClick.consumed,empty]
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    rw [only j,point]
    simp
  · intro h
    rw [Finset.mem_singleton.mp h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨first,Finset.mem_univ _,point⟩,?_⟩,?_⟩,?_⟩
    · exact ⟨namedB,pin,rfl,rfl,by simp⟩
    · exact ⟨namedB,pin,by decide,rfl,rfl,can⟩
    · exact ⟨namedB,pin,rfl,rfl,rfl,rfl,rfl⟩

private def offerB := offer input rows (pool input rows (initial input)) 1 namedB pin (by decide)
private def note := (offerB.take reader).1.note
private def state := {input with saved := (offerB.take reader).2}

private theorem askedOne (i : WholeClick.ClickInput) (a : Account) (row : Row String)
    (p : LiveField.SourcePin) (h : row.kind ≠ .set []) (read : Reader Unit)
    (ok : account i = some a) (avail : available i a = {1}) (hit : atTarget (intake a) 1 = some row)
    (id : row.id = "b") (has : row.pin = some p)
    (gain : price (menu i.fed a) (menu i.fed a).feasible 1 <
      best (cost (menu i.fed a) (menu i.fed a).feasible) (SelectionSkim.stopAt (menu i.fed a))) :
    let o := offer i a (pool i a (initial i)) 1 row p h
    let z := {i with saved := (o.take read).2}
    skim i read = ⟨z,[(o.take read).1],[]⟩ := by
  intro o z
  have ids : initial i = {"b"} := by
    rw [initial,ok]
    simp [names,avail,hit,id]
  have poolB : pool i a (initial i) = {1} := by
    rw [ids]
    simp [pool,avail,hit,id]
  have pick : (next i (initial i)).1 = some o := by
    apply singleton _ _ _ ok 1 _ _ hit has
    rw [poolB]
    exact oneLeader _ _ _ _ _ (by simp) gain (by simp)
  have last : next z ∅ = (none,[]) := by
    cases e : account z <;> simp [next,e,pool,SelectionSkim.ranked,SelectionSkim.leaders,
      SelectionSkim.lowest,SelectionSkim.bids,bids]
  rw [skim,drive]
  cases step : next i (initial i) with
  | mk x y =>
    rw [step] at pick
    cases pick
    dsimp only
    rw [show (initial i).erase o.id = ∅ by rw [ids,show o.id = "b" from id]; simp]
    have done : drive read z ∅ = ⟨z,[],[]⟩ := by rw [drive,last]
    unfold z at done ⊢
    rw [done]

private theorem asked : skim input reader = ⟨state,[(offerB.take reader).1],[]⟩ :=
  askedOne input rows namedB pin (by decide) reader admittedB offered rfl rfl rfl priced

private theorem noteSaved :
    state.saved "b" = some (LifecycleClick.appendPassive savedB (.skim note)) ∧
    note.refusal = none ∧ note.reply.answer = .cannotTell := by
  have st := written input rows disposed 1 namedB pin rfl rfl ⟨rfl,rfl,rfl⟩ (by decide)
    (reader (request input namedB pin (by decide)))
  have base : WholeClick.readBase input namedB (by decide) = savedB := by
    unfold WholeClick.readBase
    rw [show input.saved namedB.id = some savedB from namedClick.2.2.1]
    rfl
  have clear : note.raised = none := by
    simp [note,offerB,offer,WholeClick.skimNote,WholeClick.skimChecked,reader,WholeClick.advanceRow]
  refine ⟨?_,?_,?_⟩
  · rw [base] at st
    change state.saved "b" = some (WholeClick.saveReading savedB note) at st
    rw [WholeClick.saveReading,clear] at st
    exact st
  · have empty := WholeClickNaming.Example.savedTrail
    have can : WholeClick.canRead savedB (SelectionSkim.key namedB pin) := by
      simp [WholeClick.canRead,WholeClick.consumed,empty]
    simp [note,offerB,offer,WholeClick.skimNote,WholeClick.skimChecked,WholeClick.skimRefusal,base,
      reader,WholeClick.SkimExample.reply,show input.view namedB.id = WholeClickNaming.Example.view from rfl,
      WholeClickNaming.Example.view,WholeClickUnnamed.Example.name,SelectionSkim.key,SelectionMissionField.Example.pin]
    rw [if_neg (by decide : ¬ "The benefit is a reproducible check".utf8ByteSize < 4)]
    exact if_pos can
  · unfold note offerB offer WholeClick.skimNote WholeClick.skimChecked
    dsimp only
    split_ifs <;> rfl

private theorem still : state.fed = input.fed := by
  have same (id : String) (h : id ≠ "b") : state.saved id = input.saved id :=
    WholeClick.otherSkim input 1 _ id (by
      intro r hr
      rw [WholeClick.lookup,disposed] at hr
      change some namedB = some r at hr
      cases hr; exact h)
  have beforeB : input.saved "b" = some savedB := namedClick.2.2.1
  have q : ∀ id, (state.saved id).any LifecycleClick.delivered = (input.saved id).any LifecycleClick.delivered ∧
      (state.saved id).any WholeClickDelivered.pending = (input.saved id).any WholeClickDelivered.pending ∧
      SelectionFeasibility.fromSave (state.saved id) = SelectionFeasibility.fromSave (input.saved id) := by
    intro id
    by_cases h : id = "b"
    · subst id
      rw [noteSaved.1,beforeB]
      refine ⟨rfl,?_,?_⟩
      · have passive : LifecycleClick.Passive (.skim note : EntryOn Unit) := .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
        simp only [Option.any_some,WholeClickDelivered.pending,LifecycleClick.passiveJudgments savedB _ passive]
      · simp only [SelectionFeasibility.fromSave,Option.elim_some,SelectionFeasibility.skimReadings,
          LifecycleClick.SkimNote.observed,noteSaved.2.1,noteSaved.2.2,SelectionSkim.observe,
          Option.isNone_none,if_true,List.append_nil]
    · rw [same _ h]; exact ⟨rfl,rfl,rfl⟩
  unfold WholeClick.ClickInputOn.fed WholeClickDelivered.feedOn
  have r : state.raw = input.raw := rfl
  rw [r]
  have mark : WholeClickDelivered.markOn state.saved = WholeClickDelivered.markOn input.saved := by
    funext x
    simp only [WholeClickDelivered.markOn,(q x.id).1]
  rw [mark,show (fun id => SelectionFeasibility.fromSave (state.saved id)) =
    (fun id => SelectionFeasibility.fromSave (input.saved id)) from funext fun id => (q id).2.2]
  simp only [(show ∀ id, (state.saved id).any WholeClickDelivered.pending =
    (input.saved id).any WholeClickDelivered.pending from fun id => (q id).2.1)]
  rfl

private theorem finalChoice : WholeClickNaming.naming state answer = none := by
  have fixed : WholeClickNaming.ready state = state := by
    have h := (afterSkim WholeClickNaming.Example.next reader).1
    rw [asked] at h
    exact h
  have notAll : ¬ ∀ x ∈ state.raw.roster, x.kind ≠ .none := by
    intro h
    let e := SelectionMissionField.Example.e
    have savedE : WholeClickNaming.Example.next.saved e.id = none := by
      change Function.update WholeClickNaming.Example.before.saved "b" (some savedB) "e" = _
      simp [WholeClickNaming.Example.absent "e" (by decide)]
    apply h e _ rfl
    change e ∈ WholeClickUnnamed.Example.mixed.roster.map (fun r =>
      WholeClickNaming.readRow r (WholeClickNaming.Example.next.saved r.id))
    exact List.mem_map.mpr ⟨e,by simp [e,WholeClickUnnamed.Example.mixed,WholeClick.Example.raw],
      by rw [savedE]; rfl⟩
  have d := WholeClickNaming.Example.disposed
  rw [WholeClickNaming.dispose,WholeClickNaming.Example.secondField] at d
  have find : WholeClickUnnamed.lookup field 1 = some namedB := by
    rw [WholeClickUnnamed.lookup,d]; rfl
  have id := (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
  let start := LifecycleStart.fromRow namedB (state.text "b") (by decide)
  let s := LifecycleClick.resume start (some (LifecycleClick.appendPassive savedB (.skim note)))
  rw [WholeClickNaming.naming,WholeClickNaming.decide,fixed,
    WholeClickUnnamed.Example.step state field 1 namedB start s notAll (still.trans fed)
      WholeClickNaming.Example.picked find (by decide) rfl rfl rfl (by
        rw [show namedB.id = "b" from rfl,noteSaved.1]
        change WholeClick.clearChances s = s
        exact WholeClick.clearChancesClean _ (by
          change savedB.current.bind (·.chances) = none
          simp [WholeClickNaming.Example.savedBClean]))
      (show savedB.mission.entry.id = "b" from id)]
  rfl

private theorem kept (n : ℕ) (s : SavedOn Unit) (v : LifecycleClick.View) (ps : WholeClick.Supply Unit) :
    (WholeClick.drive reply n s v ps).last.mission.entry = s.mission.entry := by
  induction n generalizing s v ps with
  | zero => rfl
  | succ n ih =>
    rw [WholeClick.driveStepDefault]
    split <;> try rfl
    rename_i a p b _
    dsimp only
    rw [ih]
    cases a <;> rfl

private theorem chosenState :
    let start := LifecycleStart.fromRow namedB (state.text "b") (by decide)
    let s := LifecycleClick.resume start (some (LifecycleClick.appendPassive savedB (.skim note)))
    let v := state.view "b"
    let ps := state.patterns "b"
    WholeClick.decide state = .work (run state.fed) 1 namedB start s v (WholeClick.plan s v ps) ps := by
  let start := LifecycleStart.fromRow namedB (state.text "b") (by decide)
  let s := LifecycleClick.resume start (some (LifecycleClick.appendPassive savedB (.skim note)))
  let v := state.view "b"
  let ps := state.patterns "b"
  change WholeClick.decide state = .work (run state.fed) 1 namedB start s v (WholeClick.plan s v ps) ps
  unfold WholeClick.decide
  dsimp only
  rw [still,picked]
  dsimp only
  rw [WholeClick.lookup,still,disposed]
  simp only [Except.toOption,Option.bind_some,show atTarget (intake rows) 1 = some namedB from rfl]
  simp only [show namedB.id = "b" from rfl, noteSaved.1,
    dif_neg (show namedB.kind ≠ .set [] by decide), show namedB.pin = some pin from rfl,
    show (state.text "b").source = pin from rfl,show (state.text "b").contentHash = pin.sha256 from rfl,
    show state.conditions "b" = none from rfl,ne_eq,not_true_eq_false,or_self,if_false]
  have id := (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
  simp only [WholeClick.working,WholeClick.clearChances,WholeClickNaming.Example.savedBClean,Option.map_none,show state.costs.seen = ∅ from rfl,
    show state.preferences.lower.history.isEmpty = true from rfl,true_and,if_true,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.appendPassive,
    show savedB.mission.entry.id = "b" from id,not_true_eq_false,if_false]
  simp only [s,LifecycleClick.resumeOn,LifecycleClick.refresh,
    LifecycleClick.appendPassive,WholeClickNaming.Example.savedBClean,WholeClick.openingPlanOff]
  rfl

private theorem stored : ∃ s, store' input reader reply "b" = some s ∧
    s.mission.entry.link = some (.inl answer.benefit) ∧ EntryOn.skim note ∈ s.trail := by
  let start := LifecycleStart.fromRow namedB (state.text "b") (by decide)
  let s := LifecycleClick.resume start (some (LifecycleClick.appendPassive savedB (.skim note)))
  let v := state.view "b"
  let ps := state.patterns "b"
  let trace := WholeClick.drive reply WholeClick.plannedLength s v ps
  have chosen : WholeClick.decide state = .work (run state.fed) 1 namedB start s v (WholeClick.plan s v ps) ps :=
    chosenState
  have link : trace.last.mission.entry.link = some (.inl answer.benefit) := by
    rw [show trace.last.mission.entry = s.mission.entry from kept _ _ _ _]
    exact namedClick.2.2.2
  have seen : EntryOn.skim note ∈ s.trail := by
    change EntryOn.skim note ∈ savedB.trail ++ [.skim note]
    simp
  have saved : ∃ z, (if trace.moves.isEmpty then state.saved else Function.update state.saved "b" (some (WholeClick.persisted trace.last))) "b" = some z ∧
      z.mission.entry.link = some (.inl answer.benefit) ∧ EntryOn.skim note ∈ z.trail := by
    split
    · exact ⟨_,noteSaved.1,namedClick.2.2.2,seen⟩
    · exact ⟨_,Function.update_self _ _ _,link,(WholeClick.drivePrefix reply _ s v ps).subset seen⟩
  have final : trace.saved.mission.entry.link = some (.inl answer.benefit) ∧ EntryOn.skim note ∈ trace.saved.trail := by
    refine ⟨?_,(WholeClick.savedPrefix reply _ s v ps).subset seen⟩
    unfold WholeClick.TraceOn.saved
    split <;> exact link
  rw [store',click,preflightOff,asked]
  simp only [handoff,List.isEmpty_nil,if_true,WholeClick.click,chosen,WholeClick.complete,WholeClick.activeTablesOff,WholeClick.storeAt,
    show state.fuel = none from rfl,show state.frame = none from rfl,show state.costs = LifecycleCostLearning.initial from rfl,
    show state.preferences = LifecyclePreferenceTable.initial from rfl]
  rw [List.take_of_length_le (WholeClick.bounded reply _ s v ps).1,
    WholeClick.savedLast reply WholeClick.plannedLength s v state.saved namedB.id ps]
  simp only [WholeClick.closeStore,if_pos (WholeClick.bounded reply _ s v ps).1,show namedB.id = "b" from rfl]
  have changeIssue (t : WholeClick.TraceOn Unit) :
      ({t with listIssue := WholeClick.startIssue state "b"} : WholeClick.TraceOn Unit).saved = t.saved := by
    unfold WholeClick.TraceOn.saved
    dsimp only
    split <;> rfl
  change ∃ z, (match trace.ending with
    | .returned _ | .reviewerInstructions _ | .lengthReached _ => Function.update
        (if trace.moves.isEmpty then state.saved else Function.update state.saved "b" (some (WholeClick.persisted trace.last)))
        "b" (some (WholeClick.persisted ({trace with listIssue := WholeClick.startIssue state "b"} : WholeClick.TraceOn Unit).saved))
    | _ => if trace.moves.isEmpty then state.saved else Function.update state.saved "b" (some (WholeClick.persisted trace.last))) "b" =
    some z ∧ z.mission.entry.link = some (.inl answer.benefit) ∧ EntryOn.skim note ∈ z.trail
  rw [changeIssue]
  cases trace.ending <;> first
    | exact ⟨_,Function.update_self _ _ _,final⟩
    | exact saved

/-- B's saved name reaches the ordinary click. The reader cannot tell, so
the note changes no score. The supplied work reply is silence. -/
theorem namedWork :
    (dispatch WholeClickNaming.Example.next reader answer reply).1.ids = ["b"] ∧
    ∃ r runRecord act trace, (dispatch WholeClickNaming.Example.next reader answer reply).2 = .inr r ∧
      r.work = .work runRecord "b" act trace ∧
      trace.last.mission.entry.link = some (.inl answer.benefit) ∧
      ∃ s, WholeClick.storeAt r.search.last.saved r.work WholeClick.plannedLength "b" = some s ∧
        s.mission.entry.link = some (.inl answer.benefit) ∧ EntryOn.skim note ∈ s.trail := by
  have hand : handoff (skim input reader) = state := by rw [asked]; rfl
  simp only [dispatch,preflightOff,show WholeClickNaming.ready WholeClickNaming.Example.next = input from rfl,
    hand,finalChoice]
  let start := LifecycleStart.fromRow namedB (state.text "b") (by decide)
  let s := LifecycleClick.resume start (some (LifecycleClick.appendPassive savedB (.skim note)))
  let v := state.view "b"
  let ps := state.patterns "b"
  let trace := WholeClick.drive reply WholeClick.plannedLength s v ps
  refine ⟨by rw [asked]; rfl,click input reader reply,run input.fed,WholeClick.plan s v ps,
    {trace with listIssue := WholeClick.startIssue state "b"},rfl,?_,?_,stored⟩
  · simp only [click,preflightOff,hand,WholeClick.click,chosenState,WholeClick.complete,WholeClick.activeTablesOff,
      show state.fuel = none from rfl,show state.frame = none from rfl,
      show state.costs = LifecycleCostLearning.initial from rfl,
      show state.preferences = LifecyclePreferenceTable.initial from rfl,still]
    rfl
  · change trace.last.mission.entry.link = _
    rw [show trace.last.mission.entry = s.mission.entry from kept _ _ _ _]
    exact namedClick.2.2.2


open WholeClickNaming.Example (before beforeFixed beforeField view)
open WholeClickUnnamed.Example (xb)
open WholeClickNaming (Turn Proposal)

private theorem quiet (i : WholeClick.ClickInput) (ledger : Account)
    (h : dispose i.fed = .ok ledger) (no : ∀ t, atTarget (intake ledger) t = none) :
    skim i reader = ⟨i,[],[]⟩ := by
  have emptyInitial : initial i = ∅ := by
    unfold initial
    cases e : account i with
    | none => rfl
    | some a =>
      have d : dispose i.fed = .ok a := by
        unfold account at e
        cases d : dispose i.fed <;> rw [d] at e
        · contradiction
        · rename_i rows
          dsimp only at e
          by_cases valid : admitted (run i.fed) i.fed.draw.isNone ∧
              SelectionCascadeTrial.Admitted (expand (menu i.fed rows))
          · rw [if_pos valid] at e
            cases hd : WholeClick.decide i <;> simp [hd] at e <;> rw [e]
          · rw [if_neg valid] at e
            contradiction
      have same := Except.ok.inj (d.symm.trans h)
      subst a
      simp [names,available,no]
  have done : next i (initial i) = (none,[]) := by
    cases e : account i with
    | none => simp [next,e]
    | some a => exact noQuestion i a e (by simp [pool,emptyInitial])
  rw [skim,drive,done]

private theorem quietSkim (i : WholeClick.ClickInput)
    (h : i.fed = WholeClickUnnamed.Example.after) : skim i reader = ⟨i,[],[]⟩ := by
  apply quiet i WholeClickDelivered.Example.emptyAccount (by rw [h]; exact WholeClickDelivered.Example.disposed)
  intro t
  simp [SelectionMissionField.atTarget,SelectionMissionField.candidates,intake,
    WholeClickDelivered.Example.emptyAccount]

private theorem takesName (name : Proposal) :
    let r := dispatch before reader name reply
    r.1.history = [] ∧ r.2 = .inl ⟨"b",xb,LifecycleClick.resume xb none,view,before.saved,name,
      WholeClickNaming.asked xb (LifecycleClick.resume xb none) view name⟩ := by
  have quiet := quietSkim before beforeField
  simp only [dispatch,preflightOff,beforeFixed,quiet,handoff,List.isEmpty_nil,if_true,
    WholeClickNaming.naming,WholeClickNaming.Example.first,show SelectionMissionField.Example.b.kind = .none from rfl]
  exact ⟨trivial,rfl⟩

theorem namingClick :
    let result := dispatch before reader answer reply
    checkpoint result WholeClick.plannedLength = WholeClickNaming.Example.next.saved ∧
    (checkpoint result WholeClick.plannedLength "b").map (·.trail) =
      some [.naming (.judged answer true)] := by
  have h := namedClick.1
  rw [WholeClickNaming.naming,WholeClickNaming.Example.first] at h
  simp only [show SelectionMissionField.Example.b.kind = .none from rfl,if_true,Option.map_some] at h
  have store := Option.some.inj h
  have eq : checkpoint (dispatch before reader answer reply) WholeClick.plannedLength =
      WholeClickNaming.Example.next.saved := by
    rw [checkpoint,(takesName _).2]
    exact store
  refine ⟨eq,?_⟩
  rw [eq,namedClick.2.2.1]
  change some savedB.trail = _
  congr 1
  exact WholeClickNaming.Example.savedTrail

def noneStated : Proposal := .noneStated xb.text "author" "no benefit in this text"
def returned := dispatch before reader noneStated reply
def afterReturn := checkpoint returned WholeClick.plannedLength
def operatorStore := WholeClickNaming.answerPurpose afterReturn SelectionMissionField.Example.b 1 answer.benefit "operator receipt"
def answered := {before with saved := operatorStore}

theorem purposeReturn :
    (dispatchRecord before reader noneStated reply).awaitingPurpose = 1 ∧
    (afterReturn "b").map (·.trail) = some [.naming (.noneStated xb.text "author" "no benefit in this text"),
      .returned WholeClickNaming.purpose false] ∧
    (operatorStore "b").map (·.mission.entry.link) = some (some (.inl answer.benefit)) ∧
    (WholeClickNaming.ready answered).fed = field ∧
    (operatorStore "b").map (·.mission.entry.id) = some "b" := by
  have result := (takesName noneStated).2
  have saved : afterReturn = Function.update before.saved "b" (some
      (LifecycleClick.appendReturn (WholeClickNaming.replay (LifecycleClick.resume xb none)
        (.noneStated xb.text "author" "no benefit in this text")) WholeClickNaming.purpose false)) := by
    unfold afterReturn checkpoint returned
    rw [result]
    rfl
  let z := LifecycleClick.appendReturn (WholeClickNaming.replay (LifecycleClick.resume xb none)
    (.noneStated xb.text "author" "no benefit in this text")) WholeClickNaming.purpose false
  let s := WholeClickNaming.supplyName z 1 answer.benefit "operator receipt"
  have named : operatorStore = (WholeClickNaming.Example.withB s).saved := by
    unfold operatorStore
    have atB : afterReturn SelectionMissionField.Example.b.id = some z := by
      rw [saved,show SelectionMissionField.Example.b.id = "b" from rfl,Function.update_self]
    have ok : WholeClickNaming.canName SelectionMissionField.Example.b z 1 answer.benefit "operator receipt" :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [WholeClickNaming.answerPurpose,atB,if_pos ok]
    rw [saved,show SelectionMissionField.Example.b.id = "b" from rfl,Function.update_idem]
    rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · change WholeClickNaming.awaiting {before with saved := afterReturn} = 1
    rw [saved]
    let b := SelectionMissionField.Example.b
    have openB : LifecycleClick.delivered z = false := by
      unfold z LifecycleClick.appendReturn WholeClickNaming.replay WholeClickNaming.unname
      exact LifecycleClick.freshOpen xb ()
    have keepB : WholeClickNaming.waiting b z = true := rfl
    change ([SelectionMissionField.Example.e,SelectionMissionField.Example.a,b].filter
      fun r => r.mission.inScope && !r.mission.delivered &&
        (Function.update before.saved "b" (some z) r.id).any fun s =>
          !LifecycleClick.delivered s && WholeClickNaming.waiting r s).length = 1
    have noA (s : LifecycleClick.Saved) : WholeClickNaming.waiting SelectionMissionField.Example.a s = false := rfl
    simp [show SelectionMissionField.Example.a.id = "a" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,
      show SelectionMissionField.Example.e.mission.delivered = true from rfl,noA]
    rw [List.filter_cons]
    simp [show b.id = "b" from rfl,openB,keepB,show b.mission.inScope = true from rfl,
      show b.mission.delivered = false from rfl]
  · rw [saved,Function.update_self]; rfl
  · rw [named]; simp [WholeClickNaming.Example.withB,s,WholeClickNaming.supplyName]
  · unfold answered
    rw [named]
    apply WholeClickNaming.Example.fieldAfter s rfl
    have openB : LifecycleClick.delivered s = false := by
      simp [s,z,WholeClickNaming.supplyName,LifecycleClick.delivered,LifecycleClick.appendPassive,
        LifecycleClick.restore,LifecycleClick.appendReturn,WholeClickNaming.replay,WholeClickNaming.unname,
        LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleStart.start,LifecycleStart.row,LifecycleClick.resetRow,LifecycleClick.putsBack,
        LifecycleHoleContext.Filled,WholeClickNaming.purpose,LifecycleClick.purpose,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff,LifecycleHoleContext.contextOf]
    exact ⟨rfl,rfl,openB⟩
  · rw [named]
    simp only [WholeClickNaming.Example.withB,Function.update_self,Option.map_some]
    rfl

/-- Use the return on B with A still open, as at the start of the
mixed fixture. A can work. B is awaiting an analysis of its expected benefit. -/
def withOpenA : WholeClick.ClickInput :=
  {WholeClickUnnamed.Example.i1 with saved := fun id => if id = "b" then afterReturn id else none}

theorem anotherMission :
    let j := WholeClickNaming.ready withOpenA
    let a := SelectionMissionField.Example.a
    let b := SelectionMissionField.Example.b
    let pending := WholeClickNaming.readRow b (afterReturn "b")
    SelectionMissionField.reason j.raw.stated j.raw.roster pending = .candidate ∧
    SelectionMissionField.reason j.raw.stated j.raw.roster a = .candidate ∧
    WholeClickNaming.awaiting withOpenA = 1 := by
  have result := (takesName noneStated).2
  have saved : afterReturn "b" = some
      (LifecycleClick.appendReturn (WholeClickNaming.replay (LifecycleClick.resume xb none)
        (.noneStated xb.text "author" "no benefit in this text")) WholeClickNaming.purpose false) := by
    unfold afterReturn checkpoint returned
    rw [result]
    rfl
  dsimp only
  rw [saved]
  refine ⟨rfl,rfl,?_⟩
  let z := LifecycleClick.appendReturn (WholeClickNaming.replay (LifecycleClick.resume xb none)
    (.noneStated xb.text "author" "no benefit in this text")) WholeClickNaming.purpose false
  have h : LifecycleClick.delivered z = false := by
    unfold z LifecycleClick.appendReturn WholeClickNaming.replay WholeClickNaming.unname
    exact LifecycleClick.freshOpen xb ()
  let b := SelectionMissionField.Example.b
  have wait : WholeClickNaming.waiting b z = true := rfl
  change ([SelectionMissionField.Example.e,SelectionMissionField.Example.a,b].filter
    fun r => r.mission.inScope && !r.mission.delivered &&
      (if r.id = "b" then afterReturn r.id else none).any fun s =>
        !LifecycleClick.delivered s && WholeClickNaming.waiting r s).length = 1
  simp [show SelectionMissionField.Example.e.id = "e" from rfl,show SelectionMissionField.Example.a.id = "a" from rfl]
  rw [List.filter_cons]
  simp [show b.id = "b" from rfl,show afterReturn "b" = some z from saved,
    show b.mission.inScope = true from rfl,show b.mission.delivered = false from rfl,h,wait]

theorem carryNamedTrail :
    ((carryTo before (dispatch before reader answer reply) none).saved "b").map (·.trail) =
      some [.naming (.judged answer true)] := by
  change ((machineAt before (dispatch before reader answer reply) WholeClick.plannedLength).1
    "b").map (·.trail) = _
  rw [checkpointStore]
  exact namingClick.2

theorem carryPurposeTrail :
    ((carryTo before returned none).saved "b").map (·.trail) =
      some [.naming (.noneStated xb.text "author" "no benefit in this text"),
        .returned WholeClickNaming.purpose false] := by
  change ((machineAt before returned WholeClick.plannedLength).1 "b").map (·.trail) = _
  rw [checkpointStore]
  exact purposeReturn.2.1

private def earlierCosts :=
  LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"earlier step",.fitRow,.whole .low⟩

private def earlierBook := LifecyclePreferenceTable.closeClick LifecyclePreferenceTable.initial none none

private def withHistory : WholeClick.ClickInput :=
  {before with costs := earlierCosts, preferences := earlierBook}

private theorem takesNameWithHistory (proposal : Proposal) :
    ∃ t, (dispatch withHistory reader proposal reply).2 = .inl t := by
  have fixed : WholeClickNaming.ready withHistory = withHistory :=
    congrArg (fun i : WholeClick.ClickInput =>
      {i with costs := earlierCosts, preferences := earlierBook}) beforeFixed
  have quiet := quietSkim withHistory beforeField
  have first := WholeClickNaming.Example.firstWith earlierCosts
  let start := WholeClick.working withHistory (LifecycleClick.resume xb none)
  change WholeClickNaming.decide withHistory =
    .work (WholeClickUnnamed.run WholeClickUnnamed.Example.after) 1 SelectionMissionField.Example.b
      xb start view (WholeClick.plan start view (withHistory.patterns "b") withHistory.fuel)
      (withHistory.patterns "b") at first
  simp only [dispatch,preflightOff,fixed,quiet,handoff,List.isEmpty_nil,if_true,
    WholeClickNaming.naming,first,show SelectionMissionField.Example.b.kind = .none from rfl]
  exact ⟨_,rfl⟩

/-- An accepted naming and a purpose return carry both prior tables. -/
theorem namingCarriesHistory :
    earlierCosts ≠ LifecycleCostLearning.initial ∧
    earlierBook ≠ LifecyclePreferenceTable.initial ∧
    ∀ proposal ∈ [(.propose answer : Proposal), noneStated],
      let result := dispatch withHistory reader proposal reply
      let next := carryTo withHistory result none (some "next click")
      (∀ k, (machineAt withHistory result k).2 = (earlierCosts, earlierBook)) ∧
      next.costs = earlierCosts ∧ next.preferences = earlierBook ∧
      next.saved = checkpoint result WholeClick.plannedLength ∧
      next.fed.C = withHistory.fed.C := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have seen := congrArg LifecycleCostLearning.Table.seen h
    simp [earlierCosts,LifecycleCostLearning.update,LifecycleCostLearning.initial] at seen
  · intro h
    have count := congrArg LifecyclePreferenceTable.Book.unclassified h
    change 1 = 0 at count
    cases count
  · intro proposal _
    let result := dispatch withHistory reader proposal reply
    obtain ⟨t, h⟩ := takesNameWithHistory proposal
    have pair : result = (result.1,.inl t) := Prod.ext rfl h
    change (∀ k, (machineAt withHistory result k).2 = (earlierCosts, earlierBook)) ∧
      (carryTo withHistory result none (some "next click")).costs = earlierCosts ∧
      (carryTo withHistory result none (some "next click")).preferences = earlierBook ∧
      (carryTo withHistory result none (some "next click")).saved = checkpoint result WholeClick.plannedLength ∧
      (carryTo withHistory result none (some "next click")).fed.C = withHistory.fed.C
    rw [pair]
    exact ⟨fun _ => rfl,rfl,rfl,rfl,rfl⟩

theorem workCarriesMachine :
    let i := WholeClickNaming.Example.next
    let result := dispatch i reader answer reply
    let next := carryTo i result none (some "next click")
    ∃ r runRecord act trace, result.2 = .inr r ∧ r.work = .work runRecord "b" act trace ∧
      (∀ k, machineAt i result k = WholeClick.machineAt r.search.last r.work k) ∧
      (next.saved, next.costs, next.preferences) =
        WholeClick.machineAt r.search.last r.work WholeClick.plannedLength := by
  obtain ⟨r,runRecord,act,trace,h,work,_⟩ := namedWork.2
  have sameMachine (k : ℕ) :
      machineAt WholeClickNaming.Example.next (dispatch WholeClickNaming.Example.next reader answer reply) k =
        WholeClick.machineAt r.search.last r.work k := by
    rw [machineAt,h]
  exact ⟨r,runRecord,act,trace,h,work,sameMachine,sameMachine WholeClick.plannedLength⟩

theorem operatorWork :
    ∃ runRecord act trace, WholeClick.click (WholeClickNaming.ready answered) reply =
      .work runRecord "b" act trace := by
  let i := WholeClickNaming.ready answered
  have fld : i.fed = input.fed := purposeReturn.2.2.2.1.trans fed.symm
  have pickedB : selected (run i.fed) = some 1 := by rw [fld]; exact picked
  have found : WholeClick.lookup i 1 = some namedB := by
    rw [WholeClick.lookup,fld,disposed]
    rfl
  apply (worksOn i reply "b").mpr
  refine ⟨1,namedB,pin,pickedB,found,rfl,rfl,rfl,rfl,by decide,?_⟩
  have named := purposeReturn.2.2.2.2
  cases h : operatorStore "b" with
  | none => rw [h] at named; contradiction
  | some s =>
    have actual : i.saved "b" = some s := h
    rw [actual,show i.conditions "b" = none from rfl]
    rw [h] at named
    exact Option.some.inj named

def rejected := {answer with benefit := "other", verdict := .notStated}
def refusedClick := dispatch before reader rejected reply

/-- Re-selection is a premise here. Start with the return from the
actual click. A rejected proposal and its repetition do not take away
the question. Two findings of no stated benefit still count one row. -/
private def askedOnce := LifecycleClick.appendReturn
  (WholeClickNaming.replay (LifecycleClick.resume xb none)
    (.noneStated xb.text "author" "no benefit in this text")) WholeClickNaming.purpose false

private def secondTurn (a : Option WholeClickNaming.NamingAnswer) : Turn :=
  ⟨"b",xb,askedOnce,view,afterReturn,noneStated,a⟩

private def answeredTwice := secondTurn (some (.noneStated xb.text "author" "no benefit in this text"))
private def laterRefusal := {secondTurn (some (.judged rejected false)) with proposal := .propose rejected}
private def repeatedTurn : Turn :=
  {laterRefusal with before := laterRefusal.closed, base := laterRefusal.store, answer := none}

theorem stillAnswerable :
    let b := SelectionMissionField.Example.b
    let s := repeatedTurn.closed
    let st := WholeClickNaming.answerPurpose repeatedTurn.store b 1 answer.benefit "receipt"
    WholeClickNaming.repeated laterRefusal.closed xb rejected = true ∧
    LifecycleClick.begun (some s) = false ∧
    (st "b").map (·.mission.entry.link) = some (some (.inl answer.benefit)) ∧
    LifecycleClick.begun (st "b") = false ∧
    ¬ WholeClickNaming.canName b (WholeClickNaming.supplyName s 1 answer.benefit "receipt")
      1 answer.benefit "receipt" ∧
    ¬ WholeClickNaming.canName WholeClickNaming.Example.otherText s 1 answer.benefit "receipt" ∧
    ¬ WholeClickNaming.canName b (WholeClickNaming.replay s (.judged answer true))
      1 answer.benefit "receipt" := by
  dsimp only
  have seen : WholeClickNaming.refusedOn laterRefusal.closed xb.text.contentHash rejected.benefit :=
    ⟨rejected,by
      change _ ∈ [EntryOn.naming (.noneStated xb.text "author" "no benefit in this text"),
        .returned WholeClickNaming.purpose false, .naming (.judged rejected false), .lengthReached 1 false false]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl,rfl⟩
  have good : WholeClickNaming.canName SelectionMissionField.Example.b repeatedTurn.closed
      1 answer.benefit "receipt" := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have saved : repeatedTurn.store SelectionMissionField.Example.b.id = some repeatedTurn.closed := by
    exact (WholeClickNaming.noGain repeatedTurn rfl).1
  have supplied := (WholeClickNaming.purposeAnswer _ _ _ _ _ _ saved good).1
  change WholeClickNaming.answerPurpose repeatedTurn.store SelectionMissionField.Example.b 1
    answer.benefit "receipt" "b" = _ at supplied
  rw [supplied]
  refine ⟨decide_eq_true seen,?_,rfl,?_,?_,?_,?_⟩
  · simp [LifecycleClick.begun,LifecycleClick.skimOnly,repeatedTurn,laterRefusal,secondTurn,
      WholeClickNaming.Turn.closed,WholeClickNaming.Turn.last,WholeClickNaming.Turn.lengthEntry,
      WholeClickNaming.unname,askedOnce,WholeClickNaming.oneNaming,LifecycleClick.appendPassive,LifecycleClick.appendReturn,
      LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
      WholeClick.remaining,WholeClickNaming.purpose]
  · simp [LifecycleClick.begun,LifecycleClick.skimOnly,WholeClickNaming.supplyName,
      LifecycleClick.restore,repeatedTurn,laterRefusal,secondTurn,WholeClickNaming.Turn.closed,
      WholeClickNaming.Turn.last,WholeClickNaming.Turn.lengthEntry,WholeClickNaming.unname,askedOnce,WholeClickNaming.oneNaming,
      LifecycleClick.appendPassive,LifecycleClick.appendReturn,LifecycleClick.resume,LifecycleClick.resumeOn,
      LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.remaining,WholeClickNaming.purpose]
  · exact WholeClickNaming.closedPurpose _ _ _ _ _ (.inl (by simp [WholeClickNaming.supplyName]))
  · apply WholeClickNaming.closedPurpose _ _ _ _ _ (.inr (.inr ?_))
    intro text atReturn
    have eq : text = xb.text := Option.some.inj atReturn.symm
    subst text
    exact .inl rfl
  · exact WholeClickNaming.closedPurpose _ _ _ _ _ (.inl (by simp [WholeClickNaming.replay,LifecycleClick.appendPassive]))

theorem twoFindings :
    let s := answeredTwice.closed
    let b := SelectionMissionField.Example.b
    WholeClickNaming.awaiting {before with saved := answeredTwice.store} = 1 ∧
    LifecycleClick.begun (some s) = false ∧
    ¬ WholeClickNaming.canName b s 1 answer.benefit "receipt" ∧
    WholeClickNaming.canName b s 3 answer.benefit "receipt" ∧
    SelectionFeasibility.readings s = [.recordedMismatch,.recordedMismatch] := by
  dsimp only
  refine ⟨?_,?_,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  · let b := SelectionMissionField.Example.b
    have openB : LifecycleClick.delivered answeredTwice.closed = false := LifecycleClick.freshOpen xb ()
    have keepB : WholeClickNaming.waiting b answeredTwice.closed = true := rfl
    change ([SelectionMissionField.Example.e,SelectionMissionField.Example.a,b].filter
      fun r => r.mission.inScope && !r.mission.delivered && (answeredTwice.store r.id).any fun s =>
        !LifecycleClick.delivered s && WholeClickNaming.waiting r s).length = 1
    have noA (s : LifecycleClick.Saved) : WholeClickNaming.waiting SelectionMissionField.Example.a s = false := rfl
    simp [show SelectionMissionField.Example.a.id = "a" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,
      show SelectionMissionField.Example.e.mission.delivered = true from rfl,noA]
    rw [List.filter_cons]
    have atB : answeredTwice.store b.id = some answeredTwice.closed := by
      exact (WholeClickNaming.replayAfter answeredTwice _ rfl).2
    simp [atB,openB,keepB,show b.mission.inScope = true from rfl,show b.mission.delivered = false from rfl]
  · simp [LifecycleClick.begun,LifecycleClick.skimOnly,answeredTwice,secondTurn,
      WholeClickNaming.Turn.closed,WholeClickNaming.Turn.last,askedOnce,WholeClickNaming.oneNaming,
      LifecycleClick.appendReturn,LifecycleClick.resume,LifecycleClick.resumeOn,
      LifecycleClick.fresh,LifecycleClick.freshFor,WholeClickNaming.purpose]
  · apply WholeClickNaming.closedPurpose _ _ _ _ _ (.inr (.inr ?_))
    intro text atReturn
    exact .inr rfl

theorem otherQuestion :
    let s := checkpoint refusedClick WholeClick.plannedLength "b"
    s.map (·.trail) = some [.naming (.judged rejected false),.lengthReached 1 false false] ∧
    s.bind (fun t => WholeClickNaming.asked xb t view rejected) = none ∧
    s.bind (fun t => WholeClickNaming.asked xb t view answer) = some (.judged answer true) := by
  have first := (takesName rejected).2
  have no : WholeClickNaming.asked xb (LifecycleClick.resume xb none) view rejected =
      some (.judged rejected false) := by
    have ok : WholeClickNaming.reviewed xb (WholeClickNaming.unname (LifecycleClick.resume xb none))
        view rejected = true := decide_eq_true WholeClickNaming.Example.positive
    have no : ¬ WholeClickNaming.accepts xb (WholeClickNaming.unname (LifecycleClick.resume xb none))
        view rejected := by simp [WholeClickNaming.accepts,rejected]
    rw [WholeClickNaming.asked, if_pos (show WholeClickNaming.available _ _ _ from by
      simp [WholeClickNaming.available,WholeClickNaming.refusedOn,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor]),decide_eq_false no,ok]
    rfl
  simp only [refusedClick,checkpoint,first,no,Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),
    Function.update_self,Option.bind_some]
  refine ⟨rfl,?_,?_⟩
  · have seen : WholeClickNaming.refusedOn
        (WholeClick.persisted (⟨"b",xb,LifecycleClick.resume xb none,view,before.saved,rejected,
          some (.judged rejected false)⟩ : Turn).closed) xb.text.contentHash rejected.benefit := by
      refine ⟨rejected,?_,rfl,rfl⟩
      change _ ∈ [EntryOn.naming (.judged rejected false),.lengthReached 1 false false]
      exact List.mem_cons_self
    simp [WholeClickNaming.asked,WholeClickNaming.available,seen]
  · have allow : WholeClickNaming.available
        (WholeClick.persisted (⟨"b",xb,LifecycleClick.resume xb none,view,before.saved,rejected,
          some (.judged rejected false)⟩ : Turn).closed) xb.text answer.benefit := by
      unfold WholeClickNaming.available WholeClickNaming.refusedOn
      change ¬ ∃ a, EntryOn.naming (.judged a false xb.text.contentHash true) ∈
        [EntryOn.naming (.judged rejected false),.lengthReached 1 false false] ∧
        a.verdict = .notStated ∧ a.benefit = answer.benefit
      simp [rejected,answer]
    rw [WholeClickNaming.asked,if_pos allow]
    have yes : WholeClickNaming.accepts xb (WholeClickNaming.unname
        (WholeClick.persisted (⟨"b",xb,LifecycleClick.resume xb none,view,before.saved,rejected,
          some (.judged rejected false)⟩ : Turn).closed)) view answer :=
      WholeClickNaming.Example.positive
    rw [decide_eq_true yes,WholeClickNaming.acceptedReview _ _ _ _ yes]
    rfl


/-- Use the same first question, then feed its own refusal back for
the repeat. An unusable finding leaves no judgment. -/
theorem reasons :
    let first := fun p : Proposal => (Turn.mk "b" xb (LifecycleClick.resume xb none) view
      before.saved p (WholeClickNaming.asked xb (LifecycleClick.resume xb none) view p))
    let bad : WholeClickNaming.Answer := {rejected with receipt := ""}
    let invalid := LifecycleClick.NamingProposal.noneStated xb.text "author" ""
    let again : Turn := ⟨"b",xb,(first rejected).closed,view,(first rejected).store,
      .propose rejected,WholeClickNaming.asked xb (first rejected).closed view rejected⟩
    (first rejected).why = some .notStated ∧ (first bad).why = some .fault ∧
    (first invalid).why = some .fault ∧ again.why = some .repeatName ∧
    (first answer).why = none ∧ (first noneStated).why = none := by
  let s := LifecycleClick.resume xb none
  let first := fun p : Proposal => (Turn.mk "b" xb s view before.saved p (WholeClickNaming.asked xb s view p))
  let bad : WholeClickNaming.Answer := {rejected with receipt := ""}
  have available (b : String) : WholeClickNaming.available s xb.text b := by
    simp [WholeClickNaming.available,WholeClickNaming.refusedOn,s,LifecycleClick.resumeOn,
      LifecycleClick.fresh,LifecycleClick.freshFor]
  have no : WholeClickNaming.asked xb s view rejected = some (.judged rejected false) := by
    have deny : ¬ WholeClickNaming.accepts xb (WholeClickNaming.unname s) view rejected :=
      by simp [WholeClickNaming.accepts,rejected]
    have checked : WholeClickNaming.reviewed xb (WholeClickNaming.unname s) view rejected = true :=
      decide_eq_true WholeClickNaming.Example.positive
    rw [WholeClickNaming.asked,if_pos (available _),decide_eq_false deny,checked]
    rfl
  have fault : WholeClickNaming.reviewed xb (WholeClickNaming.unname s) view bad = false := by
    apply decide_eq_false
    simp [WholeClickNaming.accepts,bad]
  have yes : WholeClickNaming.accepts xb (WholeClickNaming.unname s) view answer :=
    WholeClickNaming.Example.positive
  have barred : WholeClickNaming.repeated (first rejected).closed xb rejected = true := by
    apply decide_eq_true
    refine ⟨rejected,?_,rfl,rfl⟩
    unfold first
    simp only [WholeClickNaming.Turn.closed,no]
    exact List.mem_cons_self
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (first rejected).why = _
    simp only [WholeClickNaming.Turn.why,first,no,show rejected.verdict = .notStated from rfl,if_true]
  · change (first bad).why = _
    have wrong := (WholeClickNaming.mechanical xb s view bad (available _) fault).2
    simp only [WholeClickNaming.Turn.why,first,wrong]
  · simp [WholeClickNaming.Turn.why,WholeClickNaming.asked,WholeClickNaming.repeated]
  · have again := WholeClickNaming.repeatedNone _ _ view _ barred
    change (Turn.mk "b" xb (first rejected).closed view (first rejected).store (.propose rejected)
      (WholeClickNaming.asked xb (first rejected).closed view rejected)).why = _
    simp only [WholeClickNaming.Turn.why,again,barred,if_true]
  · change (first answer).why = _
    simp only [WholeClickNaming.Turn.why,first,WholeClickNaming.asked,if_pos (available _),
      decide_eq_true yes,WholeClickNaming.acceptedReview _ _ _ _ yes]
  · rfl

def refusedSave := WholeClickNaming.replay (LifecycleClick.resume xb none) (.judged rejected false)
def denied := LifecycleClick.appendPassive refusedSave (.lengthReached 1 false false)

theorem refusedStore : checkpoint refusedClick WholeClick.plannedLength "b" = some denied := by
  have first := (takesName rejected).2
  have no : WholeClickNaming.asked xb (LifecycleClick.resume xb none) view rejected =
      some (.judged rejected false) := by
    have ok : WholeClickNaming.reviewed xb (WholeClickNaming.unname (LifecycleClick.resume xb none))
        view rejected = true := decide_eq_true WholeClickNaming.Example.positive
    have no : ¬ WholeClickNaming.accepts xb (WholeClickNaming.unname (LifecycleClick.resume xb none))
        view rejected := by simp [WholeClickNaming.accepts,rejected]
    rw [WholeClickNaming.asked, if_pos (show WholeClickNaming.available _ _ _ from by
      simp [WholeClickNaming.available,WholeClickNaming.refusedOn,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor]),decide_eq_false no,ok]
    rfl
  rw [refusedClick,checkpoint,first]
  simp only [Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),Function.update_self,no]
  rfl

private def agrees : Reader Unit := fun _ => {WholeClick.SkimExample.reply with answer := .yes, row := none}
private def sayYes := (offerB.take agrees).1.note
private def history := LifecycleClick.appendPassive savedB (.skim sayYes)

private theorem historic :
    (skim input agrees).last.saved = Function.update before.saved "b" (some history) ∧
    sayYes.observed = [.passingWitness] := by
  have asked := askedOne input rows namedB pin (by decide) agrees admittedB offered rfl rfl rfl priced
  rw [asked]
  have base : WholeClick.readBase input namedB (by decide) = savedB := by
    unfold WholeClick.readBase
    rw [show input.saved namedB.id = some savedB from namedClick.2.2.1]
    rfl
  have clear : sayYes.raised = none := by
    simp [sayYes,offerB,offer,WholeClick.skimNote,WholeClick.skimChecked,agrees,WholeClick.advanceRow]
  have ok : sayYes.refusal = none := by
    have can : WholeClick.canRead savedB (SelectionSkim.key namedB pin) := by
      simp [WholeClick.canRead,WholeClick.consumed,WholeClickNaming.Example.savedTrail]
    simp [sayYes,offerB,offer,WholeClick.skimNote,WholeClick.skimChecked,WholeClick.skimRefusal,base,
      agrees,WholeClick.SkimExample.reply,show input.view namedB.id = view from rfl,
      view,WholeClickUnnamed.Example.name,SelectionSkim.key,SelectionMissionField.Example.pin]
    rw [if_neg (by decide : ¬ "The benefit is a reproducible check".utf8ByteSize < 4)]
    exact if_pos can
  refine ⟨?_,?_⟩
  · change WholeClick.skimStore input 1 (agrees (request input namedB pin (by decide))) = _
    simp only [WholeClick.skimStore,disposed,show atTarget (intake rows) 1 = some namedB from rfl,
      dif_neg (show namedB.kind ≠ .set [] by decide),show namedB.pin = some pin from rfl,
      show namedB.id = "b" from rfl,show (input.text "b").source = pin from rfl,
      show (input.text "b").contentHash = pin.sha256 from rfl,
      show (input.view "b").textHash = pin.sha256 from rfl,ne_eq,not_true_eq_false,or_self,if_false]
    rw [base]
    change Function.update (Function.update before.saved "b" (some savedB)) "b"
      (some (WholeClick.saveReading savedB sayYes)) = _
    rw [WholeClick.saveReading,clear,Function.update_idem]
    rfl
  · have yes : sayYes.reply.answer = .yes := by
      unfold sayYes offerB offer WholeClick.skimNote WholeClick.skimChecked
      dsimp only
      split_ifs <;> rfl
    simp [LifecycleClick.SkimNote.observed,ok,yes,SelectionSkim.observe]

/-- The prior text already had a name and a positive reading. It is
the old skim, not the name, that survives the change of text in the
score. The new text has no file benefit. Both naming clicks and the
work click use that one publication, view and list. -/
private def pin₂ := {pin with sha256 := "changed"}
private def b₂ := WholeClickNaming.Example.otherText
private def named₂ := {namedB with pin := some pin₂}
private def newText : LifecycleTurn.MissionReading := ⟨pin₂,pin₂.sha256,"receipt"⟩
private def newView : LifecycleClick.View := {view with textHash := pin₂.sha256, text := view.text ++ "."}
private def list₂ := {WholeClickNaming.Example.conditions with textHash := pin₂.sha256}
private def proposed := {answer with passage := {answer.passage with reading := newText}}
private def refused := {proposed with benefit := "other", verdict := .notStated}
private def absent : Proposal := .noneStated newText "author" "no benefit in this text"
private def start := LifecycleStart.fromRow b₂ newText (by decide)
private def x₂ := LifecycleStart.fromRow named₂ newText (by decide)
private def pub₂ := {before.raw.pub with sources := [("a",pin),("b",pin₂),("e",pin)]}
private def trial (s : LifecycleClick.Saved) : WholeClick.ClickInput :=
  {before with
    raw := {before.raw with pub := pub₂, roster := [SelectionMissionField.Example.e,SelectionMissionField.Example.a,b₂]}
    text := Function.update before.text "b" newText
    view := Function.update before.view "b" newView
    conditions := fun id => if id = "b" then some list₂ else none
    saved := Function.update before.saved "b" (some s)}

private def old := (skim input agrees).last.saved
private def renewed := {trial history with saved := old}
private theorem renewedStore : renewed = trial history := by
  unfold renewed old
  rw [historic.1]
  rfl

private def rows₂ (b : Row String) (owed : List String) : Account :=
  [⟨WholeClickDelivered.Example.finishedA,.old (.old .delivered),["x"]⟩,⟨b,.old (.old .candidate),owed⟩,
    ⟨SelectionMissionField.Example.e,.old (.old .delivered),[]⟩]
private def raw₂ (b : Row String) (s : LifecycleClick.Saved) :=
  {field with
    pub := pub₂
    roster := [SelectionMissionField.Example.e,WholeClickDelivered.Example.finishedA,b]
    feasible := fun id => if id = "b" then SelectionFeasibility.fromSave (some s) else field.feasible id}

private theorem field₂ (s : LifecycleClick.Saved) (b : Row String) (row : WholeClickNaming.readRow b₂ (some s) = b)
    (id : b.id = "b") (openB : LifecycleClick.delivered s = false) (quietB : WholeClickDelivered.pending s = false) :
    (WholeClickNaming.ready (trial s)).fed = raw₂ b s := by
  have hold := (LifecycleClick.run_two WholeClick.Example.x WholeClick.Example.q).2.2.2.2.2.2
  have pendingA : WholeClickDelivered.pending (LifecycleClick.second WholeClick.Example.x WholeClick.Example.q) = true := by
    rw [(LifecycleClick.run_two WholeClick.Example.x WholeClick.Example.q).2.2.2.2.2.1]
    rfl
  have fileA (u : Option LifecycleClick.Saved) : WholeClickNaming.readRow SelectionMissionField.Example.a u =
      SelectionMissionField.Example.a := WholeClickNaming.fileName _ _ (by decide)
  have noE : WholeClickNaming.readRow SelectionMissionField.Example.e (none : Option LifecycleClick.Saved) =
      SelectionMissionField.Example.e := rfl
  unfold WholeClick.ClickInputOn.fed WholeClickDelivered.feedOn WholeClickNaming.ready trial
  dsimp only
  rw [WholeClickNaming.Example.savedA,WholeClickDelivered.Example.saved2,WholeClickDelivered.Example.saved1]
  simp [WholeClickDelivered.markOn,raw₂,before,WholeClickUnnamed.Example.i3,WholeClickUnnamed.Example.i1,
    WholeClickUnnamed.Example.mixed,WholeClick.Example.raw,field,WholeClickUnnamed.Example.after,
    WholeClickDelivered.Example.emptyRaw,WholeClickDelivered.Example.typedRaw,WholeClickDelivered.Example.finishedA,
    WholeClick.Example.i₁,WholeClick.Example.input3,show SelectionMissionField.Example.a.id = "a" from rfl,
    show b₂.id = "b" from rfl,show SelectionMissionField.Example.e.id = "e" from rfl,
    fileA,noE,row,id,hold,openB]
  constructor
  · funext i
    by_cases h : i = "a" <;> by_cases k : i = "b" <;>
      simp [h,k,quietB,pendingA,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
  · funext i
    by_cases h : i = "a" <;> by_cases k : i = "b" <;> simp [h,k]

private theorem trialSave (s : LifecycleClick.Saved) : (trial s).saved "b" = some s := by
  simp only [trial,Function.update_self]

private theorem trialText (s : LifecycleClick.Saved) : (trial s).text "b" = newText := by
  simp only [trial,Function.update_self]

private theorem trialView (s : LifecycleClick.Saved) : (trial s).view "b" = newView := by
  simp only [trial,Function.update_self]

private theorem unnamedField (s : LifecycleClick.Saved) (row : WholeClickNaming.readRow b₂ (some s) = b₂)
    (openB : LifecycleClick.delivered s = false) (quietB : WholeClickDelivered.pending s = false) :
    WholeClickNaming.ready (trial s) = trial s ∧ (trial s).fed = raw₂ b₂ s := by
  have fixed : WholeClickNaming.ready (trial s) = trial s := by
    apply (WholeClickNaming.noChange _ ?_).1
    intro r hr
    change r ∈ [SelectionMissionField.Example.e,SelectionMissionField.Example.a,b₂] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · rw [show SelectionMissionField.Example.e.id = "e" from rfl]
      simp only [trial,Function.update_of_ne (by decide : "e" ≠ "b"),WholeClickNaming.Example.absent "e" (by decide)]
      rfl
    · exact WholeClickNaming.fileName _ _ (by decide)
    · rw [show b₂.id = "b" from rfl,trialSave s]
      exact row
  have fld := field₂ s b₂ row rfl openB quietB
  rw [fixed] at fld
  exact ⟨fixed,fld⟩

private theorem ledgers (s : LifecycleClick.Saved) :
    WholeClickUnnamed.dispose (raw₂ b₂ s) = .ok (rows₂ b₂ []) ∧
    dispose (raw₂ b₂ s) = .ok
      [⟨WholeClickDelivered.Example.finishedA,.old (.old .delivered),["x"]⟩,⟨b₂,.old .noBenefitStated,[]⟩,
        ⟨SelectionMissionField.Example.e,.old (.old .delivered),[]⟩] ∧
    dispose (raw₂ named₂ s) = .ok (rows₂ named₂ [answer.benefit]) ∧
    WholeClickUnnamed.dispose (raw₂ named₂ s) = .ok (rows₂ named₂ [answer.benefit]) := by
  simp only [WholeClickUnnamed.dispose,dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,raw₂,pub₂,field,
    before,WholeClickUnnamed.Example.i3,WholeClickUnnamed.Example.i1,WholeClickUnnamed.Example.mixed,
    WholeClick.Example.raw,WholeClickUnnamed.Example.after,WholeClickDelivered.Example.emptyRaw,
    WholeClickDelivered.Example.typedRaw,SelectionMissionField.Example.pub,rows₂,named₂,namedB,b₂,
    WholeClickNaming.Example.otherText,WholeClickDelivered.Example.finishedA,SelectionMissionField.Example.a,
    SelectionMissionField.Example.b,SelectionMissionField.Example.e,SelectionMissionField.Example.row,
    Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,
    String.le_iff_toList_le]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem pass : SelectionFeasibility.readings history = [.passingWitness] := by
  rw [history,SelectionFeasibility.skimReadings,historic.2]
  unfold SelectionFeasibility.readings
  rw [WholeClickNaming.Example.savedTrail]
  rfl

private theorem afterPass : (SelectionFeasibility.fromSave (some history)).val = 18/19 := by
  change SelectionFeasibility.chance (SelectionFeasibility.belief (SelectionFeasibility.readings history)) = _
  rw [pass,show [.passingWitness] = SelectionSkim.observe .yes ++ [] from rfl,
    SelectionSkim.readChance,SelectionFeasibility.initial,SelectionSkim.readings.2.1]

private theorem balances (s : LifecycleClick.Saved)
    (h : SelectionFeasibility.readings s = [.passingWitness,.recordedMismatch]) :
    (SelectionFeasibility.fromSave (some s)).val = 2/3 := by
  change SelectionFeasibility.chance (SelectionFeasibility.belief (SelectionFeasibility.readings s)) = _
  rw [h,show [.passingWitness,.recordedMismatch] = SelectionSkim.observe .yes ++ [.recordedMismatch] from rfl,
    SelectionSkim.readChance,SelectionFeasibility.mismatch,SelectionSkim.readings.2.2.2.2.1]

private abbrev wide₂ (s : LifecycleClick.Saved) := WholeClickUnnamed.menu (raw₂ b₂ s) (rows₂ b₂ [])
private abbrev normal₂ (s : LifecycleClick.Saved) := menu (raw₂ named₂ s) (rows₂ named₂ [answer.benefit])
private theorem widePair (s : LifecycleClick.Saved) :
    (pairs (wide₂ s)).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  apply WholeClickUnnamed.Example.onePair _ _ rfl rfl
  change (SelectionRunRecord.cs (rows₂ b₂ [])).map (fun c => c.units.image (·.pattern)) = [{3}]
  decide +kernel

private theorem namedPair (s : LifecycleClick.Saved) :
    (pairs (normal₂ s)).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  apply WholeClickUnnamed.Example.onePair (raw₂ named₂ s) (rows₂ named₂ [answer.benefit]) rfl rfl
  change (SelectionRunRecord.cs (rows₂ named₂ [answer.benefit])).map (fun c => c.units.image (·.pattern)) = [{3}]
  decide +kernel

private theorem labelFor {n : ℕ} {B : Type} (z : SelectionCascadeTrial.Menu n B)
    (j : Fin (N z)) (t : ((pairs z).get j).2 = 1)
    (p : (z.policies ((pairs z).get j).1).patterns = [.findOutBeforeBuilding])
    (h : initialTokens (z.facts 1) = {undetermined})
    (endAt : pickEnding z.focus z.rel (some ⟨1,0⟩) = .focused)
    (k : B) (link : z.link 1 = some k) (read : z.reading k = some R1ThreeAxesWitness.uniform) :
    SelectionLumped.label z j = some (3/5,.focused,false,1) := by
  rw [SelectionLumped.label]
  dsimp only
  rw [t,link]
  dsimp only
  rw [read,h,endAt,Option.bind_some]
  let q := z.policies ((pairs z).get j).1
  have hp : q.patterns = [.findOutBeforeBuilding] := p
  have fire : SelectionLumped.firing q {undetermined} = Finset.univ := by
    ext i
    simp [SelectionLumped.firing,SelectionBenefitScore.pat,hp,interpret,mkPattern,CascadeTransition.guard]
  change SelectionLumped.shape q _ _ _ = _
  simp [SelectionLumped.shape,fire,hp,SelectionBenefitScore.pat,interpret,mkPattern,SelectionMissionReading.priorQ]

private theorem indexAt {n : ℕ} {B : Type} (z : SelectionCascadeTrial.Menu n B)
    (p : (pairs z).map (fun x => (x.1.val,x.2)) = [(0,1)]) (j : Fin (N z)) :
    ((pairs z).get j).2 = 1 := by
  have e := List.mem_map_of_mem (f := fun x => (x.1.val,x.2)) (List.get_mem (pairs z) j)
  rw [p,List.mem_singleton] at e
  exact (Prod.mk.inj e).2

private theorem patternAt (a : Account)
    (hs : (SelectionRunRecord.cs a).map (fun c => c.units.image (·.pattern)) = [{3}])
    (j : Fin (SelectionRunRecord.cs a).length) :
    (SelectionRunRecord.pol a j).patterns = [.findOutBeforeBuilding] := by
  have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern)) (List.get_mem (SelectionRunRecord.cs a) j)
  rw [hs,List.mem_singleton] at e
  change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code a)) _ = _
  rw [SelectionPolicyConstruction.patterns,e]
  rfl

private theorem readyLabel (s : LifecycleClick.Saved) (j : Fin (N (normal₂ s))) :
    SelectionLumped.label (normal₂ s) j = some (3/5,.focused,false,1) := by
  apply labelFor _ j (indexAt _ (namedPair s) j) _ rfl rfl ("b",.inl answer.benefit) rfl rfl
  exact patternAt (rows₂ named₂ [answer.benefit]) (by decide +kernel) _

private theorem wideLabel (s : LifecycleClick.Saved) (j : Fin (N (wide₂ s))) :
    SelectionLumped.label (wide₂ s) j = some (3/5,.focused,false,1) := by
  have p := WholeClickUnnamed.prior (raw₂ b₂ s) (rows₂ b₂ []) 1 rfl
  apply labelFor _ j (indexAt _ (widePair s) j) _ rfl rfl _ p.1 p.2.1
  exact patternAt (rows₂ b₂ []) (by decide +kernel) _

private theorem nextPrice (s : LifecycleClick.Saved) (h : (SelectionFeasibility.fromSave (some s)).val = 2/3) :
    price (normal₂ s) (normal₂ s).feasible 1 <
      best (cost (normal₂ s) (normal₂ s).feasible) (SelectionSkim.stopAt (normal₂ s)) := by
  have n : N (normal₂ s) = 1 := by simpa using congrArg List.length (namedPair s)
  let j : Fin (N (normal₂ s)) := ⟨0,by omega⟩
  have unique (i : Fin (N (normal₂ s))) : i = j := by apply Fin.ext; change i.val = 0; omega
  apply priceOne _ j unique (indexAt _ (namedPair s) j) (readyLabel _ j) _ rfl
  change (SelectionRunRecord.numberedChance (raw₂ named₂ s) (rows₂ named₂ [answer.benefit]) 1).val = _
  rw [SelectionRunRecord.numberedChance,show atTarget (intake (rows₂ named₂ [answer.benefit])) 1 = some named₂ from rfl]
  exact h

private theorem goodScore {p : ℝ} (h : p = 18/19 ∨ p = 2/3) :
    ∃ g, SelectionFeasibility.score preference p (3/5) .focused false 1 = some (.ok g) ∧ g < stop := by
  rcases h with rfl|rfl
  · rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    refine ⟨_,rfl,?_⟩
    have a := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 18/19) (by norm_num)
    have b := Real.log_nonpos (by norm_num : (0:ℝ) ≤ 10/19) (by norm_num)
    norm_num
    linarith
  · rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    exact ⟨_,rfl,by simpa only [Nat.cast_one,one_mul,blockedValue,WholeClickUnnamed.Example.stopG] using blockedWin⟩

private theorem widerChoice (r : SelectionRunRecord.Raw) (a : Account)
    (d : WholeClickUnnamed.dispose r = .ok a) (fault : SelectionRunRecord.failure r a = none)
    (pref : r.C = preference) (budget : work (WholeClickUnnamed.menu r a) (code a) ≤ r.budget)
    (field : (WholeClickUnnamed.menu r a).field = [⟨1,1⟩])
    (pair : (pairs (WholeClickUnnamed.menu r a)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (label : ∀ i, SelectionLumped.label (WholeClickUnnamed.menu r a) i = some (3/5,.focused,false,1))
    (h : ((WholeClickUnnamed.menu r a).feasible 1).val = 18/19 ∨
      ((WholeClickUnnamed.menu r a).feasible 1).val = 2/3) :
    selected (WholeClickUnnamed.run r) = some 1 := by
  let m := WholeClickUnnamed.menu r a
  have n : N m = 1 := by simpa using congrArg List.length (pair)
  letI : NeZero (N m) := ⟨by omega⟩
  let j : Fin (N m) := ⟨0,by omega⟩
  have one (i : Fin (N m)) : i = j := by apply Fin.ext; change i.val = 0; omega
  have pos : ((pairs m).get j).2 = 1 := by
    have hit := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [pair,List.mem_singleton] at hit
    exact (Prod.mk.inj hit).2
  obtain ⟨g,good,win⟩ := goodScore h
  have scores (i : Fin (N m)) : SelectionCascadeTrial.score (expand m) i = some (.ok g) := by
    rw [one i,SelectionLumped.scoredBy,show SelectionLumped.label m j = _ from label j,
      SelectionLumped.chanceAt,pos]
    rw [show m.C = preference from pref]
    exact good
  have ok : SelectionCascadeTrial.Admitted (expand m) := fun i => ⟨g,scores i⟩
  have best : SelectionDecision.eligible (expand m) WholeClickUnnamed.Example.stopG j :=
    ⟨by rw [SelectionSurvivors.forced]; rfl,_,scores j,win⟩
  have choice := WholeClickUnnamed.Example.selects r a d fault pref budget
    (by unfold WholeClickUnnamed.y SelectionSurvivors.expand SelectionSurvivors.pack SelectionSurvivors.canonical; simp [field])
    ok j ⟨best,fun i _ => by rw [one i]⟩ (fun i ne _ => ne (one i))
  rw [pos] at choice
  exact choice.1

private theorem noConflict (b : Row String) (s : LifecycleClick.Saved) (a : Account) :
    SelectionRunRecord.failure (raw₂ b s) a = none := by
  have empty : (raw₂ b s).records = [] := rfl
  simp [SelectionRunRecord.failure,SelectionRunRecord.relevant,SelectionBenefitObservations.bad,
    SelectionBenefitObservations.table,SelectionRunRecord.own,empty]

private theorem widePicks (s : LifecycleClick.Saved)
    (h : (SelectionFeasibility.fromSave (some s)).val = 18/19 ∨
      (SelectionFeasibility.fromSave (some s)).val = 2/3) :
    selected (WholeClickUnnamed.run (raw₂ b₂ s)) = some 1 := by
  have fresh : (wide₂ s).feasible 1 = SelectionFeasibility.fromSave (some s) := by
    change SelectionRunRecord.numberedChance (raw₂ b₂ s) (rows₂ b₂ []) 1 = _
    rw [SelectionRunRecord.numberedChance,show atTarget (intake (rows₂ b₂ [])) 1 = some b₂ from rfl]
    rfl
  have chance : ((wide₂ s).feasible 1).val = 18/19 ∨ ((wide₂ s).feasible 1).val = 2/3 := by
    rw [fresh]; exact h
  apply widerChoice _ _ (ledgers s).1 (noConflict _ _ _) rfl _ rfl (widePair s) _ chance
  · rw [SelectionRunRecord.Example.workEq,work,show (pairs (wide₂ s)).length = 1 by
      simpa using congrArg List.length (widePair s)]
    change SelectionBoundedChoice.work SelectionFieldReading.Example.code (wide₂ history).facts (wide₂ history).field + 1 * (SelectionBudget.longest SelectionFieldReading.Example.code * Finset.card SelectionFieldReading.Example.lib * (wide₂ history).field.length + Finset.card SelectionFieldReading.Example.lib) ≤ 120
    decide +kernel
  · exact wideLabel s

private theorem normalPicks (s : LifecycleClick.Saved) (h : (SelectionFeasibility.fromSave (some s)).val = 2/3) :
    selected (run (raw₂ named₂ s)) = some 1 := by
  let r := raw₂ named₂ s
  let a := rows₂ named₂ [answer.benefit]
  let m := normal₂ s
  have n : N m = 1 := by simpa using congrArg List.length (namedPair s)
  have budget : work m (code a) ≤ r.budget := by
    rw [SelectionRunRecord.Example.workEq,work,show (pairs m).length = 1 from n]
    change SelectionBoundedChoice.work SelectionFieldReading.Example.code (normal₂ history).facts (normal₂ history).field + 1 * (SelectionBudget.longest SelectionFieldReading.Example.code * Finset.card SelectionFieldReading.Example.lib * (normal₂ history).field.length + Finset.card SelectionFieldReading.Example.lib) ≤ 120
    decide +kernel
  have scores (j : Fin (N m)) : SelectionCascadeTrial.score (expand m) j = some (.ok blockedValue) := by
    rw [SelectionLumped.scoredBy,show SelectionLumped.label m j = _ from readyLabel s j,
      SelectionLumped.chanceAt,show ((pairs m).get j).2 = 1 from indexAt _ (namedPair s) j]
    change SelectionFeasibility.score preference (SelectionFeasibility.fromSave (some s)).val (3/5) .focused false 1 = _
    rw [h,SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    simp [blockedValue]
  have result := SelectionRunRecord.FeasibilityExample.outcome r a (ledgers s).2.2.1 (noConflict _ _ _)
    rfl budget (List.cons_ne_nil _ _) (by rw [show N m = 1 from n]; decide) (fun _ => blockedValue) scores
  rcases result with ⟨low,_⟩ | ⟨j,_,_,_,eq⟩ | ⟨j,k,ne,_⟩
  · exact (blockedWin.not_ge (low ⟨0,by change 0 < N m; omega⟩)).elim
  · rw [eq]; exact congrArg some (indexAt _ (namedPair s) j)
  · have hj : j.val < N m := j.isLt
    have hk : k.val < N m := k.isLt
    exact (ne (Fin.ext (by omega))).elim

private def again (s : LifecycleClick.Saved) (p : Proposal) : Turn :=
  let t := WholeClick.clearChances (LifecycleClick.resume start (some s))
  ⟨"b",start,t,newView,(trial s).saved,p,WholeClickNaming.asked start t newView p⟩

private theorem nameTurn (s : LifecycleClick.Saved) (p : Proposal)
    (row : WholeClickNaming.readRow b₂ (some s) = b₂) (openB : LifecycleClick.delivered s = false)
    (quietB : WholeClickDelivered.pending s = false) (id : s.mission.entry.id = "b")
    (h : (SelectionFeasibility.fromSave (some s)).val = 18/19 ∨
      (SelectionFeasibility.fromSave (some s)).val = 2/3) :
    (dispatch (trial s) reader p reply).2 = .inl (again s p) ∧
    checkpoint (dispatch (trial s) reader p reply) WholeClick.plannedLength =
      (trial (WholeClick.persisted (again s p).closed)).saved := by
  obtain ⟨fixed,fld⟩ := unnamedField s row openB quietB
  have empty := quiet (trial s) _ (by rw [fld]; exact (ledgers s).2.1)
    (by intro t; simp [SelectionMissionField.atTarget,SelectionMissionField.candidates,intake])
  have decision : WholeClickNaming.decide (trial s) =
      .work (WholeClickUnnamed.run (raw₂ b₂ s)) 1 b₂ start (WholeClick.clearChances (LifecycleClick.resume start (some s))) newView
        (WholeClick.plan (WholeClick.clearChances (LifecycleClick.resume start (some s))) newView ((trial s).patterns "b"))
        ((trial s).patterns "b") := by
    have mix : ¬ ∀ x ∈ (trial s).raw.roster, x.kind ≠ .none :=
      fun g => g b₂ (by simp [trial]) rfl
    have seen : WholeClickUnnamed.lookup (raw₂ b₂ s) 1 = some b₂ := by
      rw [WholeClickUnnamed.lookup,(ledgers s).1]
      rfl
    rw [WholeClickNaming.decide,fixed,WholeClickUnnamed.decide,if_neg mix,
      show (WholeClickDelivered.ready (trial s)).raw = raw₂ b₂ s from fld]
    dsimp only
    rw [widePicks s h]
    simp only [seen,WholeClickUnnamed.hand,dif_neg (show b₂.kind ≠ .set [] by decide),
      show b₂.pin = some pin₂ from rfl,show b₂.id = "b" from rfl,
      show (WholeClickDelivered.ready (trial s)).text "b" = newText from trialText s,
      show newText.source = pin₂ from rfl,show newText.contentHash = pin₂.sha256 from rfl,
      ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId,
      show (WholeClickDelivered.ready (trial s)).saved "b" = some s from trialSave s,
      show (WholeClickDelivered.ready (trial s)).view "b" = newView from trialView s,
      show (LifecycleClick.resume (LifecycleStart.fromRow b₂ newText (by decide)) (some s)).mission.entry.id = "b" from id]
    rfl
  have hit := onlyNaming (trial s) reader p reply _ _ b₂ _ _ _ _ _
    (by rw [fixed,empty]; exact decision) rfl
  refine ⟨?_,?_⟩
  · rw [hit,fixed,empty]
    rfl
  · rw [checkpoint,hit,fixed,empty]
    change (again s p).storeAt _ = _
    simp only [Turn.storeAt,if_neg (show WholeClick.plannedLength ≠ 0 by decide),again,trial,Function.update_idem]

private theorem initialName (p : Proposal) :
    (dispatch renewed reader p reply).2 = .inl (again history p) ∧
    checkpoint (dispatch renewed reader p reply) WholeClick.plannedLength =
      (trial (WholeClick.persisted (again history p).closed)).saved := by
  have accept := WholeClickNaming.Example.positive
  have id : history.mission.entry.id = "b" := (WholeClickNaming.accepted _ _ _ _ accept).2.1
  have row : WholeClickNaming.readRow b₂ (some history) = b₂ := by
    have slim : WholeClickNaming.retained history "hash" = false := by
      unfold history savedB WholeClickNaming.judged
      rw [WholeClickNaming.act,if_pos accept]
      simp [WholeClickNaming.retained,WholeClickNaming.record,LifecycleClick.appendPassive,
        LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleStart.start,LifecycleStart.row]
    have link : history.mission.entry.link = some (.inl answer.benefit) := namedClick.2.2.2
    unfold WholeClickNaming.readRow
    dsimp only
    rw [if_pos (And.intro (show b₂.kind = .none from rfl) (show history.mission.entry.id = b₂.id from id)),link]
    have trail : history.trail = [.naming (.judged answer true),.skim sayYes] := by
      unfold history LifecycleClick.appendPassive
      rw [WholeClickNaming.Example.savedTrail]
      rfl
    simp only [trail]
    simp [WholeClickNaming.backs,WholeClickNaming.holdsFor,b₂,WholeClickNaming.Example.otherText,
      show answer.passage.reading = xb.text from rfl,show xb.text.contentHash = pin.sha256 from rfl,
      show WholeClickNaming.retained history "hash" = false from slim,SelectionMissionField.Example.pin]
  have openB : LifecycleClick.delivered history = false := by
    unfold history savedB WholeClickNaming.judged
    rw [WholeClickNaming.act,if_pos accept]
    exact LifecycleClick.freshOpen xb ()
  rw [renewedStore]
  exact nameTurn history p row openB (by simp [WholeClickDelivered.pending,history,LifecycleClick.appendPassive,
    WholeClickNaming.Example.savedTrail,LifecycleClick.judgments]) id (.inl afterPass)

private def loss := WholeClick.persisted (again history refused).closed
private def waiting := WholeClick.persisted (again history absent).closed
private def accepted₂ := WholeClick.persisted (again loss proposed).closed
private def pending := {trial loss with saved := checkpoint (dispatch renewed reader refused reply) WholeClick.plannedLength}
private def returned₂ := {trial waiting with saved := checkpoint (dispatch renewed reader absent reply) WholeClick.plannedLength}

private theorem refusedAnswer : (again history refused).answer =
    some (.judged refused false newText.contentHash true) := by
  have fresh : WholeClickNaming.available (LifecycleClick.resume start (some history)) start.text refused.benefit := by
    simp [WholeClickNaming.available,WholeClickNaming.refusedOn,LifecycleClick.resume,LifecycleClick.resumeOn,
      LifecycleClick.refresh,history,LifecycleClick.appendPassive,WholeClickNaming.Example.savedTrail]
  have no : ¬ WholeClickNaming.accepts start (WholeClickNaming.unname (LifecycleClick.resume start (some history)))
      newView refused := by simp [WholeClickNaming.accepts,refused]
  have seen : WholeClickNaming.reviewed start (WholeClickNaming.unname (LifecycleClick.resume start (some history)))
      newView refused = true := by
    apply decide_eq_true
    have id := (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
    exact ⟨rfl,id,rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel,by decide +kernel⟩
  change WholeClickNaming.asked start (LifecycleClick.resume start (some history)) newView refused = _
  rw [WholeClickNaming.asked,if_pos fresh,decide_eq_false no,seen]
  rfl

private theorem noStatement : (again history absent).answer =
    some (.noneStated newText "author" "no benefit in this text") := by
  change WholeClickNaming.asked start (LifecycleClick.resume start (some history)) newView absent = _
  simp [absent,WholeClickNaming.asked,show start.text = newText from rfl,show newView.textHash = newText.contentHash from rfl]

private theorem losses :
    loss.trail = history.trail ++ [.naming (.judged refused false newText.contentHash true),
      .lengthReached 1 false false] ∧
    waiting.trail = history.trail ++ [.naming (.noneStated newText "author" "no benefit in this text"),
      .returned WholeClickNaming.purpose false] ∧
    SelectionFeasibility.readings loss = [.passingWitness,.recordedMismatch] ∧
    SelectionFeasibility.readings waiting = [.passingWitness,.recordedMismatch] := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.lengthEntry,Turn.last,refusedAnswer]
    simp only [Option.elim_some,WholeClickNaming.oneNaming,LifecycleClick.appendPassive,WholeClick.remaining,
      Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.cons_append,
      List.nil_append,history,WholeClickNaming.Example.savedTrail]
    simp [again,WholeClick.clearChances,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,WholeClick.previousBare]
  · unfold waiting WholeClick.persisted
    rw [Turn.closed,Turn.last,noStatement]
    simp only [Option.elim_some,WholeClickNaming.oneNaming,LifecycleClick.appendReturn,List.append_assoc,
      List.cons_append,List.nil_append,show (again history absent).before.trail = history.trail from rfl]
  · change SelectionFeasibility.readings (again history refused).closed = _
    rw [WholeClickNaming.refusedReading _ (.inr ⟨_,_,_,refusedAnswer⟩)]
    change SelectionFeasibility.readings history ++ _ = _
    rw [pass]
    rfl
  · change SelectionFeasibility.readings (again history absent).closed = _
    rw [WholeClickNaming.missingReading _ _ _ _ noStatement]
    change SelectionFeasibility.readings history ++ _ = _
    rw [pass]
    rfl

private theorem openHistory : LifecycleClick.delivered (LifecycleClick.resume start (some history)) = false := by
  rw [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refreshDelivered]
  unfold history savedB WholeClickNaming.judged
  rw [WholeClickNaming.act,if_pos WholeClickNaming.Example.positive]
  exact LifecycleClick.freshOpen xb ()

private theorem afterRefusal (p : Proposal) :
    (dispatch pending reader p reply).2 = .inl (again loss p) ∧
    checkpoint (dispatch pending reader p reply) WholeClick.plannedLength =
      (trial (WholeClick.persisted (again loss p).closed)).saved := by
  have e : pending = trial loss := by unfold pending loss; rw [(initialName refused).2]
  rw [e]
  have openB : LifecycleClick.delivered loss = false := by
    unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.last,refusedAnswer]
    exact openHistory
  have id : loss.mission.entry.id = "b" := by
    unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.last,refusedAnswer]
    exact (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
  apply nameTurn _ _ _ openB _ id (.inr (balances _ losses.2.2.1))
  · apply WholeClickNaming.unnamed
    unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.last,refusedAnswer]
    rfl
  · simp [WholeClickDelivered.pending,losses.1,history,LifecycleClick.appendPassive,
      WholeClickNaming.Example.savedTrail,LifecycleClick.judgments]

theorem retryAfterRefusal : (dispatch pending reader proposed reply).2 = .inl (again loss proposed) :=
  (afterRefusal proposed).1

theorem retryAfterNone : (dispatch returned₂ reader proposed reply).2 = .inl (again waiting proposed) := by
  have e : returned₂ = trial waiting := by unfold returned₂ waiting; rw [(initialName absent).2]
  rw [e]
  have openB : LifecycleClick.delivered waiting = false := by
    unfold waiting WholeClick.persisted
    rw [Turn.closed,Turn.last,noStatement]
    exact openHistory
  have id : waiting.mission.entry.id = "b" := by
    unfold waiting WholeClick.persisted
    rw [Turn.closed,Turn.last,noStatement]
    exact (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
  refine (nameTurn waiting proposed ?_ openB ?_ id (.inr (balances _ losses.2.2.2))).1
  · apply WholeClickNaming.unnamed
    unfold waiting WholeClick.persisted
    rw [Turn.closed,Turn.last,noStatement]
    rfl
  · simp [WholeClickDelivered.pending,losses.2.1,history,LifecycleClick.appendPassive,
      WholeClickNaming.Example.savedTrail,LifecycleClick.judgments]

theorem separateTests :
    LifecycleClick.begun (pending.saved "b") = false ∧ pending.conditions "b" = some list₂ ∧
    (WholeClickNaming.readRow b₂ (pending.saved "b")).kind = .none ∧
    ∀ w, (dispatch pending reader proposed reply).2 ≠ .inr w := by
  have saved : pending.saved "b" = some loss := by
    change checkpoint (dispatch renewed reader refused reply) WholeClick.plannedLength "b" = _
    rw [(initialName refused).2]
    exact trialSave loss
  rw [saved]
  refine ⟨?_,rfl,?_,fun w => by rw [retryAfterRefusal]; simp⟩
  · simp [LifecycleClick.begun,LifecycleClick.skimOnly,losses.1,history,LifecycleClick.appendPassive,
      WholeClickNaming.Example.savedTrail]
  · rw [WholeClickNaming.unnamed _ _ (by
      unfold loss WholeClick.persisted
      rw [Turn.closed,Turn.last,refusedAnswer]
      rfl)]
    rfl

private theorem approved : (again loss proposed).answer = some (.judged proposed true newText.contentHash true) := by
  let s := LifecycleClick.resume start (some loss)
  have fresh : WholeClickNaming.available s start.text proposed.benefit := by
    simp [WholeClickNaming.available,WholeClickNaming.refusedOn,s,LifecycleClick.resumeOn,
      LifecycleClick.refresh,losses.1,history,LifecycleClick.appendPassive,WholeClickNaming.Example.savedTrail,
      refused,proposed,answer]
  have yes : WholeClickNaming.accepts start (WholeClickNaming.unname s) newView proposed := by
    have id : s.mission.entry.id = "b" := by
      unfold s loss WholeClick.persisted
      rw [Turn.closed,Turn.last,refusedAnswer]
      exact (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1
    exact ⟨rfl,id,rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel,by decide +kernel⟩
  change WholeClickNaming.asked start s newView proposed = _
  rw [WholeClickNaming.asked,if_pos fresh,decide_eq_true yes,WholeClickNaming.acceptedReview _ _ _ _ yes]
  rfl

private theorem approvedTrail :
    accepted₂.trail = loss.trail ++ [.naming (.judged proposed true newText.contentHash true)] ∧
    SelectionFeasibility.readings accepted₂ = [.passingWitness,.recordedMismatch] ∧
    accepted₂.mission.entry.link = some (.inl answer.benefit) ∧
    accepted₂.mission.entry.id = "b" := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold accepted₂ WholeClick.persisted
    rw [Turn.closed,Turn.last,approved]
    rfl
  · change SelectionFeasibility.readings (again loss proposed).closed = _
    rw [WholeClickNaming.acceptedReading _ _ _ approved]
    exact losses.2.2.1
  · unfold accepted₂ WholeClick.persisted
    rw [Turn.closed,Turn.last,approved]
    rfl
  · unfold accepted₂ WholeClick.persisted
    rw [Turn.closed,Turn.last,approved]
    change loss.mission.entry.id = _
    unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.last,refusedAnswer]
    exact (WholeClickNaming.accepted _ _ _ _ WholeClickNaming.Example.positive).2.1

private def later : WholeClick.ClickInput :=
  {pending with saved := checkpoint (dispatch pending reader proposed reply) WholeClick.plannedLength}
private def named (s : LifecycleClick.Saved) := WholeClickNaming.ready (trial s)
private def namedRows := rows₂ named₂ [answer.benefit]
private theorem namedText (s : LifecycleClick.Saved) : (named s).text "b" = newText := trialText s
private theorem namedView (s : LifecycleClick.Saved) : (named s).view "b" = newView := trialView s

/-- Both examples use the same list, scores and click after acceptance. -/
private structure CanOpen (s : LifecycleClick.Saved) : Prop where
  id : s.mission.entry.id = "b"
  link : s.mission.entry.link = some (.inl answer.benefit)
  accepted : EntryOn.naming (.judged proposed true newText.contentHash true) ∈ s.trail
  openB : LifecycleClick.delivered s = false
  quietB : WholeClickDelivered.pending s = false
  start : LifecycleClick.skimOnly s = true
  readings : SelectionFeasibility.readings s = [.passingWitness,.recordedMismatch]
  old : ∀ n, EntryOn.skim n ∈ s.trail → n.key ≠ SelectionSkim.key named₂ pin₂

private theorem nextField (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    (named accepted₂).fed = raw₂ named₂ accepted₂ ∧ (named accepted₂).saved "b" = some accepted₂ := by
  have row : WholeClickNaming.readRow b₂ (some accepted₂) = named₂ := by
    simp only [WholeClickNaming.readRow,if_pos (And.intro (show b₂.kind = .none from rfl)
      (show accepted₂.mission.entry.id = b₂.id from readyToOpen.id)),readyToOpen.link]
    have active : accepted₂.trail.any (WholeClickNaming.backs accepted₂ b₂ answer.benefit) = true := by
      apply List.any_eq_true.mpr
      refine ⟨.naming (.judged proposed true newText.contentHash true),?_,?_⟩
      · exact readyToOpen.accepted
      · simp [WholeClickNaming.backs,WholeClickNaming.holdsFor,show b₂.pin = some pin₂ from rfl,
          proposed,show newText.contentHash = pin₂.sha256 from rfl]
    rw [if_pos active]
    rfl
  exact ⟨field₂ _ _ row rfl readyToOpen.openB readyToOpen.quietB,trialSave accepted₂⟩

private theorem nextPicked (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    selected (run (named accepted₂).fed) = some 1 := by
  rw [(nextField accepted₂ readyToOpen).1]
  exact normalPicks _ (balances _ readyToOpen.readings)

private theorem nextDisposal (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    dispose (named accepted₂).fed = .ok namedRows := by
  rw [(nextField accepted₂ readyToOpen).1]
  exact (ledgers accepted₂).2.2.1

private theorem startList (s : LifecycleClick.Saved) (h : LifecycleClick.skimOnly s = true) :
    let t := LifecycleClick.resumeOn x₂ () (some s) (some list₂)
    LifecycleClick.begun (some s) = false ∧ t.trail = s.trail ++ [.conditions list₂] ∧
    t.mission = (LifecycleClick.freshFor x₂ list₂.goals).mission ∧
    LifecycleSplit.parentStatement t (LifecycleStart.row x₂) = some list₂ :=
  WholeClickNaming.started x₂ () s list₂ h (by decide +kernel)

private theorem canReadAgain (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    WholeClick.canRead (WholeClick.readBase (named accepted₂) named₂ (by decide)) (SelectionSkim.key named₂ pin₂) := by
  rw [WholeClick.readBase,show named₂.id = "b" from rfl,(nextField accepted₂ readyToOpen).2]
  rintro ⟨n,mem,_,key,_⟩
  exact readyToOpen.old n mem key

private theorem namedAccount (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : account (named accepted₂) = some namedRows := by
  have good : SelectionCascadeTrial.Admitted (expand (menu (named accepted₂).fed namedRows)) := by
    rw [(nextField accepted₂ readyToOpen).1]
    intro j
    rw [SelectionLumped.scoredBy,show SelectionLumped.label (menu (raw₂ named₂ accepted₂) namedRows) j = _ from readyLabel _ j]
    exact ⟨_,SelectionFeasibility.admissible _ _ _ _ _⟩
  have ok := selectedAdmitted _ (named accepted₂).fed.draw.isNone _ (nextPicked accepted₂ readyToOpen)
  simp only [account,if_pos (And.intro ok good),WholeClick.decide,(nextPicked accepted₂ readyToOpen),
    WholeClick.lookup,(nextDisposal accepted₂ readyToOpen),Except.toOption,Option.bind_some,show atTarget (intake namedRows) 1 = some named₂ from rfl,
    show named₂.id = "b" from rfl,(nextField accepted₂ readyToOpen).2,dif_neg (show named₂.kind ≠ .set [] by decide),
    show named₂.pin = some pin₂ from rfl,namedText accepted₂,
    show newText.source = pin₂ from rfl,show newText.contentHash = pin₂.sha256 from rfl,
    show (named accepted₂).conditions "b" = some list₂ from rfl,ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId]
  have id : (LifecycleClick.resumeOn x₂ () (some accepted₂) (some list₂)).mission.entry.id = "b" := by
    rw [(startList _ readyToOpen.start).2.2.1]
    rfl
  simp only [show (named accepted₂).fact "b" = () from rfl,show LifecycleStart.fromRow named₂ newText (by decide) = x₂ from rfl,
    id,not_true_eq_false,if_false]

private theorem nextOffer (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : available (named accepted₂) namedRows = {1} := by
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    apply Finset.mem_singleton.mpr
    change target (menu (named accepted₂).fed namedRows) j = _
    generalize h : (named accepted₂).fed = r at j ⊢
    rw [(nextField accepted₂ readyToOpen).1] at h
    subst r
    exact indexAt _ (namedPair accepted₂) j
  · intro h
    rw [Finset.mem_singleton.mp h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨?_,?_⟩,?_⟩,?_⟩
    · rw [(nextField accepted₂ readyToOpen).1]
      have n : N (normal₂ accepted₂) = 1 := by simpa using congrArg List.length (namedPair accepted₂)
      let j : Fin (N (normal₂ accepted₂)) := ⟨0,by omega⟩
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,indexAt _ (namedPair accepted₂) j⟩
    · exact ⟨named₂,pin₂,rfl,rfl,by simp⟩
    · exact ⟨named₂,pin₂,by decide,rfl,rfl,(canReadAgain accepted₂ readyToOpen)⟩
    · refine ⟨named₂,pin₂,rfl,rfl,?_⟩
      unfold matching
      rw [show named₂.id = "b" from rfl,namedText accepted₂,namedView accepted₂]
      exact ⟨rfl,rfl,rfl⟩

private def secondOffer (accepted₂ : LifecycleClick.Saved) := offer (named accepted₂) namedRows (pool (named accepted₂) namedRows (initial (named accepted₂))) 1 named₂ pin₂ (by decide)
private def newNote (accepted₂ : LifecycleClick.Saved) := ((secondOffer accepted₂).take reader).1.note
private def heard (accepted₂ : LifecycleClick.Saved) := {(named accepted₂) with saved := ((secondOffer accepted₂).take reader).2}
private def withNote (accepted₂ : LifecycleClick.Saved) := LifecycleClick.appendPassive accepted₂ (.skim (newNote accepted₂))

private theorem readAgain₂ (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : skim (named accepted₂) reader = ⟨(heard accepted₂),[((secondOffer accepted₂).take reader).1],[]⟩ := by
  apply askedOne (named accepted₂) namedRows named₂ pin₂ (by decide) reader (namedAccount accepted₂ readyToOpen) (nextOffer accepted₂ readyToOpen) rfl rfl rfl
  rw [(nextField accepted₂ readyToOpen).1]
  exact nextPrice _ (balances _ readyToOpen.readings)

private theorem note₂ (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    (heard accepted₂).saved "b" = some (withNote accepted₂) ∧ (newNote accepted₂).observed = [] := by
  have st := written (named accepted₂) namedRows (nextDisposal accepted₂ readyToOpen) 1 named₂ pin₂ rfl rfl
    (by unfold matching; rw [show named₂.id = "b" from rfl,namedText accepted₂,
        namedView accepted₂]; exact ⟨rfl,rfl,rfl⟩)
    (by decide) (reader (request (named accepted₂) named₂ pin₂ (by decide)))
  have base : WholeClick.readBase (named accepted₂) named₂ (by decide) = accepted₂ := by
    rw [WholeClick.readBase,show named₂.id = "b" from rfl,(nextField accepted₂ readyToOpen).2]
    rfl
  have clear : (newNote accepted₂).raised = none := by
    simp [newNote,secondOffer,offer,WholeClick.skimNote,WholeClick.skimChecked,reader,WholeClick.advanceRow]
  refine ⟨?_,?_⟩
  · rw [base] at st
    change (heard accepted₂).saved "b" = some (WholeClick.saveReading accepted₂ (newNote accepted₂)) at st
    rw [WholeClick.saveReading,clear] at st
    exact st
  · have silent : (newNote accepted₂).reply.answer = .cannotTell := by
      unfold newNote secondOffer offer WholeClick.skimNote WholeClick.skimChecked
      dsimp only
      split_ifs <;> rfl
    simp [LifecycleClick.SkimNote.observed,silent,SelectionSkim.observe]

private theorem unchanged (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : (heard accepted₂).fed = (named accepted₂).fed := by
  have same (id : String) (h : id ≠ "b") : (heard accepted₂).saved id = (named accepted₂).saved id :=
    WholeClick.otherSkim (named accepted₂) 1 _ id (by
      intro r hr
      rw [WholeClick.lookup,(nextDisposal accepted₂ readyToOpen)] at hr
      change some named₂ = some r at hr
      cases hr
      exact h)
  have q : ∀ id, ((heard accepted₂).saved id).any LifecycleClick.delivered = ((named accepted₂).saved id).any LifecycleClick.delivered ∧
      ((heard accepted₂).saved id).any WholeClickDelivered.pending = ((named accepted₂).saved id).any WholeClickDelivered.pending ∧
      SelectionFeasibility.fromSave ((heard accepted₂).saved id) = SelectionFeasibility.fromSave ((named accepted₂).saved id) := by
    intro id
    by_cases h : id = "b"
    · subst id
      rw [(nextField accepted₂ readyToOpen).2,(note₂ accepted₂ readyToOpen).1]
      refine ⟨rfl,?_,?_⟩
      · have passive : LifecycleClick.Passive (.skim (newNote accepted₂) : EntryOn Unit) := .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
        simp only [withNote,Option.any_some,WholeClickDelivered.pending,LifecycleClick.passiveJudgments accepted₂ _ passive]
      · apply Subtype.ext
        simp only [withNote,SelectionFeasibility.fromSave,Option.elim_some,SelectionFeasibility.skimReadings,
          (note₂ accepted₂ readyToOpen).2,List.append_nil]
    · rw [same _ h]; exact ⟨rfl,rfl,rfl⟩
  unfold WholeClick.ClickInputOn.fed WholeClickDelivered.feedOn
  rw [show (heard accepted₂).raw = (named accepted₂).raw from rfl]
  have mark : WholeClickDelivered.markOn (heard accepted₂).saved = WholeClickDelivered.markOn (named accepted₂).saved := by
    funext x
    simp only [WholeClickDelivered.markOn,(q x.id).1]
  rw [mark,show (fun id => SelectionFeasibility.fromSave ((heard accepted₂).saved id)) =
    (fun id => SelectionFeasibility.fromSave ((named accepted₂).saved id)) from funext fun id => (q id).2.2]
  simp only [(show ∀ id, ((heard accepted₂).saved id).any WholeClickDelivered.pending =
    ((named accepted₂).saved id).any WholeClickDelivered.pending from fun id => (q id).2.1)]
  rfl

private theorem namedPickAgain (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : selected (WholeClickUnnamed.run (raw₂ named₂ accepted₂)) = some 1 := by
  let a := namedRows
  let r := raw₂ named₂ accepted₂
  let menu' := WholeClickUnnamed.menu r a
  have p : (pairs menu').map (fun z => (z.1.val,z.2)) = [(0,1)] := by
    apply WholeClickUnnamed.Example.onePair _ _ rfl rfl
    change (SelectionRunRecord.cs (rows₂ named₂ [answer.benefit])).map (fun c => c.units.image (·.pattern)) = [{3}]
    decide +kernel
  have fresh : (menu'.feasible 1).val = 2/3 := by
    change (SelectionFeasibility.fromSave (some accepted₂)).val = _
    exact balances _ readyToOpen.readings
  apply widerChoice r a (ledgers _).2.2.2 (noConflict _ _ _) rfl _ rfl p _ (.inr fresh)
  · rw [SelectionRunRecord.Example.workEq,work,show (pairs menu').length = 1 by
      simpa using congrArg List.length p]
    change SelectionBoundedChoice.work SelectionFieldReading.Example.code (normal₂ history).facts
      (normal₂ history).field + 1 * (SelectionBudget.longest SelectionFieldReading.Example.code *
      Finset.card SelectionFieldReading.Example.lib * (normal₂ history).field.length +
      Finset.card SelectionFieldReading.Example.lib) ≤ 120
    decide +kernel
  · intro j
    apply labelFor _ j (indexAt _ p j) _ rfl rfl ("b",.inl answer.benefit)
    · simp only [WholeClickUnnamed.menu,show SelectionMissionField.kind (intake a) 1 = .single answer.benefit from rfl,
        if_neg (by decide : ¬ SelectionMissionField.Link.single answer.benefit = .none)]
      rfl
    · simp only [WholeClickUnnamed.menu,if_neg (by decide : ¬ (Sum.inl answer.benefit : String ⊕ List String) = Sum.inr [])]
      rfl
    · exact patternAt (rows₂ named₂ [answer.benefit]) (by decide +kernel) _

private theorem namedChoice (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) : WholeClickNaming.naming (heard accepted₂) proposed = none := by
  have fixed : WholeClickNaming.ready (heard accepted₂) = (heard accepted₂) := by
    have h := (afterSkim (trial accepted₂) reader).1
    change WholeClickNaming.ready (skim (named accepted₂) reader).last = (skim (named accepted₂) reader).last at h
    rw [(readAgain₂ accepted₂ readyToOpen)] at h
    exact h
  have mixed : ¬ ∀ x ∈ (heard accepted₂).raw.roster, x.kind ≠ .none := by
    intro h
    let e := SelectionMissionField.Example.e
    have savedE : (trial accepted₂).saved e.id = none := by
      change Function.update before.saved "b" (some accepted₂) "e" = _
      simp [WholeClickNaming.Example.absent "e" (by decide)]
    apply h e _ rfl
    apply List.mem_map.mpr
    exact ⟨e,List.mem_cons_self,by rw [savedE]; rfl⟩
  have found : WholeClickUnnamed.lookup (raw₂ named₂ accepted₂) 1 = some named₂ := by
    rw [WholeClickUnnamed.lookup,(ledgers _).2.2.2]
    rfl
  rw [WholeClickNaming.naming,WholeClickNaming.decide,fixed,WholeClickUnnamed.decide,if_neg mixed,
    show (WholeClickDelivered.ready (heard accepted₂)).raw = raw₂ named₂ accepted₂ from (unchanged accepted₂ readyToOpen).trans (nextField accepted₂ readyToOpen).1]
  dsimp only
  rw [(namedPickAgain accepted₂ readyToOpen)]
  dsimp only
  rw [found]
  simp only [WholeClickUnnamed.hand,dif_neg (show named₂.kind ≠ .set [] by decide),
    show named₂.pin = some pin₂ from rfl,show named₂.id = "b" from rfl,
    show (WholeClickDelivered.ready (heard accepted₂)).text "b" = newText from namedText accepted₂,
    show newText.source = pin₂ from rfl,show newText.contentHash = pin₂.sha256 from rfl,
    ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId,
    show (WholeClickDelivered.ready (heard accepted₂)).saved "b" = some (withNote accepted₂) from (note₂ accepted₂ readyToOpen).1,
    show (LifecycleClick.resume (LifecycleStart.fromRow named₂ newText (by decide)) (some (withNote accepted₂))).mission.entry.id = "b" from readyToOpen.id]
  rfl
private theorem opens (accepted₂ : LifecycleClick.Saved) (readyToOpen : CanOpen accepted₂) :
    let r := dispatch (trial accepted₂) reader proposed reply
    let s := LifecycleClick.resumeOn x₂ () ((heard accepted₂).saved "b") (some list₂)
    r.1.ids = ["b"] ∧
    (∃ w runRecord act trace, r.2 = .inr w ∧ w.work = .work runRecord "b" act trace ∧
      s.trail <+: trace.saved.trail) ∧
    s.trail = accepted₂.trail ++ [.skim (newNote accepted₂),.conditions list₂] ∧
    LifecycleSplit.parentStatement s (LifecycleStart.row x₂) = some list₂ := by
  let s := LifecycleClick.resumeOn x₂ () ((heard accepted₂).saved "b") (some list₂)
  have onlySkim : LifecycleClick.skimOnly (withNote accepted₂) = true := by
    have h := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp readyToOpen.start).2
    have ext (es : List (EntryOn Unit)) (n : Bool) (a : LifecycleClick.SkimNote)
        (e : LifecycleClick.preamble es n = []) : LifecycleClick.preamble (es ++ [.skim a]) n = [] := by
      induction es generalizing n with
      | nil => rfl
      | cons x xs ih =>
        cases x <;> simp only [LifecycleClick.preamble,List.cons_append] at e ⊢
        all_goals try split_ifs at e ⊢
        all_goals first | contradiction | exact ih _ e
    simp [LifecycleClick.skimOnly,withNote,LifecycleClick.appendPassive,ext _ _ _ h]
  have ok := startList (withNote accepted₂) onlySkim
  have hand : handoff (skim (named accepted₂) reader) = (heard accepted₂) := by rw [(readAgain₂ accepted₂ readyToOpen)]; rfl
  have ordinary : WholeClick.decide (heard accepted₂) = .work (run (heard accepted₂).fed) 1 named₂ x₂ s ((heard accepted₂).view "b")
      (WholeClick.plan s ((heard accepted₂).view "b") ((heard accepted₂).patterns "b")) ((heard accepted₂).patterns "b") := by
    have found : WholeClick.lookup (heard accepted₂) 1 = some named₂ := by
      rw [WholeClick.lookup,(unchanged accepted₂ readyToOpen),(nextDisposal accepted₂ readyToOpen)]
      rfl
    simp only [WholeClick.decide,show selected (run (heard accepted₂).fed) = some 1 by rw [(unchanged accepted₂ readyToOpen)]; exact (nextPicked accepted₂ readyToOpen),
      found,dif_neg (show named₂.kind ≠ .set [] by decide),show named₂.pin = some pin₂ from rfl,
      show named₂.id = "b" from rfl,show (heard accepted₂).text "b" = newText from namedText accepted₂,
      show newText.source = pin₂ from rfl,show newText.contentHash = pin₂.sha256 from rfl,
      ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId,
      show (heard accepted₂).conditions "b" = some list₂ from rfl,(note₂ accepted₂ readyToOpen).1]
    have id : (LifecycleClick.resumeOn x₂ () (some (withNote accepted₂)) (some list₂)).mission.entry.id = "b" := by
      rw [ok.2.2.1]
      rfl
    simp only [show (heard accepted₂).fact "b" = () from rfl,show LifecycleStart.fromRow named₂ newText (by decide) = x₂ from rfl,
      id,not_true_eq_false,if_false]
    unfold s
    rw [(note₂ accepted₂ readyToOpen).1]
    have clean : LifecycleClick.chanceReading
        (LifecycleClick.resumeOn x₂ () (some (withNote accepted₂)) (some list₂)) = none := by
      rw [LifecycleClick.resumeOn,if_pos (Bool.and_eq_true_iff.mpr ⟨onlySkim,by decide +kernel⟩)]
      rfl
    simp only [WholeClick.working,
      show (heard accepted₂).costs.seen = ∅ from rfl,
      show (heard accepted₂).preferences.lower.history.isEmpty = true from rfl,
      true_and,if_true,WholeClick.clearChancesClean _ clean,WholeClick.openingPlanOff]
    rfl
  dsimp only
  have ids : (dispatch (trial accepted₂) reader proposed reply).1.ids = ["b"] := by
    simp only [dispatch,preflightOff,
      show WholeClickNaming.ready (trial accepted₂) = (named accepted₂) from rfl,
      readAgain₂ accepted₂ readyToOpen]
    split <;> rfl
  refine ⟨ids,?_,?_,?_⟩
  · simp only [dispatch,preflightOff,show WholeClickNaming.ready (trial accepted₂) = (named accepted₂) from rfl,hand,(namedChoice accepted₂ readyToOpen)]
    let trace := WholeClick.drive reply WholeClick.plannedLength s ((heard accepted₂).view "b") ((heard accepted₂).patterns "b")
    refine ⟨click (named accepted₂) reader reply,run (heard accepted₂).fed,WholeClick.plan s ((heard accepted₂).view "b") ((heard accepted₂).patterns "b"),
      {trace with listIssue := WholeClick.startIssue (heard accepted₂) "b"},rfl,?_,?_⟩
    · simp only [click,preflightOff,hand,WholeClick.click,ordinary,WholeClick.complete,
        show (heard accepted₂).frame = none from rfl,show (heard accepted₂).costs = LifecycleCostLearning.initial from rfl,
        show (heard accepted₂).preferences = LifecyclePreferenceTable.initial from rfl]
      rfl
    · exact WholeClick.savedPrefix reply _ s _ _
  · rw [(note₂ accepted₂ readyToOpen).1,ok.2.1]
    simp only [withNote,LifecycleClick.appendPassive,List.append_assoc,List.cons_append,List.nil_append]
  · rw [(note₂ accepted₂ readyToOpen).1]
    exact ok.2.2.2

private theorem oldSkim :
    sayYes.key ≠ SelectionSkim.key named₂ pin₂ := by
  intro key
  have bad := congrArg Prod.snd (congrArg Prod.snd key)
  have pinKey : sayYes.key = SelectionSkim.key namedB pin := by
    unfold sayYes offerB offer WholeClick.skimNote WholeClick.skimChecked
    dsimp only
    split_ifs <;> rfl
  rw [pinKey] at bad
  change pin.sha256 = pin₂.sha256 at bad
  exact (by decide : pin.sha256 ≠ pin₂.sha256) bad

private theorem afterJudgment : CanOpen accepted₂ := by
  refine ⟨approvedTrail.2.2.2,approvedTrail.2.2.1,by rw [approvedTrail.1]; simp,?_,?_,?_,approvedTrail.2.1,?_⟩
  · unfold accepted₂ WholeClick.persisted
    rw [Turn.closed,Turn.last,approved]
    change LifecycleClick.delivered (LifecycleClick.resume start (some loss)) = false
    rw [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refreshDelivered]
    unfold loss WholeClick.persisted
    rw [Turn.closed,Turn.last,refusedAnswer]
    exact openHistory
  · simp [WholeClickDelivered.pending,approvedTrail.1,losses.1,history,LifecycleClick.appendPassive,
      WholeClickNaming.Example.savedTrail,LifecycleClick.judgments]
  · simp [LifecycleClick.skimOnly,approvedTrail.1,losses.1,history,LifecycleClick.appendPassive,
      WholeClickNaming.Example.savedTrail]
  · intro n mem
    simp only [approvedTrail.1,losses.1,history,LifecycleClick.appendPassive,WholeClickNaming.Example.savedTrail,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e|e <;> try contradiction
    cases e
    exact oldSkim

/-- The list is present on every new-text click. Only the accepted
naming makes it available to ordinary work. The old reading offsets
the refusal. The new reader cannot tell, so that score stands. -/
theorem startsAfterRefusal :
    let r := dispatch later reader proposed reply
    let s := LifecycleClick.resumeOn x₂ () ((heard accepted₂).saved "b") (some list₂)
    (dispatch renewed reader refused reply).2 = .inl (again history refused) ∧
    (dispatch pending reader proposed reply).2 = .inl (again loss proposed) ∧
    (again loss proposed).answer = some (.judged proposed true newText.contentHash true) ∧
    r.1.ids = ["b"] ∧
    (∃ w runRecord act trace, r.2 = .inr w ∧ w.work = .work runRecord "b" act trace ∧
      s.trail <+: trace.saved.trail) ∧
    s.trail = history.trail ++ [.naming (.judged refused false newText.contentHash true),
      .lengthReached 1 false false,.naming (.judged proposed true newText.contentHash true),
      .skim (newNote accepted₂),.conditions list₂] ∧
    LifecycleSplit.parentStatement s (LifecycleStart.row x₂) = some list₂ ∧
    SelectionFeasibility.readings s = [.passingWitness,.recordedMismatch] := by
  have eq : later = trial accepted₂ := by unfold later accepted₂; rw [(afterRefusal proposed).2]; rfl
  have work := opens accepted₂ afterJudgment
  rw [eq]
  refine ⟨(initialName _).1,retryAfterRefusal,approved,work.1,work.2.1,?_,work.2.2.2,?_⟩
  · rw [work.2.2.1,approvedTrail.1,losses.1]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · unfold SelectionFeasibility.readings
    rw [work.2.2.1]
    simp [SelectionFeasibility.scan,SelectionFeasibility.observation,SelectionFeasibility.keep,
      SelectionFeasibility.reset,historic.2,(note₂ _ afterJudgment).2,LifecycleClick.oneLengthGrace,history,
      approvedTrail.1,losses.1,LifecycleClick.appendPassive,WholeClickNaming.Example.savedTrail]

/-- The earlier file names B. Its first skim supplies the positive
reading, without a naming entry. On the changed text B is awaiting
an analysis of its expected benefit. -/
private def fileInput : WholeClick.ClickInput := {input with saved := before.saved}
private def fileStart := LifecycleClick.fresh WholeClickNaming.Example.startB ()

private theorem fileBase : WholeClick.readBase fileInput namedB (by decide) = fileStart := by
  rw [WholeClick.readBase,show namedB.id = "b" from rfl,show fileInput.saved "b" = none from
    WholeClickNaming.Example.absent "b" (by decide)]
  rfl

private theorem fileField : fileInput.fed = input.fed := by
  have q : ∀ id, (fileInput.saved id).any LifecycleClick.delivered = (input.saved id).any LifecycleClick.delivered ∧
      (fileInput.saved id).any WholeClickDelivered.pending = (input.saved id).any WholeClickDelivered.pending ∧
      SelectionFeasibility.fromSave (fileInput.saved id) = SelectionFeasibility.fromSave (input.saved id) := by
    intro id
    by_cases h : id = "b"
    · subst id
      rw [show fileInput.saved "b" = none from WholeClickNaming.Example.absent "b" (by decide),
        show input.saved "b" = some savedB from namedClick.2.2.1]
      unfold savedB WholeClickNaming.judged
      rw [WholeClickNaming.act,if_pos WholeClickNaming.Example.positive]
      exact ⟨(LifecycleClick.freshOpen xb ()).symm,rfl,rfl⟩
    · have eq : fileInput.saved id = input.saved id := (Function.update_of_ne h _ _).symm
      rw [eq]
      exact ⟨rfl,rfl,rfl⟩
  unfold WholeClick.ClickInputOn.fed WholeClickDelivered.feedOn
  rw [show fileInput.raw = input.raw from rfl]
  have mark : WholeClickDelivered.markOn fileInput.saved = WholeClickDelivered.markOn input.saved := by
    funext x
    simp only [WholeClickDelivered.markOn,(q x.id).1]
  rw [mark,show (fun id => SelectionFeasibility.fromSave (fileInput.saved id)) =
    (fun id => SelectionFeasibility.fromSave (input.saved id)) from funext fun id => (q id).2.2]
  simp only [(show ∀ id, (fileInput.saved id).any WholeClickDelivered.pending =
    (input.saved id).any WholeClickDelivered.pending from fun id => (q id).2.1)]
  rfl

private theorem fileAdmitted : account fileInput = some rows := by
  have good : SelectionCascadeTrial.Admitted (expand m) := by
    intro j
    rw [only j,SelectionLumped.scoredBy,label]
    exact ⟨_,SelectionFeasibility.admissible _ _ _ _ _⟩
  have ok := selectedAdmitted _ input.fed.draw.isNone _ picked
  simp only [account,fileField,disposed,WholeClick.decide,picked,WholeClick.lookup]
  simp only [Except.toOption,Option.bind_some,show atTarget (intake rows) 1 = some namedB from rfl,
    show namedB.id = "b" from rfl,show fileInput.saved "b" = none from WholeClickNaming.Example.absent "b" (by decide),
    dif_neg (show namedB.kind ≠ .set [] by decide),show namedB.pin = some pin from rfl,
    show (fileInput.text "b").source = pin from rfl,show (fileInput.text "b").contentHash = pin.sha256 from rfl,
    show fileInput.conditions "b" = none from rfl,ne_eq,not_true_eq_false,or_self,if_false,WholeClick.workingId,
    LifecycleClick.resumeOn,show (LifecycleClick.fresh (LifecycleStart.fromRow namedB (fileInput.text "b")
      (by decide)) (fileInput.fact "b")).mission.entry.id = "b" from rfl]
  rw [fileField,if_pos (And.intro ok good)]

private theorem fileOffers : available fileInput rows = {1} := by
  have can : WholeClick.canRead (WholeClick.readBase fileInput namedB (by decide)) (SelectionSkim.key namedB pin) := by
    rw [fileBase]
    simp [WholeClick.canRead,WholeClick.consumed,fileStart,LifecycleClick.fresh,LifecycleClick.freshFor]
  ext t
  constructor
  · intro mem
    have e := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp e).1
    generalize h : fileInput.fed = r at j ⊢
    rw [fileField] at h
    subst r
    rw [only j,point]
    simp
  · intro h
    rw [Finset.mem_singleton.mp h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨?_,?_⟩,?_⟩,?_⟩
    · rw [fileField]; exact Finset.mem_image.mpr ⟨first,Finset.mem_univ _,point⟩
    · exact ⟨namedB,pin,rfl,rfl,by simp⟩
    · exact ⟨namedB,pin,by decide,rfl,rfl,can⟩
    · exact ⟨namedB,pin,rfl,rfl,rfl,rfl,rfl⟩

private def fileOffer := offer fileInput rows (pool fileInput rows (initial fileInput)) 1 namedB pin (by decide)
private def fileNote := (fileOffer.take agrees).1.note
private def fileHistory := LifecycleClick.appendPassive fileStart (.skim fileNote)

private theorem fileReading :
    (skim fileInput agrees).last.saved = Function.update before.saved "b" (some fileHistory) ∧
    fileNote.observed = [.passingWitness] := by
  have asked := askedOne fileInput rows namedB pin (by decide) agrees fileAdmitted fileOffers rfl rfl rfl (by rw [fileField]; exact priced)
  rw [asked]
  have base := fileBase
  have clear : fileNote.raised = none := by
    simp [fileNote,fileOffer,offer,WholeClick.skimNote,WholeClick.skimChecked,agrees,WholeClick.advanceRow]
  have ok : fileNote.refusal = none := by
    have can : WholeClick.canRead fileStart (SelectionSkim.key namedB pin) := by
      simp [WholeClick.canRead,WholeClick.consumed,fileStart,LifecycleClick.fresh,LifecycleClick.freshFor]
    simp [fileNote,fileOffer,offer,WholeClick.skimNote,WholeClick.skimChecked,WholeClick.skimRefusal,base,
      agrees,WholeClick.SkimExample.reply,show fileInput.view namedB.id = view from rfl,
      view,WholeClickUnnamed.Example.name,SelectionSkim.key,SelectionMissionField.Example.pin]
    rw [if_neg (by decide : ¬ "The benefit is a reproducible check".utf8ByteSize < 4)]
    exact if_pos can
  refine ⟨?_,?_⟩
  · change WholeClick.skimStore fileInput 1 (agrees (request fileInput namedB pin (by decide))) = _
    simp only [WholeClick.skimStore,fileField,disposed,show atTarget (intake rows) 1 = some namedB from rfl,
      dif_neg (show namedB.kind ≠ .set [] by decide),show namedB.pin = some pin from rfl,
      show namedB.id = "b" from rfl,show (fileInput.text "b").source = pin from rfl,
      show (fileInput.text "b").contentHash = pin.sha256 from rfl,
      show (fileInput.view "b").textHash = pin.sha256 from rfl,ne_eq,not_true_eq_false,or_self,if_false]
    rw [base]
    change Function.update before.saved "b" (some (WholeClick.saveReading fileStart fileNote)) = _
    rw [WholeClick.saveReading,clear]
    rfl
  · have yes : fileNote.reply.answer = .yes := by
      unfold fileNote fileOffer offer WholeClick.skimNote WholeClick.skimChecked
      dsimp only
      split_ifs <;> rfl
    simp [LifecycleClick.SkimNote.observed,ok,yes,SelectionSkim.observe]

private def invalid : Proposal := .noneStated newText "author" ""
private def fileTurn := again fileHistory invalid
private def firstLoss := WholeClick.persisted fileTurn.closed
private def firstInput : WholeClick.ClickInput := {trial fileHistory with saved := (skim fileInput agrees).last.saved}
private def secondInput := {firstInput with saved := checkpoint (dispatch firstInput reader invalid reply) WholeClick.plannedLength}
private def secondName := again firstLoss proposed
private def secondSaved := WholeClick.persisted secondName.closed
private def lastInput := {secondInput with saved := checkpoint (dispatch secondInput reader proposed reply) WholeClick.plannedLength}

private theorem firstClick :
    (dispatch firstInput reader invalid reply).2 = .inl fileTurn ∧ secondInput = trial firstLoss := by
  have eq : firstInput = trial fileHistory := by
    unfold firstInput
    rw [fileReading.1]
    rfl
  have row : WholeClickNaming.readRow b₂ (some fileHistory) = b₂ := by
    have link : fileHistory.mission.entry.link = some (.inl answer.benefit) := rfl
    simp only [WholeClickNaming.readRow,if_pos (And.intro (show b₂.kind = .none from rfl)
      (show fileHistory.mission.entry.id = b₂.id from rfl)),link]
    simp [fileHistory,LifecycleClick.appendPassive,fileStart,LifecycleClick.fresh,LifecycleClick.freshFor,
      WholeClickNaming.backs]
  have h := nameTurn fileHistory invalid row (LifecycleClick.freshOpen WholeClickNaming.Example.startB ()) rfl rfl (by
    left
    change SelectionFeasibility.chance (SelectionFeasibility.belief (SelectionFeasibility.readings fileHistory)) = _
    rw [fileHistory,SelectionFeasibility.skimReadings,fileReading.2]
    change SelectionFeasibility.chance (SelectionFeasibility.belief (SelectionSkim.observe .yes ++ [])) = _
    rw [SelectionSkim.readChance,SelectionFeasibility.initial,SelectionSkim.readings.2.1])
  unfold secondInput
  rw [eq,h.2]
  exact ⟨h.1,rfl⟩

private theorem firstEnd :
    fileTurn.answer = none ∧ firstLoss.trail = [.skim fileNote,.lengthReached 1 false false] ∧
    LifecycleClick.begun (some firstLoss) = false ∧
    SelectionFeasibility.readings firstLoss = [.passingWitness,.recordedMismatch] := by
  have no : fileTurn.answer = none := by
    change WholeClickNaming.asked start (LifecycleClick.resume start (some fileHistory)) newView invalid = _
    simp [invalid,WholeClickNaming.asked]
  have trail : firstLoss.trail = [.skim fileNote,.lengthReached 1 false false] := by
    change fileTurn.closed.trail = _
    rw [(WholeClickNaming.noGain _ no).2]
    rfl
  refine ⟨no,trail,by simp [LifecycleClick.begun,LifecycleClick.skimOnly,trail],?_⟩
  change SelectionFeasibility.readings fileTurn.closed = _
  rw [WholeClickNaming.refusedReading _ (.inl no)]
  change SelectionFeasibility.readings fileHistory ++ _ = _
  rw [fileHistory,SelectionFeasibility.skimReadings,fileReading.2]
  rfl

private theorem secondClick :
    (dispatch secondInput reader proposed reply).2 = .inl secondName ∧
    secondName.answer = some (.judged proposed true newText.contentHash true) ∧ lastInput = trial secondSaved := by
  have quietB : WholeClickDelivered.pending firstLoss = false := by
    simp [WholeClickDelivered.pending,firstEnd.2.1,LifecycleClick.judgments]
  have h := nameTurn firstLoss proposed (WholeClickNaming.unnamed _ _ (by
    unfold firstLoss WholeClick.persisted
    rw [Turn.closed,Turn.last,firstEnd.1]
    rfl)) (by
    unfold firstLoss WholeClick.persisted
    rw [Turn.closed,Turn.last,firstEnd.1]
    change LifecycleClick.delivered (LifecycleClick.resume start (some fileHistory)) = false
    rw [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refreshDelivered]
    exact LifecycleClick.freshOpen WholeClickNaming.Example.startB ()) quietB rfl (.inr (balances _ firstEnd.2.2.2))
  unfold lastInput
  rw [firstClick.2,h.2]
  refine ⟨h.1,?_,rfl⟩
  let t := LifecycleClick.resume start (some firstLoss)
  have fresh : WholeClickNaming.available t start.text proposed.benefit := by
    simp [WholeClickNaming.available,WholeClickNaming.refusedOn,t,LifecycleClick.resumeOn,LifecycleClick.refresh,firstEnd.2.1]
  have yes : WholeClickNaming.accepts start (WholeClickNaming.unname t) newView proposed :=
    ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel,by decide +kernel⟩
  change WholeClickNaming.asked start t newView proposed = _
  rw [WholeClickNaming.asked,if_pos fresh,decide_eq_true yes,WholeClickNaming.acceptedReview _ _ _ _ yes]
  rfl

private theorem secondTrail : secondSaved.trail = [.skim fileNote,.lengthReached 1 false false,
    .naming (.judged proposed true newText.contentHash true)] := by
  unfold secondSaved WholeClick.persisted
  rw [Turn.closed,Turn.last,secondClick.2.1]
  change firstLoss.trail ++ _ = _
  rw [firstEnd.2.1]
  rfl

private theorem opened : CanOpen secondSaved := by
  have trail := secondTrail
  refine ⟨?_,?_,by rw [trail]; simp,?_,by simp [WholeClickDelivered.pending,trail,LifecycleClick.judgments],
    by simp [LifecycleClick.skimOnly,trail],?_,?_⟩
  · unfold secondSaved WholeClick.persisted
    rw [Turn.closed,Turn.last,secondClick.2.1]
    rfl
  · unfold secondSaved WholeClick.persisted
    rw [Turn.closed,Turn.last,secondClick.2.1]
    rfl
  · unfold secondSaved WholeClick.persisted
    rw [Turn.closed,Turn.last,secondClick.2.1]
    change LifecycleClick.delivered (LifecycleClick.resume start (some firstLoss)) = false
    rw [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refreshDelivered]
    unfold firstLoss WholeClick.persisted
    rw [Turn.closed,Turn.last,firstEnd.1]
    change LifecycleClick.delivered (LifecycleClick.resume start (some fileHistory)) = false
    rw [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refreshDelivered]
    exact LifecycleClick.freshOpen WholeClickNaming.Example.startB ()
  · change SelectionFeasibility.readings secondName.closed = _
    rw [WholeClickNaming.acceptedReading _ _ _ secondClick.2.1]
    exact firstEnd.2.2.2
  · intro n mem
    rw [trail] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e <;> try contradiction
    cases e
    have oldKey : fileNote.key = sayYes.key := by
      unfold fileNote sayYes fileOffer offerB offer WholeClick.skimNote WholeClick.skimChecked
      dsimp only
      split_ifs <;> rfl
    rw [oldKey]
    exact oldSkim

theorem startsAfterUnusable :
    let r := dispatch lastInput reader proposed reply
    let s := LifecycleClick.resumeOn x₂ () ((heard secondSaved).saved "b") (some list₂)
    (dispatch firstInput reader invalid reply).2 = .inl fileTurn ∧ fileTurn.answer = none ∧
    (secondInput.saved "b").map (·.trail) = some [.skim fileNote,.lengthReached 1 false false] ∧
    LifecycleClick.begun (secondInput.saved "b") = false ∧
    (dispatch secondInput reader proposed reply).2 = .inl secondName ∧
    secondName.answer = some (.judged proposed true newText.contentHash true) ∧
    (∃ w runRecord act trace, r.2 = .inr w ∧ w.work = .work runRecord "b" act trace ∧
      s.trail <+: trace.saved.trail) ∧
    s.trail = [.skim fileNote,.lengthReached 1 false false,.naming (.judged proposed true newText.contentHash true),
      .skim (newNote secondSaved),.conditions list₂] ∧
    LifecycleSplit.parentStatement s (LifecycleStart.row x₂) = some list₂ ∧
    SelectionFeasibility.readings s = [.passingWitness,.recordedMismatch] := by
  have work := opens secondSaved opened
  have saved : secondInput.saved "b" = some firstLoss := by rw [firstClick.2]; exact trialSave _
  rw [secondClick.2.2,saved]
  refine ⟨firstClick.1,firstEnd.1,congrArg some firstEnd.2.1,firstEnd.2.2.1,secondClick.1,
    secondClick.2.1,work.2.1,?_,work.2.2.2,?_⟩
  · rw [work.2.2.1]
    rw [secondTrail]
    rfl
  · unfold SelectionFeasibility.readings
    rw [work.2.2.1]
    rw [secondTrail]
    simp [SelectionFeasibility.scan,SelectionFeasibility.observation,SelectionFeasibility.keep,
      SelectionFeasibility.reset,fileReading.2,(note₂ _ opened).2,LifecycleClick.oneLengthGrace]

end NamedExample

namespace RankExample
open SelectionMissionField.Example (pin row pub)
open SelectionRunRecord (code run cs failure)
open SelectionSurvivors (N pairs work expand forced keys)
open WholeClickUnnamed.Example (blockedValue blockedWin stopG)
open SelectionGOverCascades SelectionGOverCascades.SelectionToken
open SelectionCascadeTrial (mass score Admitted)
open DarkTower.AIF (Habit)

private def a := {row "a" none (.single "x") with
  facts := some ⟨.notReady,0,1⟩, extra := (false,false,true,false)}
private def b := {row "b" (some 1) (.single "y") with facts := none}
private def c := {row "c" (some 0) .none with facts := none}
private def ordinary : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old (.old .candidate),["y"]⟩,⟨c,.old .noBenefitStated,[]⟩]
private def wide : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old (.old .candidate),["y"]⟩,⟨c,.old (.old .candidate),[]⟩]
private def input : WholeClick.ClickInput := {WholeClick.Example.i₁ with raw := {WholeClick.Example.raw with
  pub := {pub with candidates := ["a","b","c"], sources := [("a",pin),("b",pin),("c",pin)]}
  roster := [a,b,c], budget := work (menu WholeClick.Example.raw wide) (code wide)}}
private abbrev m := menu input.fed ordinary
private abbrev w := WholeClickUnnamed.menu input.fed wide

private theorem field :
    dispose input.fed = .ok ordinary ∧ WholeClickUnnamed.dispose input.fed = .ok wide := by
  simp only [dispose,WholeClickUnnamed.dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    input,WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    WholeClick.Example.i₁,WholeClick.Example.input3,WholeClick.Example.raw,pub,a,b,c,row,Row.id,
    List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  exact ⟨rfl,rfl⟩

open CascadeSpec
private theorem shape (acc : Account) (h : SelectionCandidateReading.profiles (code acc)
    (SelectionMissionField.facts (intake acc)) (SelectionMissionField.field (intake acc)) = [[1],[3]]) :
    (cs acc).map (fun c => c.units.image (·.pattern)) = [{1},{3}] := by
  unfold cs SelectionCandidateReading.rows SelectionCandidateReading.raw
  rw [h]
  simp +decide [SelectionCandidateReading.readingOf,SelectionCandidateReading.pieces,SelectionRunRecord.code,
      SelectionFieldReading.label,SelectionFieldReading.cite,allReadingCascades,
      readingCascades, readingFactsB, rawReadingCascades, supportedUnits, fragmentUnitsAux,
      unitsAt, unitsAtAux, alternatives, cascadeOfUnits?, directedEdges, adjacentFragments,
      overlapPairs, readingFragment]
  have pair (x y z u : Cascade SelectionFieldReading.Example.lib) (hx : x = y) (hz : z = u)
      (a : x.units.image (·.pattern) = {1}) (b : z.units.image (·.pattern) = {3}) :
      (structuralDedup [x,y,z,u]).map (fun c => c.units.image (·.pattern)) = [{1},{3}] := by
    have ne : x.structuralIdentity ≠ z.structuralIdentity := by
      intro h
      have hh := congrArg (fun t : StructuralIdentity => t.units.image Prod.snd) h
      simp [Cascade.structuralIdentity,Finset.image_image] at hh
      change x.units.image (·.pattern) = z.units.image (·.pattern) at hh
      rw [a,b] at hh; contradiction
    subst y u
    rw [structuralDedup]
    simp [structurallyDifferent,ne,SelectionFieldReading.Example.twice _ _ rfl,a,b]
  exact pair _ _ _ _ rfl rfl (by simp) (by simp)

private theorem profiles (acc : Account) (h : acc = ordinary ∨ acc = wide) :
    SelectionCandidateReading.profiles (code acc) (SelectionMissionField.facts (intake acc))
      (SelectionMissionField.field (intake acc)) = [[1],[3]] := by
  rw [SelectionCandidateReading.profiles]
  have e : (SelectionMissionField.field (intake acc)).map
      (SelectionCandidateReading.profile (code acc) (SelectionMissionField.facts (intake acc))) =
      if acc = ordinary then [[1],[3]] else [[1],[3],[3]] := by
    rcases h with rfl | rfl
    · rw [if_pos rfl]; decide +kernel
    · rw [if_neg (by intro eq; cases eq)]; decide +kernel
  rw [e]
  apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr
  split <;> simp [or_comm]

private theorem patterns (acc : Account) (h : acc = ordinary ∨ acc = wide) (i : Fin (cs acc).length) :
    ((menu input.fed acc).policies i).patterns =
      if i.val = 0 then [.prepareTheGround] else [.findOutBeforeBuilding] := by
  have sh := shape acc (profiles acc h)
  have e := congrArg (fun xs => xs[i.val]?) sh
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
  have n : (cs acc).length = 2 := by simpa using congrArg List.length sh
  have v : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; omega
  change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code acc)) ((cs acc).get i) = _
  have hh : ((cs acc).get i).units.image (·.pattern) = if i.val = 0 then {1} else {3} := by
    rcases v with v | v <;> simp [v] at e ⊢ <;> exact e
  rw [SelectionPolicyConstruction.patterns,hh]
  rcases v with v|v <;> rw [v] <;> rfl

private theorem targets (acc : Account) (h : acc = ordinary ∨ acc = wide) :
    (pairs (menu input.fed acc)).map (fun z => (z.1.val,z.2)) =
      [(0,1),(1,if acc = ordinary then 2 else 3)] := by
  let z := menu input.fed acc
  have n : (cs acc).length = 2 := by simpa using congrArg List.length (shape acc (profiles acc h))
  have p (i : Fin (cs acc).length) : SelectionSurvivors.bestTied z i =
      [if i.val = 0 then 1 else if acc = ordinary then 2 else 3] := by
    have v : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; omega
    have st : (z.policies i).steps = (z.policies i).patterns.flatMap (code acc).steps := rfl
    unfold SelectionSurvivors.bestTied SelectionSurvivors.survivors SelectionSurvivors.lastKey
    rw [st,show (z.policies i).patterns = _ from patterns acc h i]
    rcases h with rfl|rfl
    · have fld : z.field = [⟨1,1⟩,⟨2,1⟩] := rfl
      rcases v with v|v <;> rw [v] <;> simp [code,SelectionFieldReading.Example.steps,
        SelectionStepLists.findOut,SelectionStepLists.gate,SelectionRankEvidence.rankStep,SelectionSurvivors.next,
        R20Step.applySelectionCascade,R20Step.applySelectionStep,fld,
        show (SelectionSurvivors.facts z 1).cone = 1 from rfl,show (SelectionSurvivors.facts z 2).cone = 0 from rfl,
        show (SelectionMissionField.facts (intake ordinary) 1).giraffe.status = .notReady from rfl,
        show (SelectionMissionField.facts (intake ordinary) 2).giraffe.status = .undetermined from rfl,
        Finset.sort_singleton,List.insertionSort]
    · have fld : z.field = [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩] := rfl
      rcases v with v|v <;> rw [v] <;> simp [code,SelectionFieldReading.Example.steps,
        SelectionStepLists.findOut,SelectionStepLists.gate,SelectionRankEvidence.rankStep,SelectionSurvivors.next,
        R20Step.applySelectionCascade,R20Step.applySelectionStep,fld,
        show (SelectionSurvivors.facts z 1).cone = 1 from rfl,show (SelectionSurvivors.facts z 2).cone = 0 from rfl,
        show (SelectionSurvivors.facts z 3).cone = 0 from rfl,
        show (SelectionMissionField.facts (intake wide) 1).giraffe.status = .notReady from rfl,
        show (SelectionMissionField.facts (intake wide) 2).giraffe.status = .undetermined from rfl,
        show (SelectionMissionField.facts (intake wide) 3).giraffe.status = .undetermined from rfl,
        show rankKey (intake wide) 2 = 1 from rfl,show rankKey (intake wide) 3 = 0 from rfl,
        Finset.sort_singleton,List.insertionSort]
      exact fun he => by cases he
  change (pairs z).map (fun u => (u.1.val,u.2)) = _
  simp only [pairs,p,List.map_flatMap,List.map_cons,List.map_nil]
  change (List.finRange (cs acc).length).flatMap (fun i => [(i.val,if i.val = 0 then 1 else if acc = ordinary then 2 else 3)]) = _
  rw [n]
  rfl

private theorem scores (acc : Account) (z : SelectionCascadeTrial.Menu (cs acc).length (SelectionMissionEvidence.Lookup String))
    (h : (acc = ordinary ∧ z = menu input.fed acc) ∨ (acc = wide ∧ z = WholeClickUnnamed.menu input.fed acc))
    (j : Fin (N z)) : score (expand z) j = some (.ok blockedValue) := by
  have ha : acc = ordinary ∨ acc = wide := h.imp And.left And.left
  have pair : (pairs z).map (fun v => (v.1.val,v.2)) = [(0,1),(1,if acc = ordinary then 2 else 3)] := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact targets acc ha
  have pos := List.mem_map_of_mem (f := fun v => (v.1.val,v.2)) (List.get_mem (pairs z) j)
  rw [pair,List.mem_cons,List.mem_singleton] at pos
  let p := z.policies ((pairs z).get j).1
  have pat : p.patterns = if ((pairs z).get j).1.val = 0 then [.prepareTheGround] else [.findOutBeforeBuilding] := by
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact patterns acc ha _
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  dsimp only
  have read : ∀ t, t = 1 ∨ t = (if acc = ordinary then 2 else 3) →
      (z.link t).bind z.reading = some R1ThreeAxesWitness.uniform ∧
      (z.feasible t).val = 2/3 ∧ pickEnding z.focus z.rel (some ⟨t,0⟩) = .focused := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> intro t ht
    · rw [if_pos rfl] at ht
      rcases ht with rfl|rfl <;> exact ⟨rfl,SelectionFeasibility.noSave,rfl⟩
    rw [if_neg (show wide ≠ ordinary by intro e; cases e)] at ht
    all_goals rcases ht with rfl|rfl <;> exact ⟨rfl,SelectionFeasibility.noSave,rfl⟩
  have g : z.C = SelectionFeasibility.preference := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  rw [g]
  have key : SelectionLumped.shape p (initialTokens (z.facts ((pairs z).get j).2))
      (pickEnding z.focus z.rel (some ⟨((pairs z).get j).2,0⟩))
      (SelectionR1.belowMass R1ThreeAxesWitness.uniform) = some (3/5,.focused,false,1) := by
    have e := read ((pairs z).get j).2 (pos.imp (fun q => (Prod.mk.inj q).2) (fun q => (Prod.mk.inj q).2))
    rw [e.2.2]
    rcases pos with q|q
    · rw [ (Prod.mk.inj q).2]
      rw [if_pos (Prod.mk.inj q).1] at pat
      have f : initialTokens (z.facts 1) = {cone,namedLaterItem} := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
      rw [f]
      obtain ⟨ps,steps⟩ := p
      change ps = _ at pat
      subst ps
      simp [SelectionLumped.shape,SelectionLumped.firing,SelectionBenefitScore.pat,interpret,mkPattern,
        CascadeTransition.guard,SelectionMissionReading.priorQ]
    · rw [(Prod.mk.inj q).2]
      rw [if_neg (by rw [(Prod.mk.inj q).1]; decide)] at pat
      have f : initialTokens (z.facts (if acc = ordinary then 2 else 3)) = {undetermined} := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [if_pos rfl]; rfl
        · rw [if_neg (by intro eq; cases eq)]; rfl
      rw [f]
      obtain ⟨ps,steps⟩ := p
      change ps = _ at pat
      subst ps
      simp [SelectionLumped.shape,SelectionLumped.firing,SelectionBenefitScore.pat,interpret,mkPattern,
        CascadeTransition.guard,SelectionMissionReading.priorQ]
  have e := read ((pairs z).get j).2 (pos.imp (fun q => (Prod.mk.inj q).2) (fun q => (Prod.mk.inj q).2))
  rw [e.2.1]
  cases l : z.link ((pairs z).get j).2 with
  | none => rw [l] at e; cases e.1
  | some k =>
    rw [l] at e
    have hk : z.reading k = some R1ThreeAxesWitness.uniform := e.1
    dsimp only
    rw [hk,Option.bind_some,key]
    change SelectionFeasibility.score SelectionFeasibility.preference (2/3) (3/5) .focused false 1 = _
    rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
    simp [blockedValue]

private theorem expense (acc : Account) (h : acc = ordinary ∨ acc = wide)
    (z : SelectionCascadeTrial.Menu (cs acc).length (SelectionMissionEvidence.Lookup String))
    (same : z.field = SelectionMissionField.field (intake acc) ∧ z.facts = SelectionMissionField.facts (intake acc))
    (size : N z = 2) : work z (code acc) ≤ input.fed.budget := by
  rw [SelectionRunRecord.Example.workEq,work,show (pairs z).length = 2 from size]
  unfold SelectionBoundedChoice.work SelectionCandidateReading.work
  have hp : SelectionCandidateReading.profiles SelectionFieldReading.Example.code z.facts z.field = [[1],[3]] := by
    rw [same.1,same.2]
    exact profiles acc h
  rw [SelectionCandidateReading.constructionWork,hp,SelectionCandidateReading.rows,SelectionCandidateReading.raw,hp,
    show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
  rw [same.1]
  change _ ≤ work (menu WholeClick.Example.raw wide) (code wide)
  have pair : (pairs (menu WholeClick.Example.raw wide)).length = 2 := by
    have e := targets wide (.inr rfl)
    change (pairs (menu input.fed wide)).length = 2
    simpa using congrArg List.length e
  rw [SelectionRunRecord.Example.workEq,work,pair]
  unfold SelectionBoundedChoice.work SelectionCandidateReading.work
  rw [SelectionCandidateReading.constructionWork,
    show SelectionCandidateReading.profiles SelectionFieldReading.Example.code
      (menu WholeClick.Example.raw wide).facts (menu WholeClick.Example.raw wide).field = [[1],[3]] from
        profiles wide (.inr rfl),SelectionCandidateReading.rows,SelectionCandidateReading.raw,
    show SelectionCandidateReading.profiles SelectionFieldReading.Example.code
      (menu WholeClick.Example.raw wide).facts (menu WholeClick.Example.raw wide).field = [[1],[3]] from
        profiles wide (.inr rfl),show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
  rcases h with rfl|rfl <;> decide +kernel

private theorem ordinaryStops : selected (run input.fed) = none := by
  have pair : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1),(1,2)] := by
    have t := targets ordinary (.inl rfl)
    rw [if_pos rfl] at t
    exact t
  have size : N m = 2 := by simpa using congrArg List.length pair
  have cost : work m (code ordinary) ≤ input.fed.budget := by
    exact expense ordinary (.inl rfl) m ⟨rfl,rfl⟩ size
  have ok : Admitted (expand m) := fun j => ⟨blockedValue, scores ordinary m (.inl ⟨rfl,rfl⟩) j⟩
  letI : NeZero (N m) := ⟨by omega⟩
  let E := Habit.uniform (DarkTower.AIF.Policy (Fin (N m)) 1)
  have eq (i j) : mass (expand m) ok E input.fed.β i = mass (expand m) ok E input.fed.β j := by
    have s (k) : score (expand m) k = some (.ok blockedValue) := scores ordinary m (.inl ⟨rfl,rfl⟩) k
    rw [SelectionCascadeTrial.taskMass _ _ _ _ _ s,SelectionCascadeTrial.taskMass _ _ _ _ _ s]
    simp [DarkTower.AIF.extendedPolicyPosterior,DarkTower.AIF.extendedPolicyWeight,E,Habit.uniform]
  have each (i) : SelectionDecision.eligible (expand m) stopG i :=
    ⟨by rw [forced]; rfl,_,scores ordinary m (.inl ⟨rfl,rfl⟩) i,blockedWin⟩
  let j : Fin (N m) := ⟨0,by omega⟩
  let k : Fin (N m) := ⟨1,by omega⟩
  have two : 1 < (SelectionDecision.tied (expand m) (keys m) ok E input.fed.β stopG).card := by
    have mem (i) : SelectionDecision.key (expand m) (keys m) i ∈
        SelectionDecision.tied (expand m) (keys m) ok E input.fed.β stopG :=
      Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,each i,fun u _ => (eq _ _).le⟩,rfl⟩
    have diff : SelectionDecision.key (expand m) (keys m) j ≠ SelectionDecision.key (expand m) (keys m) k := by
      intro h
      have e := (SelectionDecision.members (expand m) (keys m) j k).mp
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩)
      have e := e.1
      rw [forced,forced,Option.some.injEq] at e
      have id := congrArg (fun xs => xs[0]?) pair
      have id' := congrArg (fun xs => xs[1]?) pair
      rw [List.getElem?_map,List.getElem?_eq_getElem j.isLt] at id
      rw [List.getElem?_map,List.getElem?_eq_getElem k.isLt] at id'
      exact (by decide : (1:ℕ) ≠ 2) ((Prod.mk.inj (Option.some.inj id)).2.symm.trans
        (e.symm.trans (Prod.mk.inj (Option.some.inj id')).2))
    exact Finset.one_lt_card.mpr ⟨_,mem j,_,mem k,diff⟩
  have stop : SelectionRunRecord.stop input.fed ordinary = .ok stopG := (SelectionFeasibility.stops _).1
  rw [(SelectionRunRecord.finishValid _ _ field.1 (by decide +kernel) stop).1]
  change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun m (code ordinary) input.fed.β input.fed.draw input.fed.budget) = _
  rw [SelectionSurvivors.sameWithin _ _ _ _ _ cost stop,SelectionDecision.run,dif_neg (show N m ≠ 0 by omega),dif_pos ok,
    SelectionDecision.decide,if_neg (show (expand m).field ≠ [] from List.cons_ne_nil _ _),
    if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible (expand m) stopG i from ⟨j,each j⟩)),
    show input.fed.draw = none from rfl,SelectionDecision.drawAt,if_neg (show _ ≠ 1 from two.ne')]
  rfl

private theorem widerPicks : selected (WholeClickUnnamed.run input.fed) = some 1 := by
  have pair : (pairs w).map (fun z => (z.1.val,z.2)) = [(0,1),(1,3)] := by
    have t := targets wide (.inr rfl)
    rw [if_neg (show wide ≠ ordinary by intro e; cases e)] at t
    exact t
  have size : N w = 2 := by simpa using congrArg List.length pair
  have cost : work w (code wide) ≤ input.fed.budget := by
    exact expense wide (.inr rfl) w ⟨rfl,rfl⟩ size
  letI : NeZero (N w) := ⟨by omega⟩
  have ok : Admitted (expand w) := fun j => ⟨blockedValue, scores wide w (.inr ⟨rfl,rfl⟩) j⟩
  let j : Fin (N w) := ⟨0,by omega⟩
  have atId (i : Fin (N w)) : ((pairs w).get i).2 = if i.val = 0 then 1 else 3 := by
    have e := congrArg (fun xs => xs[i.val]?) pair
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
    have v : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; omega
    rcases v with v|v <;> simp [v] at e ⊢ <;> exact e.2
  have unique (i) : WholeClickUnnamed.named input.fed wide i ↔ i = j := by
    unfold WholeClickUnnamed.named
    rw [atId]
    by_cases h : i.val = 0
    · rw [if_pos h,show i = j from Fin.ext h]; exact iff_of_true (by decide +kernel) rfl
    · rw [if_neg h]; exact iff_of_false (by decide +kernel) (fun e => h (congrArg Fin.val e))
  have win : SelectionDecision.eligible (expand w) stopG j :=
    ⟨by rw [forced]; rfl,_,scores wide w (.inr ⟨rfl,rfl⟩) j,blockedWin⟩
  have priority : WholeClickUnnamed.priority (expand w) (WholeClickUnnamed.named input.fed wide) stopG :=
    ⟨j,(unique j).mpr rfl,win⟩
  have result := WholeClickUnnamed.Example.selects _ _ field.2 (by decide +kernel) rfl cost
    (List.cons_ne_nil _ _) ok j ⟨win,fun i _ => by
      by_cases h : i = j
      · rw [h]
      · exact (WholeClickUnnamed.unnamed_scores_lower _ _ _ ok _ priority ((unique j).mpr rfl)
          (mt (unique i).mp h)).le⟩
    (fun i ne h => ne ((unique i).mp (WholeClickUnnamed.namedWins _ _ _ ok _ priority h)))
  rw [atId j] at result
  exact result.1

/-- A prepares the ground. B and unnamed C compete for find-out.
C takes the rank slot in the wider menu. Without C the two named
alternatives tie and there is no draw. -/
theorem different :
    (∃ r t x s v act ps, WholeClickNaming.decide input = .work r t a x s v act ps) ∧
    WholeClick.click input NamedExample.reply = .noMission (run input.fed) := by
  refine ⟨?_,(WholeClick.noMission _ _ ordinaryStops).1⟩
  have fixed : WholeClickNaming.ready input = input := (WholeClickNaming.noChange input fun _ _ => rfl).1
  have mixed : ¬ ∀ x ∈ input.raw.roster, x.kind ≠ .none := fun h => h c (by simp [input]) rfl
  have found : WholeClickUnnamed.lookup input.fed 1 = some a := by rw [WholeClickUnnamed.lookup,field.2]; rfl
  let start := LifecycleStart.fromRow a (input.text "a") (by decide)
  rw [WholeClickNaming.decide,fixed,WholeClickUnnamed.Example.step input input.fed 1 a start
    (LifecycleClick.resume start none) mixed rfl widerPicks found (by decide) rfl rfl rfl rfl rfl]
  exact ⟨_,_,_,_,_,_,_,rfl⟩

end RankExample
end
end DarkTower.WarMachine.WholeClickSkim
