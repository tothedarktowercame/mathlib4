import DarkTower.WarMachine.WholeClickSkim
import DarkTower.WarMachine.LifecycleStartChoice
import DarkTower.WarMachine.LifecycleReviewerTrust
import DarkTower.WarMachine.LifecycleRequestChoice

/-!
# The tables read from the moves of a click

The saved move owns the before and after states. Replay reads those
states in the same order as the moves. This file supplies checkpoints
for the tables. It leaves the choice of a move to the caller.
-/

namespace DarkTower.WarMachine.WholeClickTables

open scoped Classical
noncomputable section

open WholeClick (MoveOn TraceOn ClickInputOn ClickRecordOn)
open LifecycleClick (Action)
open LifecycleReviewerTable (Receipt)

structure Tables where
  starts : LifecycleStartLearning.Table
  trust : LifecycleReviewerTrust.Table
  requests : LifecycleRequestChoice.Table

def initial : Tables :=
  ⟨LifecycleStartLearning.initial, LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional,
    LifecycleRequestChoice.initial⟩

/-- At the ruled start the two available readers give today's prior,
forecast and reviewer instrument. -/
theorem seedReaders {V : Type} [Fintype V] [DecidableEq V]
    (s : LifecycleClick.SavedOn V) (id : String) (truth word : Bool) :
    LifecycleStartLearning.prior initial.starts.counts s id =
        LifecycleClick.prior s (.attemptFill id) ∧
    LifecycleStartLearning.requestChance initial.starts.counts s id =
        SituatedHandOver.requestChance s id ∧
    LifecycleStartLearning.added initial.starts.counts = SituatedHandOver.added ∧
    LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      truth word =
        SituatedTypingChoice.channel truth (LifecycleReviewerTrust.word word) := by
  refine ⟨LifecycleStartLearning.atStart s id, (LifecycleStartLearning.initialForecast s id).1,
    (LifecycleStartLearning.initialForecast s id).2, ?_⟩
  change LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
    (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
      (LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional).rate) truth word = _
  rw [LifecycleReviewerTrust.startPrecision]
  exact LifecycleReviewerTrust.today truth word

theorem reviewerAtStart (prior : ℚ) (word : Bool) :
    LifecycleReviewerTrust.posterior LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      prior word =
        (LifecycleClick.update prior (LifecycleReviewerTrust.word word).asObservationValue : ℝ) := by
  change LifecycleReviewerTrust.posterior LifecycleReviewerTable.seed
    (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
      (LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional).rate) prior word = _
  rw [LifecycleReviewerTrust.startPrecision]
  exact LifecycleReviewerTrust.posteriorToday prior word

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An unanswered saved request still owns its appended position. A
move that wrote no request entry has no receipt in this table. -/
def requestReceipt (m : MoveOn V) : Option LifecycleRequestTable.Receipt :=
  match m.action with
  | .fitRow _ =>
    if m.before.trail.length < m.after.trail.length then
      some (LifecycleRequestTable.fromMove (m.before.mission.entry.id,m.before.trail.length)
        m.before m.after m.action)
    else none
  | _ => none

theorem requestAppended (m : MoveOn V) (r : LifecycleRequestTable.Receipt)
    (read : requestReceipt m = some r) :
    r.id.2 = m.before.trail.length ∧ m.before.trail.length < m.after.trail.length := by
  unfold requestReceipt at read
  split at read
  · split at read
    · rename_i grew
      have eq := Option.some.inj read
      exact ⟨(congrArg (fun r : LifecycleRequestTable.Receipt => r.id.2) eq).symm, grew⟩
    · contradiction
  · contradiction

/-- Two saved requests in order on one mission cannot use the same
batch position. The stored boundary, rather than a cost job, is the key. -/
theorem laterRequest (m n : MoveOn V) (r q : LifecycleRequestTable.Receipt)
    (first : requestReceipt m = some r) (second : requestReceipt n = some q)
    (order : m.after.trail.length ≤ n.before.trail.length) :
    r.id.2 < q.id.2 := by
  rw [(requestAppended m r first).1, (requestAppended n q second).1]
  exact (requestAppended m r first).2.trans_le order

theorem noRequestReceipt (m : MoveOn V)
    (same : m.after.trail.length ≤ m.before.trail.length) :
    requestReceipt m = none := by
  unfold requestReceipt
  split
  · exact if_neg (Nat.not_lt.mpr same)
  · rfl

theorem unansweredReceipt (m : MoveOn V) (id : String) (a : m.action = .fitRow id)
    (grew : m.before.trail.length < m.after.trail.length)
    (quiet : LifecycleRequestTable.reply m.before m.after m.action = none) :
    requestReceipt m = some ⟨(m.before.mission.entry.id,m.before.trail.length),none⟩ := by
  unfold requestReceipt
  rw [a, if_pos grew]
  change some (LifecycleRequestTable.Receipt.mk (m.before.mission.entry.id,m.before.trail.length)
    (LifecycleRequestTable.reply m.before m.after (.fitRow id))) = _
  rw [← a, quiet]


def startMove (m : MoveOn V) : LifecycleStartLearning.Move V :=
  ⟨m.action, m.before, m.after, m.receipt⟩

/-- The scored prior is already in the accepted fill. It is not the
row's birth number, nor is it reconstructed from a later table. -/
structure FirstReading where
  receipt : LifecycleStartLearning.Receipt
  prior : ℚ

def readFirst (m : MoveOn V) : Option FirstReading := do
  let receipt ← LifecycleStartChoice.readFirst (startMove m)
  let .fill _ _ prior .. ← m.after.trail[m.before.trail.length]? | none
  return ⟨receipt,prior⟩

theorem absentPrior (m : MoveOn V) (id : String) (row : LifecycleHoleRows.Row)
    (action : m.action = .attemptFill id)
    (found : (m.before.mission.rows.find? fun row => row.hole.id == id) = some row)
    (old : row.belief = none) (noResult : LifecycleStartChoice.hasOwnResult m.before id = false)
    (aligned : ∀ words o prior post parts audit,
      m.after.trail[m.before.trail.length]? = some (.fill words o prior post parts audit) →
        o.holeId = id) :
    (readFirst m).map FirstReading.receipt = LifecycleStartLearning.read (startMove m) := by
  have f : LifecycleStartChoice.fresh m.before id = true := by
    simp [LifecycleStartChoice.fresh, noResult, LifecycleStartLearning.recorded, found, old]
  cases saved : m.after.trail[m.before.trail.length]? with
  | none => simp [readFirst, LifecycleStartChoice.readFirst, action, found, f, startMove,
      LifecycleStartLearning.read, LifecycleStartLearning.Move.verdict, saved]
  | some e =>
    cases e <;> simp [readFirst, LifecycleStartChoice.readFirst, action, found, f, startMove,
      LifecycleStartLearning.read, LifecycleStartLearning.Move.verdict, saved, old]
    exact aligned _ _ _ _ _ _ saved

def firstPrior (t : LifecycleStartLearning.Table) :=
  LifecycleStartChoice.start LifecycleStartChoice.floor t.counts

def attemptPrior (t : LifecycleStartLearning.Table) (s : LifecycleClick.SavedOn V) (id : String) :=
  LifecycleStartChoice.prior LifecycleStartChoice.floor t.counts s id

theorem priorAsToday (s : LifecycleClick.SavedOn V) (id : String) :
    attemptPrior initial.starts s id = LifecycleClick.prior s (.attemptFill id) :=
  LifecycleStartChoice.priorAtSeed s id

theorem asToday (s : LifecycleClick.SavedOn V) (id : String) (truth word : Bool) :
    attemptPrior initial.starts s id = LifecycleClick.prior s (.attemptFill id) ∧
    LifecycleRequestTable.requestChance s id
      (LifecycleRequestChoice.law initial.requests.counts .full) =
        SituatedHandOver.requestChance s id ∧
    LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      truth word =
        SituatedTypingChoice.channel truth (LifecycleReviewerTrust.word word) := by
  refine ⟨priorAsToday s id, ?_, (seedReaders s id truth word).2.2.2⟩
  rw [show LifecycleRequestChoice.law initial.requests.counts .full = 1 from
    LifecycleRequestChoice.startCover]
  simpa only [Rat.cast_one] using LifecycleRequestTable.today s id

def addFirst (c : LifecycleStartLearning.Counts) (p : ℚ) (v : LifecycleTurn.ObservationValue)
    (lo : 0 ≤ p) (hi : p ≤ 1) : LifecycleStartLearning.Counts :=
  let q := LifecycleStartLearning.estimate p v
  let bounds := LifecycleStartLearning.estimateBounds p lo hi v
  ⟨c.yes + q, c.no + (1 - q), add_pos_of_pos_of_nonneg c.yesPos bounds.1,
    add_pos_of_pos_of_nonneg c.noPos (sub_nonneg.mpr bounds.2)⟩

private def newWhole (t : LifecycleStartLearning.Table) (r : LifecycleStartLearning.Receipt) : Prop :=
  r.key ∉ t.seen ∧ ∃ m, r.mark = some m ∧ m.id ∉ t.used ∧
    m.kind = .attemptFill ∧ m.level.isSome

/-- Preserve the existing rules for seen keys, cost receipts and missing
measurements. On a counted receipt use the prior stored with the result. -/
def updateFirst (t : LifecycleStartLearning.Table) (r : FirstReading) :=
  let recorded := LifecycleStartLearning.update t r.receipt
  if h : r.prior = firstPrior t ∧ 0 ≤ r.prior ∧ r.prior ≤ 1 then
    if newWhole t r.receipt then
      {recorded with counts := addFirst t.counts r.prior r.receipt.verdict h.2.1 h.2.2}
    else recorded
  else t

theorem readsPrior (t : LifecycleStartLearning.Table) (r : FirstReading)
    (prior : r.prior = firstPrior t) (lo : 0 ≤ r.prior) (hi : r.prior ≤ 1)
    (whole : newWhole t r.receipt) :
    (updateFirst t r).counts = addFirst t.counts r.prior r.receipt.verdict lo hi := by
  rw [updateFirst, dif_pos ⟨prior,lo,hi⟩, if_pos whole]

theorem priorMismatch (t : LifecycleStartLearning.Table) (r : FirstReading)
    (different : r.prior ≠ firstPrior t) : updateFirst t r = t :=
  dif_neg fun h => different h.1

theorem firstOnce (t : LifecycleStartLearning.Table) (r : FirstReading) :
    updateFirst (updateFirst t r) r = updateFirst t r := by
  by_cases h : r.prior = firstPrior t ∧ 0 ≤ r.prior ∧ r.prior ≤ 1
  · have key : r.receipt.key ∈ (updateFirst t r).seen := by
      unfold updateFirst
      rw [dif_pos h]
      split <;> exact LifecycleStartLearning.seenAfter t r.receipt
    have used : LifecycleStartLearning.update (updateFirst t r) r.receipt = updateFirst t r :=
      if_pos key
    nth_rw 1 [updateFirst]
    split
    · have notNew : ¬ newWhole (updateFirst t r) r.receipt := fun w => w.1 key
      rw [if_neg notNew]
      exact used
    · rfl
  · have eq : updateFirst t r = t := dif_neg h
    simp only [eq]

/-- The shared reader supplies the receipt. Replay checks its saved prior
against the ruled starting chance before spending the receipt. The
unguarded replay in LifecycleStartChoice has no saved-prior argument. -/
def startReplay (t : LifecycleStartLearning.Table) (ms : List (MoveOn V)) :=
  (ms.filterMap readFirst).foldl updateFirst t

theorem startCut (t : LifecycleStartLearning.Table) (xs ys : List (MoveOn V)) :
    startReplay t (xs ++ ys) = startReplay (startReplay t xs) ys := by
  simp only [startReplay, List.filterMap_append, List.foldl_append]


/-- Read independent checks whose result was saved by this fill.
The judgment and result positions are in the mission's saved trail. -/
def reviewerReceipts (m : MoveOn V) : List Receipt :=
  match m.action with
  | .attemptFill _ =>
    (LifecycleReviewerTable.fromSave m.after).filter
      fun r => decide (m.before.trail.length ≤ r.later)
  | _ => []

def trustCarry (t : LifecycleReviewerTrust.Table) (rs : List Receipt) :=
  LifecycleReviewerTrust.carry LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed t rs

def replay (t : Tables) (moves : List (MoveOn V)) : Tables :=
  ⟨startReplay t.starts moves,
    trustCarry t.trust (moves.flatMap reviewerReceipts),
    LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t.requests
      (moves.filterMap requestReceipt)⟩

def atMove (t : Tables) (trace : TraceOn V) (k : ℕ) :=
  replay t (trace.moves.take k)

theorem replayCut (t : Tables) (xs ys : List (MoveOn V)) :
    replay t (xs ++ ys) = replay (replay t xs) ys := by
  simp only [replay, List.flatMap_append, List.filterMap_append, startCut,
    trustCarry, LifecycleReviewerTrust.betweenClicks, LifecycleRequestChoice.betweenClicks]

theorem reads (t : Tables) (trace : TraceOn V) (k : ℕ) :
    (atMove t trace k).starts =
      startReplay t.starts (trace.moves.take k) ∧
    (atMove t trace k).trust =
      trustCarry t.trust ((trace.moves.take k).flatMap reviewerReceipts) ∧
    (atMove t trace k).requests =
      LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t.requests
        ((trace.moves.take k).filterMap requestReceipt) :=
  ⟨rfl, rfl, rfl⟩

/-- Continue with the remaining moves using the tables at the cut. -/
theorem resume (t : Tables) (trace : TraceOn V) (k : ℕ) :
    replay (atMove t trace k) (trace.moves.drop k) = replay t trace.moves := by
  rw [atMove, ← replayCut, List.take_append_drop]

theorem nextMove (t : Tables) (trace : TraceOn V) (k : ℕ) (m : MoveOn V)
    (entry : trace.moves[k]? = some m) :
    atMove t trace (k + 1) = replay (atMove t trace k) [m] := by
  rw [atMove, List.take_add_one, entry]
  exact replayCut t _ _

private theorem trustCarrySeen (t : LifecycleReviewerTrust.Table) (xs : List Receipt)
    (k : LifecycleReviewerTable.Key) (h : k ∈ t.seen ∨ k ∈ xs.map Receipt.id) :
    k ∈ (trustCarry t xs).seen := by
  induction xs generalizing t with
  | nil => simpa [trustCarry, LifecycleReviewerTrust.carry] using h
  | cons a xs ih =>
    change k ∈ (trustCarry
      (LifecycleReviewerTrust.update LifecycleReviewerTrust.provisional
        LifecycleReviewerTable.seed t a) xs).seen
    apply ih
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with old | same | later
    · left
      unfold LifecycleReviewerTrust.update
      split
      · exact old
      · exact Finset.mem_insert.mpr (Or.inr old)
    · left
      subst k
      unfold LifecycleReviewerTrust.update
      split
      · assumption
      · exact Finset.mem_insert_self _ _
    · exact Or.inr later

private theorem trustCarryAlreadySeen (t : LifecycleReviewerTrust.Table) (xs : List Receipt)
    (h : ∀ a ∈ xs, a.id ∈ t.seen) : trustCarry t xs = t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have seen := h a (List.mem_cons_self)
    have step : LifecycleReviewerTrust.update LifecycleReviewerTrust.provisional
        LifecycleReviewerTable.seed t a = t := if_pos seen
    change trustCarry (LifecycleReviewerTrust.update LifecycleReviewerTrust.provisional
      LifecycleReviewerTable.seed t a) xs = t
    rw [step]
    exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem reviewerOnce (t : LifecycleReviewerTrust.Table) (xs : List Receipt) :
    trustCarry (trustCarry t xs) xs = trustCarry t xs := by
  apply trustCarryAlreadySeen
  intro a ha
  exact trustCarrySeen t xs a.id (Or.inr (List.mem_map_of_mem ha))

theorem firstTryOnce (t : LifecycleStartLearning.Table) (m : MoveOn V) :
    startReplay (startReplay t [m]) [m] = startReplay t [m] := by
  cases h : readFirst m with
  | none => simp [startReplay, h]
  | some a => simpa [startReplay, h] using firstOnce t a

private theorem requestOnce (t : LifecycleRequestChoice.Table) (m : MoveOn V) :
    LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2
        (LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t
          ([m].filterMap requestReceipt)) ([m].filterMap requestReceipt) =
      LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t
        ([m].filterMap requestReceipt) := by
  cases h : requestReceipt m with
  | none => simp [h, LifecycleRequestChoice.carry]
  | some a => simpa [h, LifecycleRequestChoice.carry] using
      LifecycleRequestChoice.once LifecycleRequestTable.settings.2.2 t a

theorem once (t : Tables) (m : MoveOn V) :
    replay (replay t [m]) [m] = replay t [m] := by
  simp only [replay, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    firstTryOnce, reviewerOnce, requestOnce]

theorem quiet (t : Tables) (m : MoveOn V)
    (start : readFirst m = none) (reviewer : reviewerReceipts m = [])
    (request : requestReceipt m = none) : replay t [m] = t := by
  cases t
  simp [replay, startReplay, start, trustCarry, LifecycleReviewerTrust.carry, reviewer,
    request, LifecycleRequestChoice.carry]

theorem fitLeavesOtherTables (t : Tables) (m : MoveOn V) (id : String)
    (a : m.action = .fitRow id) :
    (replay t [m]).starts = t.starts ∧ (replay t [m]).trust = t.trust := by
  simp [replay, startReplay, readFirst, LifecycleStartChoice.readFirst, startMove, a, reviewerReceipts, trustCarry, LifecycleReviewerTrust.carry]

theorem unanswered (t : Tables) (m : MoveOn V) (id : String) (a : m.action = .fitRow id)
    (silence : LifecycleRequestTable.reply m.before m.after m.action = none) :
    (replay t [m]).requests.counts = t.requests.counts := by
  by_cases grew : m.before.trail.length < m.after.trail.length
  · have read := unansweredReceipt m id a grew silence
    simpa [replay, read, LifecycleRequestChoice.carry] using
      LifecycleRequestChoice.silentCounts LifecycleRequestTable.settings.2.2 t.requests
        ⟨(m.before.mission.entry.id,m.before.trail.length),none⟩ rfl
  · simp [replay, noRequestReceipt m (Nat.le_of_not_gt grew), LifecycleRequestChoice.carry]

theorem wait (t : Tables) (trace : TraceOn V) (k : ℕ)
    (receipt : Option LifecycleCostLearning.Receipt) :
    atMove t {trace with wait := receipt} k = atMove t trace k := rfl

def clickAt (t : Tables) (record : ClickRecordOn V) (k : ℕ) :=
  match record with
  | .work _ _ _ trace => atMove t trace k
  | _ => t

/-- The saved prior and the table's prior at the point of the dropped lesson. -/
structure DroppedFirstLesson where
  savedPrior : ℚ
  tablePrior : ℚ

def droppedFirstLesson (t : LifecycleStartLearning.Table) (m : MoveOn V) :
    Option DroppedFirstLesson := do
  let r ← readFirst m
  let expected := firstPrior t
  if r.prior = expected then none else some ⟨r.prior,expected⟩

/-- Notes have the same positions as the saved moves. -/
def firstLessonNotes (t : LifecycleStartLearning.Table) :
    List (MoveOn V) → List (Option DroppedFirstLesson)
  | [] => []
  | m :: ms => droppedFirstLesson t m :: firstLessonNotes (startReplay t [m]) ms

structure RecordedTables where
  tables : Tables
  firstLessons : List (Option DroppedFirstLesson)

def recordedAt (t : Tables) (record : ClickRecordOn V) (k : ℕ) : RecordedTables :=
  ⟨clickAt t record k, match record with
    | .work _ _ _ trace => firstLessonNotes t.starts (trace.moves.take k)
    | _ => []⟩

theorem recordedTables (t : Tables) (record : ClickRecordOn V) (k : ℕ) :
    (recordedAt t record k).tables = clickAt t record k := rfl

def machineAt (t : Tables) (i : WholeClick.ClickInput)
    (result : WholeClickSkim.Search Unit × Sum WholeClickNaming.Turn (WholeClickSkim.Record Unit))
    (k : ℕ) :=
  (WholeClickSkim.machineAt i result k, match result.2 with
    | .inl _ => t
    | .inr r => clickAt t r.work k)

def carryTo (t : Tables) (i : WholeClick.ClickInput)
    (result : WholeClickSkim.Search Unit × Sum WholeClickNaming.Turn (WholeClickSkim.Record Unit))
    (frame : Option (WholeClick.Frame Unit)) (clickId : Option String := none) :=
  (WholeClickSkim.carryTo i result frame clickId, (machineAt t i result WholeClick.plannedLength).2)

theorem namingKeepsTables (t : Tables) (i : WholeClick.ClickInput)
    (s : WholeClickSkim.Search Unit) (turn : WholeClickNaming.Turn) (k : ℕ) :
    (machineAt t i (s, .inl turn) k).2 = t := rfl

theorem skimKeepsTables (t : Tables) (i : WholeClick.ClickInput)
    (s u : WholeClickSkim.Search Unit) (record : WholeClickSkim.Record Unit) (k : ℕ) :
    (machineAt t i (s, .inr {record with search := s}) k).2 =
      (machineAt t i (u, .inr {record with search := u}) k).2 := rfl

theorem workTables (t : Tables) (i : WholeClick.ClickInput)
    (s : WholeClickSkim.Search Unit) (r : WholeClickSkim.Record Unit) (k : ℕ) :
    (machineAt t i (s, .inr r) k).2 = clickAt t r.work k := rfl

theorem carryStarts (t : Tables) (i : WholeClick.ClickInput)
    (result : WholeClickSkim.Search Unit × Sum WholeClickNaming.Turn (WholeClickSkim.Record Unit))
    (frame : Option (WholeClick.Frame Unit)) (id : Option String) :
    (carryTo t i result frame id).2 = (machineAt t i result WholeClick.plannedLength).2 := rfl

namespace Example

open LifecycleReviewerTable.Example (mismatch diagnosis)

private def x := PatternUse.Example.start
private def words := "first"

private def fitEntry : LifecycleClick.Entry :=
  .fitted (LifecycleClick.note (LifecycleClick.pattern x) words) .fits (some ∅)

def before : LifecycleClick.Saved :=
  LifecycleClick.state x (.typed words) (1/2) [.fitted
    (LifecycleClick.note (LifecycleClick.pattern x) words) .fits (some ∅),
    .typing PatternUse.Example.first]

private def audit : LifecycleClick.FillAudit :=
  { diagnosis .statement with typingAfter := some (1/2) }

def after : LifecycleClick.Saved :=
  LifecycleClick.state x (.typed words) (1/10)
    (before.trail ++ [.fill words mismatch (1/2) (1/10) [] (some audit)])

def fitMove : MoveOn Unit :=
  { action := .fitRow "initial"
    verdict := LifecycleClick.fitReply x words
    before := LifecycleClick.resume x none
    after := LifecycleClick.state x .untyped (1/2) [fitEntry] }

def typeMove : MoveOn Unit :=
  { action := .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))
    verdict := LifecycleClick.proposal x words .adequate
    before := fitMove.after
    after := before }

theorem libraryStarts :
    fitMove.after = LifecycleClick.fitted x words ∧
    typeMove.after = LifecycleClick.first x words :=
  ⟨(LifecycleClick.fittedOne x words).symm, (LifecycleClick.run_two x words).2.1.symm⟩

def fill (start : LifecycleClick.Saved) : MoveOn Unit :=
  { action := .attemptFill "initial"
    verdict := .fill words mismatch [] (some (diagnosis .statement).review)
    before := start
    after := after
    receipt := LifecycleCostLearning.receiptFor (.attemptFill "initial") "fill" (some .low) }

def trace : TraceOn Unit :=
  { moves := [fitMove,typeMove,fill before]
    last := after
    view := LifecycleClick.seen PatternUse.Example.start
    ending := .lengthReached 3 }

theorem storedHalf :
    LifecycleStartLearning.read (startMove (fill before)) = none :=
  LifecycleStartLearning.noSecond "initial" _ rfl (1/2) rfl

private theorem readExampleFirst :
    readFirst (fill before) =
      some ⟨⟨(before.mission.entry.id,"initial"),(fill before).receipt,.recordedMismatch⟩,1/2⟩ := by
  simp [readFirst, LifecycleStartChoice.readFirst, startMove, fill, before, after,
    LifecycleStartChoice.fresh, LifecycleStartChoice.hasOwnResult, LifecycleStartChoice.namesResult,
    LifecycleStartLearning.recorded, LifecycleClick.state, LifecycleStart.row]
  rfl

private theorem fitFull :
    requestReceipt fitMove = some ⟨(x.id,0),some .full⟩ := rfl

private theorem reviewerRate :
    (trustCarry initial.trust (reviewerReceipts (fill before))).rate =
      (trustCarry initial.trust LifecycleReviewerTrust.Example.faults).rate := rfl

private theorem takeFit : replay initial [fitMove] =
    {initial with
      requests := LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2
        initial.requests ⟨(x.id,0),some .full⟩} := rfl

private theorem takeType (t : Tables) : replay t [typeMove] = t :=
  quiet t typeMove rfl rfl rfl

private theorem noRequestOnFill (t : Tables) :
    (replay t [fill before]).requests = t.requests := rfl

private theorem requestCounts :
    (atMove initial trace 3).requests.counts.conc .full = 11 ∧
    (atMove initial trace 3).requests.counts.conc .part = 0 ∧
    (atMove initial trace 3).requests.counts.conc .noneFits = 0 := by
  change let t := (replay initial ([fitMove] ++ [typeMove] ++ [fill before])).requests
    t.counts.conc .full = 11 ∧ t.counts.conc .part = 0 ∧ t.counts.conc .noneFits = 0
  simp only [replayCut, takeFit, takeType, noRequestOnFill]
  norm_num [LifecycleRequestChoice.update, initial, LifecycleRequestChoice.initial,
    LifecycleRequestChoice.add, LifecycleRequestChoice.startCounts, LifecycleRequestTable.settings,
    show LifecycleRequestTable.Outcome.part ≠ .full by decide,
    show LifecycleRequestTable.Outcome.noneFits ≠ .full by decide]

/-- A constructed click with a library fit and typing, followed by the
reviewer fixture's independently diagnosed mismatch. A full reply grows
the request table's count even when its starting cover is already one. -/
theorem changes :
    (atMove initial trace 3).requests.counts.conc .full = 11 ∧
    (atMove initial trace 3).requests.counts.conc .part = 0 ∧
    (atMove initial trace 3).requests.counts.conc .noneFits = 0 ∧
    firstPrior (atMove initial trace 3).starts = 51/110 ∧
    0 < LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
      (atMove initial trace 3).trust.rate ∧
    LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
      (atMove initial trace 3).trust.rate ≤ 1/2 := by
  refine ⟨requestCounts.1, requestCounts.2.1, requestCounts.2.2, ?_, ?_⟩
  · change firstPrior (startReplay initial.starts [fill before]) = _
    unfold firstPrior LifecycleStartChoice.start
    simp only [startReplay, List.filterMap_cons, readExampleFirst,
      List.filterMap_nil, List.foldl_cons, List.foldl_nil]
    rw [readsPrior _ _ (by norm_num [firstPrior, LifecycleStartChoice.seedStart, initial,
      LifecycleStartLearning.initial, LifecycleStartLearning.initialValue.2.1])
      (by norm_num) (by norm_num)]
    · norm_num [addFirst, LifecycleStartLearning.firstReadings.1,
        LifecycleStartLearning.Counts.start, LifecycleStartLearning.Counts.raw,
        LifecycleStartLearning.Counts.total, LifecycleStartLearning.seed,
        LifecycleStartLearning.settings, LifecycleFirstStep.Defaults.provisional, LifecycleStartChoice.floor,
        initial, LifecycleStartLearning.initial, max_def]
    · refine ⟨by simp [initial, LifecycleStartLearning.initial], ⟨"fill",.attemptFill,.whole .low⟩,
        rfl, by simp [initial, LifecycleStartLearning.initial], rfl,rfl⟩
  · change 0 < LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
          (trustCarry initial.trust (reviewerReceipts (fill before))).rate ∧
        LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
          (trustCarry initial.trust (reviewerReceipts (fill before))).rate ≤ 1/2
    rw [reviewerRate]
    exact LifecycleReviewerTrust.Example.evidence

/-- The checkpoint before the fill has learned from the request only. -/
theorem near :
    (atMove initial trace 2).starts = initial.starts ∧
    (atMove initial trace 2).trust = initial.trust ∧
    (atMove initial trace 2).requests = (atMove initial trace 3).requests := by
  change (replay initial ([fitMove] ++ [typeMove])).starts = initial.starts ∧
    (replay initial ([fitMove] ++ [typeMove])).trust = initial.trust ∧
    (replay initial ([fitMove] ++ [typeMove])).requests =
      (replay initial ([fitMove] ++ [typeMove] ++ [fill before])).requests
  simp only [replayCut, takeFit, takeType, noRequestOnFill, and_self]

theorem connected :
    fitMove.after = typeMove.before ∧ typeMove.after = (fill before).before :=
  ⟨rfl,rfl⟩

theorem savedFirstPrior :
    (readFirst (fill before)).map FirstReading.prior =
      some (attemptPrior (atMove initial trace 2).starts before "initial") := by
  rw [readExampleFirst, near.1, priorAsToday]
  rfl

private def laterFill : MoveOn Unit :=
  let another (s : LifecycleClick.Saved) : LifecycleClick.Saved :=
    {s with mission := {s.mission with entry := {s.mission.entry with id := "another"}}}
  {fill before with
    before := another before
    after := another after
    receipt := LifecycleCostLearning.receiptFor (.attemptFill "initial") "next-fill" (some .low) }

private def exampleWork (saved : TraceOn Unit) : ClickRecordOn Unit :=
  .work (SelectionRunRecord.run WholeClick.Example.raw) "a" (.act (.fitRow "initial") [] []) saved

theorem droppedStalePrior :
    let t := atMove initial trace 3
    let record := recordedAt t (exampleWork {trace with moves := [laterFill], last := laterFill.after}) 1
    record.tables.starts = t.starts ∧ record.firstLessons = [some ⟨1/2,51/110⟩] := by
  have read : readFirst laterFill =
      some ⟨⟨("another","initial"),laterFill.receipt,.recordedMismatch⟩,1/2⟩ := by
    simp [readFirst, LifecycleStartChoice.readFirst, startMove, laterFill, fill, before, after,
      LifecycleStartChoice.fresh, LifecycleStartChoice.hasOwnResult, LifecycleStartChoice.namesResult,
      LifecycleStartLearning.recorded, LifecycleClick.state, LifecycleStart.row]
    rfl
  change startReplay (atMove initial trace 3).starts [laterFill] = _ ∧
    [droppedFirstLesson (atMove initial trace 3).starts laterFill] = _
  have expected := changes.2.2.2.1
  have different : (1/2 : ℚ) ≠ 51/110 := by norm_num
  constructor
  · simp only [startReplay, List.filterMap_cons, read, List.filterMap_nil,
      List.foldl_cons, List.foldl_nil]
    exact priorMismatch _ _ (by simpa only [expected] using different)
  · norm_num [droppedFirstLesson, read, expected]

theorem noFirstLessonNote :
    let record := recordedAt initial (exampleWork trace) 2
    record.firstLessons = [none,none] := rfl

theorem matchingFirstLesson :
    let record := recordedAt initial (exampleWork trace) 3
    firstPrior record.tables.starts = 51/110 ∧ record.firstLessons = [none,none,none] := by
  refine ⟨changes.2.2.2.1, ?_⟩
  change [none,none,droppedFirstLesson initial.starts (fill before)] = _
  simp [droppedFirstLesson, readExampleFirst, firstPrior, LifecycleStartChoice.seedStart, initial,
    LifecycleStartLearning.initial]

/-- The example is a constructed record, so this lets the same checkpoint
operation supply its next input without running a different choice. -/
def finalRecord : WholeClickSkim.Search Unit ×
    Sum WholeClickNaming.Turn (WholeClickSkim.Record Unit) :=
  let search : WholeClickSkim.Search Unit := ⟨WholeClick.Example.i₁,[],[]⟩
  (search, .inr ⟨search,[],none,exampleWork trace⟩)

theorem nextStarts :
    (carryTo initial WholeClick.Example.i₁ finalRecord none).2 = atMove initial trace 3 :=
  rfl

end Example


end

end DarkTower.WarMachine.WholeClickTables
