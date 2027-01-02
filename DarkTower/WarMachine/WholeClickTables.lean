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

variable {V : Type} [Fintype V] [DecidableEq V]

def atMove (t : Tables) (trace : TraceOn V) (k : ℕ) :=
  replay t (trace.moves.take k)

theorem replayCut (t : Tables) (xs ys : List (MoveOn V)) :
    replay t (xs ++ ys) = replay (replay t xs) ys := by
  simp only [replay,replayLive, List.flatMap_append, List.filterMap_append, startCut,
    trustCarry, LifecycleReviewerTrust.betweenClicks, LifecycleRequestChoice.betweenClicks, reviewerCut]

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
  simp only [replay,replayLive, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    firstTryOnce, reviewerOnce, requestOnce, reviewerReplayOnce]

theorem quiet (t : Tables) (m : MoveOn V)
    (start : readFirst m = none) (reviewer : reviewerReceipts m = [])
    (request : requestReceipt m = none) : replay t [m] = t := by
  cases t
  simp [replay,replayLive, startReplay, start, trustCarry, LifecycleReviewerTrust.carry, reviewer,
    request, LifecycleRequestChoice.carry, reviewerReplay, reviewCalls, LifecycleTrustChoice.learnAll]

theorem fitLeavesOtherTables (t : Tables) (m : MoveOn V) (id : String)
    (a : m.action = .fitRow id) :
    (replay t [m]).starts = t.starts ∧ (replay t [m]).trust = t.trust := by
  simp [replay,replayLive, startReplay, readFirst, LifecycleStartChoice.readFirst, startMove, a, reviewerReceipts, trustCarry, LifecycleReviewerTrust.carry]

theorem unanswered (t : Tables) (m : MoveOn V) (id : String) (a : m.action = .fitRow id)
    (silence : LifecycleRequestTable.reply m.before m.after m.action = none) :
    (replay t [m]).requests.counts = t.requests.counts := by
  by_cases grew : m.before.trail.length < m.after.trail.length
  · have read := unansweredReceipt m id a grew silence
    simpa [replay,replayLive, read, LifecycleRequestChoice.carry] using
      LifecycleRequestChoice.silentCounts LifecycleRequestTable.settings.2.2 t.requests
        ⟨(m.before.mission.entry.id,m.before.trail.length),none⟩ rfl
  · simp [replay,replayLive, noRequestReceipt m (Nat.le_of_not_gt grew), LifecycleRequestChoice.carry]

theorem wait (t : Tables) (trace : TraceOn V) (k : ℕ)
    (receipt : Option LifecycleCostLearning.Receipt) :
    atMove t {trace with wait := receipt} k = atMove t trace k := rfl

def clickAt (t : Tables) (record : ClickRecordOn V) (k : ℕ) :=
  match record with
  | .work _ _ _ trace => atMove t trace k
  | _ => t

/-- The saved prior and the table's prior at the point of the dropped lesson. -/
structure RecordedTables where
  tables : Tables
  firstLessons : List (Option DroppedFirstLesson)

def recordedAt (t : Tables) (record : ClickRecordOn V) (k : ℕ) : RecordedTables :=
  ⟨clickAt t record k, match record with
    | .work _ _ _ trace => firstLessonNotes t.starts (trace.moves.take k)
    | _ => []⟩

theorem recordedTables (t : Tables) (record : ClickRecordOn V) (k : ℕ) :
    (recordedAt t record k).tables = clickAt t record k := rfl

/-- The active checkpoint agrees on start and request learning. The
earlier unversioned trust table is kept only for the offline reader. -/
theorem recordedAtLive (i : ClickInputOn V) (record : ClickRecordOn V) (k : ℕ) :
    let read := recordedAt i.tables record k
    let live := WholeClick.liveTablesAt i record k true
    live.starts = read.tables.starts ∧ live.requests = read.tables.requests ∧
      WholeClick.liveLessonsAt i record k true = read.firstLessons ∧ live.trust = i.tables.trust := by
  cases record
  case work => exact ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp [WholeClick.liveTablesAt,WholeClick.liveLessonsAt,WholeClick.ClickRecordOn.moves,
    recordedAt,clickAt,replayLive,startReplay,LifecycleRequestChoice.carry,firstLessonNotes]

theorem recordedAtReview (i : ClickInputOn V) (record : ClickRecordOn V) (k : ℕ) :
    (WholeClick.liveTablesAt i record k true).reviewLearning =
      (recordedAt i.tables record k).tables.reviewLearning := by
  cases record
  case work => rfl
  all_goals simp [WholeClick.liveTablesAt,WholeClick.ClickRecordOn.moves,recordedAt,clickAt,
    replayLive,reviewerReplay,LifecycleTrustChoice.learnAll]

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
  rw [readExampleFirst, near.1, priorAsStored]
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


/-- The two-receipt save drops its stale floor readout at the boundary.
The one-receipt neighbour already offers the later attempt. -/
theorem borrowedAtBoundary {i : WholeClick.ClickInputOn (Fin 3)}
    (seed : i.costs.seen = ∅ ∧ i.preferences.lower.history.isEmpty) :
    ∃ (c : LifecycleClick.ViewOn (Fin 3)) (dirty near clean : LifecycleClick.SavedOn (Fin 3)),
      LifecycleClick.Action.attemptFill "later" ∉ LifecycleClick.actions c dirty ∧
      LifecycleClick.Action.attemptFill "later" ∈ LifecycleClick.actions c near ∧
      LifecycleClick.Action.attemptFill "later" ∈ LifecycleClick.actions c clean ∧
      WholeClick.working i dirty = clean ∧ WholeClick.working i clean = clean := by
  obtain ⟨near,miss,clean⟩ := LifecycleStartChoice.borrowedAtFloor
  refine ⟨_,_,_,_,miss,near,clean,?_,?_⟩
  all_goals
    rw [WholeClick.working,if_pos seed]
    all_goals rfl


end

end DarkTower.WarMachine.WholeClickTables
