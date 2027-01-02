import DarkTower.WarMachine.WholeClickMove
import DarkTower.WarMachine.LifecycleStartChoiceCore
import DarkTower.WarMachine.LifecycleRequestChoiceCore
import DarkTower.WarMachine.LifecycleReviewerTrust

/-! Read and advance the machine tables from saved moves, below the click loop. -/
namespace DarkTower.WarMachine.WholeClickTables
open scoped Classical
noncomputable section
open WholeClick (MoveOn)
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
theorem seedReadersStored {V : Type} [Fintype V] [DecidableEq V]
    (s : LifecycleClick.SavedOn V) (id : String) (truth word : Bool) :
    LifecycleStartLearning.prior initial.starts.counts s id =
        LifecycleClick.storedPrior s id ∧
    LifecycleStartLearning.requestChance initial.starts.counts s id =
        SituatedHandOver.requestChance s id ∧
    LifecycleStartLearning.added initial.starts.counts = SituatedHandOver.added ∧
    LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      truth word =
        SituatedTypingChoice.channel truth (LifecycleReviewerTrust.word word) := by
  refine ⟨LifecycleStartLearning.atStartStored s id, (LifecycleStartLearning.initialForecast s id).1,
    (LifecycleStartLearning.initialForecast s id).2, ?_⟩
  change LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
    (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional
      (LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional).rate) truth word = _
  rw [LifecycleReviewerTrust.startPrecision]
  exact LifecycleReviewerTrust.today truth word
theorem seedReaders {V : Type} [Fintype V] [DecidableEq V]
    (s : LifecycleClick.SavedOn V) (id : String) (truth word : Bool)
    (plain : LifecycleClick.chanceReading s = none) :
    LifecycleStartLearning.prior initial.starts.counts s id =
        LifecycleClick.prior s (.attemptFill id) ∧
    LifecycleStartLearning.requestChance initial.starts.counts s id =
        SituatedHandOver.requestChance s id ∧
    LifecycleStartLearning.added initial.starts.counts = SituatedHandOver.added ∧
    LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      truth word =
        SituatedTypingChoice.channel truth (LifecycleReviewerTrust.word word) := by
  rw [LifecycleClick.priorWithoutReading _ _ plain]
  exact seedReadersStored s id truth word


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

theorem priorAsStored (s : LifecycleClick.SavedOn V) (id : String) :
    attemptPrior initial.starts s id = LifecycleClick.storedPrior s id :=
  LifecycleStartChoice.priorAtSeedStored s id

theorem priorAsToday (s : LifecycleClick.SavedOn V) (id : String)
    (plain : LifecycleClick.chanceReading s = none) :
    attemptPrior initial.starts s id = LifecycleClick.prior s (.attemptFill id) :=
  (priorAsStored s id).trans (LifecycleClick.priorWithoutReading s id plain).symm

theorem asToday (s : LifecycleClick.SavedOn V) (id : String) (truth word : Bool)
    (plain : LifecycleClick.chanceReading s = none) :
    attemptPrior initial.starts s id = LifecycleClick.prior s (.attemptFill id) ∧
    LifecycleRequestTable.requestChance s id
      (LifecycleRequestChoice.law initial.requests.counts .full) =
        SituatedHandOver.requestChance s id ∧
    LifecycleReviewerTrust.tempered LifecycleReviewerTable.seed
      (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional initial.trust.rate)
      truth word =
        SituatedTypingChoice.channel truth (LifecycleReviewerTrust.word word) := by
  refine ⟨priorAsToday s id plain, ?_, (seedReaders s id truth word plain).2.2.2⟩
  rw [show LifecycleRequestChoice.law initial.requests.counts .full = 1 from
    LifecycleRequestChoice.startCover]
  simpa only [Rat.cast_one] using LifecycleRequestTable.today s id


def addFirst (c : LifecycleStartLearning.Counts) (p : ℚ) (v : LifecycleTurn.ObservationValue)
    (lo : 0 ≤ p) (hi : p ≤ 1) : LifecycleStartLearning.Counts :=
  let q := LifecycleStartLearning.estimate p v
  let bounds := LifecycleStartLearning.estimateBounds p lo hi v
  ⟨c.yes + q, c.no + (1 - q), add_pos_of_pos_of_nonneg c.yesPos bounds.1,
    add_pos_of_pos_of_nonneg c.noPos (sub_nonneg.mpr bounds.2)⟩

def newWhole (t : LifecycleStartLearning.Table) (r : LifecycleStartLearning.Receipt) : Prop :=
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

/-- The two enabled learners. The reviewer table travels with them at
its start. The earlier reviewer replay remains an independent table reader. -/
def replayLive (t : Tables) (moves : List (MoveOn V)) : Tables :=
  {t with
    starts := startReplay t.starts moves
    requests := LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t.requests
      (moves.filterMap requestReceipt)}

theorem replayLiveCut (t : Tables) (xs ys : List (MoveOn V)) :
    replayLive t (xs ++ ys) = replayLive (replayLive t xs) ys := by
  simp only [replayLive, startCut, List.filterMap_append, LifecycleRequestChoice.betweenClicks]

def replay (t : Tables) (moves : List (MoveOn V)) : Tables :=
  {replayLive t moves with trust := trustCarry t.trust (moves.flatMap reviewerReceipts)}

/-- Omit the projection when both rates are still at the starting
readings. A first result can be recorded with precisely the old save. -/
def reading (s : LifecycleClick.SavedOn V) (t : Option Tables) :
    Option LifecyclePreferenceTable.ChanceReadout :=
  t.bind fun tables =>
    let b := firstPrior tables.starts
    let cover := LifecycleRequestChoice.law tables.requests.counts .full
    if b = 1/2 ∧ cover = 1 then none
    else
      let ch := LifecycleStartChoice.chances LifecycleStartChoice.floor tables.starts.counts
        (by norm_num [LifecycleStartChoice.floor]) (V := V) [] s
      some ⟨b, ⟨cover,LifecycleRequestChoice.lawBounds _ _⟩,
        ⟨_,rfl⟩, ch.fill,ch.request,ch.question⟩

@[simp] theorem readingNone (s : LifecycleClick.SavedOn V) :
    reading s none = none := rfl

@[simp] theorem readingInitial (s : LifecycleClick.SavedOn V) :
    reading s (some initial) = none := by
  simp only [reading, Option.bind_some]
  exact if_pos ⟨LifecycleStartChoice.seedStart,LifecycleRequestChoice.startCover⟩

def source (read : LifecyclePreferenceTable.ChanceReadout) : SituatedChancesChoice.Source V :=
  fun fits =>
    { request := fun i =>
        let q := read.typing i
        have lo : (0 : ℝ) ≤ (read.cover.val : ℝ) := by exact_mod_cast read.cover.property.1
        have hi : (read.cover.val : ℝ) ≤ 1 := by exact_mod_cast read.cover.property.2
        ⟨(read.cover.val : ℝ) * q.val, mul_nonneg lo q.property.1,
          mul_le_one₀ hi q.property.1 q.property.2⟩
      typing := fun i => read.typing (fits.get i).1.rowId
      fill := read.attempt
      question := read.question }

def attach (s : LifecycleClick.SavedOn V) (read : Option LifecyclePreferenceTable.ChanceReadout) :
    LifecycleClick.SavedOn V :=
  match read with
  | none => s
  | some _ =>
    {s with current := some {s.current.getD LifecyclePreferenceTable.startReadout with chances := read}}

@[simp] theorem attachNone (s : LifecycleClick.SavedOn V) : attach s none = s := rfl

/-- The projection depends on the rows and their trail, not on an earlier
projection in the transient field. -/
theorem readingAttach (s : LifecycleClick.SavedOn V) (r : Option LifecyclePreferenceTable.ChanceReadout)
    (tables : Option Tables) :
    reading (attach s r) tables = reading s tables := by
  cases r <;> rfl

def fromCarrier (s : LifecycleClick.SavedOn V) (enabled : Option LifecyclePreferenceTable.ChanceReadout) :=
  enabled.bind fun _ => LifecycleClick.chanceReading s

@[simp] theorem fromAttach (s : LifecycleClick.SavedOn V) (r : Option LifecyclePreferenceTable.ChanceReadout) :
    fromCarrier (attach s r) r = r := by cases r <;> rfl

theorem attachedPrior (s : LifecycleClick.SavedOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (id : String) : LifecycleClick.prior (attach s (some read)) (.attemptFill id) = read.attempt id :=
  LifecycleClick.priorWithReading _ _ read rfl

/-- The explicit writer argument on the live path is the attached prior,
so the ordinary writer on the attached save gives the identical result. -/
theorem applyAttached (s : LifecycleClick.SavedOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (c : LifecycleClick.ViewOn V) (a : LifecycleClick.Action) (v : LifecycleClick.VerdictOn V) :
    LifecycleClick.apply c (attach s (some read)) a v (some read.attempt) =
      LifecycleClick.apply c (attach s (some read)) a v := by
  rw [show read.attempt = fun i => LifecycleClick.prior (attach s (some read)) (.attemptFill i)
    from funext fun i => (attachedPrior s read i).symm]
  exact LifecycleClick.applyAtToday c _ _ _

theorem projectedSeedAttempt (t : Tables) (s : LifecycleClick.SavedOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) (projected : reading s (some t) = some read)
    (seed : t.starts = LifecycleStartLearning.initial) (id : String) :
    read.attempt id = LifecycleClick.storedPrior s id := by
  simp only [reading,Option.bind_some] at projected
  split at projected
  · contradiction
  · cases projected
    change attemptPrior t.starts s id = _
    rw [seed]
    exact priorAsStored s id

def nextTables (t : Option Tables) (m : MoveOn V) :=
  t.map fun state => replayLive state [m]

def attemptReadings (t : Option Tables) : List (MoveOn V) → List (Option (String → ℚ))
  | [] => []
  | m :: ms => ((reading m.before t).map (·.attempt)) :: attemptReadings (nextTables t m) ms

theorem attachedDelivered (s : LifecycleClick.SavedOn V) (r : Option LifecyclePreferenceTable.ChanceReadout) :
    LifecycleClick.delivered (attach s r) = LifecycleClick.delivered s := by cases r <;> rfl

/-- The scored hole and the writer share the projected prior on any row
that can execute an attempt. -/
theorem scoredPrior (read : LifecyclePreferenceTable.ChanceReadout)
    (fits : LifecycleFirstFit.Catalogue V) (s : LifecycleClick.SavedOn V) (r : LifecycleHoleRows.Row)
    (listed : r ∈ s.mission.rows) :
    (SituatedChancesChoice.onSave fits s (source read fits)).fill r.hole.id =
      read.attempt r.hole.id := by
  have named : r.hole.id ∈ s.mission.rows.map (·.hole.id) :=
    List.mem_map.mpr ⟨r,listed,rfl⟩
  simp only [SituatedChancesChoice.onSave,if_pos named]
  all_goals rfl

theorem scoredAttachedPrior (read : LifecyclePreferenceTable.ChanceReadout)
    (fits : LifecycleFirstFit.Catalogue V) (s : LifecycleClick.SavedOn V) (r : LifecycleHoleRows.Row)
    (listed : r ∈ s.mission.rows) :
    (SituatedChancesChoice.onSave fits (attach s (some read)) (source read fits)).fill r.hole.id =
      LifecycleClick.prior (attach s (some read)) (.attemptFill r.hole.id) :=
  (scoredPrior read fits (attach s (some read)) r listed).trans
    (attachedPrior s read r.hole.id).symm

/-- The scored request reads the cover and the typing component of the
same projection kept in the move's before state. -/
theorem scoredRequest (read : LifecyclePreferenceTable.ChanceReadout)
    (fits : LifecycleFirstFit.Catalogue V) (s : LifecycleClick.SavedOn V) (r : LifecycleHoleRows.Row)
    (listed : r ∈ s.mission.rows) :
    ((SituatedChancesChoice.onSave fits s (source read fits)).request r.hole.id).val =
      (read.cover.val : ℝ) * (read.typing r.hole.id).val := by
  have named : r.hole.id ∈ s.mission.rows.map (·.hole.id) :=
    List.mem_map.mpr ⟨r,listed,rfl⟩
  simp only [SituatedChancesChoice.onSave,if_pos named]
  all_goals rfl

/-- Learning about requests does not change the rate of a named fit in
hand. Both forecasts read the same underlying typing component. -/
theorem scoredTyping (read : LifecyclePreferenceTable.ChanceReadout)
    (fits : LifecycleFirstFit.Catalogue V) (s : LifecycleClick.SavedOn V)
    (j : SituatedMissionTrial.I fits) :
    (SituatedChancesChoice.onSave fits s (source read fits)).typing j =
      read.typing (fits.get j).1.rowId := rfl

/-- On a first result the posterior update consumes the same prior which
the table rereads from the new trail entry. -/
theorem projectedFirstPrior (t : Tables) (s : LifecycleClick.SavedOn V)
    (i : String) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some t) = some read) (fresh : LifecycleStartChoice.fresh s i = true) :
    read.attempt i = firstPrior t.starts := by
  simp only [reading,Option.bind_some] at projected
  split at projected
  · contradiction
  · cases projected
    simp [LifecycleStartChoice.chances,LifecycleStartChoice.prior,fresh,firstPrior]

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

end
end DarkTower.WarMachine.WholeClickTables
