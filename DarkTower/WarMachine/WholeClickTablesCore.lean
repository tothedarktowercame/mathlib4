import DarkTower.WarMachine.WholeClickMove
import DarkTower.WarMachine.LifecycleStartChoiceCore
import DarkTower.WarMachine.LifecycleRequestChoiceCore
import DarkTower.WarMachine.LifecycleTrustChoice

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
  reviewLearning : LifecycleTrustChoice.LearningRecord := LifecycleTrustChoice.startLearning ∅
  reviewer : Option LifecycleTrustChoice.ReviewerVersion := none

def initial : Tables :=
  ⟨LifecycleStartLearning.initial, LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional,
    LifecycleRequestChoice.initial,LifecycleTrustChoice.startLearning ∅,none⟩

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
  LifecycleStartLearning.addAt c p v lo hi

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

/-- Use only the original saved judgment's version. The schedule chooses
which learner gets the receipt after its attribution has checked out. -/
def reviewCalls (scheduled : Finset LifecycleReviewerTable.Key) (m : MoveOn V) :
    List LifecycleTrustChoice.LearningCall :=
  (reviewerReceipts m).filterMap (LifecycleTrustChoice.versionedCall scheduled m.after)

def reviewerReplay (t : LifecycleTrustChoice.LearningRecord) (moves : List (MoveOn V)) :=
  LifecycleTrustChoice.learnAll t (moves.flatMap (reviewCalls t.scheduled))

theorem reviewerCut (t : LifecycleTrustChoice.LearningRecord) (xs ys : List (MoveOn V)) :
    reviewerReplay t (xs ++ ys) = reviewerReplay (reviewerReplay t xs) ys := by
  unfold reviewerReplay
  rw [LifecycleTrustChoice.learnAllSchedule, List.flatMap_append]
  simp only [LifecycleTrustChoice.learnAll, List.foldl_append]

theorem reviewerReplayOnce (t : LifecycleTrustChoice.LearningRecord) (moves : List (MoveOn V)) :
    reviewerReplay (reviewerReplay t moves) moves = reviewerReplay t moves := by
  unfold reviewerReplay
  rw [LifecycleTrustChoice.learnAllSchedule, LifecycleTrustChoice.learnAllOnce]

def trustCarry (t : LifecycleReviewerTrust.Table) (rs : List Receipt) :=
  LifecycleReviewerTrust.carry LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed t rs

/-- Replay the three live learners in trail order. -/
def replayLive (t : Tables) (moves : List (MoveOn V)) : Tables :=
  {t with
    starts := startReplay t.starts moves
    requests := LifecycleRequestChoice.carry LifecycleRequestTable.settings.2.2 t.requests
      (moves.filterMap requestReceipt)
    reviewLearning := reviewerReplay t.reviewLearning moves}

theorem replayLiveCut (t : Tables) (xs ys : List (MoveOn V)) :
    replayLive t (xs ++ ys) = replayLive (replayLive t xs) ys := by
  simp only [replayLive, startCut, List.filterMap_append, LifecycleRequestChoice.betweenClicks, reviewerCut]

def replay (t : Tables) (moves : List (MoveOn V)) : Tables :=
  {replayLive t moves with trust := trustCarry t.trust (moves.flatMap reviewerReceipts)}

end
end DarkTower.WarMachine.WholeClickTables

namespace DarkTower.WarMachine.WholeClickLearnedReadings
open LifecycleClick (SavedOn)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue)
open LifecycleTrustChoice (learned)
open SituatedTypingChoice.Forecast (pass passing)
open SituatedChancesChoice (Chance Chances)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The later fill of an ordinary addition uses the learned start only for
a fresh row, as in LifecycleStartChoice.requestChance. -/
def futureFill (starts : LifecycleStartLearning.Table) (s : SavedOn V) (id : String) : ℚ :=
  if LifecycleStartChoice.fresh s id then WholeClickTables.firstPrior starts
  else provisional.adequacy

theorem futureFillBounds (starts : LifecycleStartLearning.Table) (s : SavedOn V) (id : String) :
    0 ≤ futureFill starts s id ∧ futureFill starts s id ≤ 1 := by
  unfold futureFill
  split
  · exact LifecycleStartChoice.startBounds _ _ (by norm_num [LifecycleStartChoice.floor])
  · norm_num [provisional]

private theorem approvalBounds (z b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1) :
    0 ≤ LifecycleTrustChoice.approval z b ∧ LifecycleTrustChoice.approval z b ≤ 1 := by
  exact LifecycleTrustChoice.approvalBounds z b lo hi

/-- The same guarded approval as LifecycleTrustChoice, with the fill
component from LifecycleStartChoice. Named fits have no request factor. -/
def typingChance (starts : LifecycleStartLearning.Table) (reviewer : LifecycleTrustChoice.TrustRecord)
    (s : SavedOn V) (id : String) : Chance :=
  let b : ℚ := SituatedHandOver.bound (LifecycleClick.typingBelief s id)
  let f := futureFill starts s id
  let a := LifecycleTrustChoice.approval (learned reviewer) b
  have loB : (0 : ℝ) ≤ (SituatedHandOver.bound (LifecycleClick.typingBelief s id) : ℝ) := by
    exact_mod_cast le_max_left (0:ℚ) (min 1 (LifecycleClick.typingBelief s id))
  have hiB : (SituatedHandOver.bound (LifecycleClick.typingBelief s id) : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 (LifecycleClick.typingBelief s id))
  have ab : 0 ≤ a ∧ a ≤ 1 := approvalBounds _ _ loB hiB
  have fb := futureFillBounds starts s id
  have lo : (0:ℝ) ≤ f := by exact_mod_cast fb.1
  have hi : (f:ℝ) ≤ 1 := by exact_mod_cast fb.2
  have pb : 0 ≤ pass f ∧ pass f ≤ 1 := by rw [passing]; constructor <;> linarith
  ⟨a * pass f, mul_nonneg ab.1 pb.1, mul_le_one₀ ab.2 pb.1 pb.2⟩

def requestChance (starts : LifecycleStartLearning.Table) (requests : LifecycleRequestChoice.Table)
    (reviewer : LifecycleTrustChoice.TrustRecord) (s : SavedOn V) (id : String) : Chance :=
  let cover : ℝ := LifecycleRequestChoice.law requests.counts .full
  let typing := typingChance starts reviewer s id
  have b := LifecycleRequestChoice.lawBounds requests.counts .full
  have lo : (0 : ℝ) ≤ (LifecycleRequestChoice.law requests.counts .full : ℝ) := by
    exact_mod_cast b.1
  have hi : (LifecycleRequestChoice.law requests.counts .full : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast b.2
  ⟨cover * typing.val, mul_nonneg lo typing.property.1,
    mul_le_one₀ hi typing.property.1 typing.property.2⟩

/-- Use one bounded scalar for the model and the result writer. -/
def boundedAttempt (starts : LifecycleStartLearning.Table) (s : SavedOn V) (id : String) : ℚ :=
  SituatedHandOver.bound (WholeClickTables.attemptPrior starts s id)

theorem boundedAttemptBounds (starts : LifecycleStartLearning.Table) (s : SavedOn V) (id : String) :
    0 ≤ boundedAttempt starts s id ∧ boundedAttempt starts s id ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem boundedAttemptKeeps (starts : LifecycleStartLearning.Table) (s : SavedOn V) (id : String)
    (lo : 0 ≤ WholeClickTables.attemptPrior starts s id)
    (hi : WholeClickTables.attemptPrior starts s id ≤ 1) :
    boundedAttempt starts s id = WholeClickTables.attemptPrior starts s id := by
  simp [boundedAttempt,SituatedHandOver.bound,min_eq_right hi,max_eq_right lo]

/-- Only the reading for the selected reviewer version is supplied.
The review mark is a menu condition of the caller, not a probability. -/
def chances (starts : LifecycleStartLearning.Table) (requests : LifecycleRequestChoice.Table)
    (reviewer : LifecycleTrustChoice.TrustRecord) (fits : Catalogue V) (s : SavedOn V) : Chances fits :=
  { request := requestChance starts requests reviewer s
    typing := fun i => typingChance starts reviewer s (fits.get i).1.rowId
    fill := boundedAttempt starts s
    question := (LifecycleStartChoice.chances LifecycleStartChoice.floor starts.counts
      (by norm_num [LifecycleStartChoice.floor]) fits s).question
    review := (LifecycleTrustChoice.wholeChances fits s (learned reviewer)).review }

end
end DarkTower.WarMachine.WholeClickLearnedReadings

namespace DarkTower.WarMachine.WholeClickTables
open WholeClick (MoveOn)
open LifecycleClick (Action)
open LifecycleReviewerTable (Receipt)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def selectedReviewer (t : Tables) : LifecycleTrustChoice.TrustRecord :=
  t.reviewer.elim LifecycleTrustChoice.initial t.reviewLearning.book

def reviewerNamed (t : Option Tables) : Bool :=
  t.any fun tables => (selectedReviewer tables).named

@[simp] theorem reviewerNamedNone : reviewerNamed none = false := rfl
@[simp] theorem reviewerNamedInitial : reviewerNamed (some initial) = false := rfl

/-- Omit the projection when both rates are still at the starting
readings. A first result can be recorded with precisely the old save. -/
def reading (s : LifecycleClick.SavedOn V) (t : Option Tables) :
    Option LifecyclePreferenceTable.ChanceReadout :=
  t.bind fun tables =>
    let b := firstPrior tables.starts
    let cover := LifecycleRequestChoice.law tables.requests.counts .full
    if tables.reviewer = none ∧ b = 1/2 ∧ cover = 1 then none
    else
      let reviewer := selectedReviewer tables
      let z := LifecycleTrustChoice.learned reviewer
      let ch := LifecycleStartChoice.chances LifecycleStartChoice.floor tables.starts.counts
        (by norm_num [LifecycleStartChoice.floor]) (V := V) [] s
      let typing := match tables.reviewer with
        | none => ch.request
        | some _ => WholeClickLearnedReadings.typingChance tables.starts reviewer s
      some ⟨b, ⟨cover,LifecycleRequestChoice.lawBounds _ _⟩,
        ⟨LifecycleTrustChoice.readAgreement z, LifecycleTrustChoice.readAgreementBounds _⟩,
        (if tables.reviewer.isNone then ch.fill else WholeClickLearnedReadings.boundedAttempt tables.starts s),
        typing,ch.question,tables.reviewer.map (fun k => (k.reviewer,k.instructionsHash)),
        decide (z ≠ 1)⟩

@[simp] theorem readingNone (s : LifecycleClick.SavedOn V) :
    reading s none = none := rfl

@[simp] theorem readingInitial (s : LifecycleClick.SavedOn V) :
    reading s (some initial) = none := by
  simp only [reading, Option.bind_some]
  exact if_pos ⟨rfl,LifecycleStartChoice.seedStart,LifecycleRequestChoice.startCover⟩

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
      question := read.question
      review := if read.useReviewLaw then
        some (LifecycleTrustChoice.reviewLawAt read.reviewer.val read.reviewer.property)
        else none }

/-- A versioned live projection supplies the very same comparison as
the named readings proved separately for the Clojure entry point. -/
theorem sourceSelected (s : LifecycleClick.SavedOn V) (t : Tables) (k : LifecycleTrustChoice.ReviewerVersion)
    (picked : t.reviewer = some k) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some t) = some read) (fits : LifecycleFirstFit.Catalogue V) :
    source read fits = WholeClickLearnedReadings.chances
      t.starts t.requests (t.reviewLearning.book k) fits s := by
  simp only [reading,Option.bind_some,picked,Option.some_ne_none,false_and,if_false] at projected
  cases projected
  have book : selectedReviewer t = t.reviewLearning.book k := by simp [selectedReviewer,picked]
  rw [book]
  apply SituatedChancesChoice.Chances.ext
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [source,WholeClickLearnedReadings.chances,LifecycleTrustChoice.wholeChances]
    split_ifs <;> simp_all

theorem sourceAttemptBounded (s : LifecycleClick.SavedOn V) (t : Tables)
    (k : LifecycleTrustChoice.ReviewerVersion) (picked : t.reviewer = some k)
    (read : LifecyclePreferenceTable.ChanceReadout) (projected : reading s (some t) = some read)
    (id : String) : 0 ≤ read.attempt id ∧ read.attempt id ≤ 1 := by
  let ps : LifecycleFirstFit.Catalogue V := []
  have h := congrArg (fun ch : SituatedChancesChoice.Chances ps => ch.fill id)
    (sourceSelected s t k picked read projected ps)
  change read.attempt id = WholeClickLearnedReadings.boundedAttempt t.starts s id at h
  rw [h]
  exact WholeClickLearnedReadings.boundedAttemptBounds t.starts s id

def stampTyping (read : LifecyclePreferenceTable.ChanceReadout) (e : LifecycleClick.EntryOn V) :
    LifecycleClick.EntryOn V :=
  match e,read.reviewerVersion with
  | .typing b omitted said found covered words _, some (seat, hash) =>
    if seat = b.observation.evidence.judge then
      .typing (LifecycleTrustChoice.typingBreadcrumbAt read.reviewer.val b.before b.observation)
        omitted said found covered words (some (seat,hash))
    else e
  | _,_ => e

theorem stampedBelief (read : LifecyclePreferenceTable.ChanceReadout)
    (b : LifecycleHole.TypingBreadcrumb) (omitted found covered : Finset V)
    (said : LifecycleHole.TypingVerdict) (words seat hash : String)
    (version : read.reviewerVersion = some (seat,hash)) (judge : seat = b.observation.evidence.judge) :
    stampTyping read (.typing b omitted said found covered words : LifecycleClick.EntryOn V) =
      .typing (LifecycleTrustChoice.typingBreadcrumbAt read.reviewer.val b.before b.observation)
        omitted said found covered words (some (seat,hash)) := by
  simp [stampTyping,version,judge]

/-- At the seed the new provenance is already observable on the first
accepted typed entry, before any check could teach the reviewer. -/
theorem seededStampChangesEntry (read : LifecyclePreferenceTable.ChanceReadout)
    (b : LifecycleHole.TypingBreadcrumb) (omitted found covered : Finset V)
    (said : LifecycleHole.TypingVerdict) (words seat hash : String)
    (version : read.reviewerVersion = some (seat,hash)) (judge : seat = b.observation.evidence.judge) :
    stampTyping read (.typing b omitted said found covered words : LifecycleClick.EntryOn V) ≠
      .typing b omitted said found covered words := by
  rw [stampedBelief _ _ _ _ _ _ _ _ _ version judge]
  intro eq
  injection eq
  contradiction

/-- The selected reviewer is checked before keeping any result of the
ordinary or replacement writer. A different seat leaves the row as it was. -/
def reviewedTyping (action : Action) (verdict : LifecycleClick.VerdictOn V)
    (before after : LifecycleClick.SavedOn V) : LifecycleClick.SavedOn V :=
  match action, verdict, LifecycleClick.chanceReading before with
  | .typeHole .., .typing p _ _ _ _ _ judge, some read =>
    match read.reviewerVersion with
    | none => after
    | some (seat, _) =>
      let who := judge.getD p.judge
      if who ≠ seat then
        {before with trail := before.trail ++
          [.rejected action .wrongTypingReviewer (LifecycleClick.describe verdict)]}
      else {after with trail := after.trail.take before.trail.length ++
        (after.trail.drop before.trail.length).map (stampTyping read)}
  | _,_,_ => after

theorem wrongTypingReviewer (action : Action) (i : String) (key : String × String)
    (p : LifecyclePatternInput.FittedPattern V) (q receipt words : String)
    (v : LifecycleHole.TypingVerdict) (omitted : Finset V) (judge : Option String)
    (before after : LifecycleClick.SavedOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (seat hash : String) (typed : action = .typeHole i key)
    (projected : LifecycleClick.chanceReading before = some read)
    (selected : read.reviewerVersion = some (seat, hash)) (wrong : judge.getD p.judge ≠ seat) :
    let verdict := LifecycleClick.VerdictOn.typing p q receipt v omitted words judge
    reviewedTyping action verdict before after =
      {before with trail := before.trail ++
        [.rejected action .wrongTypingReviewer (LifecycleClick.describe verdict)]} := by
  subst action
  simp only [reviewedTyping, projected, selected, if_pos wrong]



/-- The shared ordinary writer takes the evidence judge from the typing
reply. Retyping calls the same writer after clearing the old statement. -/
theorem typingWriterEvidence (c : LifecycleClick.ViewOn V) (before : LifecycleClick.SavedOn V)
    (id : String) (key : String × String) (p : LifecyclePatternInput.FittedPattern V)
    (q receipt words : String) (d : LifecycleHole.TypingVerdict) (omitted : Finset V)
    (judge : Option String) (attempt : Option (String → ℚ)) (b : LifecycleHole.TypingBreadcrumb)
    (so ff cc : Finset V) (said : LifecycleHole.TypingVerdict) (ws : String)
    (pair : Option (String × String))
    (written : (LifecycleClick.apply c before (.typeHole id key)
      (.typing p q receipt d omitted words judge) attempt).trail =
      before.trail ++ [.typing b so said ff cc ws pair]) :
    b.observation.evidence.judge = judge.getD p.judge := by
  simp only [LifecycleClick.apply] at written
  split at written
  · split at written
    · simp only [LifecycleFirstFit.write,List.map_cons,List.map_nil,
        List.append_cancel_left_eq,List.cons.injEq,LifecycleClick.EntryOn.typing.injEq] at written
      rw [← written.1.1]
      rfl
    · simp at written
  · split at written <;> simp at written

/-- On an accepted typing, the entry uses the exact guarded, rounded
rational carried in the same live readout as the plan's likelihood. -/
theorem reviewedTypingWrites (i : String) (key : String × String)
    (p : LifecyclePatternInput.FittedPattern V) (q receipt words : String)
    (v : LifecycleHole.TypingVerdict) (omitted found covered : Finset V) (judge : Option String)
    (before after : LifecycleClick.SavedOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (seat hash : String) (b : LifecycleHole.TypingBreadcrumb)
    (projected : LifecycleClick.chanceReading before = some read)
    (selected : read.reviewerVersion = some (seat, hash))
    (right : judge.getD p.judge = seat)
    (evidence : b.observation.evidence.judge = seat)
    (written : after.trail = before.trail ++ [.typing b omitted v found covered words]) :
    let a := LifecycleClick.Action.typeHole i key
    let verdict := LifecycleClick.VerdictOn.typing p q receipt v omitted words judge
    reviewedTyping a verdict before after =
      {after with trail := before.trail ++ [.typing
        (LifecycleTrustChoice.typingBreadcrumbAt read.reviewer.val b.before b.observation)
        omitted v found covered words (some (seat,hash))]} := by
  simp only [reviewedTyping, projected, selected, if_neg (not_not_intro right), written,
    List.take_left,List.drop_left,List.map_cons,List.map_nil]
  rw [stampedBelief _ _ _ _ _ _ _ _ _ selected evidence.symm]



/-- For an accepted typed entry, the newest trail value and the next
reader's belief are the selected rate for an approval, its complement
for a refusal. The text test is the ordinary reader's test. -/
theorem carriedTypedBelief (s : LifecycleClick.SavedOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) (b : LifecycleHole.TypingBreadcrumb)
    (omitted found covered : Finset V) (said : LifecycleHole.TypingVerdict)
    (words seat hash : String)
    (same : ∃ r ∈ s.mission.rows, r.hole.id = b.before.id ∧
      b.observation.evidence.artifactRevision = r.hole.place.reading.contentHash) :
    let written := LifecycleTrustChoice.typingBreadcrumbAt read.reviewer.val b.before b.observation
    let t := {s with trail := s.trail ++ [.typing written omitted said found covered words (some (seat,hash))]}
    LifecycleClick.typingBelief t b.before.id = written.posteriorAdequate ∧
      written.posteriorAdequate = LifecycleTrustChoice.posteriorAt read.reviewer.val b.observation.verdict := by
  refine ⟨?_,rfl⟩
  simp [LifecycleClick.typingBelief,List.reverse_append,same]

theorem scoredReviewerAgreement (read : LifecyclePreferenceTable.ChanceReadout)
    (enabled : read.useReviewLaw = true) (fits : LifecycleFirstFit.Catalogue V) :
    ∃ law, (source read fits).review = some law ∧
      law.channel true .adequate = (read.reviewer.val : ℝ) ∧
      law.channel true .inadequate = 1 - (read.reviewer.val : ℝ) := by
  refine ⟨LifecycleTrustChoice.reviewLawAt read.reviewer.val read.reviewer.property,?_,rfl,rfl⟩
  simp [source,enabled]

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
    (seed : t.starts = LifecycleStartLearning.initial) (legacy : t.reviewer = none) (id : String) :
    read.attempt id = LifecycleClick.storedPrior s id := by
  simp only [reading,Option.bind_some] at projected
  split at projected
  · contradiction
  · cases projected
    simp only [legacy,Option.isNone_none,if_true]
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
    cases version : t.reviewer
    · simp [LifecycleStartChoice.chances,LifecycleStartChoice.prior,fresh,firstPrior]
    · have h := LifecycleStartChoice.startBounds LifecycleStartChoice.floor t.starts.counts
          (by norm_num [LifecycleStartChoice.floor])
      simp [WholeClickLearnedReadings.boundedAttempt,attemptPrior,LifecycleStartChoice.prior,
        fresh,firstPrior,SituatedHandOver.bound,h.2,max_eq_right h.1]

structure DroppedFirstLesson where
  savedPrior : ℚ
  tablePrior : ℚ

def droppedFirstLesson (t : LifecycleStartLearning.Table) (m : MoveOn V) :
    Option DroppedFirstLesson := do
  let r ← readFirst m
  let expected := firstPrior t
  if r.prior = expected then none else some ⟨r.prior,expected⟩

/-- The new readout uses exactly the table left by the preceding lesson.
A saved first result that carries this scored prior has no mismatch. -/
theorem nextProjectedFirstPrior (t : Tables) (moves : List (MoveOn V))
    (s : LifecycleClick.SavedOn V) (id : String) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some (replayLive t moves)) = some read)
    (fresh : LifecycleStartChoice.fresh s id = true)
    (m : MoveOn V) (r : FirstReading) (lesson : readFirst m = some r)
    (written : r.prior = read.attempt id) :
    r.prior = firstPrior (replayLive t moves).starts ∧
    droppedFirstLesson (replayLive t moves).starts m = none := by
  have same := written.trans (projectedFirstPrior _ _ _ _ projected fresh)
  exact ⟨same,by simp [droppedFirstLesson,lesson,same]⟩

/-- Notes have the same positions as the saved moves. -/
def firstLessonNotes (t : LifecycleStartLearning.Table) :
    List (MoveOn V) → List (Option DroppedFirstLesson)
  | [] => []
  | m :: ms => droppedFirstLesson t m :: firstLessonNotes (startReplay t [m]) ms

end
end DarkTower.WarMachine.WholeClickTables
