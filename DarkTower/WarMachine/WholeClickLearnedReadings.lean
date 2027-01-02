import DarkTower.WarMachine.WholeClickTables
import DarkTower.WarMachine.LifecycleTrustChoice

/-!
The readings a joined click needs from its machine tables. This file
supplies no menu or choice. It combines the three existing readings and
keeps the existing split question independent of reviewer trust.
-/
namespace DarkTower.WarMachine.WholeClickLearnedReadings

open scoped Classical
noncomputable section

open LifecycleClick (SavedOn)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue)
open LifecycleStartLearning (Table)
open LifecycleTrustChoice (TrustRecord LearningRecord ReviewerVersion learned)
open LifecycleReviewerTable (Key Receipt)
open SituatedTypingChoice.Forecast (adequateValue pass passing)
open SituatedChancesChoice (Chance Chances)
open WholeClick (MoveOn)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The later fill of an ordinary addition uses the learned start only for
a fresh row, as in LifecycleStartChoice.requestChance. -/
def futureFill (starts : Table) (s : SavedOn V) (id : String) : ℚ :=
  if LifecycleStartChoice.fresh s id then WholeClickTables.firstPrior starts
  else provisional.adequacy

theorem futureFillBounds (starts : Table) (s : SavedOn V) (id : String) :
    0 ≤ futureFill starts s id ∧ futureFill starts s id ≤ 1 := by
  unfold futureFill
  split
  · exact LifecycleStartChoice.startBounds _ _ (by norm_num [LifecycleStartChoice.floor])
  · norm_num [provisional]

private theorem approvalBounds (z b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1) :
    0 ≤ LifecycleTrustChoice.approval z b ∧ LifecycleTrustChoice.approval z b ≤ 1 := by
  obtain ⟨a,c⟩ := LifecycleTrustChoice.agreementBounds (LifecycleTrustChoice.effective z)
  simp only [LifecycleTrustChoice.approval, LifecycleReviewerTrust.symmetric,
    if_true, Bool.false_eq_true, if_false]
  constructor <;> nlinarith [mul_nonneg lo a, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr c),
    mul_nonneg lo (sub_nonneg.mpr c), mul_nonneg (sub_nonneg.mpr hi) a]

/-- The same guarded approval as LifecycleTrustChoice, with the fill
component from LifecycleStartChoice. Named fits have no request factor. -/
def typingChance (starts : Table) (reviewer : TrustRecord)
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

def requestChance (starts : Table) (requests : LifecycleRequestChoice.Table)
    (reviewer : TrustRecord) (s : SavedOn V) (id : String) : Chance :=
  let cover : ℝ := LifecycleRequestChoice.law requests.counts .full
  let typing := typingChance starts reviewer s id
  have b := LifecycleRequestChoice.lawBounds requests.counts .full
  have lo : (0 : ℝ) ≤ (LifecycleRequestChoice.law requests.counts .full : ℝ) := by
    exact_mod_cast b.1
  have hi : (LifecycleRequestChoice.law requests.counts .full : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast b.2
  ⟨cover * typing.val, mul_nonneg lo typing.property.1,
    mul_le_one₀ hi typing.property.1 typing.property.2⟩

/-- Only the reading for the selected reviewer version is supplied.
The review mark is a menu condition of the caller, not a probability. -/
def chances (starts : Table) (requests : LifecycleRequestChoice.Table)
    (reviewer : TrustRecord) (fits : Catalogue V) (s : SavedOn V) : Chances fits :=
  { request := requestChance starts requests reviewer s
    typing := fun i => typingChance starts reviewer s (fits.get i).1.rowId
    fill := WholeClickTables.attemptPrior starts s
    question := (LifecycleStartChoice.chances LifecycleStartChoice.floor starts.counts
      (by norm_num [LifecycleStartChoice.floor]) fits s).question
    review := (LifecycleTrustChoice.wholeChances fits s (learned reviewer)).review }

private theorem learnedAtStart : learned LifecycleTrustChoice.initial = 1 :=
  LifecycleReviewerTrust.startPrecision

theorem futureFillAtStart (s : SavedOn V) (id : String) :
    futureFill WholeClickTables.initial.starts s id = 1/2 := by
  unfold futureFill
  rw [show WholeClickTables.firstPrior WholeClickTables.initial.starts = 1/2 from
    LifecycleStartChoice.seedStart]
  split <;> rfl

theorem typingAtStart (s : SavedOn V) (id : String) :
    (typingChance WholeClickTables.initial.starts LifecycleTrustChoice.initial s id).val =
      SituatedHandOver.requestChance s id := by
  change LifecycleTrustChoice.approval (learned LifecycleTrustChoice.initial)
    (SituatedHandOver.bound (LifecycleClick.typingBelief s id)) *
    pass (futureFill WholeClickTables.initial.starts s id) = _
  rw [learnedAtStart]
  rw [futureFillAtStart, ← LifecycleTrustChoice.chanceReads, LifecycleTrustChoice.chanceToday]
  rfl

theorem chancesAtStart (fits : Catalogue V) (s : SavedOn V) :
    chances WholeClickTables.initial.starts WholeClickTables.initial.requests
      LifecycleTrustChoice.initial fits s = SituatedChancesChoice.today fits s := by
  apply Chances.ext
  · funext i
    apply Subtype.ext
    change (↑(LifecycleRequestChoice.law WholeClickTables.initial.requests.counts .full) : ℝ) *
      (typingChance WholeClickTables.initial.starts LifecycleTrustChoice.initial s i).val = _
    rw [show LifecycleRequestChoice.law WholeClickTables.initial.requests.counts .full = 1 from
      LifecycleRequestChoice.startCover, Rat.cast_one, one_mul, typingAtStart]
    rfl
  · funext i
    exact Subtype.ext (typingAtStart s _)
  · funext i
    exact WholeClickTables.priorAsToday s i
  · have eq := congrArg (fun r : Chances fits => r.question) (LifecycleStartChoice.chancesAtSeed fits s)
    exact eq
  · change (LifecycleTrustChoice.wholeChances fits s (learned LifecycleTrustChoice.initial)).review = _
    rw [learnedAtStart, LifecycleTrustChoice.wholeChancesToday]

/-- The joined request column, with the other tables unread, is exactly the
request unit's supplied-chance record. -/
theorem requestOnly (requests : LifecycleRequestChoice.Table) (fits : Catalogue V) (s : SavedOn V) :
    chances WholeClickTables.initial.starts requests LifecycleTrustChoice.initial fits s =
      LifecycleRequestChoice.learnedChances fits s requests.counts := by
  apply Chances.ext
  · funext i
    apply Subtype.ext
    change (↑(LifecycleRequestChoice.law requests.counts .full) : ℝ) *
      (typingChance WholeClickTables.initial.starts LifecycleTrustChoice.initial s i).val =
        LifecycleRequestTable.requestChance s i (LifecycleRequestChoice.law requests.counts .full)
    rw [typingAtStart, LifecycleRequestChoice.requestFactor]
  · funext i
    exact Subtype.ext (typingAtStart s _)
  · funext i
    exact WholeClickTables.priorAsToday s i
  · have eq := congrArg (fun r : Chances fits => r.question) (LifecycleStartChoice.chancesAtSeed fits s)
    exact eq
  · change (LifecycleTrustChoice.wholeChances fits s (learned LifecycleTrustChoice.initial)).review = _
    rw [learnedAtStart, LifecycleTrustChoice.wholeChancesToday]
    rfl

/-- The guarded reviewer changes the typing and request predictions,
but not the question about dividing the row. -/
theorem questionIgnoresTrust (starts : Table) (requests : LifecycleRequestChoice.Table)
    (r u : TrustRecord) (fits : Catalogue V) (s : SavedOn V) :
    (chances starts requests r fits s).question = (chances starts requests u fits s).question :=
  rfl

theorem planAtStart (s : SavedOn V) (v : LifecycleClick.ViewOn V)
    (patterns : WholeClick.Supply V) (fuel : Option ℕ) :
    let read : SituatedChancesChoice.Source V := fun fits =>
      chances WholeClickTables.initial.starts WholeClickTables.initial.requests
        LifecycleTrustChoice.initial fits s
    WholeClick.plan s v patterns fuel (some read) = WholeClick.plan s v patterns fuel ∧
      WholeClick.compared s v patterns fuel (some read) = WholeClick.compared s v patterns fuel := by
  dsimp only
  have eq :
      (fun fits : Catalogue V => chances WholeClickTables.initial.starts
        WholeClickTables.initial.requests LifecycleTrustChoice.initial fits s) =
        (fun fits => SituatedChancesChoice.today fits s) := funext (fun fits => chancesAtStart fits s)
  rw [eq]
  exact WholeClick.planAtToday s v patterns fuel

/-- The version is the one whose instructions were used at the original
judgment, supplied as a lookup keyed by that judgment. The reviewer's
identity itself comes from the independently checked receipt. -/
def reviewCalls (instructions : Key → String) (m : MoveOn V) :
    List LifecycleTrustChoice.LearningCall :=
  (WholeClickTables.reviewerReceipts m).map fun a =>
    .trust (⟨a.judgment.judge,instructions a.id⟩ : ReviewerVersion) a

def reviewerReplay (instructions : Key → String) (t : LearningRecord)
    (moves : List (MoveOn V)) :=
  LifecycleTrustChoice.learnAll t (moves.flatMap (reviewCalls instructions))

theorem reviewerCut (instructions : Key → String) (t : LearningRecord)
    (xs ys : List (MoveOn V)) :
    reviewerReplay instructions t (xs ++ ys) =
      reviewerReplay instructions (reviewerReplay instructions t xs) ys := by
  simp only [reviewerReplay, List.flatMap_append, LifecycleTrustChoice.learnAll, List.foldl_append]

theorem auditAtStart (instructions : Key → String) (moves : List (MoveOn V)) :
    (reviewerReplay instructions (LifecycleTrustChoice.startLearning ∅) moves).audit =
      LifecycleReviewerTable.initial :=
  LifecycleTrustChoice.frozenBeforeAudit _

/-- Starting the click at the seed does not keep the seed in force after
a measured miss. The legacy attempt prior of a separate fresh row is
still one half. This is a prefix of the existing constructed table case. -/
theorem firstFailureChangesReading (s : SavedOn V) (id : String)
    (birth : LifecycleStartLearning.recorded s id = some (1/2))
    (fresh : LifecycleStartChoice.fresh s id = true) :
    let t := WholeClickTables.atMove WholeClickTables.initial WholeClickTables.Example.trace 3
    WholeClickTables.attemptPrior t.starts s id = 51/110 ∧
      LifecycleClick.prior s (.attemptFill id) = 1/2 := by
  dsimp only
  constructor
  · simpa only [WholeClickTables.attemptPrior, LifecycleStartChoice.prior, fresh, if_true,
      WholeClickTables.firstPrior] using WholeClickTables.Example.changes.2.2.2.1
  · change (LifecycleStartLearning.recorded s id).getD provisional.adequacy = _
    rw [birth]
    rfl

end

end DarkTower.WarMachine.WholeClickLearnedReadings
