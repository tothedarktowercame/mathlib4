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

theorem chancesAtStart (fits : Catalogue V) (s : SavedOn V)
    (plain : LifecycleClick.chanceReading s = none)
    (valid : ∀ i, 0 ≤ LifecycleClick.storedPrior s i ∧ LifecycleClick.storedPrior s i ≤ 1) :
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
    exact (boundedAttemptKeeps _ _ _ (by simpa only [WholeClickTables.priorAsStored] using (valid i).1)
        (by simpa only [WholeClickTables.priorAsStored] using (valid i).2)).trans
      (WholeClickTables.priorAsToday s i plain)
  · have eq := congrArg (fun r : Chances fits => r.question) (LifecycleStartChoice.chancesAtSeed fits s plain)
    exact eq
  · change (LifecycleTrustChoice.wholeChances fits s (learned LifecycleTrustChoice.initial)).review = _
    rw [learnedAtStart, LifecycleTrustChoice.wholeChancesToday]

/-- The joined request column, with the other tables unread, is exactly the
request unit's supplied-chance record. -/
theorem requestOnly (requests : LifecycleRequestChoice.Table) (fits : Catalogue V) (s : SavedOn V)
    (plain : LifecycleClick.chanceReading s = none)
    (valid : ∀ i, 0 ≤ LifecycleClick.storedPrior s i ∧ LifecycleClick.storedPrior s i ≤ 1) :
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
    exact (boundedAttemptKeeps _ _ _ (by simpa only [WholeClickTables.priorAsStored] using (valid i).1)
        (by simpa only [WholeClickTables.priorAsStored] using (valid i).2)).trans
      (WholeClickTables.priorAsToday s i plain)
  · have eq := congrArg (fun r : Chances fits => r.question) (LifecycleStartChoice.chancesAtSeed fits s plain)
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

theorem questionAtSeedAnyTrust (requests : LifecycleRequestChoice.Table)
    (reviewer : TrustRecord) (fits : Catalogue V) (s : SavedOn V) (id : String) :
    ((chances WholeClickTables.initial.starts requests reviewer fits s).question id).val = 1/4 := by
  change LifecycleStartChoice.questionChance LifecycleStartChoice.floor LifecycleStartLearning.seed s id = 1/4
  rw [LifecycleStartChoice.questionChance,LifecycleStartChoice.seedStart]
  split
  · norm_num [SituatedTypingChoice.Forecast.chance,adequateValue,passing,provisional]
  · norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.chance,adequateValue,passing,provisional]

theorem planAtStart (s : SavedOn V) (v : LifecycleClick.ViewOn V)
    (patterns : WholeClick.Supply V) (fuel : Option ℕ) (plain : LifecycleClick.chanceReading s = none)
    (valid : ∀ i, 0 ≤ LifecycleClick.storedPrior s i ∧ LifecycleClick.storedPrior s i ≤ 1) :
    let read : SituatedChancesChoice.Source V := fun fits =>
      chances WholeClickTables.initial.starts WholeClickTables.initial.requests
        LifecycleTrustChoice.initial fits s
    WholeClick.plan s v patterns fuel (some read) = WholeClick.plan s v patterns fuel ∧
      WholeClick.compared s v patterns fuel (some read) = WholeClick.compared s v patterns fuel := by
  dsimp only
  have eq :
      (fun fits : Catalogue V => chances WholeClickTables.initial.starts
        WholeClickTables.initial.requests LifecycleTrustChoice.initial fits s) =
        (fun fits => SituatedChancesChoice.today fits s) := funext (fun fits => chancesAtStart fits s plain valid)
  rw [eq]
  exact WholeClick.planAtToday s v patterns fuel

/-- The selected version's score and writer read the same in-range
prior, even when the imported row's stored belief was out of range. -/
theorem boundedOnWorkingSave (t : WholeClickTables.Tables) (s : SavedOn V)
    (k : ReviewerVersion) (selected : t.reviewer = some k)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : WholeClickTables.reading s (some t) = some read)
    (fits : Catalogue V) (r : LifecycleHoleRows.Row) (listed : r ∈ s.mission.rows) :
    let before := WholeClickTables.attach s (some read)
    let scored := (SituatedChancesChoice.onSave fits before (WholeClickTables.source read fits)).fill r.hole.id
    let written := LifecycleClick.prior before (.attemptFill r.hole.id)
    scored = written ∧ 0 ≤ written ∧ written ≤ 1 := by
  dsimp only
  exact ⟨WholeClickTables.scoredAttachedPrior read fits s r listed, by
    rw [WholeClickTables.attachedPrior]
    exact WholeClickTables.sourceAttemptBounded s t k selected read projected r.hole.id⟩

export WholeClickTables (reviewCalls reviewerReplay reviewerCut)

/-- The live record leaves the audit table at its start when no checks
were scheduled for audit. -/
theorem auditAtStart (moves : List (MoveOn V)) :
    (reviewerReplay (LifecycleTrustChoice.startLearning ∅) moves).audit =
      LifecycleReviewerTable.initial :=
  LifecycleTrustChoice.frozenBeforeAudit _

/-- Starting the click at the seed does not keep the seed in force after
a measured miss. The legacy attempt prior of a separate fresh row is
still one half. This is a prefix of the existing constructed table case. -/
theorem firstFailureChangesReading (s : SavedOn V) (id : String)
    (birth : LifecycleStartLearning.recorded s id = some (1/2))
    (fresh : LifecycleStartChoice.fresh s id = true)
    (plain : LifecycleClick.chanceReading s = none) :
    let t := WholeClickTables.atMove WholeClickTables.initial WholeClickTables.Example.trace 3
    WholeClickTables.attemptPrior t.starts s id = 463/1000 ∧
      LifecycleClick.prior s (.attemptFill id) = 1/2 := by
  dsimp only
  constructor
  · simpa only [WholeClickTables.attemptPrior, LifecycleStartChoice.prior, fresh, if_true,
      WholeClickTables.firstPrior] using WholeClickTables.Example.changes.2.2.2.1
  · rw [LifecycleClick.priorWithoutReading _ _ plain]
    change (LifecycleStartLearning.recorded s id).getD provisional.adequacy = _
    rw [birth]
    rfl

end

end DarkTower.WarMachine.WholeClickLearnedReadings
