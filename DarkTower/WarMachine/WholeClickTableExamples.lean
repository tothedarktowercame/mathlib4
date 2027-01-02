import DarkTower.WarMachine.WholeClickTableReceipt
import DarkTower.WarMachine.LifecycleStartChoice

/-! A constructed request lesson produced by the click itself. -/
namespace DarkTower.WarMachine.WholeClickTables.ClickExample

open WholeClick
open WholeClick.SplitExample (startInput firstClick firstTrace initialMove firstNote fit rowList reply)
open LifecycleSplit.Example.Refusal (listedStart view onList conditions narrowPattern)
open LifecycleRequestTable (Outcome)
open scoped Classical
noncomputable section

section StartThreshold

open LifecycleStartChoice (floor misses twoOffers)
open SituatedHandOver.Example (twoView)
open SituatedFitRow.Example (catalogue)

def firstTryHistory (n : ℕ) : Tables :=
  {initial with starts := LifecycleStartLearning.carry LifecycleStartLearning.initial (misses n)}

private theorem firstTryReading (n : ℕ) (positive : 1 ≤ n) (bounded : n ≤ 20) :
    ∃ read, reading twoOffers (some (firstTryHistory n)) = some read := by
  have below : firstPrior (firstTryHistory n).starts < 1/2 := by
    change LifecycleStartChoice.start floor
      (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses n)).counts < 1/2
    rw [LifecycleStartChoice.measuredPrefix n bounded]
    have fall := antitone_nat_of_succ_le
      (f := fun m => (LifecycleStartLearning.missSequence m).start) LifecycleStartLearning.missStartsFall
    exact lt_of_le_of_lt (fall positive) (by decide +kernel)
  have notSeed : ¬ ((firstTryHistory n).reviewer = none ∧ firstPrior (firstTryHistory n).starts = 1/2 ∧
      LifecycleRequestChoice.law (firstTryHistory n).requests.counts .full = 1) :=
    fun h => below.ne h.2.1
  simp only [reading,Option.bind_some,if_neg notSeed]
  exact ⟨_,rfl⟩

/-- At the verified first-failure crossover, the live hole comparison
turns to the old row instead of retrying a fresh one. -/
theorem firstTryThreshold :
    (∃ read, reading twoOffers (some (firstTryHistory 13)) = some read ∧
      SituatedChancesChoice.holeTies twoView catalogue twoOffers (source read catalogue) =
        {.attemptFill "another"}) ∧
    (∃ read, reading twoOffers (some (firstTryHistory 14)) = some read ∧
      SituatedChancesChoice.holeTies twoView catalogue twoOffers (source read catalogue) =
        {.attemptFill "other"}) := by
  obtain ⟨nearRead, nearProjected⟩ := firstTryReading 13 (by decide) (by decide +kernel)
  obtain ⟨changedRead, changedProjected⟩ := firstTryReading 14 (by decide) (by decide +kernel)
  exact ⟨⟨nearRead,nearProjected,
    (WholeClickLiveReadings.projectedHoles _ _ _ _ _ nearProjected rfl).trans LifecycleStartChoice.near⟩,
    ⟨changedRead,changedProjected,
      (WholeClickLiveReadings.projectedHoles _ _ _ _ _ changedProjected rfl).trans
        LifecycleStartChoice.changes.2⟩⟩

end StartThreshold

end
end DarkTower.WarMachine.WholeClickTables.ClickExample
