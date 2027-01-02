import DarkTower.WarMachine.WholeClickSplit
import DarkTower.WarMachine.WholeClickLearningProofs
import DarkTower.WarMachine.WholeClickLiveReadings
import DarkTower.WarMachine.LifecycleRequestChoice

/-! A constructed request lesson produced by the click itself. -/
namespace DarkTower.WarMachine.WholeClickTables.ClickExample

open WholeClick
open WholeClick.SplitExample (startInput firstClick firstTrace initialMove firstNote fit rowList reply)
open LifecycleSplit.Example.Refusal (listedStart view onList conditions narrowPattern)
open LifecycleRequestTable (Outcome)
open scoped Classical
noncomputable section

section RequestThreshold

open LifecycleRequestTable.Example (mission)
open SituatedFitRow.Example (catalogue)
open SituatedPlanFuel.Example (h4 ra rb)

abbrev requestView := SituatedFitRow.Example.view

def requestHistory (n : ℕ) : Tables :=
  {initial with requests := LifecycleRequestChoice.Example.after n}

theorem requestReading (n : ℕ) (positive : 0 < n) :
    ∃ read, reading mission (some (requestHistory n)) = some read := by
  have below : LifecycleRequestChoice.law (requestHistory n).requests.counts .full < 1 := by
    change LifecycleRequestChoice.law (LifecycleRequestChoice.Example.after n).counts .full < 1
    rw [LifecycleRequestChoice.Example.reading, div_lt_one]
    · have h : (0 : ℚ) < n := by exact_mod_cast positive
      linarith
    · positivity
  have notSeed : ¬ ((requestHistory n).reviewer = none ∧ firstPrior (requestHistory n).starts = 1/2 ∧
      LifecycleRequestChoice.law (requestHistory n).requests.counts .full = 1) :=
    fun h => below.ne h.2.2
  simp only [reading,Option.bind_some,if_neg notSeed]
  exact ⟨_,rfl⟩

theorem requestPriorSame (n : ℕ) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading mission (some (requestHistory n)) = some read) (i : String) :
    read.attempt i = LifecycleClick.prior mission (.attemptFill i) :=
  (projectedSeedAttempt _ _ _ projected rfl rfl i).trans (LifecycleClick.priorWithoutReading _ _ rfl).symm

theorem actualWinners (n : ℕ) (read : LifecyclePreferenceTable.ChanceReadout)
    (readout : reading mission (some (requestHistory n)) = some read) :
    SituatedChancesChoice.winners requestView catalogue mission (source read catalogue) h4 =
      LifecycleRequestChoice.winners requestView catalogue mission h4 (requestHistory n).requests := by
  apply WholeClickLiveReadings.projectedRequests _ _ _ _ _ _ readout rfl rfl (requestPriorSame n read readout)
    LifecycleRequestChoice.OrderedExample.noExtra
  change LifecycleRequestChoice.OrderedExample.requests ≠ ∅
  rw [LifecycleRequestChoice.OrderedExample.requestList]
  simp

/-- Four partial replies preserve the request, while five give the
existing named fit a strict lead in the live comparison. -/
theorem threshold :
    (∃ read, reading mission (some (requestHistory 4)) = some read ∧
      SituatedChancesChoice.winners requestView catalogue mission (source read catalogue) h4 = {some rb}) ∧
    (∃ read, reading mission (some (requestHistory 5)) = some read ∧
      SituatedChancesChoice.winners requestView catalogue mission (source read catalogue) h4 = {some ra}) := by
  obtain ⟨four, projectedFour⟩ := requestReading 4 (by decide)
  obtain ⟨five, projectedFive⟩ := requestReading 5 (by decide)
  exact ⟨⟨four,projectedFour,(actualWinners 4 four projectedFour).trans
    LifecycleRequestChoice.OrderedExample.near.2.1⟩,
    ⟨five,projectedFive,(actualWinners 5 five projectedFive).trans
      LifecycleRequestChoice.OrderedExample.changes.2.1⟩⟩

end RequestThreshold

end
end DarkTower.WarMachine.WholeClickTables.ClickExample
