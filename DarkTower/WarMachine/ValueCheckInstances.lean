import DarkTower.WarMachine.PatternThetaNovelty
import DarkTower.WarMachine.MachinePredictionError
import DarkTower.WarMachine.MachineTemperature
import DarkTower.WarMachine.R15HabitPrior
import Mathlib.Tactic

/-!
# Value-check instances

These are instances of existing definitions at the inputs used by futon2
`scripts/wm_alignment_*.clj`. They add no definitions and no literature claim.
-/

namespace DarkTower.WarMachine.ValueCheckInstances

open DarkTower.WarMachine

/-! ## `wm_alignment_novelty.clj` -/

/-- `wm_alignment_novelty.clj`, case `(1/2,1/2)`. -/
theorem novelty_half_half : PatternThetaNovelty.novelty (1/2) (1/2) = 1/2 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(3/2,1/2)`. -/
theorem novelty_three_halves_half : PatternThetaNovelty.novelty (3/2) (1/2) = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(1/2,3/2)`. -/
theorem novelty_half_three_halves : PatternThetaNovelty.novelty (1/2) (3/2) = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(5/2,7/2)`. -/
theorem novelty_five_halves_seven_halves :
    PatternThetaNovelty.novelty (5/2) (7/2) = 1/12 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(1,1)`. -/
theorem novelty_one_one : PatternThetaNovelty.novelty 1 1 = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(5,7)`. -/
theorem novelty_five_seven : PatternThetaNovelty.novelty 5 7 = 1/24 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(21/2,1/2)`. -/
theorem novelty_twenty_one_halves_half :
    PatternThetaNovelty.novelty (21/2) (1/2) = 1/22 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(100,1)`. -/
theorem novelty_hundred_one : PatternThetaNovelty.novelty 100 1 = 1/202 := by
  norm_num [PatternThetaNovelty.novelty]

/-! ## `wm_alignment_r8.clj` -/

/-- `wm_alignment_r8.clj`, case `:error`; the script uses float `2.0`. -/
theorem prediction_error_error :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).error = 2 := by
  norm_num [MachinePredictionError.presentRecord]

/-- `wm_alignment_r8.clj`, case `:precision`; the script uses float `4.0`. -/
theorem prediction_error_precision :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).perCallPrecision = 4 := by
  norm_num [MachinePredictionError.presentRecord, max_eq_left]

/-- `wm_alignment_r8.clj`, case `:weighted-error`; the script uses float `8.0`. -/
theorem prediction_error_weighted :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).weightedError = 8 := by
  norm_num [MachinePredictionError.presentRecord, max_eq_left]

/-! ## `wm_alignment_r14.clj` -/

/-- `wm_alignment_r14.clj`, case `beta=0.5`; the script uses float `4.0`.
This is the log-weight gap between G=0 and G=2 at habit log-mass zero. -/
theorem temperature_gap_half :
    MachineTemperature.selectionScore 0 0 (1/2) -
      MachineTemperature.selectionScore 0 2 (1/2) = 4 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-- `wm_alignment_r14.clj`, case `beta=1.0`; the script uses float `2.0`. -/
theorem temperature_gap_one :
    MachineTemperature.selectionScore 0 0 1 -
      MachineTemperature.selectionScore 0 2 1 = 2 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-- `wm_alignment_r14.clj`, case `beta=8.0`; the script uses float `0.25`. -/
theorem temperature_gap_eight :
    MachineTemperature.selectionScore 0 0 8 -
      MachineTemperature.selectionScore 0 2 8 = 1/4 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-! ## `wm_alignment_r15.clj` -/

open DarkTower.WarMachine.R15TemporalHierarchy
open DarkTower.WarMachine.R15HabitPrior

private inductive Policy | p1 | p2 | p3 deriving DecidableEq

private def stateTwo : SlowState Policy := [(.p1, ⟨3, 1⟩), (.p2, ⟨2, 1⟩)]
private def menuTwo : List Policy := [.p1, .p2]
private def menuTwoReversed : List Policy := [.p2, .p1]
private def stateThree : SlowState Policy :=
  [(.p1, ⟨1, 1⟩), (.p2, ⟨1, 1⟩), (.p3, ⟨4, 1⟩)]
private def menuThree : List Policy := [.p1, .p2, .p3]

/-- `wm_alignment_r15.clj`, case `counts 2,1`. -/
theorem habit_counts_two_one :
    policyHabitPrior stateTwo menuTwo .p1 = 3/5 ∧
      policyHabitPrior stateTwo menuTwo .p2 = 2/5 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateTwo, menuTwo, countsFor]
  norm_num

/-- `wm_alignment_r15.clj`, case `counts 2,1 reversed`. -/
theorem habit_counts_two_one_reversed :
    policyHabitPrior stateTwo menuTwoReversed .p2 = 2/5 ∧
      policyHabitPrior stateTwo menuTwoReversed .p1 = 3/5 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateTwo, menuTwoReversed, countsFor]
  norm_num

/-- `wm_alignment_r15.clj`, case `counts 0,0,3`. -/
theorem habit_counts_zero_zero_three :
    policyHabitPrior stateThree menuThree .p1 = 1/6 ∧
      policyHabitPrior stateThree menuThree .p2 = 1/6 ∧
      policyHabitPrior stateThree menuThree .p3 = 2/3 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateThree, menuThree, countsFor]
  norm_num

end DarkTower.WarMachine.ValueCheckInstances
