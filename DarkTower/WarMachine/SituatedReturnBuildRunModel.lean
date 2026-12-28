import DarkTower.WarMachine.SituatedBuildRunActionLengthOne
import DarkTower.WarMachine.SituatedReturnBuildRun

/-!
# The situated model with return-aware action runs

This specializes `ReturnStoppedReadingDeepRunWithHabit` to the situated build
model and cascade habit.  Its concrete fixture is deliberately the no-return
conversion of the accepted horizon-length action run: it checks the carrier,
learning, ascent, and step accounting, but contains no enacted return.  A
concrete return-selecting model is separate work.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance situatedStateDecidableEq {V I J X : Type} :
    DecidableEq (SituatedBuildState V I J X) := Classical.decEq _

/-- Situated open construction, fixed model, outcome-dependent habit, and
return-aware last-state lower runs. -/
abbrev SituatedReturnModelBuildRun
    {V I J E X O₁ : Type} {T₂ T₁ : ℕ}
    [Fintype E] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁]
    (leak : ℝ) (hleak : 0 < leak) (squares : I → DoubleSquare V)
    (actionHabit : Habit (Policy (Finset I) T₁))
    (Rd : Readers I J E X) (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) (C : Preference (SituatedOpenOutcome V I J))
    (buildHabit : Habit (Policy (Move I J) T₂))
    (β₂ : PolicyTemperature) (hT₂ : 0 < T₂)
    (c₁ : Concentrations (Finset V) O₁ (Finset I) T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (Finset V → ℝ) → Prop)
    (upperTest : (SituatedBuildState V I J X → ℝ) → Prop)
    (isReturn : Finset I → Prop) (η : ℝ) (hη : 0 ≤ η) :=
  SituatedReturnBuildRun leak hleak
    (situatedCascadeHabitLink squares actionHabit)
    (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂)
    c₁ β₁ hT₁ lowerTest upperTest isReturn η hη

namespace SituatedReturnBuildRunModelExample

open SituatedBuildRunExists

/-- The accepted one-action situated record, viewed as return-aware with an
impossible return predicate. -/
noncomputable def run :=
  ReturnStoppedReadingDeepRunWithHabit.ofStoppedReading
    SituatedBuildRunActionLengthOne.run

theorem run_actionStepCount : run.actionStepCount = 1 := by
  change (ReturnStoppedReadingDeepRunWithHabit.ofStoppedReading
    SituatedBuildRunActionLengthOne.run).actionStepCount = 1
  rw [ReturnStoppedReadingDeepRunWithHabit.actionStepCount_ofStoppedReading]
  exact SituatedBuildRunActionLengthOne.run_actionStepCount

theorem situatedReturnModelBuildRun_nonempty : Nonempty
    (SituatedReturnModelBuildRun
      (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
      actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
      ∅ SituatedFixtureSettlesUpper.hiddenMass
      SituatedFixtureSettlesUpper.hiddenMass_nonneg
      SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
      ⟨1, by norm_num⟩ (by norm_num)
      ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
      (by norm_num) (fun _ => False) upperTest (fun _ => False)
      0 (by norm_num)) := ⟨run⟩

end SituatedReturnBuildRunModelExample
end DarkTower.WarMachine
