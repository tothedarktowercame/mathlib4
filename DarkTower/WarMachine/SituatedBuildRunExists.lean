import DarkTower.WarMachine.SituatedFixtureSettlesLower
import DarkTower.WarMachine.SituatedFixtureSettlesUpper

/-!
# A small situated build run exists

Both levels of this fixture stop at step zero.  The construction therefore
shows that the situated run record can be inhabited; it does not yet show the
plan level reading evidence passed up by a nonzero-length action run.  That is
the later E1b step.
-/

namespace DarkTower.WarMachine.SituatedBuildRunExists

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

abbrev PlanState := SituatedBuildState Bool (Fin 2) (Fin 2) Bool
abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)

/-- A concrete test of the lower last-state estimate. -/
def lowerTest (b : Finset Bool → ℝ) : Prop := 0 ≤ b ∅

/-- The plan state read by the concrete upper test. -/
def upperState : PlanState :=
  (∅, ∅, (CascadeBuild.start, (fun _ => false, false)))

/-- A concrete test of the upper first-state estimate. -/
def upperTest (b : PlanState → ℝ) : Prop := 0 ≤ b upperState

/-- A fixed hard observation stream for every action run. -/
def lowerObs : ℕ → Fin 3 := fun _ => 0

/-- The plan trial's step-zero prediction.  `predictedOutcomeAt_zero_eq`
shows that it is independent of the as-yet-constructed passed-state stream. -/
noncomputable def predicted (o : PlanOutcome) : ℝ :=
  ∑ s, SituatedFixtureSettlesUpper.x.gen.model.A s o *
    SituatedFixtureSettlesUpper.x.gen.model.q₀ s

theorem predicted_nonneg (o : PlanOutcome) : 0 ≤ predicted o := by
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (SituatedFixtureSettlesUpper.x.gen.model.A_nonneg s o)
      (SituatedFixtureSettlesUpper.x.gen.model.q₀_nonneg s)

theorem predicted_sum : ∑ o, predicted o = 1 := by
  simp_rw [predicted]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s, SituatedFixtureSettlesUpper.x.gen.model.q₀ s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul,
        SituatedFixtureSettlesUpper.x.gen.model.A_colsum s, one_mul]
    _ = 1 := SituatedFixtureSettlesUpper.x.gen.model.q₀_sum

/-- The action trial produced by the actual prediction and handed-down
generated-policy habit. -/
noncomputable abbrev actionTrial :=
  lowerTrialWithHandedHabit
    (situatedJoin (X := Bool) (1 / 10) (by norm_num))
    (situatedCascadeHabitLink ActiveInferenceProfileDeepExample.squares
      (Habit.uniform _))
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩ (by norm_num)
    predicted predicted_nonneg predicted_sum

theorem actionTrial_settled_exists :
    ∃ β, actionTrial.SettledFrom
      (actionTrial.softBeliefUnder actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      (actionTrial.softFreeEnergy actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs)) β 0 := by
  exact SituatedFixtureSettlesLower.lowerTrial_settled_zero_exists predicted
    predicted_nonneg predicted_sum lowerObs

noncomputable def actionTemperature : PolicyTemperature :=
  Classical.choose actionTrial_settled_exists

theorem actionTemperature_spec :
    actionTrial.SettledFrom
      (actionTrial.softBeliefUnder actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      (actionTrial.softFreeEnergy actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      actionTemperature 0 :=
  Classical.choose_spec actionTrial_settled_exists

private theorem lowerTest_met :
    lowerTest (actionTrial.softStateEstimateUpTo actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs)
      actionTemperature 0 0) :=
  actionTrial.softStateEstimateUpTo_nonneg actionTrial.gen.model.A
    actionTrial.gen.model.A_nonneg (pointStream lowerObs)
    actionTemperature 0 0 ∅

/-- The only reached action run stops at step zero. -/
noncomputable def actionRun : StoppedReadingRun actionTrial id lowerTest :=
  stoppedReadingRunZero actionTrial lowerObs id lowerTest actionTemperature
    actionTemperature_spec lowerTest_met

@[simp] theorem actionRun_stop : actionRun.halt.stop = 0 := rfl

end DarkTower.WarMachine.SituatedBuildRunExists
