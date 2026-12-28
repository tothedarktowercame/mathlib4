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

/-- The message supplied to the plan level.  Only index zero is reached; a
constant continuation keeps the total stream defined without asserting that
later construction steps exist. -/
noncomputable def passedState (_ : ℕ) : Finset Bool → ℝ :=
  actionRun.halt.lastEstimate

/-- The upper soft-input stream obtained by applying the situated join's
identity ascent to the lower last-state message. -/
noncomputable def upperStream : ℕ → Finset Bool → ℝ := fun τ =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (passedState τ)

noncomputable def upperTemperature : PolicyTemperature :=
  SituatedFixtureSettlesUpper.settledZero upperStream

theorem upperTemperature_spec :
    SituatedFixtureSettlesUpper.x.SettledFrom
      (SituatedFixtureSettlesUpper.x.softBeliefUnder
        SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
        upperStream)
      (SituatedFixtureSettlesUpper.x.softFreeEnergy
        SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
        upperStream) upperTemperature 0 :=
  SituatedFixtureSettlesUpper.settledZero_spec _

private theorem upperTest_met :
    upperTest (SituatedFixtureSettlesUpper.x.softStateEstimateUpTo
      SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
      upperStream upperTemperature 0 0) :=
  SituatedFixtureSettlesUpper.x.softStateEstimateUpTo_nonneg
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    upperStream upperTemperature 0 0 upperState

/-- The plan run stops immediately after reading the lower run's last-state
estimate at index zero. -/
noncomputable def upperHalt : SituatedFixtureSettlesUpper.x.Stopped
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    upperStream upperTest :=
  SituatedFixtureSettlesUpper.x.stoppedZero
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    upperStream upperTest upperTemperature upperTemperature_spec
    upperTest_met

@[simp] theorem upperHalt_stop : upperHalt.stop = 0 := rfl

/-- Counts at the reached index and their learned successor.  Values from
index two onward repeat the learned counts because the stop-zero record never
constrains them. -/
noncomputable def lowerCounts : ℕ →
    Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1
  | 0 => ActiveInferenceProfileDeepExample.actionCounts
  | _ + 1 => ActiveInferenceProfileDeepExample.actionCounts.learnFromStoppedReading
      0 (by norm_num) actionRun

/-- The concrete preferences used by the fixture plan trial. -/
noncomputable def planPreference : Preference PlanOutcome :=
  Preference.constant (fun _ => 1) (fun _ => by norm_num)

noncomputable def actionHabit : Habit (Policy (Finset (Fin 2)) 1) :=
  Habit.uniform _

noncomputable def buildHabit : Habit (Policy (Move (Fin 2) (Fin 2)) 1) :=
  Habit.uniform _

/-- The fully concrete two-level situated build record. -/
noncomputable def run : SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) lowerTest upperTest 0 (by norm_num) where
  passedState := passedState
  halt := upperHalt
  predicted := fun _ => predicted
  predicted_nonneg := fun _ => predicted_nonneg
  predicted_sum := fun _ => predicted_sum
  predicted_eq := by
    intro t ht out _ o
    have ht0 : t = 0 := by simpa using ht
    subst t
    rw [Trial.predictedOutcomeAt_zero_eq]
    unfold predicted planPreference buildHabit SituatedFixtureSettlesUpper.x
    rfl
  lower := lowerCounts
  lower_zero := rfl
  run := by
    intro t ht
    have ht0 : t = 0 := by simpa using ht
    subst t
    exact actionRun
  ascended := by
    intro t ht
    have ht0 : t = 0 := by simpa using ht
    subst t
    rfl
  carried := by
    intro t ht
    have ht0 : t = 0 := by simpa using ht
    subst t
    rfl

@[simp] theorem run_halt_stop : run.halt.stop = 0 := rfl

@[simp] theorem run_actionStepCount : run.actionStepCount = 0 := by
  unfold StoppedReadingDeepRunWithHabit.actionStepCount
  rw [Finset.sum_eq_zero]
  intro i _
  have hs : run.halt.stop = 0 := rfl
  have hi : (i : ℕ) = 0 := by
    have := i.isLt
    omega
  have : i = ⟨0, by simpa [hs]⟩ := Fin.ext hi
  subst i
  rfl

/-- The exact requested situated fixture run type is inhabited without any
premise supplying a run or settled precision. -/
theorem situatedModelBuildRun_nonempty : Nonempty (SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) lowerTest upperTest 0 (by norm_num)) :=
  ⟨run⟩

end DarkTower.WarMachine.SituatedBuildRunExists
