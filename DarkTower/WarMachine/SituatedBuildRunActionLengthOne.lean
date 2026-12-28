import DarkTower.AIF.LastEstimateDistribution
import DarkTower.WarMachine.SituatedActionLengthOne

/-!
# A situated run whose action run reaches its horizon

The reached action run has a constantly false test and ends at its planned
length of one step.  It enacts one action, so the vector passed upward is its
last-state estimate after that action.  The plan level itself stops at step
zero on an always-satisfied nonnegativity test; no later plan step reads that
vector in this example.
-/

namespace DarkTower.WarMachine.SituatedBuildRunActionLengthOne

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.PrecisionExists
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

open SituatedBuildRunExists

/-- The post-action last-state estimate supplied to the plan level. -/
noncomputable def passedState (_ : ℕ) : Finset Bool → ℝ :=
  SituatedActionLengthOne.actionRunLengthOne.halt.lastEstimate

noncomputable def upperStream : ℕ → Finset Bool → ℝ := fun τ =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (passedState τ)

noncomputable def upperTemperature : PolicyTemperature :=
  SituatedFixtureSettlesUpper.settledZero upperStream

theorem upperTemperature_spec :
    SituatedFixtureSettlesUpper.x.SettledFrom
      (SituatedFixtureSettlesUpper.x.softBeliefUnder
        SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK upperStream)
      (SituatedFixtureSettlesUpper.x.softFreeEnergy
        SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK upperStream)
      upperTemperature 0 :=
  SituatedFixtureSettlesUpper.settledZero_spec _

private theorem upperTest_met :
    upperTest (SituatedFixtureSettlesUpper.x.softStateEstimateUpTo
      SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK upperStream
      upperTemperature 0 0) :=
  SituatedFixtureSettlesUpper.x.softStateEstimateUpTo_nonneg
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK upperStream
    upperTemperature 0 0 upperState

noncomputable def upperHalt : SituatedFixtureSettlesUpper.x.Stopped
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    upperStream upperTest :=
  SituatedFixtureSettlesUpper.x.stoppedZero
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK upperStream
    upperTest upperTemperature upperTemperature_spec upperTest_met

noncomputable def lowerCounts : ℕ →
    Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1
  | 0 => ActiveInferenceProfileDeepExample.actionCounts
  | _ + 1 => ActiveInferenceProfileDeepExample.actionCounts.learnFromStoppedReading
      0 (by norm_num) SituatedActionLengthOne.actionRunLengthOne

/-- The situated record with one reached, horizon-length action run. -/
noncomputable def run : SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) (fun _ => False) upperTest 0 (by norm_num) where
  passedState := passedState
  halt := upperHalt
  predicted := fun _ => predicted
  predicted_nonneg := fun _ => predicted_nonneg
  predicted_sum := fun _ => predicted_sum
  predicted_eq := by
    intro t ht out _ o
    have ht0 : t = 0 := by
      have : t ≤ 0 := by simpa [upperHalt] using ht
      omega
    subst t
    rw [Trial.predictedOutcomeAt_zero_eq]
    unfold predicted planPreference SituatedBuildRunExists.buildHabit
      SituatedFixtureSettlesUpper.x
    rfl
  lower := lowerCounts
  lower_zero := rfl
  run := by
    intro t ht
    have ht0 : t = 0 := by
      have : t ≤ 0 := by simpa [upperHalt] using ht
      omega
    subst t
    exact SituatedActionLengthOne.actionRunLengthOne
  ascended := by
    intro t ht
    have ht0 : t = 0 := by
      have : t ≤ 0 := by simpa [upperHalt] using ht
      omega
    subst t
    rfl
  carried := by
    intro t ht
    have ht0 : t = 0 := by
      have : t ≤ 0 := by simpa [upperHalt] using ht
      omega
    subst t
    rfl

@[simp] theorem run_halt_stop : run.halt.stop = 0 := rfl

noncomputable def reachedActionRun := run.run 0 (by norm_num)

@[simp] theorem reachedActionRun_stop : reachedActionRun.halt.stop = 1 := rfl

theorem run_actionStepCount : run.actionStepCount = 1 := by
  unfold StoppedReadingDeepRunWithHabit.actionStepCount
  calc
    _ = ∑ _i : Fin 1, 1 := by
      apply Finset.sum_congr
      · simp [run_halt_stop]
      · intro i _
        have hil : (i : ℕ) < 1 := by
          simpa [run_halt_stop] using i.isLt
        have hi : (i : ℕ) = 0 := by omega
        have hei : i = ⟨0, by simpa [run_halt_stop]⟩ := Fin.ext hi
        subst i
        rfl
    _ = 1 := by simp

theorem situatedModelBuildRun_nonempty : Nonempty (SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) (fun _ => False) upperTest 0 (by norm_num)) := ⟨run⟩

private theorem actionBelief_one_exists
    (π : Policy (Finset (Fin 2)) 1) :
    ∃ b, SituatedBuildRunExists.actionTrial.softBeliefUnder
      SituatedBuildRunExists.actionTrial.gen.model.A
      SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
      (pointStream lowerObs) π 1 = some b := by
  apply Option.isSome_iff_exists.mp
  apply SituatedBuildRunExists.actionTrial.softBeliefUnder_isSome_of_pos
  exact SituatedFixtureSettlesLower.lowerTrial_A_pos predicted
    predicted_nonneg predicted_sum

private theorem actionPosterior_sum_one :
    ∑ π, (SituatedBuildRunExists.actionTrial.posteriorFrom
      (SituatedBuildRunExists.actionTrial.softBeliefUnder
        SituatedBuildRunExists.actionTrial.gen.model.A
        SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
        (pointStream lowerObs))
      (SituatedBuildRunExists.actionTrial.softFreeEnergy
        SituatedBuildRunExists.actionTrial.gen.model.A
        SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
        (pointStream lowerObs))
      SituatedActionLengthOne.actionRunLengthOne.halt.stopTemperature
      SituatedActionLengthOne.actionRunLengthOne.halt.stop π).toReal = 1 := by
  unfold Trial.posteriorFrom
  apply sum_toReal_posterior
  · intro π
    exact SituatedBuildRunExists.actionTrial.softFreeEnergy_ne_bot
      SituatedBuildRunExists.actionTrial.gen.model.A
      SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
      (pointStream lowerObs) π 1
  · intro π
    exact SituatedBuildRunExists.actionTrial.gFrom_ne_bot _ π 1
  · refine ⟨SituatedFixtureSettlesLower.emptyPolicy,
      (weightOf_ne_zero_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · exact (SituatedFixtureSettlesLower.emptyPolicy_habit_pos predicted
        predicted_nonneg predicted_sum).ne'
    · obtain ⟨b, hb⟩ :=
        actionBelief_one_exists SituatedFixtureSettlesLower.emptyPolicy
      exact SituatedBuildRunExists.actionTrial.softFreeEnergy_ne_top_of_some
        SituatedBuildRunExists.actionTrial.gen.model.A
        SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
        (pointStream lowerObs) SituatedFixtureSettlesLower.emptyPolicy 1 hb
    · obtain ⟨b, hb⟩ :=
        actionBelief_one_exists SituatedFixtureSettlesLower.emptyPolicy
      change SituatedBuildRunExists.actionTrial.gFrom
        (SituatedBuildRunExists.actionTrial.softBeliefUnder
          SituatedBuildRunExists.actionTrial.gen.model.A
          SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
          (pointStream lowerObs)) SituatedFixtureSettlesLower.emptyPolicy 1 ≠ ⊤
      unfold Trial.gFrom
      rw [hb]
      simp

private theorem actionPosterior_belief_one
    (π : Policy (Finset (Fin 2)) 1)
    (_ : 0 < (SituatedBuildRunExists.actionTrial.posteriorFrom
      (SituatedBuildRunExists.actionTrial.softBeliefUnder
        SituatedBuildRunExists.actionTrial.gen.model.A
        SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
        (pointStream lowerObs))
      (SituatedBuildRunExists.actionTrial.softFreeEnergy
        SituatedBuildRunExists.actionTrial.gen.model.A
        SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
        (pointStream lowerObs))
      SituatedActionLengthOne.actionRunLengthOne.halt.stopTemperature
      SituatedActionLengthOne.actionRunLengthOne.halt.stop π).toReal) :
    ∃ b, SituatedBuildRunExists.actionTrial.softBeliefUnder
      SituatedBuildRunExists.actionTrial.gen.model.A
      SituatedBuildRunExists.actionTrial.gen.model.A_nonneg
      (pointStream lowerObs) π
      SituatedActionLengthOne.actionRunLengthOne.halt.stop = some b := by
  simpa using actionBelief_one_exists π

/-- The post-action vector passed upward is a probability distribution. -/
theorem run_passedState_zero_sum : ∑ s, run.passedState 0 s = 1 := by
  change ∑ s, SituatedActionLengthOne.actionRunLengthOne.halt.lastEstimate s = 1
  exact SituatedActionLengthOne.actionRunLengthOne.halt
    |>.sum_lastEstimate_of_posterior_normalized
      actionPosterior_sum_one actionPosterior_belief_one

end DarkTower.WarMachine.SituatedBuildRunActionLengthOne
