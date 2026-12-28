import DarkTower.WarMachine.DeepRunExists
import DarkTower.WarMachine.SituatedFixturePredictionOne
import DarkTower.WarMachine.SituatedFixtureSettlesLowerGeneral
import DarkTower.WarMachine.SituatedUpperStopOne

/-!
# A situated build run with one plan turn

The plan run ends because it reaches its declared length of one turn, not
because a stopping test held. Both reached action runs stop at step zero, so
the vectors passed upward are action-level estimates before any action is
enacted.
-/

namespace DarkTower.WarMachine.SituatedBuildRunOneStep

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)

/-- Counts carried from the first reached action run. -/
noncomputable def lowerOne :=
  ActiveInferenceProfileDeepExample.actionCounts.learnFromStoppedReading
    0 (by norm_num) SituatedBuildRunExists.actionRun

/-- Before constructing the second action run, only the first upward message
is relevant. Later entries are harmless zero extensions. -/
noncomputable def provisionalPassed : ℕ → Finset Bool → ℝ
  | 0 => SituatedBuildRunExists.actionRun.halt.lastEstimate
  | _ + 1 => fun _ => 0

noncomputable def provisionalInput : ℕ → Finset Bool → ℝ := fun t =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (provisionalPassed t)

/-- The unique plan turn, chosen using only the already constructed first
upward message. -/
noncomputable def planTurn : TurnOutput (Move (Fin 2) (Fin 2)) :=
  SituatedUpperStopOne.turn provisionalInput

noncomputable def planTurns : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)) :=
  fun _ => planTurn

/-- The canonical step-one prediction formed after the first upward message
and plan turn. -/
noncomputable def predictedOne (o : PlanOutcome) : ℝ :=
  SituatedFixtureSettlesUpper.x.predictedOutcomeAt
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    provisionalInput planTurns 1 o

theorem predictedOne_nonneg (o : PlanOutcome) : 0 ≤ predictedOne o :=
  SituatedFixturePredictionOne.predictedOne_nonneg provisionalInput planTurns o

theorem predictedOne_sum : ∑ o, predictedOne o = 1 :=
  SituatedFixturePredictionOne.predictedOne_sum provisionalInput planTurns

/-- The second reached action trial uses learned counts and the canonical
step-one upper prediction. -/
noncomputable abbrev actionTrialOne :=
  SituatedFixtureSettlesLowerGeneral.lowerTrial lowerOne
    ⟨1, by norm_num⟩ (by norm_num)
    predictedOne predictedOne_nonneg predictedOne_sum

theorem actionTrialOne_settled_exists :
    ∃ β, actionTrialOne.SettledFrom
      (actionTrialOne.softBeliefUnder actionTrialOne.gen.model.A
        actionTrialOne.gen.model.A_nonneg
        (pointStream SituatedBuildRunExists.lowerObs))
      (actionTrialOne.softFreeEnergy actionTrialOne.gen.model.A
        actionTrialOne.gen.model.A_nonneg
        (pointStream SituatedBuildRunExists.lowerObs)) β 0 :=
  SituatedFixtureSettlesLowerGeneral.lowerTrial_settled_zero_exists
    lowerOne ⟨1, by norm_num⟩ (by norm_num)
    predictedOne predictedOne_nonneg predictedOne_sum
    SituatedBuildRunExists.lowerObs

noncomputable def actionTemperatureOne : PolicyTemperature :=
  Classical.choose actionTrialOne_settled_exists

theorem actionTemperatureOne_spec :
    actionTrialOne.SettledFrom
      (actionTrialOne.softBeliefUnder actionTrialOne.gen.model.A
        actionTrialOne.gen.model.A_nonneg
        (pointStream SituatedBuildRunExists.lowerObs))
      (actionTrialOne.softFreeEnergy actionTrialOne.gen.model.A
        actionTrialOne.gen.model.A_nonneg
        (pointStream SituatedBuildRunExists.lowerObs))
      actionTemperatureOne 0 :=
  Classical.choose_spec actionTrialOne_settled_exists

private theorem lowerTestOne_met :
    SituatedBuildRunExists.lowerTest (actionTrialOne.softStateEstimateUpTo
      actionTrialOne.gen.model.A actionTrialOne.gen.model.A_nonneg
      (pointStream SituatedBuildRunExists.lowerObs) actionTemperatureOne 0 0) :=
  actionTrialOne.softStateEstimateUpTo_nonneg actionTrialOne.gen.model.A
    actionTrialOne.gen.model.A_nonneg
    (pointStream SituatedBuildRunExists.lowerObs)
    actionTemperatureOne 0 0 ∅

/-- The action run at plan index one also stops before enacting an action. -/
noncomputable def actionRunOne :
    StoppedReadingRun actionTrialOne id SituatedBuildRunExists.lowerTest :=
  stoppedReadingRunZero actionTrialOne SituatedBuildRunExists.lowerObs id
    SituatedBuildRunExists.lowerTest
    actionTemperatureOne actionTemperatureOne_spec lowerTestOne_met

@[simp] theorem actionRunOne_stop : actionRunOne.halt.stop = 0 := rfl

/-- The total upward stream contains each reached lower last-state estimate. -/
noncomputable def passedState : ℕ → Finset Bool → ℝ
  | 0 => SituatedBuildRunExists.actionRun.halt.lastEstimate
  | _ + 1 => actionRunOne.halt.lastEstimate

noncomputable def upperInput : ℕ → Finset Bool → ℝ := fun t =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (passedState t)

theorem upperInput_zero : upperInput 0 = provisionalInput 0 := rfl

theorem planTurn_spec :
    SituatedFixtureSettlesUpper.x.SoftYields
      SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
      upperInput 0 (by norm_num) planTurn := by
  apply softYields_of_congr_upTo SituatedFixtureSettlesUpper.x
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    provisionalInput upperInput 0 (by norm_num)
  · intro τ hτ
    have : τ = 0 := by omega
    subst τ
    exact upperInput_zero.symm
  · exact SituatedUpperStopOne.turn_spec provisionalInput

/-- The plan-level record takes its one turn and reaches its horizon. -/
noncomputable def upperHalt : SituatedFixtureSettlesUpper.x.Stopped
    SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
    upperInput (fun _ => False) where
  stop := 1
  stop_le := le_rfl
  turn := fun t ht => by
    have : t = 0 := by omega
    subst t
    exact planTurn
  stopTemperature := SituatedFixtureSettlesUpper.x.betaPrior
  yields := by
    intro t ht
    have : t = 0 := by omega
    subst t
    exact planTurn_spec
  settled := (SituatedFixtureSettlesUpper.x.settledFrom_last_iff _ _ _).mpr rfl
  not_before := by simp
  met := by simp

@[simp] theorem upperHalt_stop : upperHalt.stop = 1 := rfl

/-- Stored predictions at the two reached upper indices. -/
noncomputable def predicted : ℕ → PlanOutcome → ℝ
  | 0 => SituatedBuildRunExists.predicted
  | _ + 1 => predictedOne

theorem predicted_nonneg (t : ℕ) (o : PlanOutcome) : 0 ≤ predicted t o := by
  cases t with
  | zero => exact SituatedBuildRunExists.predicted_nonneg o
  | succ _ => exact predictedOne_nonneg o

theorem predicted_sum (t : ℕ) : ∑ o, predicted t o = 1 := by
  cases t with
  | zero => exact SituatedBuildRunExists.predicted_sum
  | succ _ => exact predictedOne_sum

/-- Counts before each reached run and after the second carry. -/
noncomputable def lowerCounts : ℕ →
    Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1
  | 0 => ActiveInferenceProfileDeepExample.actionCounts
  | 1 => lowerOne
  | _ + 2 => lowerOne.learnFromStoppedReading 0 (by norm_num) actionRunOne

noncomputable def actionHabit : Habit (Policy (Finset (Fin 2)) 1) :=
  Habit.uniform _

noncomputable def buildHabit : Habit (Policy (Move (Fin 2) (Fin 2)) 1) :=
  Habit.uniform _

noncomputable def planPreference : Preference PlanOutcome :=
  Preference.constant (fun _ => 1) (fun _ => by norm_num)

/-- The situated record with two reached lower runs and one upper turn. -/
noncomputable def run : SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) SituatedBuildRunExists.lowerTest (fun _ => False)
    0 (by norm_num) where
  passedState := passedState
  halt := upperHalt
  predicted := predicted
  predicted_nonneg := predicted_nonneg
  predicted_sum := predicted_sum
  predicted_eq := by
    intro t ht out hout o
    have hs : upperHalt.stop = 1 := rfl
    have htt : t ≤ 1 := by simpa [hs] using ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · rw [Trial.predictedOutcomeAt_zero_eq]
      unfold predicted SituatedBuildRunExists.predicted planPreference buildHabit
        SituatedFixtureSettlesUpper.x
      rfl
    · exact SituatedFixtureSettlesUpper.x.predictedOutcomeAt_congr_before
        SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
        provisionalInput upperInput planTurns out 1
        (by
          intro τ hτ
          have : τ = 0 := by omega
          subst τ
          exact upperInput_zero.symm)
        (by
          intro i hi
          have hi0 : (i : ℕ) = 0 := by omega
          have hei : i = ⟨0, by norm_num⟩ := Fin.ext hi0
          subst i
          exact (hout 0 (by norm_num)).symm)
        o
  lower := lowerCounts
  lower_zero := rfl
  run := by
    intro t ht
    have hs : upperHalt.stop = 1 := rfl
    have htt : t ≤ 1 := by simpa [hs] using ht
    interval_cases t
    · exact SituatedBuildRunExists.actionRun
    · exact actionRunOne
  ascended := by
    intro t ht
    have hs : upperHalt.stop = 1 := rfl
    have htt : t ≤ 1 := by simpa [hs] using ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> rfl
  carried := by
    intro t ht
    have hs : upperHalt.stop = 1 := rfl
    have htt : t ≤ 1 := by simpa [hs] using ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> rfl

@[simp] theorem run_halt_stop : run.halt.stop = 1 := rfl

/-- The reached action run at plan index zero. -/
noncomputable def reachedRunZero := run.run 0 (by norm_num)

/-- The reached action run at plan index one. -/
noncomputable def reachedRunOne := run.run 1 (by norm_num)

@[simp] theorem reachedRunZero_stop : reachedRunZero.halt.stop = 0 := by
  change SituatedBuildRunExists.actionRun.halt.stop = 0
  rfl

@[simp] theorem reachedRunOne_stop : reachedRunOne.halt.stop = 0 := by
  change actionRunOne.halt.stop = 0
  rfl

/-- Directly usable step-one canonical-prediction equation. -/
theorem run_predicted_one (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)))
    (hout : run.halt.Agrees out) (o : PlanOutcome) :
    run.predicted 1 o = SituatedFixtureSettlesUpper.x.predictedOutcomeAt
      SituatedFixtureSettlesUpper.K SituatedFixtureSettlesUpper.hK
      (fun τ => (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
        (1 / 10) (by norm_num)).up (run.passedState τ)) out 1 o :=
  run.predicted_eq 1 (by norm_num) out hout o

@[simp] theorem run_passedState_zero :
    run.passedState 0 = SituatedBuildRunExists.actionRun.halt.lastEstimate := rfl

theorem run_actionStepCount : run.actionStepCount = 0 := by
  simp [StoppedReadingDeepRunWithHabit.actionStepCount, run,
    SituatedBuildRunExists.actionRun_stop, actionRunOne_stop]

/-- The requested fully concrete one-turn situated run type is inhabited. -/
theorem situatedModelBuildRun_nonempty : Nonempty (SituatedModelBuildRun
    (1 / 10) (by norm_num) ActiveInferenceProfileDeepExample.squares
    actionHabit Readers.situatedReadersFixture EndPrediction.uniformFixture
    ∅ SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference buildHabit
    ⟨1, by norm_num⟩ (by norm_num)
    ActiveInferenceProfileDeepExample.actionCounts ⟨1, by norm_num⟩
    (by norm_num) SituatedBuildRunExists.lowerTest (fun _ => False)
    0 (by norm_num)) := ⟨run⟩

end DarkTower.WarMachine.SituatedBuildRunOneStep
