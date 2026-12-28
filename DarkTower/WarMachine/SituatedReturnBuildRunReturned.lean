import DarkTower.WarMachine.SituatedReturnActionRunCounts
import DarkTower.WarMachine.SituatedReturnBuildRunModel
import DarkTower.WarMachine.SituatedReturnPlanPrediction
import DarkTower.AIF.PredictedOutcomeZero
import DarkTower.WarMachine.DeepRunExists

/-!
# A situated build run whose reached action runs return

The first action run returns, but the plan run continues to its second reached
plan index and starts a second action run, which returns as well.  Thus an
operator return ends only the current action run.  The operator's answer
between these runs is not modelled.  Return wins solely through the action
habit; the plan fixture supports only its single add-square move.  Learning
rate is zero, so only initial-state counts move between action runs.
-/

namespace DarkTower.WarMachine.SituatedReturnBuildRunReturned

set_option maxRecDepth 10000

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.WarMachine.CascadeBuild
open DarkTower.WarMachine.ActiveInferenceProfileDeepExample
open DarkTower.WarMachine.SituatedReturnActionFixture

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) := Classical.decEq _

local instance : DecidablePred SituatedReturnEmptyUnit.isReturn := fun _ => by
  unfold SituatedReturnEmptyUnit.isReturn
  infer_instance

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)

noncomputable def lowerObs : ℕ → Fin 3 := fun _ => 0
noncomputable def zeroInput : ℕ → Finset Bool → ℝ := fun _ _ => 0
noncomputable def zeroTurn := Classical.choose
  (SituatedReturnPlanFixture.turn_exists zeroInput)
noncomputable def zeroTurns : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)) := fun _ => zeroTurn

noncomputable def predictedZero (o : PlanOutcome) : ℝ :=
  SituatedReturnPlanFixture.x.predictedOutcomeAt
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK zeroInput zeroTurns 0 o

theorem predictedZero_nonneg (o : PlanOutcome) : 0 ≤ predictedZero o :=
  SituatedReturnPlanFixture.x.predictedOutcomeAt_zero_nonneg
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK zeroInput zeroTurns o

theorem predictedZero_sum : ∑ o, predictedZero o = 1 :=
  SituatedReturnPlanFixture.x.predictedOutcomeAt_zero_sum
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK zeroInput zeroTurns

noncomputable def runZero := SituatedReturnActionRunCounts.run
  actionCounts SituatedReturnActionRunCounts.actionCounts_admissible
  predictedZero predictedZero_nonneg predictedZero_sum ⟨1, by norm_num⟩ lowerObs

noncomputable def lowerOne := actionCounts.learnFromReturnStoppedReading
  0 (by norm_num) runZero

theorem lowerOne_admissible : SituatedReturnActionRunCounts.ReturnAdmissible lowerOne :=
  SituatedReturnActionRunCounts.admissible_learn_zero actionCounts
    SituatedReturnActionRunCounts.actionCounts_admissible runZero

noncomputable def provisionalPassed : ℕ → Finset Bool → ℝ
  | 0 => runZero.halt.lastEstimate
  | _ + 1 => fun _ => 0

noncomputable def provisionalInput : ℕ → Finset Bool → ℝ := fun t =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (provisionalPassed t)

noncomputable def planTurn : TurnOutput (Move (Fin 2) (Fin 2)) :=
  Classical.choose (SituatedReturnPlanFixture.turn_exists provisionalInput)

theorem planTurn_spec : SituatedReturnPlanFixture.x.SoftYields
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK provisionalInput
    0 (by norm_num) planTurn :=
  Classical.choose_spec (SituatedReturnPlanFixture.turn_exists provisionalInput)

noncomputable def planTurns : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)) := fun _ => planTurn

noncomputable def predictedOne : PlanOutcome → ℝ :=
  SituatedReturnPlanPrediction.predicted provisionalInput planTurns

theorem predictedOne_nonneg (o : PlanOutcome) : 0 ≤ predictedOne o :=
  SituatedReturnPlanPrediction.predicted_nonneg provisionalInput planTurns o

theorem predictedOne_sum : ∑ o, predictedOne o = 1 :=
  SituatedReturnPlanPrediction.predicted_sum provisionalInput planTurns

noncomputable def runOne := SituatedReturnActionRunCounts.run
  lowerOne lowerOne_admissible predictedOne predictedOne_nonneg predictedOne_sum
  ⟨1, by norm_num⟩ lowerObs

noncomputable def passedState : ℕ → Finset Bool → ℝ
  | 0 => runZero.halt.lastEstimate
  | _ + 1 => runOne.halt.lastEstimate

noncomputable def upperInput : ℕ → Finset Bool → ℝ := fun t =>
  (situatedJoin (V := Bool) (I := Fin 2) (J := Fin 2) (X := Bool)
    (1 / 10) (by norm_num)).up (passedState t)

theorem upperInput_zero : upperInput 0 = provisionalInput 0 := rfl

theorem planTurn_final_spec : SituatedReturnPlanFixture.x.SoftYields
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK upperInput
    0 (by norm_num) planTurn := by
  apply softYields_of_congr_upTo SituatedReturnPlanFixture.x
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK
    provisionalInput upperInput 0 (by norm_num)
  · intro τ hτ
    have : τ = 0 := by omega
    subst τ
    exact upperInput_zero.symm
  · exact planTurn_spec

noncomputable def upperHalt : SituatedReturnPlanFixture.x.Stopped
    SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK upperInput
    (fun _ => False) where
  stop := 1
  stop_le := le_rfl
  turn := fun t ht => by
    have : t = 0 := by omega
    subst t
    exact planTurn
  stopTemperature := SituatedReturnPlanFixture.x.betaPrior
  yields := by
    intro t ht
    have : t = 0 := by omega
    subst t
    exact planTurn_final_spec
  settled := (SituatedReturnPlanFixture.x.settledFrom_last_iff _ _ _).mpr rfl
  not_before := by simp
  met := by simp

@[simp] theorem upperHalt_stop : upperHalt.stop = 1 := rfl

noncomputable def predicted : ℕ → PlanOutcome → ℝ
  | 0 => predictedZero
  | _ + 1 => predictedOne

theorem predicted_nonneg (t : ℕ) (o : PlanOutcome) : 0 ≤ predicted t o := by
  cases t with
  | zero => exact predictedZero_nonneg o
  | succ _ => exact predictedOne_nonneg o

theorem predicted_sum (t : ℕ) : ∑ o, predicted t o = 1 := by
  cases t with
  | zero => exact predictedZero_sum
  | succ _ => exact predictedOne_sum

noncomputable def lowerCounts : ℕ → SituatedReturnActionRunCounts.Counts
  | 0 => actionCounts
  | 1 => lowerOne
  | _ + 2 => lowerOne.learnFromReturnStoppedReading 0 (by norm_num) runOne

noncomputable def planPreference : Preference PlanOutcome :=
  Preference.constant (fun _ => 1) (fun _ => by norm_num)

noncomputable def run : SituatedReturnModelBuildRun
    (1 / 10) (by norm_num) squares SituatedReturnEmptyUnit.emptyReturnHabit
    Readers.situatedReadersFixture EndPrediction.uniformFixture ∅
    SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference
    SituatedReturnPlanFixture.planHabit ⟨1, by norm_num⟩ (by norm_num)
    actionCounts ⟨1, by norm_num⟩ (by norm_num)
    (fun _ => False) (fun _ => False) SituatedReturnEmptyUnit.isReturn
    0 (by norm_num) where
  passedState := passedState
  halt := upperHalt
  predicted := predicted
  predicted_nonneg := predicted_nonneg
  predicted_sum := predicted_sum
  predicted_eq := by
    intro t ht out hout o
    have htt : t ≤ 1 := by simpa using ht
    interval_cases t
    · change predictedZero o = _
      unfold predictedZero
      rw [Trial.predictedOutcomeAt_zero_eq]
      rfl
    · apply SituatedReturnPlanFixture.x.predictedOutcomeAt_congr_before
        SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK
        provisionalInput upperInput planTurns out 1
      · intro τ hτ
        have : τ = 0 := by omega
        subst τ
        exact upperInput_zero.symm
      · intro i hi
        have : i = ⟨0, by norm_num⟩ := Fin.ext (by omega)
        subst i
        change planTurn = out ⟨0, by norm_num⟩
        exact (hout 0 (by norm_num)).symm
  lower := lowerCounts
  lower_zero := rfl
  run := by
    intro t ht
    have htt : t ≤ 1 := by simpa using ht
    interval_cases t
    · exact runZero
    · exact runOne
  ascended := by
    intro t ht
    have htt : t ≤ 1 := by simpa using ht
    interval_cases t <;> rfl
  carried := by
    intro t ht
    have htt : t ≤ 1 := by simpa using ht
    interval_cases t <;> rfl

@[simp] theorem run_halt_stop : run.halt.stop = 1 := rfl

noncomputable def reachedRunZero := run.run 0 (by norm_num)
noncomputable def reachedRunOne := run.run 1 (by norm_num)

theorem reachedRunZero_ending : ReturnStoppedReading.ending reachedRunZero =
    ActiveInferenceProfileDeep.DeepActionEnding.returned :=
  SituatedReturnActionRunCounts.run_ending _ _ _ _ _ _ _

theorem reachedRunOne_ending : ReturnStoppedReading.ending reachedRunOne =
    ActiveInferenceProfileDeep.DeepActionEnding.returned :=
  SituatedReturnActionRunCounts.run_ending _ _ _ _ _ _ _

theorem run_actionStepCount : run.actionStepCount = 2 := by
  change runZero.halt.stop + runOne.halt.stop = 2
  rfl

theorem run_nonempty : Nonempty (SituatedReturnModelBuildRun
    (1 / 10) (by norm_num) squares SituatedReturnEmptyUnit.emptyReturnHabit
    Readers.situatedReadersFixture EndPrediction.uniformFixture ∅
    SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum planPreference
    SituatedReturnPlanFixture.planHabit ⟨1, by norm_num⟩ (by norm_num)
    actionCounts ⟨1, by norm_num⟩ (by norm_num)
    (fun _ => False) (fun _ => False) SituatedReturnEmptyUnit.isReturn
    0 (by norm_num)) := ⟨run⟩

#print axioms reachedRunZero_ending
#print axioms reachedRunOne_ending
#print axioms run_actionStepCount
#print axioms run_nonempty

end DarkTower.WarMachine.SituatedReturnBuildRunReturned
