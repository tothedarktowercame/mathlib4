import DarkTower.WarMachine.SituatedBuildRunExists

/-!
# A situated action run reaches its one-step horizon

This is the existing situated fixture's action trial and hard-observation
stream.  Its stopping test is constantly false, so the run ends because it
reaches its planned length of one step.  Exactly one action is enacted;
`lastEstimate` is consequently the state estimate after that action.
-/

namespace DarkTower.WarMachine.SituatedActionLengthOne

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.SituatedBuildRunExists

/-- The fixture action trial has a soft turn at its only action index. -/
theorem turn_exists :
    ∃ r : TurnOutput (Finset (Fin 2)),
      actionTrial.SoftYields actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs) 0
        (by norm_num) r := by
  apply actionTrial.exists_softYields actionTrial.gen.model.A
    actionTrial.gen.model.A_nonneg (pointStream lowerObs) 0 (by norm_num)
  · intro π
    exact actionTrial.softFreeEnergy_ne_bot actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) π 0
  · exact ⟨SituatedFixtureSettlesLower.emptyPolicy,
      SituatedFixtureSettlesLower.emptyPolicy_habit_pos predicted
        predicted_nonneg predicted_sum,
      SituatedFixtureSettlesLower.lowerTrial_F_zero_ne_top predicted
        predicted_nonneg predicted_sum lowerObs,
      SituatedFixtureSettlesLower.lowerTrial_g_zero_ne_top predicted
        predicted_nonneg predicted_sum lowerObs⟩

/-- A chosen result of the fixture's only action turn. -/
noncomputable def turn : TurnOutput (Finset (Fin 2)) :=
  Classical.choose turn_exists

theorem turn_spec :
    actionTrial.SoftYields actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) 0
      (by norm_num) turn :=
  Classical.choose_spec turn_exists

/-- The fixture enacts its chosen turn and reaches its declared action
horizon.  The constantly-false test cannot end it early. -/
noncomputable def actionRunLengthOne :
    StoppedReadingRun actionTrial id (fun _ => False) where
  obs := lowerObs
  halt :=
    { stop := 1
      stop_le := le_rfl
      turn := fun t ht => by
        have ht0 : t = 0 := by omega
        subst t
        exact turn
      stopTemperature := actionTrial.betaPrior
      yields := by
        intro t ht
        have ht0 : t = 0 := by omega
        subst t
        exact turn_spec
      settled := (actionTrial.settledFrom_last_iff _ _ _).mpr rfl
      not_before := by simp
      met := by simp }

@[simp] theorem actionRunLengthOne_stop :
    actionRunLengthOne.halt.stop = 1 := rfl

end DarkTower.WarMachine.SituatedActionLengthOne
