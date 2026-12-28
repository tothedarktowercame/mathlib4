import DarkTower.WarMachine.SituatedReturnPlanFixture
import DarkTower.AIF.PredictedOutcomeSuccessor

/-!
# Step-one support of the single-move return plan

The fixture's only supported plan policy adds square `1`.  Accordingly its
step-one prediction is supported only on situated snapshots whose partial
cascade contains that square.
-/

namespace DarkTower.WarMachine.SituatedReturnPlanPrediction

set_option maxRecDepth 2000

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open SituatedReturnPlanFixture

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev PlanState := SituatedBuildState Bool (Fin 2) (Fin 2) Bool

private theorem softMass_zero_of_q0_zero (ξ : ℕ → Finset Bool → ℝ)
    (s : PlanState) (hs : x.gen.model.q₀ s = 0) :
    x.softMass K hK ξ addReturnSquarePolicy 0 s = 0 := by
  unfold Trial.softMass
  cases hb : x.softBeliefUnder K hK ξ addReturnSquarePolicy 0 with
  | none => rfl
  | some b =>
      change softBayes K hK noTransition noTransition_nonneg (ξ 0)
        (initialBeliefAsBelief x.gen.model) = some b at hb
      have hp := softBayes_p K hK noTransition noTransition_nonneg (ξ 0)
        (initialBeliefAsBelief x.gen.model)
      rw [hb] at hp
      simp only [Option.map_some] at hp
      rw [predictedState_noTransition] at hp
      unfold softUpdate at hp
      split at hp
      · contradiction
      · have hfun := congrFun (Option.some.inj hp.symm) s
        simp [initialBeliefAsBelief, hs] at hfun
        change b.p s = 0
        exact hfun.symm

private theorem q0_zero_of_not_start (s : PlanState)
    (hs : s.build.1 ≠ start) : x.gen.model.q₀ s = 0 := by
  change (if s.start = ∅ ∧ s.build.1 = start then
    EndPrediction.uniformFixture.mass start ∅ s.finish *
      SituatedFixtureSettlesUpper.hiddenMass s.build.2 else 0) = 0
  rw [if_neg]
  exact fun h => hs h.2

private theorem predictedState_zero_of_square_absent
    (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)))
    (s : PlanState) (hs : 1 ∉ s.build.1.squares) :
    x.predictedStateAt K hK ξ out 1 s = 0 := by
  classical
  simp only [Trial.predictedStateAt, dif_pos (by norm_num : 0 < 1)]
  apply Finset.sum_eq_zero
  intro π _
  by_cases hp : π = addReturnSquarePolicy
  · subst π
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s' _
    by_cases hstart : s'.build.1 = start
    · have hB : x.gen.model.B (x.actionAt addReturnSquarePolicy 0) s' s = 0 := by
        change situatedBuildKernel EndPrediction.uniformFixture (.addSquare 1) s' s = 0
        unfold situatedBuildKernel
        split_ifs with _ hbuild
        · exfalso
          apply hs
          rw [hbuild, hstart]
          simp [step, start]
        · rfl
        · rfl
      rw [hB, zero_mul]
    · rw [softMass_zero_of_q0_zero ξ s' (q0_zero_of_not_start s' hstart), mul_zero]
  · have hz : x.gen.E.weight π = 0 := by
      change planHabit.weight π = 0
      exact planHabit_other_zero hp
    rw [x.posteriorFrom_eq_zero_of_habit_zero
      (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ)
      (out ⟨0, by norm_num⟩).temperature 0 π hz]
    simp

noncomputable def predicted (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (o : PlanOutcome) : ℝ :=
  x.predictedOutcomeAt K hK ξ out 1 o

/-- Outcomes whose exposed partial cascade omits square `1` have zero
step-one predicted mass. -/
theorem predicted_zero_of_square_absent
    (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)))
    (o : PlanOutcome) (ho : 1 ∉ o.1.2.squares) :
    predicted ξ out o = 0 := by
  unfold predicted Trial.predictedOutcomeAt
  apply Finset.sum_eq_zero
  intro s _
  by_cases hA : 0 < x.gen.model.A s o
  · have hsnap := Readers.situatedOpenA_snapshot_of_pos
      Readers.situatedReadersFixture hA
    have hs : 1 ∉ s.build.1.squares := by
      rw [hsnap] at ho
      exact ho
    rw [predictedState_zero_of_square_absent ξ out s hs, mul_zero]
  · have hAz : x.gen.model.A s o = 0 :=
      le_antisymm (not_lt.mp hA) (x.gen.model.A_nonneg s o)
    rw [hAz, zero_mul]

theorem predicted_nonneg (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (o : PlanOutcome) :
    0 ≤ predicted ξ out o :=
  x.predictedOutcomeAt_succ_nonneg K hK ξ out 0 o

/-- The supported policy supplies successor admissibility, so the step-one
prediction is normalized for every turn-output stream. -/
theorem predicted_sum (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    ∑ o, predicted ξ out o = 1 := by
  apply x.predictedOutcomeAt_succ_sum K hK ξ out 0 (by norm_num)
  refine ⟨addReturnSquarePolicy, planHabit_policy_pos, ?_, g_zero_ne_top ξ⟩
  exact Option.isSome_iff_exists.mpr (belief_zero_exists ξ)

#print axioms predicted_zero_of_square_absent
#print axioms predicted_nonneg
#print axioms predicted_sum

end DarkTower.WarMachine.SituatedReturnPlanPrediction
