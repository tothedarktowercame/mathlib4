import DarkTower.AIF.PredictedOutcomeSuccessor
import DarkTower.WarMachine.SituatedFixtureSettlesUpper

/-!
# The situated fixture's step-one prediction is a distribution

The generic successor theorem applies to the actual situated plan fixture:
its uniform habit gives the all-hand-over policy positive weight, the
strictly positive join kernel leaves that policy a belief, and its positive
preference makes expected free energy finite.
-/

namespace DarkTower.WarMachine.SituatedFixturePredictionOne

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.WarMachine.SituatedFixtureSettlesUpper

abbrev PlanOutcome :=
  SituatedOpenOutcome Bool (Fin 2) (Fin 2)

theorem admissible (ξ : ℕ → Finset Bool → ℝ) :
    x.SuccessorPredictionAdmissible K hK ξ 0 := by
  refine ⟨policy, policy_habit_pos, ?_, g_zero_ne_top ξ⟩
  exact Option.isSome_iff_exists.mpr (belief_zero_exists ξ)

/-- Every step-one outcome mass of the situated fixture is nonnegative. -/
theorem predictedOne_nonneg (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (o : PlanOutcome) :
    0 ≤ x.predictedOutcomeAt K hK ξ out 1 o := by
  simpa using x.predictedOutcomeAt_succ_nonneg K hK ξ out 0 o

/-- The situated fixture's step-one outcome masses sum to one, with no
assumption on its soft-input stream or turn output. -/
theorem predictedOne_sum (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    ∑ o, x.predictedOutcomeAt K hK ξ out 1 o = 1 := by
  simpa using x.predictedOutcomeAt_succ_sum K hK ξ out 0 (by norm_num)
    (admissible ξ)

#print axioms predictedOne_nonneg
#print axioms predictedOne_sum

end DarkTower.WarMachine.SituatedFixturePredictionOne
