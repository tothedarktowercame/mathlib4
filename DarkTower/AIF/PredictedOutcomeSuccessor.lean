import DarkTower.AIF.DeepTrial
import DarkTower.AIF.PrecisionExists
import DarkTower.AIF.ScaledLikelihood
import DarkTower.AIF.SoftTurnRecord

/-!
# Successor predictions are distributions

At a successor step, prediction averages normalized transitioned beliefs by
the policy posterior from the preceding turn.  A single positive-habit,
surviving policy with finite expected free energy makes that posterior
nonempty and normalized; policies without beliefs receive posterior mass
zero.
-/

namespace DarkTower.AIF

open PolicyPrecision PrecisionExists

universe u

namespace Trial

variable {S O U Ω : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [Fintype Ω]
  {T : ℕ} (x : Trial S O U T) (K : S → Ω → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)
  (out : Fin T → TurnOutput U)

/-- Operational admissibility at step `t`: some positive-habit policy still
has a belief and has finite expected free energy. -/
def SuccessorPredictionAdmissible (t : ℕ) : Prop :=
  ∃ π, 0 < x.gen.E.weight π ∧
    (x.softBeliefUnder K hK ξ π t).isSome ∧
    x.gFrom (x.softBeliefUnder K hK ξ) π t ≠ ⊤

private theorem successorPosterior_sum (t : ℕ) (ht : t < T)
    (hadm : x.SuccessorPredictionAdmissible K hK ξ t) :
    ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) (out ⟨t, ht⟩).temperature t π).toReal = 1 := by
  apply PrecisionExists.sum_toReal_posterior
  · exact fun π => x.softFreeEnergy_ne_bot K hK ξ π t
  · exact fun π => x.gFrom_ne_bot _ π t
  · obtain ⟨π, he, hb, hg⟩ := hadm
    refine ⟨π, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2 ⟨he.ne', ?_, hg⟩⟩
    rw [Ne, x.softFreeEnergy_eq_top_iff]
    exact Option.ne_none_iff_isSome.mpr hb

private theorem successorPosterior_zero_of_none (t : ℕ) (ht : t < T)
    (π : Policy U T) (hb : x.softBeliefUnder K hK ξ π t = none) :
    (x.posteriorFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) (out ⟨t, ht⟩).temperature t π).toReal = 0 := by
  apply PrecisionExists.toReal_posterior_of_weight_zero
  · exact fun ρ => x.softFreeEnergy_ne_bot K hK ξ ρ t
  · exact fun ρ => x.gFrom_ne_bot _ ρ t
  · simp [weightOf, x.softFreeEnergy_eq_top_iff K hK ξ π t, hb]

private theorem successorPredictedState_nonneg (t : ℕ) (s : S) :
    0 ≤ x.predictedStateAt K hK ξ out (t + 1) s := by
  unfold predictedStateAt
  exact Finset.sum_nonneg fun π _ => mul_nonneg (by
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl)
    (Finset.sum_nonneg fun s' _ => mul_nonneg (x.gen.model.B_nonneg _ _ _)
      (by
        unfold softMass
        split
        · exact ‹Belief S›.nonneg _
        · exact le_rfl))

/-- A successor predicted outcome is nonnegative. -/
theorem predictedOutcomeAt_succ_nonneg (t : ℕ) (o : O) :
    0 ≤ x.predictedOutcomeAt K hK ξ out (t + 1) o := by
  unfold predictedOutcomeAt
  exact Finset.sum_nonneg fun s _ => mul_nonneg (x.gen.model.A_nonneg s o)
    (x.successorPredictedState_nonneg K hK ξ out t s)

private theorem successorPredictedState_sum (t : ℕ) (ht : t < T)
    (hadm : x.SuccessorPredictionAdmissible K hK ξ t) :
    ∑ s, x.predictedStateAt K hK ξ out (t + 1) s = 1 := by
  simp only [predictedStateAt, dif_pos ht]
  rw [Finset.sum_comm]
  calc
    _ = ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK ξ)
          (x.softFreeEnergy K hK ξ) (out ⟨t, ht⟩).temperature t π).toReal := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.mul_sum]
      by_cases hb : x.softBeliefUnder K hK ξ π t = none
      · rw [x.successorPosterior_zero_of_none K hK ξ out t ht π hb]
        simp
      · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hb
        rw [show (∑ s, ∑ s', x.gen.model.B (x.actionAt π t) s' s *
            x.softMass K hK ξ π t s') = 1 by
          rw [Finset.sum_comm]
          calc
            _ = ∑ s', x.softMass K hK ξ π t s' := by
              apply Finset.sum_congr rfl
              intro s' _
              rw [← Finset.sum_mul, x.gen.model.B_rowsum, one_mul]
            _ = 1 := by
              simp only [softMass, hb]
              exact b.sum_one]
        simp
    _ = 1 := x.successorPosterior_sum K hK ξ out t ht hadm

/-- Under operational admissibility, the successor predicted outcome masses
sum to one. -/
theorem predictedOutcomeAt_succ_sum (t : ℕ) (ht : t < T)
    (hadm : x.SuccessorPredictionAdmissible K hK ξ t) :
    ∑ o, x.predictedOutcomeAt K hK ξ out (t + 1) o = 1 := by
  unfold predictedOutcomeAt
  rw [Finset.sum_comm]
  calc
    _ = ∑ s, x.predictedStateAt K hK ξ out (t + 1) s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, x.gen.model.A_colsum, one_mul]
    _ = 1 := x.successorPredictedState_sum K hK ξ out t ht hadm

#print axioms predictedOutcomeAt_succ_nonneg
#print axioms predictedOutcomeAt_succ_sum

end Trial

end DarkTower.AIF
