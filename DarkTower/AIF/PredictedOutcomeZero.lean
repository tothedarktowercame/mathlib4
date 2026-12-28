import DarkTower.AIF.CascadeBuildSituatedModel
import DarkTower.AIF.SituatedBuildJoin

/-!
# Prediction before the first turn

At step zero a trial has not read its soft-input stream or any turn output.
Its predicted state is the model's initial prior, so its predicted outcome is
`A · q₀`.  This module records the resulting equality, nonnegativity, and
normalization without assumptions on either stream.
-/

namespace DarkTower.AIF

open DarkTower.AIF.PolicyRollout

universe u

variable {S O U Ω : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U]
  [Fintype Ω] {T : ℕ}

/-- Before the first turn, predicted outcomes are the likelihood applied to
the initial state prior. -/
theorem Trial.predictedOutcomeAt_zero_eq (x : Trial S O U T)
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (out : Fin T → TurnOutput U) (o : O) :
    x.predictedOutcomeAt K hK ξ out 0 o =
      ∑ s, x.gen.model.A s o * x.gen.model.q₀ s := rfl

/-- The prediction before the first turn is nonnegative. -/
theorem Trial.predictedOutcomeAt_zero_nonneg (x : Trial S O U T)
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (out : Fin T → TurnOutput U) (o : O) :
    0 ≤ x.predictedOutcomeAt K hK ξ out 0 o := by
  rw [x.predictedOutcomeAt_zero_eq K hK ξ out o]
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (x.gen.model.A_nonneg s o) (x.gen.model.q₀_nonneg s)

/-- The prediction before the first turn sums to one. -/
theorem Trial.predictedOutcomeAt_zero_sum (x : Trial S O U T)
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (out : Fin T → TurnOutput U) :
    ∑ o, x.predictedOutcomeAt K hK ξ out 0 o = 1 := by
  simp_rw [x.predictedOutcomeAt_zero_eq K hK ξ out]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s, x.gen.model.q₀ s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, x.gen.model.A_colsum s, one_mul]
    _ = 1 := x.gen.model.q₀_sum

/-! ## Situated finite acceptance instance -/

namespace PredictedOutcomeZeroFixture

open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

noncomputable def trial :
    Trial (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) 1 where
  gen :=
    { model := Readers.situatedOpenModelFixture
      C := Preference.constant (fun _ => 1) (fun _ => by norm_num)
      E := Habit.uniform _ }
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by norm_num
  novelty := fun _ _ => 0
  novelty_nonneg := by intros; rfl

noncomputable def kernel :=
  (situatedJoin (X := Bool) (1 / 10) (by norm_num)).kernel trial.gen.model.A

private theorem kernel_nonneg (s : SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
    (ω : Finset Bool) : 0 ≤ kernel s ω :=
  (softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω).le

example (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (o) :
    trial.predictedOutcomeAt kernel kernel_nonneg ξ out 0 o =
      ∑ s, trial.gen.model.A s o * trial.gen.model.q₀ s :=
  trial.predictedOutcomeAt_zero_eq kernel kernel_nonneg ξ out o

example (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (o) :
    0 ≤ trial.predictedOutcomeAt kernel kernel_nonneg ξ out 0 o :=
  trial.predictedOutcomeAt_zero_nonneg kernel kernel_nonneg ξ out o

example (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    ∑ o, trial.predictedOutcomeAt kernel kernel_nonneg ξ out 0 o = 1 :=
  trial.predictedOutcomeAt_zero_sum kernel kernel_nonneg ξ out

end PredictedOutcomeZeroFixture

#print axioms Trial.predictedOutcomeAt_zero_eq
#print axioms Trial.predictedOutcomeAt_zero_nonneg
#print axioms Trial.predictedOutcomeAt_zero_sum

end DarkTower.AIF
