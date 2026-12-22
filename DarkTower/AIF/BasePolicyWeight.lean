import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

namespace DarkTower.AIF.BasePolicyWeight

noncomputable section

variable {PolicyIndex : Type*}

/-- Unnormalised policy weight `E(π) · exp(−G(π) − F(π))`, with `G` extended. -/
def policyWeight (habit F : PolicyIndex → ℝ) (G : PolicyIndex → EReal)
    (π : PolicyIndex) : ENNReal :=
  ENNReal.ofReal (habit π) * EReal.exp (-(G π) - (F π : EReal))

/-- The policy posterior with extended `G`. -/
def policyPosterior [Fintype PolicyIndex] (habit F : PolicyIndex → ℝ)
    (G : PolicyIndex → EReal) (π : PolicyIndex) : ENNReal :=
  policyWeight habit F G π / ∑ π', policyWeight habit F G π'

/-- A policy whose expected free energy is `⊤` has weight zero. -/
theorem policyWeight_eq_zero_of_top (habit F : PolicyIndex → ℝ)
    (G : PolicyIndex → EReal) (π : PolicyIndex) (hG : G π = ⊤) :
    policyWeight habit F G π = 0 := by
  simp [policyWeight, hG]

/-- On finite `G` the weight is the real softmax weight
`E(π) · exp(−G(π) − F(π))` of `PolicyPosterior.softmaxWithFPi` (τ = 1). -/
theorem policyWeight_coe (habit F g : PolicyIndex → ℝ) (hhabit : ∀ π, 0 ≤ habit π)
    (π : PolicyIndex) :
    policyWeight habit F (fun π => (g π : EReal)) π
      = ENNReal.ofReal (habit π * Real.exp (-(g π) - F π)) := by
  rw [policyWeight, ENNReal.ofReal_mul (hhabit π)]
  congr 1

/-- The posterior sums to one whenever some policy has positive finite weight
(the total is neither `0` nor `⊤`). -/
theorem policyPosterior_sum [Fintype PolicyIndex] (habit F : PolicyIndex → ℝ)
    (G : PolicyIndex → EReal)
    (h0 : ∑ π', policyWeight habit F G π' ≠ 0)
    (htop : ∑ π', policyWeight habit F G π' ≠ ⊤) :
    ∑ π, policyPosterior habit F G π = 1 := by
  simp only [policyPosterior, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel h0 htop

end
end DarkTower.AIF.BasePolicyWeight
