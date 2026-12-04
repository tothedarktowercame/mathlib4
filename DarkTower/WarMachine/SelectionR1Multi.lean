import DarkTower.WarMachine.OutcomeModalities

/-!
# Selection reads R1 for every benefit a pick is linked to

`SelectionR1` states selection's starting belief for a pick linked to one benefit: mass
`q` that the benefit is below CAPABILITY, and an observation that ends in the pick's own
class with probability `q` and in `unrelated` with probability `1 − q`.  A pick may be
linked to several benefits.  This module states the same thing for a finite family of
linked benefits, using only what the sources give for several factors and several outcome
modalities:

* the belief over several hidden state factors is the product of the per-factor beliefs
  (the mean-field factorisation: Da Costa et al. 2020, appendix A.3,
  `refs/dacosta2020.txt:1273-1283`; `BenefitFactoredMulti.allBelief` is that product over
  benefits);
* outcomes are separated into modalities, with one likelihood and one preference per
  modality (Parr, Pezzulo and Friston 2022, `refs/parr2022.txt:6534-6542` and appendix
  C.5, `refs/parr2022.txt:13534-13542`);
* risk is the divergence of predicted outcomes from preferred outcomes (Da Costa et al.
  2020, equation 42, `refs/dacosta2020.txt:1403`).

Each linked benefit is one outcome modality.  `piKernel` is the product of the
per-benefit predictions (or preferences).  `risk_pi`: the risk of the product is the sum
over linked benefits of the per-benefit risks.  This is `OutcomeModalities.risk_prod`
for a finite family in place of a pair; no rule for combining benefits is added.

`risk_pi_unique`: for a family with exactly one member the sum is that member's risk, so
one linked benefit is the case `SelectionR1` already states.  `twoOutcome` and
`riskSum_twoOutcome` give the per-benefit term in the form of `SelectionR1.riskTwo`.

Not stated here: a token per linked benefit in `SelectionToken` (it has the one token
`benefitBelow`), and the summed `cascadeGrainG` over the patterns' trajectory.  The
sources cited do not say which benefits a pick is linked to; that is read from the store.
-/

namespace DarkTower.WarMachine.SelectionR1Multi

open scoped BigOperators
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities

noncomputable section

variable {L O : Type*} [Fintype L] [DecidableEq L] [Fintype O]

/-- The product over the linked benefits `L` of one distribution per benefit. -/
def piKernel (p : L → ProbabilityKernel Unit O) : ProbabilityKernel Unit (L → O) :=
  finiteKernel (fun _ f => ∏ b, (p b).mass () (f b))
    (fun _ f => Finset.prod_nonneg fun b _ => (p b).nonnegative () (f b))
    (by
      intro _
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun b _ => kernel_sum (p b) ())

@[simp] theorem piKernel_mass (p : L → ProbabilityKernel Unit O) (f : L → O) :
    (piKernel p).mass () f = ∏ b, (p b).mass () (f b) := rfl

/-- The marginal of the product on one benefit, weighted by any function of that
benefit's outcome. -/
theorem pi_marginal (p : L → ProbabilityKernel Unit O) (b₀ : L) (g : O → ℝ) :
    ∑ f : L → O, (∏ b, (p b).mass () (f b)) * g (f b₀) =
      ∑ o, (p b₀).mass () o * g o := by
  let h : L → O → ℝ := fun b o =>
    if b = b₀ then (p b).mass () o * g o else (p b).mass () o
  have hprod : ∀ f : L → O,
      (∏ b, (p b).mass () (f b)) * g (f b₀) = ∏ b, h b (f b) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase Finset.univ (fun b => h b (f b)) (Finset.mem_univ b₀)]
    have herase : ∏ b ∈ Finset.univ.erase b₀, (p b).mass () (f b) =
        ∏ b ∈ Finset.univ.erase b₀, h b (f b) := by
      apply Finset.prod_congr rfl
      intro b hb
      simp [h, Finset.ne_of_mem_erase hb]
    rw [herase]
    simp [h]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single b₀]
  · simp [h]
  · intro b _ hb
    simp only [h, hb, if_false]
    exact kernel_sum (p b) ()
  · simp

omit [DecidableEq L] in
/-- The KL summand of a finite product, when every factor is admissible. -/
theorem klTerm_prod (x c : L → ℝ) (hc : ∀ b, x b ≠ 0 → 0 < c b) :
    klTerm (∏ b, x b) (∏ b, c b) = ∑ b₀, (∏ b, x b) * Real.log (x b₀ / c b₀) := by
  by_cases h0 : ∃ b, x b = 0
  · obtain ⟨b, hb⟩ := h0
    have hz : ∏ b, x b = 0 := Finset.prod_eq_zero (Finset.mem_univ b) hb
    simp [klTerm, hz]
  · simp only [not_exists] at h0
    have hne : ∏ b, x b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => h0 b
    simp only [klTerm, hne, if_false]
    rw [← Finset.prod_div_distrib, Real.log_prod]
    · rw [Finset.mul_sum]
    · intro b _
      exact div_ne_zero (h0 b) (hc b (h0 b)).ne'

/-- **Risk over the linked benefits is the sum of the per-benefit risks.** -/
theorem risk_pi (q c : L → ProbabilityKernel Unit O)
    (h : ∀ b, admissible (q b) (c b)) :
    riskSum (piKernel q) (piKernel c) = ∑ b, riskSum (q b) (c b) := by
  unfold riskSum
  simp only [piKernel_mass]
  have hk : ∀ f : L → O,
      klTerm (∏ b, (q b).mass () (f b)) (∏ b, (c b).mass () (f b)) =
        ∑ b₀, (∏ b, (q b).mass () (f b)) *
          Real.log ((q b₀).mass () (f b₀) / (c b₀).mass () (f b₀)) := fun f =>
    klTerm_prod _ _ (fun b => h b (f b))
  simp_rw [hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b₀ _
  rw [pi_marginal q b₀ (fun o => Real.log ((q b₀).mass () o / (c b₀).mass () o))]
  apply Finset.sum_congr rfl
  intro o _
  rw [klTerm_eq_mul_log]

/-- **One linked benefit is the single-benefit case.** -/
theorem risk_pi_unique [Unique L] (q c : L → ProbabilityKernel Unit O)
    (h : ∀ b, admissible (q b) (c b)) :
    riskSum (piKernel q) (piKernel c) = riskSum (q default) (c default) := by
  rw [risk_pi q c h, Fintype.sum_unique]

/-- A two-outcome law: mass `q` on `true` (the pick's own class), `1 − q` on `false`
(`unrelated`). -/
def twoOutcome (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ProbabilityKernel Unit Bool :=
  finiteKernel (fun _ o => if o then q else 1 - q)
    (by intro _ o; cases o <;> simp <;> linarith)
    (by intro _; simp)

/-- The per-benefit risk in the form of `SelectionR1.riskTwo`. -/
theorem riskSum_twoOutcome (q cC : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hc0 : 0 ≤ cC) (hc1 : cC ≤ 1) :
    riskSum (twoOutcome q h0 h1) (twoOutcome cC hc0 hc1) =
      q * Real.log (q / cC) + (1 - q) * Real.log ((1 - q) / (1 - cC)) := by
  unfold riskSum
  simp [twoOutcome, finiteKernel, klTerm_eq_mul_log]

end
end DarkTower.WarMachine.SelectionR1Multi
