import DarkTower.WarMachine.BenefitFactoredG

/-!
# Several benefits at once

`BenefitFactoredG` pairs a lane's hidden state with one benefit's rung. Here the
benefit factor is all of them: a configuration `B → Rung`, one rung per benefit, with
R1's belief taken as a product over benefits (`allBelief`; the mean-field form, as in
`BenefitBelief`'s factorisation remark).

* `allBelief_marginal`: the marginal of the product on any one benefit is R1's belief
  about that benefit. So G's initial belief over all benefits agrees with R1 on each.
* `jointInitialAll` pairs a lane's initial belief with that product;
  `initialAll_marginal`: its marginal on benefit `b` is again R1's belief about `b`, for
  any lane.

The per-benefit transition is the one of `BenefitFactoredG` applied to each benefit with
its own delivery predicate; under conditional independence of the benefits given the
lane's state, each benefit's one-step marginal is `BenefitFactoredG.one_step_rung` for
that benefit. Stating the joint multi-benefit transition is left to the port design,
which decides whether benefits share deliverables.
-/

namespace DarkTower.WarMachine.BenefitFactoredMulti

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.BenefitBelief

noncomputable section

variable {B X : Type*} [Fintype B] [DecidableEq B] [Fintype X]

/-- R1's belief over all benefits: the product of the per-benefit beliefs. -/
def allBelief (r : R1 B) : ProbabilityKernel Unit (B → Rung) :=
  finiteKernel (fun _ f => ∏ b, (belief r b).mass () (f b))
    (fun _ f => Finset.prod_nonneg fun b _ => (belief r b).nonnegative () (f b))
    (by
      intro _
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun b _ => kernel_sum (belief r b) ())

/-- **Each benefit's marginal is R1's belief about it.** -/
theorem allBelief_marginal (r : R1 B) (b₀ : B) (k : Rung) :
    ∑ f : B → Rung, (if f b₀ = k then (allBelief r).mass () f else 0) =
      (belief r b₀).mass () k := by
  let g : B → Rung → ℝ := fun b j =>
    if b = b₀ then (if j = k then (belief r b).mass () j else 0) else (belief r b).mass () j
  have hprod : ∀ f : B → Rung,
      (if f b₀ = k then (allBelief r).mass () f else 0) = ∏ b, g b (f b) := by
    intro f
    by_cases hf : f b₀ = k
    · rw [if_pos hf]
      show ∏ b, (belief r b).mass () (f b) = ∏ b, g b (f b)
      apply Finset.prod_congr rfl
      intro b _
      by_cases hb : b = b₀
      · subst hb; simp [g, hf]
      · simp [g, hb]
    · rw [if_neg hf]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ b₀)
      simp [g, hf]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single b₀]
  · simp [g]
  · intro b _ hb
    simp only [g, hb, if_false]
    exact kernel_sum (belief r b) ()
  · simp

/-- G's initial belief over a lane's state and all benefits. -/
def jointInitialAll (q : ProbabilityKernel Unit X) (r : R1 B) :
    ProbabilityKernel Unit (X × (B → Rung)) :=
  prodKernel q (allBelief r)

/-- **G starts from R1 on every benefit, for any lane.** -/
theorem initialAll_marginal (q : ProbabilityKernel Unit X) (r : R1 B) (b₀ : B) (k : Rung) :
    ∑ x, ∑ f : B → Rung, (if f b₀ = k then (jointInitialAll q r).mass () (x, f) else 0) =
      (belief r b₀).mass () k := by
  have h : ∀ x, ∑ f : B → Rung, (if f b₀ = k then (jointInitialAll q r).mass () (x, f) else 0) =
      q.mass () x * (belief r b₀).mass () k := by
    intro x
    rw [← allBelief_marginal r b₀ k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp [jointInitialAll]
  simp_rw [h, ← Finset.sum_mul, kernel_sum q (), one_mul]

end
end DarkTower.WarMachine.BenefitFactoredMulti
