import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The want rule's choice: the strict minimum of G, and nothing on an exact tie

The want path gives every candidate cascade a score `G` (`WantCascadeAcceptance.wantScore`)
and binds the one candidate whose `G` is strictly below every other candidate's. When two
or more candidates share the least `G` it binds nothing and returns a typed refusal
(futon2 `want-execution/tie-at-minimum`, refusal `:want-tie-at-minimum`).

Literature (futon2 `holes/labs/wm-contract/refs/`):

* dacosta2020.txt eq. (10) and the sentence after it (lines 670–676): `Q(π) = σ(−G(π))`;
  "This means that the most likely (i.e., best) policies minimise expected free energy."
* dacosta2020.txt §6.3 (lines 710–719): the posterior can carry "an (inverse) temperature
  parameter γ multiplying the expected free energy inside the softmax function ... This
  temperature parameter regulates how precisely the softmax approximates the maximum
  function, thus recovering winner take-all architectures for high parameter values
  (technically, this converts Bayesian model averaging into Bayesian model selection, where
  the policy corresponds to a model of what the agent is doing)."

What this module states, for the posterior `Q_γ(π) ∝ exp(−γ G(π))` over a finite set of
candidates and any `γ > 0`:

* `IsChosen.posterior_lt`: the strict minimiser of `G` is strictly the most likely candidate.
* `IsChosen.posterior_tendsto_one`: as `γ` grows its posterior mass tends to 1 (the
  winner-take-all limit, model selection).
* `posterior_eq_of_G_eq`: two candidates with equal `G` have equal posterior mass at every
  `γ`. So under a tie at the least `G` no candidate is strictly the most likely, at any
  precision `γ ≥ 0` (`IsTie.no_strictly_most_likely`), and there is no candidate for the limit to
  select: `IsTie.not_isChosen`.
* `isChosen_or_isTie`: a nonempty candidate set has a strict minimiser or a tie at the
  minimum, never both, and a strict minimiser is unique.

Not stated here, and not found in the refs: that an agent facing a tie should refuse. The
refs sample from `Q(π)` in that case. The want rule refuses; what this module supplies is
that the refusal coincides exactly with the posterior having no strictly most likely
candidate. The want rule's `G` has no prior over policies (`ln E`) and no per-policy `F`;
this module is about the rule as it is, with those terms absent.
-/

namespace DarkTower.WarMachine.WantChoice

open Finset Filter Topology

variable {ι : Type*}

/-- `p` is the chosen candidate: it is in the set and its `G` is strictly below every
other candidate's. -/
def IsChosen (G : ι → ℝ) (s : Finset ι) (p : ι) : Prop :=
  p ∈ s ∧ ∀ q ∈ s, q ≠ p → G p < G q

/-- A tie at the minimum: two distinct candidates share the least `G`. -/
def IsTie (G : ι → ℝ) (s : Finset ι) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ G p = G q ∧ ∀ r ∈ s, G p ≤ G r

/-- The posterior over the candidates at precision `γ`: `exp(−γ G p)` over the sum. -/
noncomputable def posterior (γ : ℝ) (G : ι → ℝ) (s : Finset ι) (p : ι) : ℝ :=
  Real.exp (-γ * G p) / ∑ q ∈ s, Real.exp (-γ * G q)

theorem sum_exp_pos (γ : ℝ) (G : ι → ℝ) {s : Finset ι} (hs : s.Nonempty) :
    0 < ∑ q ∈ s, Real.exp (-γ * G q) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hs

/-- The chosen candidate is unique. -/
theorem IsChosen.unique {G : ι → ℝ} {s : Finset ι} {p q : ι}
    (hp : IsChosen G s p) (hq : IsChosen G s q) : p = q := by
  by_contra hne
  have h1 := hp.2 q hq.1 (Ne.symm hne)
  have h2 := hq.2 p hp.1 hne
  linarith

/-- Under a tie nothing is chosen. -/
theorem IsTie.not_isChosen {G : ι → ℝ} {s : Finset ι} (ht : IsTie G s) (p : ι) :
    ¬ IsChosen G s p := by
  obtain ⟨a, ha, b, hb, hab, hG, hmin⟩ := ht
  intro hp
  by_cases hpa : a = p
  · subst hpa
    have := hp.2 b hb (Ne.symm hab)
    linarith
  · have h1 := hp.2 a ha hpa
    have h2 := hmin p hp.1
    linarith

/-- A nonempty candidate set has a chosen candidate or a tie at the minimum. -/
theorem isChosen_or_isTie (G : ι → ℝ) {s : Finset ι} (hs : s.Nonempty) :
    (∃ p, IsChosen G s p) ∨ IsTie G s := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s G hs
  by_cases h : ∃ q ∈ s, q ≠ p ∧ G q = G p
  · obtain ⟨q, hq, hqp, hG⟩ := h
    exact Or.inr ⟨p, hp, q, hq, Ne.symm hqp, hG.symm, hmin⟩
  · left
    refine ⟨p, hp, fun q hq hqp => ?_⟩
    have hle := hmin q hq
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd ⟨q, hq, hqp, heq.symm⟩ h

/-- Equal `G` gives equal posterior mass, at every precision. -/
theorem posterior_eq_of_G_eq (γ : ℝ) {G : ι → ℝ} (s : Finset ι) {p q : ι} (h : G p = G q) :
    posterior γ G s p = posterior γ G s q := by
  unfold posterior
  rw [h]

/-- The chosen candidate is strictly the most likely one, at every positive precision
(dacosta2020 after eq. (10): "the most likely (i.e., best) policies minimise expected free
energy"). -/
theorem IsChosen.posterior_lt {G : ι → ℝ} {s : Finset ι} {p : ι} (hp : IsChosen G s p)
    {γ : ℝ} (hγ : 0 < γ) {q : ι} (hq : q ∈ s) (hqp : q ≠ p) :
    posterior γ G s q < posterior γ G s p := by
  unfold posterior
  have hpos := sum_exp_pos γ G ⟨p, hp.1⟩
  apply div_lt_div_of_pos_right _ hpos
  apply Real.exp_lt_exp.mpr
  have := hp.2 q hq hqp
  nlinarith

/-- Under a tie no candidate is strictly more likely than every other, at any precision
`γ ≥ 0`. -/
theorem IsTie.no_strictly_most_likely {G : ι → ℝ} {s : Finset ι} (ht : IsTie G s) {γ : ℝ}
    (hγ : 0 ≤ γ) (p : ι) :
    ¬ (p ∈ s ∧ ∀ q ∈ s, q ≠ p → posterior γ G s q < posterior γ G s p) := by
  obtain ⟨a, ha, b, hb, hab, hG, hmin⟩ := ht
  rintro ⟨hp, hbest⟩
  have hab' := posterior_eq_of_G_eq γ s hG
  by_cases hpa : a = p
  · subst hpa
    have := hbest b hb (Ne.symm hab)
    linarith
  · have h1 := hbest a ha hpa
    unfold posterior at h1
    have hle : Real.exp (-γ * G p) ≤ Real.exp (-γ * G a) := by
      apply Real.exp_le_exp.mpr
      have := hmin p hp
      nlinarith
    have hpos := sum_exp_pos γ G ⟨p, hp⟩
    have := div_le_div_of_nonneg_right hle hpos.le
    linarith

/-- The posterior mass of `p` written with the gaps `G q − G p`. -/
theorem posterior_eq_inv_sum (γ : ℝ) (G : ι → ℝ) {s : Finset ι} (hs : s.Nonempty) (p : ι) :
    posterior γ G s p = (∑ q ∈ s, Real.exp (-γ * (G q - G p)))⁻¹ := by
  unfold posterior
  have hpos := sum_exp_pos γ G hs
  have h : ∑ q ∈ s, Real.exp (-γ * (G q - G p))
      = (∑ q ∈ s, Real.exp (-γ * G q)) / Real.exp (-γ * G p) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [h, inv_div]

/-- As the precision grows, the chosen candidate's posterior mass tends to 1 (dacosta2020
§6.3: high precision "converts Bayesian model averaging into Bayesian model selection"). -/
theorem IsChosen.posterior_tendsto_one [DecidableEq ι] {G : ι → ℝ} {s : Finset ι} {p : ι}
    (hp : IsChosen G s p) :
    Tendsto (fun γ : ℝ => posterior γ G s p) atTop (𝓝 1) := by
  have hs : s.Nonempty := ⟨p, hp.1⟩
  have hterm : ∀ q ∈ s, Tendsto (fun γ : ℝ => Real.exp (-γ * (G q - G p))) atTop
      (𝓝 (if q = p then 1 else 0)) := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      simp
    · have hd : 0 < G q - G p := sub_pos.mpr (hp.2 q hq hqp)
      have h1 : Tendsto (fun γ : ℝ => γ * (G q - G p)) atTop atTop :=
        tendsto_id.atTop_mul_const hd
      have h2 : Tendsto (fun γ : ℝ => Real.exp (-(γ * (G q - G p)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa [hqp, neg_mul] using h2
  have hsum : Tendsto (fun γ : ℝ => ∑ q ∈ s, Real.exp (-γ * (G q - G p))) atTop
      (𝓝 (∑ q ∈ s, if q = p then (1 : ℝ) else 0)) :=
    tendsto_finsetSum s hterm
  have hone : (∑ q ∈ s, if q = p then (1 : ℝ) else 0) = 1 := by
    simp [Finset.sum_ite_eq', hp.1]
  rw [hone] at hsum
  have hinv := hsum.inv₀ (one_ne_zero)
  rw [inv_one] at hinv
  refine hinv.congr fun γ => ?_
  exact (posterior_eq_inv_sum γ G hs p).symm

end DarkTower.WarMachine.WantChoice
