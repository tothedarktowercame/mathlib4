import DarkTower.AIF.PrecisionExists

/-!
# Which root of the precision equation is the settled one

`Turn.PrecisionSettled` asks only that the precision error
`e(β) = β_prior − β + (π − π₀)·G` (Friston et al. 2017 eq. 2.7 and appendix,
`refs/friston2017.txt:1703-1723`) is zero. That equation can have several
roots. With habits `E = [1, 1]`, `F = [3, 0]`, `G = [0, 2]` and
`β_prior = 1/5` it has three, near 0.2019, 0.3815 and 1.4668
(futon2 `holes/labs/DISCOVERY-precision-beta-root-2026-12-22.md`); that example
is not restated in Lean here.

The reference does not solve the equation from nowhere: it moves `β` from
`β_prior` along `β̇ ∝ e(β)`. A flow on the line that starts at `β_prior` and
moves in the direction of the sign of `e(β_prior)` stops at the first zero of
`e` it meets. So the settled temperature is:

* `β_prior` itself, if `e(β_prior) = 0`;
* the least root above `β_prior`, if `e(β_prior) > 0`;
* the greatest root below `β_prior`, if `e(β_prior) < 0`.

This does not depend on the step size. The reference's 16 fixed steps are a
numerical approximation of the flow and are not the definition.

* `IsFirstRoot`: the predicate, for any error function on temperatures.
* `IsFirstRoot.unique`: at most one temperature satisfies it.
* `exists_isFirstRoot`: one exists when the error is continuous and changes
  sign across a bracket around the prior.
* `mean_eq_of_marginals`, `Trial.precisionErrorFrom_eq_of_marginals`,
  `Trial.settledFromPrior_iff_of_marginals`: when the posterior's and the
  prior's weights put proportional total weight on each value of `G`, the
  error is `β_prior − β` and the prior is the settled temperature.
* `Trial.SettledFromPrior`, `Trial.PrecisionSettledFromPrior`: the predicate
  for the soft and the exact turn; each implies `SettledFrom` /
  `PrecisionSettled`, is unique, and exists under the hypotheses of
  `exists_settledFrom` / `exists_precisionSettled`.

## Declared

* `PrecisionSettled`, `Yields` and the run records are unchanged: they still
  accept any root. A record whose temperature is a later root satisfies them
  and does not satisfy `PrecisionSettledFromPrior`. Moving the records to
  the predicate here is a separate change.
-/

namespace DarkTower.AIF.PrecisionExists

open DarkTower.WarMachine.PolicyPrecision

/-- `β` is the zero of `e` first reached from `β₀` in the direction of the
sign of `e β₀`: a zero, on the side that sign points to, with no zero from
`β₀` (included) up to `β` (excluded). -/
def IsFirstRoot (e : PolicyTemperature → ℝ) (β₀ β : PolicyTemperature) : Prop :=
  e β = 0 ∧ (0 < e β₀ → β₀.beta ≤ β.beta) ∧ (e β₀ < 0 → β.beta ≤ β₀.beta) ∧
    ∀ c : PolicyTemperature,
      (β₀.beta ≤ c.beta ∧ c.beta < β.beta) ∨ (β.beta < c.beta ∧ c.beta ≤ β₀.beta) → e c ≠ 0

theorem PolicyTemperature.ext_beta {β β' : PolicyTemperature} (h : β.beta = β'.beta) :
    β = β' := by
  cases β; cases β'; simp_all

/-- If the error is already zero at the prior, the prior is the settled
temperature. -/
theorem IsFirstRoot.eq_prior {e : PolicyTemperature → ℝ} {β₀ β : PolicyTemperature}
    (h : IsFirstRoot e β₀ β) (h0 : e β₀ = 0) : β = β₀ := by
  apply PolicyTemperature.ext_beta
  rcases lt_trichotomy β₀.beta β.beta with hlt | heq | hgt
  · exact absurd h0 (h.2.2.2 β₀ (Or.inl ⟨le_refl _, hlt⟩))
  · exact heq.symm
  · exact absurd h0 (h.2.2.2 β₀ (Or.inr ⟨hgt, le_refl _⟩))

private theorem IsFirstRoot.not_lt {e : PolicyTemperature → ℝ} {β₀ β β' : PolicyTemperature}
    (h : IsFirstRoot e β₀ β) (h' : IsFirstRoot e β₀ β') : ¬ β.beta < β'.beta := by
  intro hlt
  rcases lt_trichotomy (e β₀) 0 with hneg | hzero | hpos
  · exact h.2.2.2 β' (Or.inr ⟨hlt, h'.2.2.1 hneg⟩) h'.1
  · rw [h.eq_prior hzero, h'.eq_prior hzero] at hlt
    exact lt_irrefl _ hlt
  · exact h'.2.2.2 β (Or.inl ⟨h.2.1 hpos, hlt⟩) h.1

/-- **The settled temperature is unique.** -/
theorem IsFirstRoot.unique {e : PolicyTemperature → ℝ} {β₀ β β' : PolicyTemperature}
    (h : IsFirstRoot e β₀ β) (h' : IsFirstRoot e β₀ β') : β = β' :=
  PolicyTemperature.ext_beta
    (le_antisymm (_root_.not_lt.mp (h'.not_lt h)) (_root_.not_lt.mp (h.not_lt h')))

/-- A zero that lies beyond another zero, on the side the sign points to, is
not the settled temperature. -/
theorem not_isFirstRoot_of_root_between {e : PolicyTemperature → ℝ}
    {β₀ β c : PolicyTemperature} (hc : e c = 0)
    (hbetween : (β₀.beta ≤ c.beta ∧ c.beta < β.beta) ∨ (β.beta < c.beta ∧ c.beta ≤ β₀.beta)) :
    ¬ IsFirstRoot e β₀ β :=
  fun h => h.2.2.2 c hbetween hc

/-- **A settled temperature exists** when the error agrees on `β > 0` with a
real function that is continuous on a bracket `[a, b]` around the prior, not
negative at `a` and not positive at `b`. -/
theorem exists_isFirstRoot (e : PolicyTemperature → ℝ) (f : ℝ → ℝ)
    (hef : ∀ β : PolicyTemperature, e β = f β.beta) (β₀ : PolicyTemperature) (a b : ℝ)
    (ha : 0 < a) (haβ : a ≤ β₀.beta) (hβb : β₀.beta ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hfa : 0 ≤ f a) (hfb : f b ≤ 0) :
    ∃ β : PolicyTemperature, IsFirstRoot e β₀ β := by
  rcases lt_trichotomy (e β₀) 0 with hneg | hzero | hpos
  · -- the greatest zero in `[a, β₀]`
    have hcont' : ContinuousOn f (Set.Icc a β₀.beta) :=
      hcont.mono (Set.Icc_subset_Icc_right hβb)
    set Z : Set ℝ := Set.Icc a β₀.beta ∩ f ⁻¹' {0} with hZ
    have hZne : Z.Nonempty := by
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' haβ hcont'
        ⟨by rw [← hef]; exact hneg.le, hfa⟩
      exact ⟨c, hc, hfc⟩
    have hZc : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset
        (hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        Set.inter_subset_left
    obtain ⟨c, hcZ, hcmax⟩ := hZc.exists_isGreatest hZne
    have hcpos : 0 < c := lt_of_lt_of_le ha hcZ.1.1
    refine ⟨⟨c, hcpos⟩, ?_, fun h => absurd h (not_lt.mpr hneg.le), fun _ => hcZ.1.2, ?_⟩
    · rw [hef]; exact hcZ.2
    · rintro d (⟨h1, h2⟩ | ⟨h1, h2⟩) hd
      · exact absurd (lt_of_le_of_lt h1 h2) (not_lt.mpr hcZ.1.2)
      · have : d.beta ∈ Z := ⟨⟨hcZ.1.1.trans h1.le, h2⟩, by
          show f d.beta = 0
          rw [← hef]; exact hd⟩
        exact absurd (hcmax this) (not_le.mpr h1)
  · exact ⟨β₀, hzero, fun _ => le_refl _, fun _ => le_refl _, by
      rintro d (⟨h1, h2⟩ | ⟨h1, h2⟩) _
      · exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)⟩
  · -- the least zero in `[β₀, b]`
    have hcont' : ContinuousOn f (Set.Icc β₀.beta b) :=
      hcont.mono (Set.Icc_subset_Icc_left haβ)
    set Z : Set ℝ := Set.Icc β₀.beta b ∩ f ⁻¹' {0} with hZ
    have hZne : Z.Nonempty := by
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hβb hcont'
        ⟨hfb, by rw [← hef]; exact hpos.le⟩
      exact ⟨c, hc, hfc⟩
    have hZc : IsCompact Z :=
      isCompact_Icc.of_isClosed_subset
        (hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        Set.inter_subset_left
    obtain ⟨c, hcZ, hcmin⟩ := hZc.exists_isLeast hZne
    have hcpos : 0 < c := lt_of_lt_of_le β₀.beta_pos hcZ.1.1
    refine ⟨⟨c, hcpos⟩, ?_, fun _ => hcZ.1.1, fun h => absurd h (not_lt.mpr hpos.le), ?_⟩
    · rw [hef]; exact hcZ.2
    · rintro d (⟨h1, h2⟩ | ⟨h1, h2⟩) hd
      · have : d.beta ∈ Z := ⟨⟨h1, h2.le.trans hcZ.1.2⟩, by
          show f d.beta = 0
          rw [← hef]; exact hd⟩
        exact absurd (hcmin this) (not_le.mpr h2)
      · exact absurd (lt_of_lt_of_le h1 h2) (not_lt.mpr hcZ.1.1)

/-! ## When the equation has only the prior as a root -/

section Marginals

open Finset

variable {P : Type*} [Fintype P]

/-- A weighted sum of a function of `g` reads only the total weight on each
value of `g`. -/
theorem sum_mul_comp (w g : P → ℝ) (φ : ℝ → ℝ) :
    ∑ i, w i * φ (g i) =
      ∑ y ∈ univ.image g, (∑ i ∈ univ.filter (fun i => g i = y), w i) * φ y := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ.image g)
    (fun i _ => mem_image_of_mem g (mem_univ i))]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

/-- **If the two weightings put proportional total weight on each value of
`g`, their means agree at every `γ`.** This holds when `F` and `G` are
independent under the habit (the table of habit mass by `F` value and `G`
value has rank at most one), and in particular when every policy has the same
`F`. -/
theorem mean_eq_of_marginals (u v g : P → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (h : ∀ y, ∑ i ∈ univ.filter (fun i => g i = y), u i =
      κ * ∑ i ∈ univ.filter (fun i => g i = y), v i) (γ : ℝ) :
    mean u g γ = mean v g γ := by
  have key : ∀ φ : ℝ → ℝ, ∑ i, u i * φ (g i) = κ * ∑ i, v i * φ (g i) := by
    intro φ
    rw [sum_mul_comp u g φ, sum_mul_comp v g φ, mul_sum]
    exact sum_congr rfl fun y _ => by rw [h y, mul_assoc]
  have hnum : ∑ i, u i * Real.exp (-γ * g i) * g i =
      κ * ∑ i, v i * Real.exp (-γ * g i) * g i := by
    simpa [mul_assoc] using key fun y => Real.exp (-γ * y) * y
  have hZ : Z u g γ = κ * Z v g γ := key fun y => Real.exp (-γ * y)
  unfold mean
  rw [hnum, hZ, mul_div_mul_left _ _ hκ]

end Marginals

end DarkTower.AIF.PrecisionExists

namespace DarkTower.AIF.Trial

open DarkTower.WarMachine DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.AIF.PrecisionExists

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) [Fintype U]

/-- **Precision, settled from the prior** (soft turn): the zero of the
precision error first reached from `β_prior` (Friston et al. 2017 eq. 2.7,
with the flow from `β_prior`). -/
def SettledFromPrior (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : PolicyTemperature) (t : ℕ) : Prop :=
  IsFirstRoot (fun c => x.precisionErrorFrom bel F c t) x.betaPrior β

/-- **Precision, settled from the prior**: the zero of `precisionError` first
reached from `β_prior`. -/
def PrecisionSettledFromPrior (o : ℕ → O) (β : PolicyTemperature) (t : ℕ) : Prop :=
  IsFirstRoot (fun c => x.precisionError o c t) x.betaPrior β

theorem SettledFromPrior.settledFrom {bel : Policy U T → ℕ → Option (Belief S)}
    {F : Policy U T → ℕ → EReal} {β : PolicyTemperature} {t : ℕ}
    (h : x.SettledFromPrior bel F β t) : x.SettledFrom bel F β t := h.1

theorem PrecisionSettledFromPrior.precisionSettled {o : ℕ → O} {β : PolicyTemperature} {t : ℕ}
    (h : x.PrecisionSettledFromPrior o β t) : x.PrecisionSettled o β t := h.1

theorem SettledFromPrior.unique {bel : Policy U T → ℕ → Option (Belief S)}
    {F : Policy U T → ℕ → EReal} {β β' : PolicyTemperature} {t : ℕ}
    (h : x.SettledFromPrior bel F β t) (h' : x.SettledFromPrior bel F β' t) : β = β' :=
  IsFirstRoot.unique h h'

/-- **The temperature settled from the prior is unique.** -/
theorem PrecisionSettledFromPrior.unique {o : ℕ → O} {β β' : PolicyTemperature} {t : ℕ}
    (h : x.PrecisionSettledFromPrior o β t) (h' : x.PrecisionSettledFromPrior o β' t) :
    β = β' :=
  IsFirstRoot.unique h h'

/-- The weights of the posterior, the weights of the prior, and `G` as real
numbers, in the terms of `PrecisionExists`. -/
noncomputable def posteriorWeight (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (π : Policy U T) : ℝ :=
  weightOf (x.gen.E.weight π) (F π t) (x.gFrom bel π t)

noncomputable def priorWeight (bel : Policy U T → ℕ → Option (Belief S)) (t : ℕ)
    (π : Policy U T) : ℝ :=
  weightOf (x.gen.E.weight π) 0 (x.gFrom bel π t)

noncomputable def gReal (bel : Policy U T → ℕ → Option (Belief S)) (t : ℕ)
    (π : Policy U T) : ℝ :=
  (x.gFrom bel π t).toReal

/-- **The precision error as a real function of `β`.** -/
theorem precisionErrorFrom_eq_mean (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥) (β : PolicyTemperature) :
    x.precisionErrorFrom bel F β t =
      x.betaPrior.beta - β.beta +
        (PrecisionExists.mean (x.posteriorWeight bel F t) (x.gReal bel t) (1 / β.beta) -
          PrecisionExists.mean (x.priorWeight bel t) (x.gReal bel t) (1 / β.beta)) := by
  have hG : ∀ π, x.gFrom bel π t ≠ ⊥ := fun π => x.gFrom_ne_bot bel π t
  unfold precisionErrorFrom
  have hpost := sum_posterior_mul β x.gen.E (fun p => F p t) (fun p => x.gFrom bel p t)
    hF hG
  have hprior := sum_posterior_mul β x.gen.E (fun _ => (0 : EReal))
    (fun p => x.gFrom bel p t) (fun _ => EReal.zero_ne_bot) hG
  simp only [sub_mul, Finset.sum_sub_distrib]
  unfold posteriorFrom priorFrom
  rw [hpost, hprior]
  rfl

/-- **A temperature settled from the prior exists**, under the hypotheses of
`exists_settledFrom`. -/
theorem exists_settledFromPrior (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ F π t ≠ ⊤ ∧ x.gFrom bel π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.SettledFromPrior bel F β t := by
  have hu : ∀ π, 0 ≤ x.posteriorWeight bel F t π :=
    fun π => weightOf_nonneg _ (x.gen.E.nonneg π) _ _
  have hv : ∀ π, 0 ≤ x.priorWeight bel t π :=
    fun π => weightOf_nonneg _ (x.gen.E.nonneg π) _ _
  have huv : ∀ π, x.posteriorWeight bel F t π ≠ 0 → x.priorWeight bel t π ≠ 0 := by
    intro π hπ
    simp only [posteriorWeight, priorWeight, weightOf] at hπ ⊢
    split_ifs at hπ with h
    · exact absurd rfl hπ
    · push_neg at h
      have he : x.gen.E.weight π ≠ 0 := fun h0 => hπ (by rw [h0, zero_mul])
      simp [h.2, he]
  have hexu : ∃ π, x.posteriorWeight bel F t π ≠ 0 := by
    obtain ⟨π, hE, hFt, hGt⟩ := hex
    refine ⟨π, ?_⟩
    simp only [posteriorWeight, weightOf, hFt, hGt, or_self, if_false]
    exact (mul_pos hE (Real.exp_pos _)).ne'
  obtain ⟨a, b, hapos, hale, hβb, hcont, hfa, hfb⟩ :=
    exists_bracket _ _ (x.gReal bel t) hu hv huv hexu x.betaPrior.beta x.betaPrior.beta_pos
  exact exists_isFirstRoot _ _ (fun β => x.precisionErrorFrom_eq_mean bel F t hF β)
    x.betaPrior a b hapos hale hβb hcont hfa.le hfb

/-- **With proportional weight on each value of `G`, the precision error is
`β_prior − β` at every temperature.** -/
theorem precisionErrorFrom_eq_of_marginals (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥) (κ : ℝ) (hκ : κ ≠ 0)
    (h : ∀ y, ∑ π ∈ Finset.univ.filter (fun π => x.gReal bel t π = y),
        x.posteriorWeight bel F t π =
      κ * ∑ π ∈ Finset.univ.filter (fun π => x.gReal bel t π = y), x.priorWeight bel t π)
    (β : PolicyTemperature) :
    x.precisionErrorFrom bel F β t = x.betaPrior.beta - β.beta := by
  rw [x.precisionErrorFrom_eq_mean bel F t hF β,
    mean_eq_of_marginals _ _ _ κ hκ h, sub_self, add_zero]

/-- **Then the prior temperature is the settled one, and the only root.** -/
theorem settledFromPrior_iff_of_marginals (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥) (κ : ℝ) (hκ : κ ≠ 0)
    (h : ∀ y, ∑ π ∈ Finset.univ.filter (fun π => x.gReal bel t π = y),
        x.posteriorWeight bel F t π =
      κ * ∑ π ∈ Finset.univ.filter (fun π => x.gReal bel t π = y), x.priorWeight bel t π)
    (β : PolicyTemperature) :
    x.SettledFromPrior bel F β t ↔ β = x.betaPrior := by
  have he : ∀ c : PolicyTemperature,
      x.precisionErrorFrom bel F c t = x.betaPrior.beta - c.beta :=
    x.precisionErrorFrom_eq_of_marginals bel F t hF κ hκ h
  have h0 : x.precisionErrorFrom bel F x.betaPrior t = 0 := by rw [he, sub_self]
  constructor
  · intro hs
    exact IsFirstRoot.eq_prior hs h0
  · rintro rfl
    refine ⟨h0, fun _ => le_refl _, fun _ => le_refl _, ?_⟩
    rintro d (⟨h1, h2⟩ | ⟨h1, h2⟩) _
    · exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

/-- **`Turn`'s precision equation has a solution settled from the prior.** -/
theorem exists_precisionSettledFromPrior (o : ℕ → O) (t : ℕ)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ x.freeEnergy o π t ≠ ⊤ ∧
      x.expectedFreeEnergy o π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.PrecisionSettledFromPrior o β t :=
  x.exists_settledFromPrior (x.beliefUnder o) (x.freeEnergy o) t
    (fun π => x.freeEnergy_ne_bot o π t) hex

end DarkTower.AIF.Trial
