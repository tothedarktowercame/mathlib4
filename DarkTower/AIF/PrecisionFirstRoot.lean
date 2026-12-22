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

/-- **A temperature settled from the prior exists**, under the hypotheses of
`exists_settledFrom`. -/
theorem exists_settledFromPrior (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ F π t ≠ ⊤ ∧ x.gFrom bel π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.SettledFromPrior bel F β t := by
  have hG : ∀ π, x.gFrom bel π t ≠ ⊥ := fun π => x.gFrom_ne_bot bel π t
  set u : Policy U T → ℝ := fun π => weightOf (x.gen.E.weight π) (F π t) (x.gFrom bel π t)
  set v : Policy U T → ℝ := fun π => weightOf (x.gen.E.weight π) 0 (x.gFrom bel π t)
  set g : Policy U T → ℝ := fun π => (x.gFrom bel π t).toReal
  have hu : ∀ π, 0 ≤ u π := fun π => weightOf_nonneg _ (x.gen.E.nonneg π) _ _
  have hv : ∀ π, 0 ≤ v π := fun π => weightOf_nonneg _ (x.gen.E.nonneg π) _ _
  have huv : ∀ π, u π ≠ 0 → v π ≠ 0 := by
    intro π hπ
    simp only [u, v, weightOf] at hπ ⊢
    split_ifs at hπ with h
    · exact absurd rfl hπ
    · push_neg at h
      have he : x.gen.E.weight π ≠ 0 := fun h0 => hπ (by rw [h0, zero_mul])
      simp [h.2, he]
  have hexu : ∃ π, u π ≠ 0 := by
    obtain ⟨π, hE, hFt, hGt⟩ := hex
    refine ⟨π, ?_⟩
    simp only [u, weightOf, hFt, hGt, or_self, if_false]
    exact (mul_pos hE (Real.exp_pos _)).ne'
  obtain ⟨a, b, hapos, hale, hβb, hcont, hfa, hfb⟩ :=
    exists_bracket u v g hu hv huv hexu x.betaPrior.beta x.betaPrior.beta_pos
  refine exists_isFirstRoot _
    (fun β => x.betaPrior.beta - β + (PrecisionExists.mean u g (1 / β) -
      PrecisionExists.mean v g (1 / β)))
    (fun β => ?_) x.betaPrior a b hapos hale hβb hcont hfa.le hfb
  unfold precisionErrorFrom
  have hpost := sum_posterior_mul β x.gen.E (fun p => F p t) (fun p => x.gFrom bel p t)
    hF hG
  have hprior := sum_posterior_mul β x.gen.E (fun _ => (0 : EReal))
    (fun p => x.gFrom bel p t) (fun _ => EReal.zero_ne_bot) hG
  simp only [sub_mul, Finset.sum_sub_distrib]
  unfold posteriorFrom priorFrom
  rw [hpost, hprior]
  rfl

/-- **`Turn`'s precision equation has a solution settled from the prior.** -/
theorem exists_precisionSettledFromPrior (o : ℕ → O) (t : ℕ)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ x.freeEnergy o π t ≠ ⊤ ∧
      x.expectedFreeEnergy o π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.PrecisionSettledFromPrior o β t :=
  x.exists_settledFromPrior (x.beliefUnder o) (x.freeEnergy o) t
    (fun π => x.freeEnergy_ne_bot o π t) hex

end DarkTower.AIF.Trial
