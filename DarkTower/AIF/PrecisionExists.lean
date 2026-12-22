import DarkTower.AIF.SoftPerception

/-!
# A settled precision exists

`Turn.PrecisionSettled` asks for a temperature `β` with
`β = β_prior + (π − π₀)·G` (Friston et al. 2017 eq. 2.7/2.8), where both `π`
and `π₀` depend on `β`. This module proves that such a `β > 0` exists.

The argument is claude-11's (2026-12-13), with an explicit small `β` in place
of a limit. Write `mean_w(γ)` for the average of `G` under the weights
`w_i·exp(−γ·G_i)`. The equation is `β_prior − β + mean_u(1/β) − mean_v(1/β) = 0`
where `u` are the posterior's weights (habit times `exp(−F)`) and `v` the
prior's (habit).

* At `β = β_prior + (max G − min G)` the left side is `≤ 0`, because both
  means lie between `min G` and `max G`.
* For small `β` the prior's mean is within `K·β` of the least `G` on its
  support (`mean_le_small`), and the posterior's mean is at least that least
  `G`, because the posterior's support is inside the prior's. So at
  `β = β_prior / (2(1 + K))` the left side is `≥ β_prior / 2 > 0`.
* The left side is continuous in `β > 0`, so it has a root between.

## What is stated

* `PrecisionExists.exists_root`: the real-analysis statement, for any two
  families of non-negative weights with the first's support inside the
  second's.
* `PrecisionExists.toReal_posterior`: the `ENNReal`-valued posterior
  `σ(ln E − F − γG)` of `Turn`, read as a real number, is
  `u_π·exp(−γ·g_π)/Σ_j u_j·exp(−γ·g_j)` with `u_π = E_π·exp(−F_π)` (0 where
  `F_π = ⊤` or `G_π = ⊤`) and `g` the real part of `G`.
* **`Trial.exists_settledFrom`**: for any perception, a settled temperature
  exists at every turn. **`Trial.exists_precisionSettled`** and
  **`Trial.exists_yields`**: so `Turn`'s turn has a result. The same for a
  turn on soft outcomes (`Trial.exists_softYields`).

## What this module does not claim

* Uniqueness of the root.
* The hypothesis of `Trial.exists_yields` is that some policy has positive
  habit and finite `F` and `G`; without one, every policy has posterior mass
  0 and the turn has no meaning. That `G` is never `−∞` is proved
  (`Trial.gFrom_ne_bot`; the observation is claude-11's). For a turn on soft
  outcomes, `F ≠ −∞` is a further hypothesis.
* The reference's 16 half-steps (`spm_MDP_VB_X.m:963–974`) are not stated,
  and neither is their convergence to a root.
-/

namespace DarkTower.AIF.PrecisionExists

open Finset

variable {P : Type*} [Fintype P]

/-- The normaliser `Σ_i w_i·exp(−γ·g_i)`. -/
noncomputable def Z (w g : P → ℝ) (γ : ℝ) : ℝ := ∑ i, w i * Real.exp (-γ * g i)

/-- The average of `g` under the weights `w_i·exp(−γ·g_i)`. -/
noncomputable def mean (w g : P → ℝ) (γ : ℝ) : ℝ :=
  (∑ i, w i * Real.exp (-γ * g i) * g i) / Z w g γ

theorem Z_pos (w g : P → ℝ) (γ : ℝ) (hw : ∀ i, 0 ≤ w i) (hex : ∃ i, w i ≠ 0) :
    0 < Z w g γ := by
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < w i * Real.exp (-γ * g i) :=
    mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) (Real.exp_pos _)
  exact lt_of_lt_of_le hpos
    (single_le_sum (f := fun j => w j * Real.exp (-γ * g j))
      (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le) (mem_univ i))

/-- The mean is at least any bound below `g` on the support. -/
theorem le_mean (w g : P → ℝ) (γ m : ℝ) (hw : ∀ i, 0 ≤ w i) (hex : ∃ i, w i ≠ 0)
    (hm : ∀ i, w i ≠ 0 → m ≤ g i) : m ≤ mean w g γ := by
  have hZ := Z_pos w g γ hw hex
  rw [mean, le_div_iff₀ hZ, Z, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · have := mul_nonneg (hw i) (Real.exp_pos (-γ * g i)).le
    nlinarith [hm i hi]

/-- The mean is at most any bound above `g` on the support. -/
theorem mean_le (w g : P → ℝ) (γ M : ℝ) (hw : ∀ i, 0 ≤ w i) (hex : ∃ i, w i ≠ 0)
    (hM : ∀ i, w i ≠ 0 → g i ≤ M) : mean w g γ ≤ M := by
  have hZ := Z_pos w g γ hw hex
  rw [mean, div_le_iff₀ hZ, Z, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · have := mul_nonneg (hw i) (Real.exp_pos (-γ * g i)).le
    nlinarith [hM i hi]

/-- `d·exp(−γ·d) ≤ 1/γ` for `γ > 0`. -/
theorem mul_exp_neg_le (γ d : ℝ) (hγ : 0 < γ) : d * Real.exp (-γ * d) ≤ 1 / γ := by
  have h1 : γ * d + 1 ≤ Real.exp (γ * d) := Real.add_one_le_exp _
  have hexp : Real.exp (-γ * d) = (Real.exp (γ * d))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hγ]
  nlinarith [Real.exp_pos (γ * d)]

/-- **For large `γ` the mean is not far above `g` at any point of the
support**: at most `g i₀ + (Σ w / w_{i₀})/γ`. Used with `i₀` attaining the
least `g` on the support. -/
theorem mean_le_small (w g : P → ℝ) (γ : ℝ) (hγ : 0 < γ) (hw : ∀ i, 0 ≤ w i) (i₀ : P)
    (hi₀ : w i₀ ≠ 0) :
    mean w g γ ≤ g i₀ + (∑ i, w i) / w i₀ / γ := by
  have hw₀ : 0 < w i₀ := lt_of_le_of_ne (hw i₀) (Ne.symm hi₀)
  have hZ := Z_pos w g γ hw ⟨i₀, hi₀⟩
  set e₀ := Real.exp (-γ * g i₀) with he₀
  have he₀pos : 0 < e₀ := Real.exp_pos _
  -- the normaliser is at least the term of `i₀`
  have hZge : w i₀ * e₀ ≤ Z w g γ :=
    single_le_sum (f := fun j => w j * Real.exp (-γ * g j))
      (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le) (mem_univ i₀)
  -- each term of the numerator, less `g i₀` times its weight, is small
  have hterm : ∀ i, w i * Real.exp (-γ * g i) * g i ≤
      g i₀ * (w i * Real.exp (-γ * g i)) + w i * e₀ / γ := by
    intro i
    by_cases hi : w i = 0
    · simp [hi]
    · have hd := mul_exp_neg_le γ (g i - g i₀) hγ
      have hsplit : Real.exp (-γ * g i) = e₀ * Real.exp (-γ * (g i - g i₀)) := by
        rw [he₀, ← Real.exp_add]; congr 1; ring
      have hwi := hw i
      have h2 : w i * e₀ * ((g i - g i₀) * Real.exp (-γ * (g i - g i₀))) ≤
          w i * e₀ * (1 / γ) :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg hwi he₀pos.le)
      have h3 : w i * Real.exp (-γ * g i) * g i =
          g i₀ * (w i * Real.exp (-γ * g i)) +
            w i * e₀ * ((g i - g i₀) * Real.exp (-γ * (g i - g i₀))) := by
        rw [hsplit]; ring
      rw [h3]
      have h4 : w i * e₀ * (1 / γ) = w i * e₀ / γ := by ring
      linarith
  have hnum : ∑ i, w i * Real.exp (-γ * g i) * g i ≤
      g i₀ * Z w g γ + (∑ i, w i) * e₀ / γ := by
    calc ∑ i, w i * Real.exp (-γ * g i) * g i
        ≤ ∑ i, (g i₀ * (w i * Real.exp (-γ * g i)) + w i * e₀ / γ) :=
          sum_le_sum fun i _ => hterm i
      _ = g i₀ * Z w g γ + (∑ i, w i) * e₀ / γ := by
          rw [sum_add_distrib, ← mul_sum, Z, sum_mul, sum_div]
  rw [mean, div_le_iff₀ hZ]
  have hsum : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  -- `(Σ w)·e₀/γ ≤ ((Σ w)/w i₀/γ)·Z`, since `Z ≥ w i₀·e₀`
  have hbound : (∑ i, w i) * e₀ / γ ≤ (∑ i, w i) / w i₀ / γ * Z w g γ := by
    have hc : 0 ≤ (∑ i, w i) / w i₀ / γ := div_nonneg (div_nonneg hsum hw₀.le) hγ.le
    calc (∑ i, w i) * e₀ / γ = (∑ i, w i) / w i₀ / γ * (w i₀ * e₀) := by
          field_simp
      _ ≤ (∑ i, w i) / w i₀ / γ * Z w g γ := mul_le_mul_of_nonneg_left hZge hc
  nlinarith [hnum, hbound]

/-- The mean is continuous in the temperature `β > 0`, with `γ = 1/β`. -/
theorem continuousOn_mean (w g : P → ℝ) (hw : ∀ i, 0 ≤ w i) (hex : ∃ i, w i ≠ 0)
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun β : ℝ => mean w g (1 / β)) (Set.Icc a b) := by
  have hinv : ContinuousOn (fun β : ℝ => 1 / β) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id fun β hβ => (lt_of_lt_of_le ha hβ.1).ne'
  have hexp : ∀ i, ContinuousOn (fun β : ℝ => Real.exp (-(1 / β) * g i)) (Set.Icc a b) :=
    fun i => Real.continuous_exp.comp_continuousOn (hinv.neg.mul continuousOn_const)
  unfold mean Z
  refine ContinuousOn.div ?_ ?_ fun β _ => (Z_pos w g (1 / β) hw hex).ne'
  · exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_const.mul (hexp i)).mul continuousOn_const
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hexp i)

/-- **The precision equation changes sign around the prior temperature.**
There are `0 < a ≤ β₀ ≤ b` with the left side continuous on `[a, b]`,
positive at `a` and not positive at `b`. -/
theorem exists_bracket (u v g : P → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huv : ∀ i, u i ≠ 0 → v i ≠ 0) (hex : ∃ i, u i ≠ 0) (β₀ : ℝ) (hβ₀ : 0 < β₀) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ β₀ ∧ β₀ ≤ b ∧
      ContinuousOn (fun β => β₀ - β + (mean u g (1 / β) - mean v g (1 / β))) (Set.Icc a b) ∧
      0 < β₀ - a + (mean u g (1 / a) - mean v g (1 / a)) ∧
      β₀ - b + (mean u g (1 / b) - mean v g (1 / b)) ≤ 0 := by
  classical
  obtain ⟨j, hj⟩ := hex
  have hexv : ∃ i, v i ≠ 0 := ⟨j, huv j hj⟩
  haveI : Nonempty P := ⟨j⟩
  obtain ⟨iM, -, hM⟩ := exists_max_image (univ : Finset P) g univ_nonempty
  obtain ⟨im, -, hm⟩ := exists_min_image (univ : Finset P) g univ_nonempty
  -- the least `g` on the support of `v`
  have hsupp : (univ.filter fun i => v i ≠ 0).Nonempty := ⟨j, by simp [huv j hj]⟩
  obtain ⟨i₀, hi₀mem, hi₀min⟩ := exists_min_image _ g hsupp
  have hi₀ : v i₀ ≠ 0 := (mem_filter.mp hi₀mem).2
  have hmin : ∀ i, v i ≠ 0 → g i₀ ≤ g i := fun i hi => hi₀min i (by simp [hi])
  have hv₀ : 0 < v i₀ := lt_of_le_of_ne (hv i₀) (Ne.symm hi₀)
  set K := (∑ i, v i) / v i₀ with hK
  have hKnn : 0 ≤ K := div_nonneg (sum_nonneg fun i _ => hv i) hv₀.le
  set R := g iM - g im with hR
  have hRnn : 0 ≤ R := sub_nonneg.mpr (hM im (mem_univ _))
  set a := β₀ / (2 * (1 + K)) with ha
  set b := β₀ + R with hb
  have hden : 0 < 2 * (1 + K) := by positivity
  have hapos : 0 < a := div_pos hβ₀ hden
  have hale : a ≤ β₀ := by
    rw [ha, div_le_iff₀ hden]; nlinarith
  have hab : a ≤ b := by linarith
  set f : ℝ → ℝ := fun β => β₀ - β + (mean u g (1 / β) - mean v g (1 / β)) with hf
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuousOn_const.sub continuousOn_id).add
      ((continuousOn_mean u g hu ⟨j, hj⟩ a b hapos).sub
        (continuousOn_mean v g hv hexv a b hapos))
  -- at the small end the left side is positive
  have hfa : 0 < f a := by
    have hγ : 0 < 1 / a := one_div_pos.mpr hapos
    have h1 : g i₀ ≤ mean u g (1 / a) :=
      le_mean u g _ _ hu ⟨j, hj⟩ fun i hi => hmin i (huv i hi)
    have h2 : mean v g (1 / a) ≤ g i₀ + K / (1 / a) :=
      mean_le_small v g _ hγ hv i₀ hi₀
    have h3 : K / (1 / a) = K * a := by field_simp
    have h4 : (1 + K) * a = β₀ / 2 := by
      rw [ha]; field_simp
    simp only [hf]
    nlinarith
  -- at the large end it is not positive
  have hfb : f b ≤ 0 := by
    have h1 : mean u g (1 / b) ≤ g iM :=
      mean_le u g _ _ hu ⟨j, hj⟩ fun i _ => hM i (mem_univ _)
    have h2 : g im ≤ mean v g (1 / b) :=
      le_mean v g _ _ hv hexv fun i _ => hm i (mem_univ _)
    simp only [hf, hb, hR]
    linarith
  exact ⟨a, b, hapos, hale, by linarith, hcont, hfa, hfb⟩

/-- **A settled precision exists.** For non-negative weights `u` (the
posterior's) and `v` (the prior's), with `u`'s support inside `v`'s and not
empty, and `β₀ > 0`, there is `β > 0` with
`β₀ − β + (mean_u(1/β) − mean_v(1/β)) = 0`. -/
theorem exists_root (u v g : P → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huv : ∀ i, u i ≠ 0 → v i ≠ 0) (hex : ∃ i, u i ≠ 0) (β₀ : ℝ) (hβ₀ : 0 < β₀) :
    ∃ β : ℝ, 0 < β ∧ β₀ - β + (mean u g (1 / β) - mean v g (1 / β)) = 0 := by
  obtain ⟨a, b, hapos, hale, hβb, hcont, hfa, hfb⟩ := exists_bracket u v g hu hv huv hex β₀ hβ₀
  obtain ⟨β, hβmem, hβ⟩ := intermediate_value_Icc' (hale.trans hβb) hcont ⟨hfb, hfa.le⟩
  exact ⟨β, lt_of_lt_of_le hapos hβmem.1, hβ⟩

/-! ## The posterior of `Turn` in these terms -/

section Bridge

open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection

/-- The real weight of a policy: habit times `exp(−F)`, 0 where `F` or `G`
is `⊤`. -/
noncomputable def weightOf (e : ℝ) (f g : EReal) : ℝ :=
  if f = ⊤ ∨ g = ⊤ then 0 else e * Real.exp (-f.toReal)

theorem weightOf_nonneg (e : ℝ) (he : 0 ≤ e) (f g : EReal) : 0 ≤ weightOf e f g := by
  unfold weightOf
  split_ifs
  · exact le_rfl
  · exact mul_nonneg he (Real.exp_pos _).le

/-- One policy's weight `E·exp(−γG − F)` as a real number. -/
theorem weight_scalar (γ : ℝ) (hγ : 0 < γ) (e : ℝ) (he : 0 ≤ e) (f g : EReal)
    (hf : f ≠ ⊥) (hg : g ≠ ⊥) :
    ENNReal.ofReal e * EReal.exp (-((γ : EReal) * g) - f) =
      ENNReal.ofReal (weightOf e f g * Real.exp (-γ * g.toReal)) := by
  induction g using EReal.rec with
  | bot => exact absurd rfl hg
  | top =>
    rw [EReal.coe_mul_top_of_pos hγ, EReal.neg_top, EReal.bot_sub]
    simp [weightOf]
  | coe g =>
    induction f using EReal.rec with
    | bot => exact absurd rfl hf
    | top =>
      rw [EReal.sub_top]
      simp [weightOf]
    | coe f =>
      have h1 : (-((γ : EReal) * (g : EReal)) - (f : EReal)) = ((-(γ * g) - f : ℝ) : EReal) := by
        push_cast; rfl
      rw [h1, EReal.exp_coe, ← ENNReal.ofReal_mul he]
      congr 1
      simp only [weightOf, EReal.coe_ne_top, or_self, if_false, EReal.toReal_coe]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

variable (t : PolicyTemperature) (E : Habit P) (F G : P → EReal)

theorem extendedPolicyWeight_eq (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) (π : P) :
    extendedPolicyWeight t E F G π =
      ENNReal.ofReal (weightOf (E.weight π) (F π) (G π) *
        Real.exp (-(policyPrecision t) * (G π).toReal)) :=
  weight_scalar _ (policyPrecision_pos t) _ (E.nonneg π) _ _ (hF π) (hG π)

/-- **`Turn`'s posterior as a real number.** -/
theorem toReal_posterior (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) (π : P) :
    (extendedPolicyPosterior t E F G π).toReal =
      weightOf (E.weight π) (F π) (G π) * Real.exp (-(policyPrecision t) * (G π).toReal) /
        Z (fun j => weightOf (E.weight j) (F j) (G j)) (fun j => (G j).toReal)
          (policyPrecision t) := by
  have hnn : ∀ j, 0 ≤ weightOf (E.weight j) (F j) (G j) *
      Real.exp (-(policyPrecision t) * (G j).toReal) := fun j =>
    mul_nonneg (weightOf_nonneg _ (E.nonneg j) _ _) (Real.exp_pos _).le
  unfold extendedPolicyPosterior
  simp only [extendedPolicyWeight_eq t E F G hF hG]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hnn π),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => hnn j)]
  rfl

/-- The posterior-weighted sum of `G` is the mean. -/
theorem sum_posterior_mul (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) :
    ∑ π, (extendedPolicyPosterior t E F G π).toReal * (G π).toReal =
      mean (fun j => weightOf (E.weight j) (F j) (G j)) (fun j => (G j).toReal)
        (policyPrecision t) := by
  simp only [toReal_posterior t E F G hF hG, mean]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ => ?_
  ring

end Bridge

end DarkTower.AIF.PrecisionExists

/-! ## A turn has a result -/

namespace DarkTower.AIF.Trial

open DarkTower.WarMachine DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.AIF.PrecisionExists

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) [Fintype U]

omit [Fintype U] in
/-- **`G` is never `−∞`**: each step's risk is `⊤` or a real number, its
ambiguity is a real number, and `G` is a finite sum of such terms, or 0, or
`⊤`. No normalisation of the preferences is needed for this. -/
theorem gFrom_ne_bot (bel : Policy U T → ℕ → Option (Belief S)) (π : Policy U T) (t : ℕ) :
    x.gFrom bel π t ≠ ⊥ := by
  unfold gFrom
  cases bel π t with
  | none => simp
  | some s =>
    by_cases ht : t < T
    · simp only [dif_pos ht]
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      refine EReal.add_ne_bot_iff.mpr ⟨?_, EReal.coe_ne_bot _⟩
      unfold DarkTower.AIF.expectedFreeEnergy PolicyHorizon.horizonEFE
      refine Finset.sum_induction _ (· ≠ ⊥)
        (fun _ _ h1 h2 => EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩) (by simp) fun τ _ => ?_
      unfold PolicyHorizon.stepTerm
      refine EReal.add_ne_bot_iff.mpr ⟨?_, EReal.coe_ne_bot _⟩
      unfold PolicyHorizon.stepRisk
      split_ifs
      · simp
      · exact EReal.coe_ne_bot _
    · simp [dif_neg ht]

/-- **A settled temperature exists**, for any perception: if no policy has
`F = −∞` or `G = −∞` and some policy has positive habit and finite `F` and
`G`. -/
theorem exists_settledFrom (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (hF : ∀ π, F π t ≠ ⊥)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ F π t ≠ ⊤ ∧ x.gFrom bel π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.SettledFrom bel F β t := by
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
  obtain ⟨β, hβ, hroot⟩ := exists_root u v g hu hv huv hexu x.betaPrior.beta x.betaPrior.beta_pos
  refine ⟨⟨β, hβ⟩, ?_⟩
  unfold SettledFrom precisionErrorFrom
  have hpost := sum_posterior_mul ⟨β, hβ⟩ x.gen.E (fun p => F p t) (fun p => x.gFrom bel p t)
    hF hG
  have hprior := sum_posterior_mul ⟨β, hβ⟩ x.gen.E (fun _ => (0 : EReal))
    (fun p => x.gFrom bel p t) (fun _ => EReal.zero_ne_bot) hG
  simp only [sub_mul, Finset.sum_sub_distrib]
  unfold posteriorFrom priorFrom
  rw [hpost, hprior]
  exact hroot

/-- **`Turn`'s precision equation has a solution.** -/
theorem exists_precisionSettled (o : ℕ → O) (t : ℕ)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ x.freeEnergy o π t ≠ ⊤ ∧
      x.expectedFreeEnergy o π t ≠ ⊤) :
    ∃ β : PolicyTemperature, x.PrecisionSettled o β t :=
  x.exists_settledFrom (x.beliefUnder o) (x.freeEnergy o) t
    (fun π => x.freeEnergy_ne_bot o π t) hex

/-- **`Turn`'s turn has a result.** -/
theorem exists_yields [DecidableEq U] [Nonempty U] (o : ℕ → O) (t : ℕ) (ht : t < T)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ x.freeEnergy o π t ≠ ⊤ ∧
      x.expectedFreeEnergy o π t ≠ ⊤) :
    ∃ r : TurnOutput U, x.Yields o t ht r := by
  obtain ⟨β, hβ⟩ := x.exists_precisionSettled o t hex
  obtain ⟨u, hu⟩ := x.exists_selects o β t ht
  exact ⟨⟨β, u⟩, hβ, hu⟩

/-- **A turn on soft outcomes has a result**, under the same conditions and
`F ≠ −∞`. -/
theorem exists_softYields [DecidableEq U] [Nonempty U] {Ω : Type*} [Fintype Ω]
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ) (t : ℕ) (ht : t < T)
    (hF : ∀ π, x.softFreeEnergy K hK ξ π t ≠ ⊥)
    (hex : ∃ π, 0 < x.gen.E.weight π ∧ x.softFreeEnergy K hK ξ π t ≠ ⊤ ∧
      x.gFrom (x.softBeliefUnder K hK ξ) π t ≠ ⊤) :
    ∃ r : TurnOutput U, x.SoftYields K hK ξ t ht r := by
  obtain ⟨β, hβ⟩ := x.exists_settledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) t
    hF hex
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ
    (x.actionMassFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t ht)
    Finset.univ_nonempty
  exact ⟨⟨β, u⟩, hβ, fun u' => hu u' (Finset.mem_univ u')⟩

end DarkTower.AIF.Trial
