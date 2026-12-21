import DarkTower.AIF.Turn
import DarkTower.AIF.PrecisionExists
import DarkTower.AIF.TrialLearning

/-!
# A likelihood scaled by a factor that does not depend on the state

Diagram queue DQ1 (`futon2 wm-defproject.clj`), conservativity, general form.
Joe, 2026-12-13: "kinds themselves could be extensible later too". Adding a
kind of outcome does change what an agent believes, in general. What leaves
everything else as it was is a kind that says nothing about the state. This
module states that in the form it takes for any two trials, before any talk
of kinds:

`x'` **reads through** `x` (`ReadsThrough`) when each outcome `o'` of `x'`
maps to an outcome `ρ o'` of `x`, and the likelihood of `o'` in every state
is that of `ρ o'` times a positive number `κ o'` that does not depend on the
state; and the two have the same transitions, first-state belief, habit and
starting temperature.

Then, for any observations `o'` of `x'`, against `x` observing `ρ ∘ o'`:

1. `beliefUnder_eq`: the belief under every policy is the same.
2. `freeEnergy_eq`: `F` differs by `−Σ_τ ln κ(o'_τ)`, which does not mention
   the policy.
4. `policyPosterior_eq`, `policyPrior_eq`, `selects_iff`: where `G` also
   differs by a constant that does not mention the policy, the posterior and
   the prior over policies are equal at every temperature, and the same
   actions are selected.

5. `precisionError_eq`, `yields_iff`: the precision equation has the same
   roots, so a turn yields the same temperature and action.

6. `restrictRun`, `stateEstimate_restrictRun`: a run of `x'` restricts to a
   run of `x` with the same result at every turn and the same state estimate
   (`Smoothing.smoothed_scaled`: smoothing does not see the scaling).

The instance for one more kind of outcome, its `G` (3) and learning (7) are
in `AddKind`.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

variable {S O O' U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype O'] [DecidableEq O']

/-! ## One update -/

omit [DecidableEq S] [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O'] in
theorem observationProbability_scaled (A : S → O → ℝ) (A' : S → O' → ℝ) (B : S → S → ℝ)
    (o : O) (o' : O') (p : S → ℝ) (κ : ℝ) (hA : ∀ z, A' z o' = κ * A z o) :
    observationProbability A' B o' p = κ * observationProbability A B o p := by
  unfold observationProbability
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [hA, mul_assoc]

omit [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O'] in
/-- Scaling the likelihood of the observation by a nonzero number, the same
in every state, does not change the exact update. -/
theorem exactBeliefUpdate_scaled (A : S → O → ℝ) (A' : S → O' → ℝ) (B : S → S → ℝ)
    (o : O) (o' : O') (p : S → ℝ) {κ : ℝ} (hκ : κ ≠ 0) (hA : ∀ z, A' z o' = κ * A z o) :
    exactBeliefUpdate A' B o' p = exactBeliefUpdate A B o p := by
  have hobs := observationProbability_scaled A A' B o o' p κ hA
  unfold exactBeliefUpdate exactUpdate
  rw [hobs]
  by_cases h0 : observationProbability A B o p = 0
  · simp [h0]
  · rw [if_neg (mul_ne_zero hκ h0), if_neg h0]
    congr 1
    funext z
    rw [hA]
    field_simp

omit [DecidableEq S] in
theorem belief_p_injective : Function.Injective (fun b : Belief S => b.p) := by
  intro a b h
  cases a; cases b
  simp_all

/-- The same for `bayesUpdate`, with the transitions allowed to be given as
two equal functions. -/
theorem bayesUpdate_scaled (M : ForwardModel S O U) (M' : ForwardModel S O' U)
    (B B' : S → S → ℝ) (hB : ∀ s s', 0 ≤ B s s') (hB' : ∀ s s', 0 ≤ B' s s') (hBB : B' = B)
    (o : O) (o' : O') (s : Belief S) {κ : ℝ} (hκ : κ ≠ 0)
    (hA : ∀ z, M'.A z o' = κ * M.A z o) :
    bayesUpdate M' B' hB' o' s = bayesUpdate M B hB o s := by
  subst hBB
  apply Option.map_injective belief_p_injective
  rw [bayesUpdate_p, bayesUpdate_p]
  exact exactBeliefUpdate_scaled M.A M'.A B' o o' s.p hκ hA

/-! ## Two trials -/

variable {T : ℕ}

/-- `x'` reads through `x`: its outcomes map to `x`'s by `ρ`, its likelihood
is `x`'s times `κ`, which does not depend on the state, and the rest of the
two models is the same. Preferences and novelty are not constrained here. -/
structure ReadsThrough (x : Trial S O U T) (x' : Trial S O' U T) (ρ : O' → O)
    (κ : O' → ℝ) : Prop where
  A : ∀ s o', x'.gen.model.A s o' = κ o' * x.gen.model.A s (ρ o')
  κ_pos : ∀ o', 0 < κ o'
  B : x'.gen.model.B = x.gen.model.B
  q₀ : x'.gen.model.q₀ = x.gen.model.q₀
  E : x'.gen.E = x.gen.E
  beta : x'.betaPrior = x.betaPrior

namespace ReadsThrough

variable {x : Trial S O U T} {x' : Trial S O' U T} {ρ : O' → O} {κ : O' → ℝ}
  (h : ReadsThrough x x' ρ κ) (o' : ℕ → O')

include h

/-- **(1) The beliefs are the same.** -/
theorem beliefUnder_eq (π : Policy U T) (t : ℕ) :
    x'.beliefUnder o' π t = x.beliefUnder (fun τ => ρ (o' τ)) π t := by
  induction t with
  | zero =>
    have hq : initialBeliefAsBelief x'.gen.model = initialBeliefAsBelief x.gen.model :=
      belief_p_injective (show x'.gen.model.q₀ = x.gen.model.q₀ from h.q₀)
    simp only [Trial.beliefUnder]
    rw [hq]
    exact bayesUpdate_scaled x.gen.model x'.gen.model noTransition noTransition
      noTransition_nonneg noTransition_nonneg rfl _ _ _ (h.κ_pos (o' 0)).ne'
      (fun z => h.A z (o' 0))
  | succ t ih =>
    simp only [Trial.beliefUnder]
    rw [ih]
    congr 1
    funext s
    exact bayesUpdate_scaled x.gen.model x'.gen.model _ _ _ _
      (by rw [h.B]; rfl) _ _ s (h.κ_pos (o' (t + 1))).ne' (fun z => h.A z (o' (t + 1)))

/-- Each summand of `F` differs by `−ln κ` of that step's outcome. -/
theorem stepFreeEnergy_eq (π : Policy U T) (t : ℕ) :
    x'.stepFreeEnergy o' π t =
      x.stepFreeEnergy (fun τ => ρ (o' τ)) π t + ↑(-Real.log (κ (o' t))) := by
  cases hb : x.beliefUnder (fun τ => ρ (o' τ)) π t with
  | none =>
    have hb' : x'.beliefUnder o' π t = none := by rw [h.beliefUnder_eq o' π t, hb]
    rw [x'.stepFreeEnergy_of_beliefUnder_none o' π t hb',
      x.stepFreeEnergy_of_beliefUnder_none _ π t hb, EReal.top_add_coe]
  | some s' =>
    have hb' : x'.beliefUnder o' π t = some s' := by rw [h.beliefUnder_eq o' π t, hb]
    cases t with
    | zero =>
      rw [x'.stepFreeEnergy_zero o' π hb', x.stepFreeEnergy_zero _ π hb, ← EReal.coe_add]
      have hobs := observationProbability_scaled x.gen.model.A x'.gen.model.A noTransition
        (ρ (o' 0)) (o' 0) x.gen.model.q₀ (κ (o' 0)) (fun z => h.A z (o' 0))
      have hne : observationProbability x.gen.model.A noTransition (ρ (o' 0))
          x.gen.model.q₀ ≠ 0 := by
        intro h0
        have := (bayesUpdate_eq_none_iff x.gen.model noTransition noTransition_nonneg
          (ρ (o' 0)) (initialBeliefAsBelief x.gen.model)).mpr h0
        simp only [Trial.beliefUnder] at hb
        rw [this] at hb
        exact absurd hb (by simp)
      rw [h.q₀, hobs, Real.log_mul (h.κ_pos _).ne' hne]
      congr 1
      ring
    | succ t =>
      obtain ⟨s, hs⟩ := x.beliefUnder_some_of_succ _ π t hb
      have hs' : x'.beliefUnder o' π t = some s := by rw [h.beliefUnder_eq o' π t, hs]
      rw [x'.stepFreeEnergy_succ o' π t hs' hb', x.stepFreeEnergy_succ _ π t hs hb,
        ← EReal.coe_add]
      have hB : x'.gen.model.B (x'.actionAt π t) = x.gen.model.B (x.actionAt π t) := by
        rw [h.B]; rfl
      have hobs := observationProbability_scaled x.gen.model.A x'.gen.model.A
        (x.gen.model.B (x.actionAt π t)) (ρ (o' (t + 1))) (o' (t + 1)) s.p (κ (o' (t + 1)))
        (fun z => h.A z (o' (t + 1)))
      have hne : observationProbability x.gen.model.A (x.gen.model.B (x.actionAt π t))
          (ρ (o' (t + 1))) s.p ≠ 0 := by
        intro h0
        have := (bayesUpdate_eq_none_iff x.gen.model (x.gen.model.B (x.actionAt π t))
          (x.gen.model.B_nonneg _) (ρ (o' (t + 1))) s).mpr h0
        rw [x.beliefUnder_succ _ π t hs, this] at hb
        exact absurd hb (by simp)
      rw [hB, hobs, Real.log_mul (h.κ_pos _).ne' hne]
      congr 1
      ring

/-- **(2) `F` differs by a constant that does not mention the policy**:
minus the sum of `ln κ` over the outcomes read so far. -/
theorem freeEnergy_eq (π : Policy U T) (t : ℕ) :
    x'.freeEnergy o' π t =
      x.freeEnergy (fun τ => ρ (o' τ)) π t +
        ↑(∑ τ ∈ Finset.range (t + 1), -Real.log (κ (o' τ))) := by
  induction t with
  | zero =>
    simp only [Trial.freeEnergy, zero_add, Finset.range_one, Finset.sum_singleton]
    exact h.stepFreeEnergy_eq o' π 0
  | succ t ih =>
    simp only [Trial.freeEnergy]
    rw [ih, h.stepFreeEnergy_eq o' π (t + 1),
      Finset.sum_range_succ (fun τ => -Real.log (κ (o' τ))) (t + 1), EReal.coe_add]
    exact add_add_add_comm (x.freeEnergy (fun τ => ρ (o' τ)) π t) _ _ _

end ReadsThrough

/-! ## The posterior under a shift of `F` and of `G` -/

section Shift

variable {P : Type*}

/-- Adding a real constant to `F` and another to `G`, the same for every
policy, multiplies every weight by the same positive number. -/
theorem extendedPolicyWeight_shift (t : PolicyTemperature) (E : Habit P) (F G : P → EReal)
    (f g : ℝ) (π : P) :
    extendedPolicyWeight t E (fun p => F p + f) (fun p => G p + g) π =
      extendedPolicyWeight t E F G π *
        ENNReal.ofReal (Real.exp (-(policyPrecision t * g) - f)) := by
  simp only [extendedPolicyWeight]
  rw [mul_assoc, ← EReal.exp_coe, ← EReal.exp_add]
  congr 2
  have hγ := policyPrecision_pos t
  generalize G π = a
  generalize F π = b
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp [EReal.coe_mul_top_of_pos hγ, EReal.coe_mul_bot_of_pos hγ, sub_eq_add_neg] <;>
    first
      | (norm_cast; ring)
      | rfl

/-- So the posterior is unchanged. -/
theorem extendedPolicyPosterior_shift [Fintype P] (t : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (f g : ℝ) (π : P) :
    extendedPolicyPosterior t E (fun p => F p + f) (fun p => G p + g) π =
      extendedPolicyPosterior t E F G π := by
  simp only [extendedPolicyPosterior]
  rw [extendedPolicyWeight_shift t E F G f g π,
    Finset.sum_congr rfl fun π' _ => extendedPolicyWeight_shift t E F G f g π', ← Finset.sum_mul]
  exact ENNReal.mul_div_mul_right _ _ (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top

end Shift

namespace ReadsThrough

variable {x : Trial S O U T} {x' : Trial S O' U T} {ρ : O' → O} {κ : O' → ℝ}
  (h : ReadsThrough x x' ρ κ) (o' : ℕ → O') [Fintype U]

include h

/-- **(4) The posterior over policies is the same**, at every temperature,
where `G` differs by a constant that does not mention the policy. -/
theorem policyPosterior_eq (β : PolicyTemperature) (t : ℕ) (g : ℝ)
    (hG : ∀ π, x'.expectedFreeEnergy o' π t =
      x.expectedFreeEnergy (fun τ => ρ (o' τ)) π t + ↑g) (π : Policy U T) :
    x'.policyPosterior o' β t π = x.policyPosterior (fun τ => ρ (o' τ)) β t π := by
  unfold Trial.policyPosterior
  rw [h.E, funext fun p => h.freeEnergy_eq o' p t, funext hG]
  exact extendedPolicyPosterior_shift β x.gen.E _ _ _ g π

/-- The prior over policies is the same. -/
theorem policyPrior_eq (β : PolicyTemperature) (t : ℕ) (g : ℝ)
    (hG : ∀ π, x'.expectedFreeEnergy o' π t =
      x.expectedFreeEnergy (fun τ => ρ (o' τ)) π t + ↑g) (π : Policy U T) :
    x'.policyPrior o' β t π = x.policyPrior (fun τ => ρ (o' τ)) β t π := by
  unfold Trial.policyPrior
  rw [h.E, funext hG]
  have h0 : (fun _ : Policy U T => (0 : EReal)) = fun _ => (0 : EReal) + ((0 : ℝ) : EReal) := by
    funext; simp
  conv_lhs => rw [h0]
  exact extendedPolicyPosterior_shift β x.gen.E _ _ 0 g π

variable [DecidableEq U]

/-- The same actions are selected. -/
theorem selects_iff (β : PolicyTemperature) (t : ℕ) (ht : t < T) (g : ℝ)
    (hG : ∀ π, x'.expectedFreeEnergy o' π t =
      x.expectedFreeEnergy (fun τ => ρ (o' τ)) π t + ↑g) (u : U) :
    x'.Selects o' β t ht u ↔ x.Selects (fun τ => ρ (o' τ)) β t ht u := by
  have hm : ∀ v, x'.actionMass o' β t ht v = x.actionMass (fun τ => ρ (o' τ)) β t ht v := by
    intro v
    unfold Trial.actionMass
    exact Finset.sum_congr rfl fun π _ => by rw [h.policyPosterior_eq o' β t g hG π]
  simp only [Trial.Selects, hm]

end ReadsThrough

/-! ## The precision equation under a shift of `G` -/

namespace PrecisionExists

open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection

variable {P : Type*} [Fintype P] (t : PolicyTemperature) (E : Habit P) (F G : P → EReal)

/-- Where some policy has a nonzero weight, the posterior masses add to one. -/
theorem sum_toReal_posterior (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥)
    (hex : ∃ π, weightOf (E.weight π) (F π) (G π) ≠ 0) :
    ∑ π, (extendedPolicyPosterior t E F G π).toReal = 1 := by
  simp only [toReal_posterior t E F G hF hG]
  rw [← Finset.sum_div]
  exact div_self (Z_pos _ _ _ (fun j => weightOf_nonneg _ (E.nonneg j) _ _) hex).ne'

/-- A policy with weight zero has posterior mass zero. -/
theorem toReal_posterior_of_weight_zero (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) (π : P)
    (h0 : weightOf (E.weight π) (F π) (G π) = 0) :
    (extendedPolicyPosterior t E F G π).toReal = 0 := by
  rw [toReal_posterior t E F G hF hG, h0]
  simp

omit [Fintype P] in
theorem weightOf_ne_zero_iff (e : ℝ) (f g : EReal) :
    weightOf e f g ≠ 0 ↔ e ≠ 0 ∧ f ≠ ⊤ ∧ g ≠ ⊤ := by
  unfold weightOf
  split_ifs with h
  · simp only [ne_eq, not_true_eq_false, false_iff]
    rcases h with h | h <;> simp [h]
  · rw [not_or] at h
    simp [h.1, h.2, (Real.exp_pos _).ne']

/-- **The precision equation does not see a constant added to `G`.** The
posterior and the prior over policies have the same total mass, since a
policy with `F = ⊤` has `G = ⊤`; so a constant added to every finite `G`
cancels in `(π − π₀)·G`. In `Turn` the hypothesis `hFG` holds because `G`
is computed from the same belief as `F`: `F = ⊤` exactly where there is no
belief, and `G` is `⊤` there. It would fail for a `G` kept from an earlier
belief. -/
theorem sum_sub_mul_shift (g : ℝ) (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥)
    (hFG : ∀ π, F π = ⊤ → G π = ⊤) :
    ∑ π, ((extendedPolicyPosterior t E F G π).toReal -
        (extendedPolicyPosterior t E (fun _ => 0) G π).toReal) * (G π + (g : EReal)).toReal =
      ∑ π, ((extendedPolicyPosterior t E F G π).toReal -
        (extendedPolicyPosterior t E (fun _ => 0) G π).toReal) * (G π).toReal := by
  have h0 : ∀ π : P, (fun _ : P => (0 : EReal)) π ≠ ⊥ := fun _ => by simp
  have hreal : ∀ a : EReal, a ≠ ⊥ → a ≠ ⊤ → (a + (g : EReal)).toReal = a.toReal + g := by
    intro a
    induction a using EReal.rec with
    | bot => intro h; exact absurd rfl h
    | top => intro _ h; exact absurd rfl h
    | coe a => intro _ _; rw [← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have hterm : ∀ π, ((extendedPolicyPosterior t E F G π).toReal -
        (extendedPolicyPosterior t E (fun _ => 0) G π).toReal) * (G π + (g : EReal)).toReal =
      ((extendedPolicyPosterior t E F G π).toReal -
        (extendedPolicyPosterior t E (fun _ => 0) G π).toReal) * (G π).toReal +
      g * ((extendedPolicyPosterior t E F G π).toReal -
        (extendedPolicyPosterior t E (fun _ => 0) G π).toReal) := by
    intro π
    by_cases hG' : G π = ⊤
    · have hp := toReal_posterior_of_weight_zero t E F G hF hG π (by simp [weightOf, hG'])
      have hq := toReal_posterior_of_weight_zero t E (fun _ => 0) G h0 hG π
        (by simp [weightOf, hG'])
      rw [hp, hq]; simp
    · rw [hreal (G π) (hG π) hG']; ring
  rw [Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  suffices hs : ∑ π, (extendedPolicyPosterior t E F G π).toReal =
      ∑ π, (extendedPolicyPosterior t E (fun _ => 0) G π).toReal by
    rw [hs]; simp
  by_cases hex : ∃ π, weightOf (E.weight π) (F π) (G π) ≠ 0
  · have hex' : ∃ π, weightOf (E.weight π) ((fun _ : P => (0 : EReal)) π) (G π) ≠ 0 := by
      obtain ⟨π, hπ⟩ := hex
      refine ⟨π, ?_⟩
      rw [weightOf_ne_zero_iff] at hπ ⊢
      exact ⟨hπ.1, by simp, hπ.2.2⟩
    rw [sum_toReal_posterior t E F G hF hG hex,
      sum_toReal_posterior t E (fun _ => 0) G h0 hG hex']
  · simp only [not_exists, not_not] at hex
    have hq0 : ∀ π, weightOf (E.weight π) ((fun _ : P => (0 : EReal)) π) (G π) = 0 := by
      intro π
      by_contra hne0
      have hne := (weightOf_ne_zero_iff _ _ _).mp hne0
      have : weightOf (E.weight π) (F π) (G π) ≠ 0 :=
        (weightOf_ne_zero_iff _ _ _).mpr ⟨hne.1, fun hF' => hne.2.2 (hFG π hF'), hne.2.2⟩
      exact this (hex π)
    rw [Finset.sum_congr rfl fun π _ => toReal_posterior_of_weight_zero t E F G hF hG π (hex π),
      Finset.sum_congr rfl fun π _ =>
        toReal_posterior_of_weight_zero t E (fun _ => 0) G h0 hG π (hq0 π)]

end PrecisionExists

namespace ReadsThrough

variable {x : Trial S O U T} {x' : Trial S O' U T} {ρ : O' → O} {κ : O' → ℝ}
  (h : ReadsThrough x x' ρ κ) (o' : ℕ → O') [Fintype U]

include h

/-- The precision error is the same, at every temperature. -/
theorem precisionError_eq (β : PolicyTemperature) (t : ℕ) (g : ℝ)
    (hG : ∀ π, x'.expectedFreeEnergy o' π t =
      x.expectedFreeEnergy (fun τ => ρ (o' τ)) π t + ↑g) :
    x'.precisionError o' β t = x.precisionError (fun τ => ρ (o' τ)) β t := by
  unfold Trial.precisionError
  rw [h.beta]
  congr 1
  simp only [h.policyPosterior_eq o' β t g hG, h.policyPrior_eq o' β t g hG, hG]
  exact PrecisionExists.sum_sub_mul_shift β x.gen.E
    (fun p => x.freeEnergy (fun τ => ρ (o' τ)) p t)
    (fun p => x.expectedFreeEnergy (fun τ => ρ (o' τ)) p t) g
    (fun π => x.freeEnergy_ne_bot _ π t)
    (fun π => x.gFrom_ne_bot (x.beliefUnder (fun τ => ρ (o' τ))) π t)
    (fun π hF => by
      have hb := (x.freeEnergy_eq_top_iff _ π t).mp hF
      simp [Trial.expectedFreeEnergy, hb])

variable [DecidableEq U]

/-- **(5) A turn yields the same temperature and action.** The precision
equation has the same roots, and at each the same actions are selected. -/
theorem yields_iff (t : ℕ) (ht : t < T) (g : ℝ)
    (hG : ∀ π, x'.expectedFreeEnergy o' π t =
      x.expectedFreeEnergy (fun τ => ρ (o' τ)) π t + ↑g) (r : TurnOutput U) :
    x'.Yields o' t ht r ↔ x.Yields (fun τ => ρ (o' τ)) t ht r := by
  unfold Trial.Yields Trial.PrecisionSettled
  rw [h.precisionError_eq o' r.temperature t g hG, h.selects_iff o' r.temperature t ht g hG]

end ReadsThrough

/-! ## Smoothing under a likelihood scaled step by step -/

namespace Smoothing

variable {S : Type*} [Fintype S] (A A' : S → ℕ → ℝ) (B : ℕ → S → S → ℝ) (q₀ : S → ℝ)
  (c : ℕ → ℝ)

/-- The product of the factors of steps `0 … τ`. -/
def scaleUpTo (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0
  | τ + 1 => c (τ + 1) * scaleUpTo c τ

/-- The product of the factors of the `k` steps after `τ`. -/
def scaleBeyond (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, τ => c (τ + 1) * scaleBeyond c k (τ + 1)

theorem scaleUpTo_pos (hc : ∀ t, 0 < c t) : ∀ τ, 0 < scaleUpTo c τ
  | 0 => hc 0
  | τ + 1 => mul_pos (hc _) (scaleUpTo_pos hc τ)

theorem scaleUpTo_mul_scaleBeyond (k : ℕ) : ∀ τ,
    scaleUpTo c τ * scaleBeyond c k τ = scaleUpTo c (τ + k) := by
  induction k with
  | zero => intro τ; simp [scaleBeyond]
  | succ k ih =>
    intro τ
    have h1 : τ + (k + 1) = τ + 1 + k := by omega
    rw [h1, ← ih (τ + 1)]
    simp only [scaleBeyond, scaleUpTo]
    ring

variable {A A'} (hA : ∀ s t, A' s t = c t * A s t)

include hA

theorem fwd_scaled (τ : ℕ) : ∀ s, fwd A' B q₀ id τ s = scaleUpTo c τ * fwd A B q₀ id τ s := by
  induction τ with
  | zero => intro s; simp only [fwd, scaleUpTo, id_eq, hA]; ring
  | succ τ ih =>
    intro s'
    simp only [fwd, scaleUpTo, id_eq, hA, ih]
    have : ∑ s, B τ s s' * (scaleUpTo c τ * fwd A B q₀ id τ s) =
        scaleUpTo c τ * ∑ s, B τ s s' * fwd A B q₀ id τ s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring

theorem bwd_scaled (k : ℕ) : ∀ τ s,
    bwd A' B id k τ s = scaleBeyond c k τ * bwd A B id k τ s := by
  induction k with
  | zero => intro τ s; simp [bwd, scaleBeyond]
  | succ k ih =>
    intro τ s
    simp only [bwd, scaleBeyond, id_eq, hA, ih]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem evidence_scaled (t : ℕ) :
    evidence A' B q₀ id t = scaleUpTo c t * evidence A B q₀ id t := by
  unfold evidence
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => fwd_scaled B q₀ c hA t s

/-- **The smoothed belief does not see the scaling.** -/
theorem smoothed_scaled (hc : ∀ t, 0 < c t) (τ k : ℕ) (s : S) :
    smoothed A' B q₀ id τ k s = smoothed A B q₀ id τ k s := by
  unfold smoothed
  rw [fwd_scaled B q₀ c hA, bwd_scaled B c hA, evidence_scaled B q₀ c hA,
    ← scaleUpTo_mul_scaleBeyond c k τ, mul_mul_mul_comm]
  have hpos : scaleUpTo c τ * scaleBeyond c k τ ≠ 0 := by
    rw [scaleUpTo_mul_scaleBeyond]; exact (scaleUpTo_pos c hc _).ne'
  exact mul_div_mul_left _ _ hpos

end Smoothing

/-! ## Runs -/

namespace ReadsThrough

variable {x : Trial S O U T} {x' : Trial S O' U T} {ρ : O' → O} {κ : O' → ℝ}
  (h : ReadsThrough x x' ρ κ) (o' : ℕ → O') [Fintype U]

include h

omit [Fintype U] in
/-- The smoothed mass under each policy is the same. -/
theorem softSmoothedMass_eq (π : Policy U T) (τ : ℕ) (s : S) :
    x'.softSmoothedMass x'.gen.model.A (pointStream o') π τ s =
      x.softSmoothedMass x.gen.model.A (pointStream fun τ => ρ (o' τ)) π τ s := by
  have hA : ∀ s t, Trial.streamLikelihood x'.gen.model.A (pointStream o') s t =
      κ (o' t) * Trial.streamLikelihood x.gen.model.A (pointStream fun τ => ρ (o' τ)) s t := by
    intro s t
    show softLikelihood x'.gen.model.A (fun o'' => if o'' = o' t then 1 else 0) s =
      κ (o' t) * softLikelihood x.gen.model.A (fun o'' => if o'' = ρ (o' t) then 1 else 0) s
    rw [softLikelihood_point, softLikelihood_point]
    exact h.A s (o' t)
  have hc : ∀ t, 0 < κ (o' t) := fun t => h.κ_pos _
  have hB : (fun τ' => x'.gen.model.B (x'.actionAt π τ')) =
      fun τ' => x.gen.model.B (x.actionAt π τ') := by
    funext τ'; rw [h.B]; rfl
  unfold Trial.softSmoothedMass
  rw [hB, h.q₀, Smoothing.evidence_scaled _ _ _ hA, Smoothing.smoothed_scaled _ _ _ hA hc]
  simp only [mul_eq_zero, (Smoothing.scaleUpTo_pos _ hc _).ne', false_or]

variable [DecidableEq U]

/-- **(6) A run of `x'` restricts to a run of `x`**, with the same result at
every turn, where `G` differs at each turn by a constant. -/
def restrictRun (r' : TrialRun x') (g : ℕ → ℝ)
    (hG : ∀ t π, x'.expectedFreeEnergy r'.obs π t =
      x.expectedFreeEnergy (fun τ => ρ (r'.obs τ)) π t + ↑(g t)) : TrialRun x where
  obs := fun τ => ρ (r'.obs τ)
  out := r'.out
  yields := fun t => (h.yields_iff r'.obs t.val t.isLt (g t.val) (hG t.val) (r'.out t)).mp
    (r'.yields t)

/-- **The restricted run has the same state estimate.** -/
theorem stateEstimate_restrictRun (r' : TrialRun x') (g : ℕ → ℝ)
    (hG : ∀ t π, x'.expectedFreeEnergy r'.obs π t =
      x.expectedFreeEnergy (fun τ => ρ (r'.obs τ)) π t + ↑(g t)) (τ : ℕ) (s : S) :
    r'.stateEstimate τ s = (h.restrictRun r' g hG).stateEstimate τ s := by
  have hfin : ∀ π, r'.finalPosterior π = (h.restrictRun r' g hG).finalPosterior π := by
    intro π
    rw [r'.finalPosterior_eq, (h.restrictRun r' g hG).finalPosterior_eq, h.beta]
    exact congrArg ENNReal.toReal (h.policyPosterior_eq r'.obs x.betaPrior T (g T) (hG T) π)
  show ∑ π, r'.finalPosterior π * _ = ∑ π, (h.restrictRun r' g hG).finalPosterior π * _
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hfin π]
  congr 1
  exact h.softSmoothedMass_eq r'.obs π τ s

end ReadsThrough

end DarkTower.AIF
