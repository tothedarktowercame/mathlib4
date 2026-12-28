import DarkTower.WarMachine.SituatedReturnEqualEFE

/-!
# Dominance of the situated return action

At horizon one, each action determines exactly one policy.  This file isolates
the order-theoretic facts needed to turn strict posterior dominance of the
return policy into enactment of the return action.  The example's preference
for return comes from its handed-down habit; equal free energy and expected
free energy do not distinguish its policies.
-/

namespace DarkTower.WarMachine.SituatedReturnDominance

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

variable {S O U : Type*} [Fintype S] [Fintype O] [Fintype U]
  [DecidableEq S] [DecidableEq O] [DecidableEq U]

/-- With common finite free-energy scores, strict habit-weight order is
preserved by the normalized policy posterior. -/
theorem extendedPolicyPosterior_lt_of_weight_lt
    {P : Type*} [Fintype P] (t : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (f g : ℝ)
    (hF : ∀ ρ, F ρ = (f : EReal)) (hG : ∀ ρ, G ρ = (g : EReal))
    {π πR : P} (h : E.weight π < E.weight πR) :
    extendedPolicyPosterior t E F G π <
      extendedPolicyPosterior t E F G πR := by
  have hR : 0 < E.weight πR := lt_of_le_of_lt (E.nonneg π) h
  have harg : -((policyPrecision t : EReal) * (g : EReal)) - (f : EReal) =
      ((-(policyPrecision t) * g - f : ℝ) : EReal) := by
    norm_cast
    ring
  let q : ENNReal := EReal.exp (-((policyPrecision t : EReal) * (g : EReal)) - (f : EReal))
  have hq : q = ENNReal.ofReal (Real.exp (-(policyPrecision t) * g - f)) := by
    simp only [q, harg, EReal.exp_coe]
  have hq0 : q ≠ 0 := by rw [hq]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hqtop : q ≠ ⊤ := by rw [hq]; exact ENNReal.ofReal_ne_top
  have hw (ρ : P) : extendedPolicyWeight t E F G ρ = ENNReal.ofReal (E.weight ρ) * q := by
    simp only [extendedPolicyWeight, hF, hG, q]
  have hp (ρ : P) : extendedPolicyPosterior t E F G ρ =
      ENNReal.ofReal (E.weight ρ) / ∑ σ, ENNReal.ofReal (E.weight σ) := by
    unfold extendedPolicyPosterior
    rw [hw ρ, Finset.sum_congr rfl fun σ _ => hw σ, ← Finset.sum_mul]
    exact ENNReal.mul_div_mul_right _ _ hq0 hqtop
  rw [hp π, hp πR]
  apply ENNReal.div_lt_div_right
  · have hpos : 0 < ENNReal.ofReal (E.weight πR) := ENNReal.ofReal_pos.mpr hR
    have hle : ENNReal.ofReal (E.weight πR) ≤
        ∑ σ : P, ENNReal.ofReal (E.weight σ) :=
      Finset.single_le_sum (f := fun σ : P => ENNReal.ofReal (E.weight σ))
        (fun _ _ => zero_le) (Finset.mem_univ πR)
    exact ne_of_gt (lt_of_lt_of_le hpos hle)
  · exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  · exact (ENNReal.ofReal_lt_ofReal_iff hR).2 h

/-- A selected action is the return when the return is the unique action with
strictly maximal posterior action mass. -/
theorem selectsFrom_isReturn_of_dominates
    (x : Trial S O U 1) (bel : Policy U 1 → ℕ → Option (Belief S))
    (F : Policy U 1 → ℕ → EReal) (β : PolicyTemperature)
    (isReturn : U → Prop) (uR : U)
    (hret : isReturn uR)
    (hdom : ∀ u, u ≠ uR →
      x.actionMassFrom bel F β 0 (by norm_num) u <
        x.actionMassFrom bel F β 0 (by norm_num) uR)
    {u : U} (hsel : x.SelectsFrom bel F β 0 (by norm_num) u) :
    isReturn u := by
  by_contra hn
  have hne : u ≠ uR := by
    intro h
    apply hn
    simpa [h] using hret
  exact (not_lt_of_ge (hsel uR)) (hdom u hne)

/-- At horizon one there is exactly one policy with a prescribed step-zero
action, hence its action mass is that policy's posterior mass. -/
theorem actionMassFrom_zero_eq_posterior
    (x : Trial S O U 1) (bel : Policy U 1 → ℕ → Option (Belief S))
    (F : Policy U 1 → ℕ → EReal) (β : PolicyTemperature) (u : U) :
    x.actionMassFrom bel F β 0 (by norm_num) u =
      x.posteriorFrom bel F β 0 (fun _ => u) := by
  classical
  unfold Trial.actionMassFrom
  rw [Finset.sum_eq_single (fun _ : Fin 1 => u)]
  · simp
  · intro π _ hπ
    have hne : π 0 ≠ u := by
      intro heq
      apply hπ
      funext k
      simpa [Subsingleton.elim k 0] using heq
    simp [hne]
  · simp

/-- Strict posterior dominance of the return policy gives strict dominance of
the return action at horizon one. -/
theorem actionMassFrom_return_lt_of_posterior_lt
    (x : Trial S O U 1) (bel : Policy U 1 → ℕ → Option (Belief S))
    (F : Policy U 1 → ℕ → EReal) (β : PolicyTemperature)
    (uR u : U)
    (hpost : x.posteriorFrom bel F β 0 (fun _ => u) <
      x.posteriorFrom bel F β 0 (fun _ => uR)) :
    x.actionMassFrom bel F β 0 (by norm_num) u <
      x.actionMassFrom bel F β 0 (by norm_num) uR := by
  simpa only [actionMassFrom_zero_eq_posterior] using hpost

/-- At horizon one, common finite `F` and `G` scores make strict habit
dominance sufficient for selection of the return action. -/
theorem selectsFrom_eq_return_of_weight_dominates
    (x : Trial S O U 1) (bel : Policy U 1 → ℕ → Option (Belief S))
    (F : Policy U 1 → ℕ → EReal) (β : PolicyTemperature)
    (f g : ℝ)
    (hF : ∀ π, F π 0 = (f : EReal))
    (hG : ∀ π, x.gFrom bel π 0 = (g : EReal))
    (uR : U)
    (hw : ∀ π, π ≠ (fun _ : Fin 1 => uR) →
      x.gen.E.weight π < x.gen.E.weight (fun _ => uR))
    {u : U} (hsel : x.SelectsFrom bel F β 0 (by norm_num) u) :
    u = uR := by
  have hdom : ∀ v, v ≠ uR →
      x.actionMassFrom bel F β 0 (by norm_num) v <
        x.actionMassFrom bel F β 0 (by norm_num) uR := by
    intro v hv
    apply actionMassFrom_return_lt_of_posterior_lt
    apply extendedPolicyPosterior_lt_of_weight_lt β x.gen.E
      (fun π => F π 0) (fun π => x.gFrom bel π 0) f g hF hG
    exact hw (fun _ => v) (by
      intro heq
      apply hv
      have := congrFun heq (0 : Fin 1)
      simpa using this)
  have hr : (fun v => v = uR) u :=
    selectsFrom_isReturn_of_dominates x bel F β (fun v => v = uR) uR rfl hdom hsel
  exact hr

#print axioms selectsFrom_isReturn_of_dominates
#print axioms actionMassFrom_zero_eq_posterior
#print axioms actionMassFrom_return_lt_of_posterior_lt
#print axioms extendedPolicyPosterior_lt_of_weight_lt
#print axioms selectsFrom_eq_return_of_weight_dominates

end DarkTower.WarMachine.SituatedReturnDominance
