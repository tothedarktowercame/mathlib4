import DarkTower.AIF.PrecisionExists

/-!
# Habit support of policy and action posteriors

The posterior over policies is a softmax of variational and expected free
energy, weighted by the prior habit.  Friston et al. say that a policy is
selected "using a softmax function of their expected free energies"
(`futon2/holes/labs/wm-contract/refs/friston2017deep.txt:121`) and that
"expected policies rest upon their variational and expected free energy"
(same file, `:140`).

The results below are consequences of that formula: zero prior habit gives
zero posterior policy mass, and an action unsupported by every positive-habit
policy has zero posterior action mass.  They add no War Machine convention.
-/

namespace DarkTower.AIF

open PolicyPrecision

/-- A zero-habit policy has zero posterior mass. -/
theorem extendedPolicyPosterior_eq_zero_of_habit_zero
    {P : Type*} [Fintype P] (β : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (π : P) (h : E.weight π = 0) :
    extendedPolicyPosterior β E F G π = 0 := by
  unfold extendedPolicyPosterior extendedPolicyWeight
  rw [h]
  simp

namespace Trial

universe u

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ} (x : Trial S O U T)

omit [DecidableEq U] in
/-- `posteriorFrom` inherits the policy habit's zero support exactly. -/
theorem posteriorFrom_eq_zero_of_habit_zero
    (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : PolicyTemperature) (t : ℕ)
    (π : Policy U T) (h : x.gen.E.weight π = 0) :
    x.posteriorFrom bel F β t π = 0 := by
  exact extendedPolicyPosterior_eq_zero_of_habit_zero β x.gen.E
    (fun p => F p t) (fun p => x.gFrom bel p t) π h

/-- An action absent at this step from every positive-habit policy has zero
posterior action mass. -/
theorem actionMassFrom_eq_zero_of_unsupported
    (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : PolicyTemperature)
    (t : ℕ) (ht : t < T) (u : U)
    (hunsupported : ∀ π : Policy U T,
      0 < x.gen.E.weight π → π ⟨t, ht⟩ ≠ u) :
    x.actionMassFrom bel F β t ht u = 0 := by
  unfold actionMassFrom
  apply Finset.sum_eq_zero
  intro π _
  split_ifs with hπ
  · apply x.posteriorFrom_eq_zero_of_habit_zero bel F β t
    by_contra hE
    have hEpos : 0 < x.gen.E.weight π :=
      lt_of_le_of_ne (x.gen.E.nonneg π) (Ne.symm hE)
    exact hunsupported π hEpos hπ
  · rfl

/-- If all positive-habit policies prescribe one action, then any selected
action with positive supported mass is that action.  The positivity premise
rules out the all-zero posterior tie. -/
theorem selectsFrom_eq_of_unique_support
    (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : PolicyTemperature)
    (t : ℕ) (ht : t < T) (u₀ u : U)
    (hsupport : ∀ π : Policy U T,
      0 < x.gen.E.weight π → π ⟨t, ht⟩ = u₀)
    (hpos : 0 < x.actionMassFrom bel F β t ht u₀)
    (hselects : x.SelectsFrom bel F β t ht u) :
    u = u₀ := by
  by_contra hne
  have hzero : x.actionMassFrom bel F β t ht u = 0 :=
    x.actionMassFrom_eq_zero_of_unsupported bel F β t ht u fun π hπ hu =>
      hne (hu ▸ hsupport π hπ)
  have hle := hselects u₀
  rw [hzero] at hle
  exact (not_lt_of_ge hle hpos)

end Trial
end DarkTower.AIF
