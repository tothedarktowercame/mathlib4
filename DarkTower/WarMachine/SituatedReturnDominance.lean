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

#print axioms selectsFrom_isReturn_of_dominates
#print axioms actionMassFrom_zero_eq_posterior
#print axioms actionMassFrom_return_lt_of_posterior_lt

end DarkTower.WarMachine.SituatedReturnDominance
