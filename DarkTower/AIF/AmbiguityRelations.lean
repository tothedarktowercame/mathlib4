import DarkTower.AIF.Terms
import DarkTower.WarMachine.PolicyExpectedFreeEnergy
import DarkTower.WarMachine.CascadeEFE

/-!
# Ambiguity: the census entry and how the other definitions relate to it

Da Costa et al. 2020, eq. (42), first term and the text after it
(`refs/dacosta2020.txt:1403`, `:1428`): "The ambiguity term of (42) is
`E_{Q(s_τ|π)} [H[P(o_τ|s_τ)]]`": the expected entropy of the likelihood under
the predicted state.

The census entry is `PolicyHorizon.stepAmbiguity`, the term the census's
`expectedFreeEnergy` sums (decision: futon2
`holes/labs/wm-contract/CENSUS-decisions.md`). Two other modules define a
quantity called `ambiguity`. This module proves each is the same formula read
on different carriers:

* `PolicyExpectedFreeEnergy.ambiguity`, on a bare matrix indexed outcome-first
  and a bare state vector;
* `CascadeEFE.ambiguity`, on finite-support kernels, whose entropy skips zero
  masses explicitly (which changes nothing, since `0 * log 0 = 0` in Mathlib).

`Holes.ambiguity` (a sum over a kernel's support list) and
`GNonPointMassDecomposition.ambiguity` (token states) are not related here.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-- Ambiguity at step `n` of an action sequence: the census entry. -/
noncomputable def ambiguity (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) : ℝ :=
  stepAmbiguity M σ n

theorem ambiguity_def (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    ambiguity M σ n = stepAmbiguity M σ n := rfl

/-- Written out: the expected entropy of the likelihood under the predicted state. -/
theorem ambiguity_eq (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    ambiguity M σ n =
      ∑ s, rolloutState M σ n s * -(∑ o, M.A s o * Real.log (M.A s o)) := rfl

/-- `PolicyExpectedFreeEnergy.ambiguity` is the census ambiguity, with the
likelihood read outcome-first and the predicted state passed as a vector. -/
theorem policyEFE_ambiguity_eq (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    PolicyExpectedFreeEnergy.ambiguity (fun o s => M.A s o) (rolloutState M σ n) =
      ambiguity M σ n := rfl

/-- The entropy of `CascadeEFE` is the plain sum: skipping zero masses changes nothing. -/
theorem cascadeEntropy_eq {X : Type*} [Fintype X] (p : X → ℝ) :
    CascadeEFE.entropy p = -(∑ x, p x * Real.log (p x)) := by
  unfold CascadeEFE.entropy
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : p x = 0 <;> simp [h]

/-- `CascadeEFE.ambiguity` is the same formula on kernel masses: the expected
entropy of the observation kernel's rows under the state kernel. -/
theorem cascadeEFE_ambiguity_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (q : ProbabilityKernel Unit X) (a : ProbabilityKernel X Y) :
    CascadeEFE.ambiguity q a =
      ∑ s, q.mass () s * -(∑ o, a.mass s o * Real.log (a.mass s o)) := by
  unfold CascadeEFE.ambiguity
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cascadeEntropy_eq]

end DarkTower.AIF
