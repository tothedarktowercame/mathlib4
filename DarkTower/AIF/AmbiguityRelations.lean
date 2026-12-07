import DarkTower.AIF.Terms
import DarkTower.WarMachine.PolicyExpectedFreeEnergy
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.GNonPointMassDecomposition

/-!
# Ambiguity: the census entry and how the other definitions relate to it

Da Costa et al. 2020, eq. (42), first term and the text after it
(`refs/dacosta2020.txt:1403`, `:1428`): "The ambiguity term of (42) is
`E_{Q(s_τ|π)} [H[P(o_τ|s_τ)]]`": the expected entropy of the likelihood under
the predicted state.

The census entry is `PolicyHorizon.stepAmbiguity`, the term the census's
`expectedFreeEnergy` sums (decision: futon2
`holes/labs/wm-contract/CENSUS-decisions.md`). Four other modules define a
quantity called `ambiguity`. This module proves each is the same formula read
on different carriers:

* `PolicyExpectedFreeEnergy.ambiguity`, on a bare matrix indexed outcome-first
  and a bare state vector;
* `CascadeEFE.ambiguity`, on finite-support kernels, whose entropy skips zero
  masses explicitly (which changes nothing, since `0 * log 0 = 0` in Mathlib).

* `Holes.ambiguity`, a sum over the kernels' support lists; on finite types it
  is the same finite sum, because a kernel's mass is zero off its support;
* `GNonPointMassDecomposition.ambiguity`, on token states (subsets of a finite
  vertex set), which is `PolicyExpectedFreeEnergy.ambiguity` with the
  likelihood read state-first.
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

/-- A sum over a kernel's support list of a function that vanishes wherever the
mass does is the sum over the whole finite type. -/
theorem supportSum_eq {X Y : Type*} [Fintype Y] (k : ProbabilityKernel X Y) (x : X)
    (f : Y → ℝ) (hf : ∀ y, k.mass x y = 0 → f y = 0) :
    ((k.support x).map f).sum = ∑ y, f y := by
  classical
  let t : Finset Y := ⟨k.support x, k.support_nodup x⟩
  have h : ∑ y ∈ t, f y = ((k.support x).map f).sum := by
    simp [t, Finset.sum_mk]
  rw [← h]
  apply Finset.sum_subset (Finset.subset_univ t)
  intro y _ hy
  exact hf y (k.mass_eq_zero_of_not_mem x y hy)

/-- The row entropy of `Holes` is the plain finite sum. -/
theorem holes_observationEntropy_eq {State Observation : Type*} [Fintype Observation]
    (A : observationKernel State Observation) (s : State) :
    observationEntropy A s = -(∑ o, A.mass s o * Real.log (A.mass s o)) := by
  unfold observationEntropy
  rw [supportSum_eq A s (fun o => A.mass s o * Real.log (A.mass s o))
    (fun o h => by simp [h])]

/-- `Holes.ambiguity` is the same formula: expected row entropy under the
predicted state, as finite sums. -/
theorem holes_ambiguity_eq {PolicyIndex State Observation : Type*} [Fintype State]
    [Fintype Observation] (predictedState : ProbabilityKernel PolicyIndex State)
    (A : observationKernel State Observation) (π : PolicyIndex) :
    Holes.ambiguity predictedState A π =
      ∑ s, predictedState.mass π s * -(∑ o, A.mass s o * Real.log (A.mass s o)) := by
  unfold Holes.ambiguity
  rw [supportSum_eq predictedState π
    (fun s => predictedState.mass π s * observationEntropy A s) (fun s h => by simp [h])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [holes_observationEntropy_eq]

/-- The token-state `ambiguity` is `PolicyExpectedFreeEnergy.ambiguity` with the
likelihood read state-first. -/
theorem tokenState_ambiguity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (b : Finset V → ℝ) (A : Finset V → Finset V → ℝ) :
    GNonPointMassDecomposition.ambiguity b A =
      PolicyExpectedFreeEnergy.ambiguity (fun o s => A s o) b := rfl

end DarkTower.AIF
