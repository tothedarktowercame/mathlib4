import DarkTower.AIF.Carriers
import Mathlib.Algebra.BigOperators.Field

namespace DarkTower.AIF.FiniteKernel
open DarkTower.AIF.Carriers
open scoped BigOperators

variable {X Y Z : Type*}

theorem kernel_sum [Fintype Y] (k : ProbabilityKernel X Y) (x : X) :
    ∑ y, k.mass x y = 1 := by
  classical
  let t : Finset Y := ⟨k.support x, k.support_nodup x⟩
  have h : ∑ y ∈ t, k.mass x y = 1 := by
    simpa [t, Finset.sum_mk] using k.normalised x
  rw [← h]
  symm
  apply Finset.sum_subset (Finset.subset_univ t)
  intro y _ hy
  exact k.mass_eq_zero_of_not_mem x y hy

end DarkTower.AIF.FiniteKernel
