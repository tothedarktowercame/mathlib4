import DarkTower.AIF.CascadeBuild

/-!
# Open-plan cascade build model

Deep models may expose several outcome kinds (`futon2/holes/labs/wm-contract/refs/dacosta2020.txt:1273-1282`) and nest lower processes (`dacosta2020.txt:1289-1301`). Sequential structure learning updates with each action/outcome pair (`futon2/holes/labs/wm-contract/refs/friston2023ssl.txt:186-190`).

This War Machine model replaces the old hand-over-only outcome by a deterministic snapshot at every step. Fit and review remain external. `ran` is dropped: in the open plan the action run's estimate ascends through the deep link rather than arriving from a second external reader.
-/

namespace DarkTower.AIF.CascadeBuild

open DarkTower.AIF
open DarkTower.AIF.PolicyRollout

variable {ι J E X : Type} [Fintype E]

/-- Snapshot, fit verdict, and review verdict. -/
abbrev OpenOutcome (ι J : Type) := Partial ι J × Option Verdict × Option Verdict

namespace Readers

variable (Rd : Readers ι J E X)

/-- Open likelihood: the partial snapshot is deterministic at every state;
fit and review retain their existing reader likelihoods. -/
def openA [DecidableEq ι] [DecidableEq J]
    (s : BuildState ι J X) (o : OpenOutcome ι J) : ℝ :=
  (if o.1 = s.1 then 1 else 0) * Rd.fitA s o.2.1 * Rd.reviewA s o.2.2

theorem openA_nonneg [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (s : BuildState ι J X) (o : OpenOutcome ι J) : 0 ≤ Rd.openA s o := by
  exact mul_nonneg
    (mul_nonneg (by split_ifs <;> norm_num) (Rd.modal.A_nonneg .fit s o.2.1))
    (Rd.modal.A_nonneg .review s o.2.2)

theorem openA_snapshot_of_pos [DecidableEq ι] [DecidableEq J]
    {s : BuildState ι J X} {o : OpenOutcome ι J} (h : 0 < Rd.openA s o) :
    o.1 = s.1 := by
  by_contra hn
  simp [openA, hn] at h

/-- The open likelihood is normalized. -/
theorem openA_sum [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (s : BuildState ι J X) : ∑ o : OpenOutcome ι J, Rd.openA s o = 1 := by
  classical
  have hf : ∑ v, Rd.fitA s v = 1 := Rd.modal.A_sum .fit s
  have hr : ∑ v, Rd.reviewA s v = 1 := Rd.modal.A_sum .review s
  have hprod : ∑ x : Option Verdict × Option Verdict,
      Rd.fitA s x.1 * Rd.reviewA s x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [hr]
    simpa using hf
  rw [Fintype.sum_prod_type]
  simp [openA, hprod]

/-- The open forward model beside `Readers.model`. -/
noncomputable def openModel [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (d : Hidden ι X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h) (d_sum : ∑ h, d h = 1) :
    ForwardModel (BuildState ι J X) (OpenOutcome ι J) (Move ι J) where
  B := kernel
  B_nonneg := fun m s s' => by unfold kernel; split_ifs <;> norm_num
  B_rowsum := fun m s => by unfold kernel; simp
  A := Rd.openA
  A_nonneg := Rd.openA_nonneg
  A_colsum := Rd.openA_sum
  q₀ := fun s => if s.1 = start then d s.2 else 0
  q₀_nonneg := fun s => by split_ifs; exacts [d_nonneg _, le_rfl]
  q₀_sum := by rw [Fintype.sum_prod_type]; simp [d_sum]

end Readers
end DarkTower.AIF.CascadeBuild
