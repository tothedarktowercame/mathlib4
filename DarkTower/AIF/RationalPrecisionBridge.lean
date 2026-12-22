import DarkTower.AIF.StepRecordPrecision
import DarkTower.AIF.RationalCheck
import DarkTower.AIF.RationalIntervalBounds

/-! # Bridges from rational step records to precision weights -/

namespace DarkTower.AIF

open scoped BigOperators
open Finset
open DarkTower.WarMachine

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- The computable live-policy test on a rational record. -/
def qLive (i : Fin nP) : Prop := (r.F i).value.isSome ∧ 0 < (r.E i).value

instance (i : Fin nP) : Decidable (r.qLive i) := by unfold qLive; infer_instance

/-- Habit mass restricted to the support used by the precision calculation. -/
def Eeff (i : Fin nP) : ℚ := if r.qLive i then (r.E i).value else 0

/-- The finite free-energy value, with an irrelevant zero off the live support. -/
def fval (i : Fin nP) : ℚ := ((r.F i).value).getD 0

/-- Posterior exponent at temperature `β`. -/
noncomputable def Xpost (β : ℝ) (i : Fin nP) : ℝ :=
  -((1 / β) * (r.G i : ℝ) + (r.fval i : ℝ))

/-- Prior exponent at temperature `β`. -/
noncomputable def Xprior (β : ℝ) (i : Fin nP) : ℝ := -((1 / β) * (r.G i : ℝ))

theorem toReal_live_iff (i : Fin nP) : (r.toReal).Live i ↔ r.qLive i := by
  simp [StepRecord.Live, qLive, QStepRecord.toReal]

theorem postWeightAt_toReal {β : ℝ} (hβ : 0 < β) (i : Fin nP) :
    (r.toReal).postWeightAt ⟨β, hβ⟩ i =
      (r.Eeff i : ℝ) * Real.exp (r.Xpost β i) := by
  unfold StepRecord.postWeightAt
  by_cases hF : (r.F i).value.isSome
  · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hF
    by_cases hE : 0 < (r.E i).value
    · have hEr : (0 : ℝ) < ((r.E i).value : ℝ) := by exact_mod_cast hE
      have hx : Real.log ((r.E i).value : ℝ) - (f : ℝ) - (r.G i : ℝ) / β =
          Real.log ((r.E i).value : ℝ) + r.Xpost β i := by
        simp [Xpost, fval, hf, div_eq_mul_inv]
        ring
      simp only [QStepRecord.toReal, hf, Option.map_some]
      rw [if_pos hEr]
      simp only [castQ]
      rw [hx, Real.exp_add, Real.exp_log hEr]
      simp [Eeff, qLive, hf, hE]
    · simp [QStepRecord.toReal, hf, hE, Eeff, qLive, fval, Xpost, castQ]
  · have hnone : (r.F i).value = none := Option.not_isSome_iff_eq_none.mp hF
    simp [QStepRecord.toReal, hnone, Eeff, qLive, fval, Xpost]

theorem priorWeightAt_toReal {β : ℝ} (hβ : 0 < β) (i : Fin nP) :
    (r.toReal).priorWeightAt ⟨β, hβ⟩ i =
      (r.Eeff i : ℝ) * Real.exp (r.Xprior β i) := by
  classical
  by_cases hlive : (r.toReal).Live i
  · have hqlive := (r.toReal_live_iff i).1 hlive
    have hE : 0 < (r.E i).value := hqlive.2
    have hEr : (0 : ℝ) < ((r.E i).value : ℝ) := by exact_mod_cast hE
    rw [StepRecord.priorWeightAt, if_pos hlive]
    have hx : Real.log ((r.E i).value : ℝ) - (r.G i : ℝ) / β =
        Real.log ((r.E i).value : ℝ) + r.Xprior β i := by
      simp [Xprior, div_eq_mul_inv]
      ring
    change Real.exp (Real.log ((r.E i).value : ℝ) - (r.G i : ℝ) / β) = _
    rw [hx, Real.exp_add, Real.exp_log hEr]
    simp [Eeff, hqlive]
  · have hqlive : ¬r.qLive i := fun h => hlive ((r.toReal_live_iff i).2 h)
    rw [StepRecord.priorWeightAt, if_neg hlive]
    simp [Eeff, hqlive]

theorem postAt_toReal_shift {β : ℝ} (hβ : 0 < β) (s : ℝ) (i : Fin nP) :
    (r.toReal).postAt ⟨β, hβ⟩ i =
      ((r.Eeff i : ℝ) * Real.exp (r.Xpost β i - s)) /
        ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xpost β j - s) := by
  rw [StepRecord.postAt, StepRecord.postZAt]
  simp_rw [r.postWeightAt_toReal hβ]
  exact (normalize_shift (fun j => (r.Eeff j : ℝ)) (r.Xpost β) s i).symm

theorem priorAt_toReal_shift {β : ℝ} (hβ : 0 < β) (s : ℝ) (i : Fin nP) :
    (r.toReal).priorAt ⟨β, hβ⟩ i =
      ((r.Eeff i : ℝ) * Real.exp (r.Xprior β i - s)) /
        ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xprior β j - s) := by
  rw [StepRecord.priorAt, StepRecord.priorZAt]
  simp_rw [r.priorWeightAt_toReal hβ]
  exact (normalize_shift (fun j => (r.Eeff j : ℝ)) (r.Xprior β) s i).symm

theorem precisionErrorAt_toReal {β : ℝ} (hβ : 0 < β) (sPost sPrior : ℝ) :
    (r.toReal).precisionErrorAt ⟨β, hβ⟩ = (r.beta0 : ℝ) - β +
      ∑ i, ((((r.Eeff i : ℝ) * Real.exp (r.Xpost β i - sPost)) /
          ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xpost β j - sPost)) -
        (((r.Eeff i : ℝ) * Real.exp (r.Xprior β i - sPrior)) /
          ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xprior β j - sPrior))) * (r.G i : ℝ) := by
  unfold StepRecord.precisionErrorAt
  simp_rw [r.postAt_toReal_shift hβ sPost, r.priorAt_toReal_shift hβ sPrior]
  rfl

end QStepRecord

end DarkTower.AIF
