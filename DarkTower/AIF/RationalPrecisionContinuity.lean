import DarkTower.AIF.RationalPrecisionBridge

/-! # Continuity of record-internal precision error -/

namespace DarkTower.AIF

open scoped BigOperators
open Finset
open DarkTower.WarMachine

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- The precision error as an ordinary real function of positive temperature. -/
noncomputable def ehatReal (β : ℝ) : ℝ :=
  (r.beta0 : ℝ) - β +
    ∑ i, ((((r.Eeff i : ℝ) * Real.exp (r.Xpost β i)) /
        ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xpost β j)) -
      (((r.Eeff i : ℝ) * Real.exp (r.Xprior β i)) /
        ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xprior β j))) * (r.G i : ℝ)

theorem precisionErrorAt_eq_ehatReal (b : PolicyPrecision.PolicyTemperature) :
    (r.toReal).precisionErrorAt b = r.ehatReal b.beta := by
  cases b with
  | mk β hβ =>
    simpa [ehatReal] using r.precisionErrorAt_toReal hβ 0 0

private theorem Eeff_nonneg (i : Fin nP) : 0 ≤ (r.Eeff i : ℝ) := by
  by_cases h : r.qLive i
  · simp [Eeff, h]; exact_mod_cast h.2.le
  · simp [Eeff, h]

private theorem weightSum_pos (hLive : ∃ i, r.qLive i) (X : Fin nP → ℝ) :
    0 < ∑ i, (r.Eeff i : ℝ) * Real.exp (X i) := by
  obtain ⟨i, hi⟩ := hLive
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (r.Eeff_nonneg j) (Real.exp_pos _).le
  · refine ⟨i, mem_univ i, mul_pos ?_ (Real.exp_pos _)⟩
    simp [Eeff, hi]
    exact_mod_cast hi.2

theorem continuousOn_ehatReal : ContinuousOn r.ehatReal (Set.Ioi 0) := by
  by_cases hLive : ∃ i, r.qLive i
  · have hpw (i : Fin nP) : ContinuousOn
        (fun β => (r.Eeff i : ℝ) * Real.exp (r.Xpost β i)) (Set.Ioi 0) := by
      intro β hβ
      apply ContinuousAt.continuousWithinAt
      unfold Xpost
      fun_prop (disch := aesop)
    have hrw (i : Fin nP) : ContinuousOn
        (fun β => (r.Eeff i : ℝ) * Real.exp (r.Xprior β i)) (Set.Ioi 0) := by
      intro β hβ
      apply ContinuousAt.continuousWithinAt
      unfold Xprior
      fun_prop (disch := aesop)
    have hpz : ContinuousOn
        (fun β => ∑ i, (r.Eeff i : ℝ) * Real.exp (r.Xpost β i)) (Set.Ioi 0) :=
      continuousOn_finsetSum univ fun i hi => hpw i
    have hrz : ContinuousOn
        (fun β => ∑ i, (r.Eeff i : ℝ) * Real.exp (r.Xprior β i)) (Set.Ioi 0) :=
      continuousOn_finsetSum univ fun i hi => hrw i
    have hpq (i : Fin nP) : ContinuousOn (fun β =>
        ((r.Eeff i : ℝ) * Real.exp (r.Xpost β i)) /
          ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xpost β j)) (Set.Ioi 0) :=
      (hpw i).div hpz fun β hβ => ne_of_gt (r.weightSum_pos hLive (r.Xpost β))
    have hrq (i : Fin nP) : ContinuousOn (fun β =>
        ((r.Eeff i : ℝ) * Real.exp (r.Xprior β i)) /
          ∑ j, (r.Eeff j : ℝ) * Real.exp (r.Xprior β j)) (Set.Ioi 0) :=
      (hrw i).div hrz fun β hβ => ne_of_gt (r.weightSum_pos hLive (r.Xprior β))
    exact (continuousOn_const.sub continuousOn_id).add
      (continuousOn_finsetSum univ fun i hi => ((hpq i).sub (hrq i)).mul continuousOn_const)
  · have hz : ∀ i, r.Eeff i = 0 := by
      intro i
      simp [Eeff, show ¬r.qLive i from fun hi => hLive ⟨i, hi⟩]
    have heq : Set.EqOn r.ehatReal (fun β => (r.beta0 : ℝ) - β) (Set.Ioi 0) := by
      intro β hβ
      simp [ehatReal, hz]
    exact (continuous_const.sub continuous_id).continuousOn.congr heq

theorem continuousOn_ehatReal_Icc {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn r.ehatReal (Set.Icc lo hi) :=
  r.continuousOn_ehatReal.mono fun _ hx => hlo.trans_le hx.1

end QStepRecord

end DarkTower.AIF
