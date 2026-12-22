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

end QStepRecord

end DarkTower.AIF
