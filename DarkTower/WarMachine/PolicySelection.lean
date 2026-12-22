import DarkTower.WarMachine.PolicyPrecision
import DarkTower.WarMachine.OutcomeRiskKL
import DarkTower.AIF.PolicySelection

/-!
# War Machine risk-top exclusion

The generic policy selection law lives in `DarkTower.AIF.PolicySelection`.
This module exports the original names and retains the risk-top theorem.
-/

namespace DarkTower.WarMachine.PolicySelection

open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.OutcomeRiskKL

variable {ι : Type*} [Fintype ι]

export DarkTower.AIF.PolicySelection (selectionWeight selectionPosterior selectionWeight_top
  selectionWeight_coe selectionPosterior_finite selectionPosterior_all_finite)

/-- **Infinite risk excludes the policy, at every temperature.** -/
theorem selectionPosterior_eq_zero_of_risk_top {Obs : Holes.Vertex → Type*}
    (Q : Holes.PredictiveOutcomeKernel ι Obs) (C : Holes.PreferenceDistribution Obs)
    (t : PolicyTemperature) (habit F ambiguity : ι → ℝ) (π : ι)
    (hrisk : outcomeRisk Q C π = ⊤) :
    selectionPosterior t habit F (fun π => outcomeRisk Q C π + (ambiguity π : EReal)) π = 0 := by
  rw [selectionPosterior, selectionWeight_top _ _ _ _ _ (by simp [hrisk]), ENNReal.zero_div]

end DarkTower.WarMachine.PolicySelection
