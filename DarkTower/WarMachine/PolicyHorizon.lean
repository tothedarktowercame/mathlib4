import DarkTower.AIF.PolicyHorizon
import DarkTower.WarMachine.PolicyRollout

/-! Compatibility exports for the generic policy horizon. -/

namespace DarkTower.WarMachine.PolicyHorizon

export DarkTower.AIF.PolicyHorizon (rowEntropy stepAmbiguity stepRisk stepTerm horizonEFE
  stepTerm_congr rowEntropy_nonneg stepAmbiguity_nonneg stepRisk_nonneg stepTerm_nonneg
  horizonEFE_succ horizonEFE_mono horizonEFE_one horizonEFE_eq_top_iff
  fixture_first_step_equal fixture_depth_two_differs fixture_stepIndexed_preference)

end DarkTower.WarMachine.PolicyHorizon
