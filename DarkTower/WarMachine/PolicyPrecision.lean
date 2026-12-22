import DarkTower.WarMachine.PolicyPosterior
import DarkTower.AIF.PolicyPrecision

/-!
# Old path of policy precision

Policy precision lives in `DarkTower.AIF.PolicyPrecision`. This file preserves
the old declaration names and the legacy policy-posterior import.
-/

namespace DarkTower.WarMachine.PolicyPrecision

export DarkTower.AIF.PolicyPrecision (
  PolicyTemperature PolicyTemperature.mk PolicyTemperature.beta PolicyTemperature.beta_pos
  policyPrecision policyPrecision_pos policyPrecision_mul_beta
  precisionWeightedPosterior precisionWeighted_total_pos precisionWeightedPosterior_nonneg
  precisionWeightedPosterior_sum_eq_one higherPrecisionSharpens sum_map_enum enum_ne_nil
  precisionWeightedPosterior_eq_softmaxWithFPi quarterTemperature quarterTemperature_gamma)

end DarkTower.WarMachine.PolicyPrecision
