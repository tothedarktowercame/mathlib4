import DarkTower.WarMachine.Holes
import DarkTower.AIF.PolicyPosterior

/-!
# Old path of the policy posterior

The policy posterior lives in `DarkTower.AIF.PolicyPosterior`. This file keeps
its old module path and source declaration names available as aliases.
-/

namespace DarkTower.WarMachine.PolicyPosterior

export DarkTower.AIF.PolicyPosterior (softmaxWithFPi foldl_add_pos_of_pos
  foldl_add_eq sum_map_div softmaxWithFPi_total_pos softmaxWithFPi_nonneg
  softmaxWithFPi_sum_eq_one softmaxWithFPi_zero)

end DarkTower.WarMachine.PolicyPosterior
