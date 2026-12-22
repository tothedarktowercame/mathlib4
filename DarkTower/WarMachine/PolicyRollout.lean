import DarkTower.AIF.PolicyRollout

/-!
# Old path of the policy rollout

The forward model and its rollout are generic active inference, not War
Machine content, and live in `DarkTower/AIF/PolicyRollout.lean` under the
namespace `DarkTower.AIF.PolicyRollout`. This file keeps the old module path
and the old names resolving: each name below is an alias of the declaration
of the same name there. No declaration is defined here.
-/

namespace DarkTower.WarMachine.PolicyRollout

export DarkTower.AIF.PolicyRollout (ForwardModel rolloutState rolloutState_zero
  rolloutState_succ policySeq policySeq_lt rolloutState_congr rolloutAt
  rolloutAt_eq_of_extends rolloutState_nonneg rolloutState_sum predictedOutcome
  predictedOutcome_nonneg predictedOutcome_sum predictedOutcome_one
  fixture_outcome_one_eq fixture_outcome_two_diff)

end DarkTower.WarMachine.PolicyRollout
