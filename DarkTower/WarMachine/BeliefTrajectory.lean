import DarkTower.AIF.BeliefTrajectory

/-! Compatibility exports for `DarkTower.AIF.BeliefTrajectory`. -/

namespace DarkTower.WarMachine.BeliefTrajectory

export DarkTower.AIF.BeliefTrajectory (stateWeight beliefUpdate stateWeight_nonneg
  stateWeight_eq_zero beliefUpdate_dist beliefUpdate_eq_none_iff
  beliefUpdate_eq_statePosterior beliefUpdate_observed beliefAt beliefAt_succ beliefAt_dist
  beliefAt_congr fxA fxB fixture_deterministic_zero fixture_impossible_refused fxAnoisy
  fixture_meanField_refuses_possible)

end DarkTower.WarMachine.BeliefTrajectory
