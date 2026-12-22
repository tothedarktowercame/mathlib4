import DarkTower.AIF.StatePredictionError

/-! Compatibility exports for `DarkTower.AIF.StatePredictionError`. -/

namespace DarkTower.WarMachine.StatePredictionError

export DarkTower.AIF.StatePredictionError (likTerm pastTerm futureTerm logMessage
  statePredictionError LogDefined statePosterior partition_pos statePosterior_pos
  statePosterior_sum error_const_iff_posterior error_at_posterior onestep_bayes_observed
  fixtureA fixtureB fixtureUniform fixture_futureTerm fixture_observed_bayes controlB
  fixture_meanField_not_bayes)

end DarkTower.WarMachine.StatePredictionError
