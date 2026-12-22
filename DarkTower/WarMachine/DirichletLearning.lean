import DarkTower.AIF.DirichletLearning
import Mathlib

/-! Compatibility exports for generic Dirichlet learning. -/

namespace DarkTower.WarMachine.DirichletLearning

export DarkTower.AIF.DirichletLearning
  (DirichletParams ext Trial TrialNonneg trialNonneg_of_cons trialNonneg_tail_of_cons
   step accumulate accumulate_cons accumulate_nil accumulate_conc accumulate_append
   accumulate_onehot total total_step accumulate_total map_masses_sum
   accumulate_total_of_normalized fixturePrior fixtureTrial fixtureTrial_nonneg
   fixture_accumulate fixture_total)

namespace DirichletParams
export DarkTower.AIF.DirichletLearning.DirichletParams
  (mk conc pos)
end DirichletParams

end DarkTower.WarMachine.DirichletLearning
