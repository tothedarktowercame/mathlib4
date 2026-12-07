import DarkTower.AIF.TermsIdentified
import DarkTower.WarMachine.BeliefTrajectory
import DarkTower.WarMachine.LaplaceBeliefUpdate

/-!
# Belief updates: the census entry and the other definitions

Parr, Pezzulo & Friston 2022 states exact Bayes' rule as
`P(x | y) = P(x)P(y | x) / P(y)` (`refs/parr2022.txt:938-944`), after
explaining that it translates a prior and likelihood into the posterior
(`refs/parr2022.txt:926-931`).  This is the normalized-product update carried
by `AIF.exactBeliefUpdate` through `ExactBeliefTrajectory.exactUpdate`.

For a discrete POMDP, eq. (4.13) instead evolves a log-posterior auxiliary
variable by a free-energy gradient and obtains the belief by softmax:
`sπτ = σ(vπτ)` and
`v̇πτ = ln A · oτ + ln Bπτ sπτ−1 + ln Bπτ+1 · sπτ+1 − ln sπτ`
(`refs/parr2022.txt:3800-3815`).  `BeliefTrajectory.beliefUpdate` implements a
different, filtering-only geometric product of transition probabilities; the
counterexample below compares that body with exact Bayes on identical inputs.

Buckley et al. 2017 says that brain states are optimized to minimize
instantaneous free energy through gradient descent
(`refs/buckley2017.txt:327-330`) and gives
`µ̇α = −κ µ̂α · ∇µα E` in eq. (48) (`refs/buckley2017.txt:1173-1181`).
`LaplaceBeliefUpdate.beliefUpdate` is an order-0 real-channel gradient step,
not a categorical Bayes update.  Relating the rules would require a map from
finite categorical states and observations to Gaussian channel means and
precisions, plus a theorem connecting a converged gradient flow to the exact
categorical posterior.  Neither map is supplied by the two definitions.
-/

namespace DarkTower.AIF.BeliefUpdateRelations

open DarkTower.AIF
open DarkTower.WarMachine

noncomputable section

/-! ## The geometric transition product differs from exact Bayes -/

private def likelihood (_ : Bool) (_ : Unit) : ℝ := 1

private def identityTransition (s x : Bool) : ℝ := if s = x then 1 else 0

private def halfPrior (_ : Bool) : ℝ := 1 / 2

/-- With a half-half prior and identity transition, the geometric transition
product includes one zero factor for each candidate state, so the older update
refuses even though the observation has positive predictive probability. -/
theorem beliefTrajectory_refuses_positive_exact_case :
    BeliefTrajectory.beliefUpdate likelihood identityTransition () halfPrior = none := by
  simp [BeliefTrajectory.beliefUpdate, BeliefTrajectory.stateWeight,
    likelihood, identityTransition, halfPrior]

/-- On exactly the same inputs, exact Bayes returns the half-half posterior. -/
theorem exactBeliefUpdate_accepts_same_case :
    exactBeliefUpdate likelihood identityTransition () halfPrior = some halfPrior := by
  simp [exactBeliefUpdate, ExactBeliefTrajectory.exactUpdate,
    ExactBeliefTrajectory.observationProbability, ExactBeliefTrajectory.predictedState,
    likelihood, identityTransition, halfPrior]
  funext x
  norm_num [halfPrior]

theorem update_rules_differ_on_same_inputs :
    BeliefTrajectory.beliefUpdate likelihood identityTransition () halfPrior ≠
      exactBeliefUpdate likelihood identityTransition () halfPrior := by
  rw [beliefTrajectory_refuses_positive_exact_case, exactBeliefUpdate_accepts_same_case]
  simp

/-! ## The only model-independent commonality with the Laplace step is a fixed point -/

theorem laplace_zero_prediction_error_fixed
    (α : ℝ) (prec : Holes.Channel → ℝ) (o : Holes.ObservationVector)
    (μ : Holes.Channel → ℝ)
    (hmatch : o.value = μ) :
    LaplaceBeliefUpdate.beliefUpdate α prec o μ = μ := by
  funext k
  simp [LaplaceBeliefUpdate.beliefUpdate,
    LaplaceBeliefUpdate.sensoryPredictionError_identityMap, hmatch]

private def pointPrior (x : Bool) : ℝ := if x = false then 1 else 0

/-- Exact Bayes also has a fixed point in a deterministic matching model: a
point-mass prior remains that point mass.  This is not an equality of update
rules; its carrier and hypotheses differ from the Laplace theorem above. -/
theorem exact_point_mass_matching_fixed :
    exactBeliefUpdate likelihood identityTransition () pointPrior = some pointPrior := by
  simp [exactBeliefUpdate, ExactBeliefTrajectory.exactUpdate,
    ExactBeliefTrajectory.observationProbability, ExactBeliefTrajectory.predictedState,
    likelihood, identityTransition, pointPrior]
  rfl

end
end DarkTower.AIF.BeliefUpdateRelations

#print axioms DarkTower.AIF.BeliefUpdateRelations.beliefTrajectory_refuses_positive_exact_case
#print axioms DarkTower.AIF.BeliefUpdateRelations.exactBeliefUpdate_accepts_same_case
#print axioms DarkTower.AIF.BeliefUpdateRelations.update_rules_differ_on_same_inputs
#print axioms DarkTower.AIF.BeliefUpdateRelations.laplace_zero_prediction_error_fixed
#print axioms DarkTower.AIF.BeliefUpdateRelations.exact_point_mass_matching_fixed
