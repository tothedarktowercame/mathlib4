import DarkTower.WarMachine.ExactBeliefTrajectory
import DarkTower.WarMachine.Holes

/-!
# AIF term census: generic terms identified with existing carriers

It introduces no new mathematics: every census entry below is definitionally
equal to the declaration that already carries the concept.

The literature passages checked for these identifications are:

* **Exact belief update.** Parr, Pezzulo & Friston 2022, Appendix B, equation
  (B.4) (`refs/parr2022.txt:12557`):
  `Fπ = sπ 1 i (ln sπ 1 − ln A i o1 − lnD) + ...`.
  `ExactBeliefTrajectory.exactUpdate` is the exact categorical minimiser used
  by this implementation; its module records the reductions from B.2/B.4.
* **Expected information gain.** Parr, Pezzulo & Friston 2022, equation (7.11)
  (`refs/parr2022.txt:7315`): `Parameter information gain`.
* **Model-uncertainty bonus.** This is an engineering term, not expected
  information gain. Parr, Pezzulo & Friston 2022, Chapter 10
  (`refs/parr2022.txt:10539`) says epistemic objectives are sometimes added to
  classical rewards `for example, as a “novelty bonus”`; the carrier here is a
  sum of posterior standard deviations, and `Holes.modelUncertaintyAndEIG`
  proves it can differ from canonical expected information gain.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes

/-! ## Exact categorical belief update -/

/-- Exact categorical belief update, identified with its existing carrier. -/
noncomputable def exactBeliefUpdate {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    Option (S → ℝ) :=
  ExactBeliefTrajectory.exactUpdate A B o sPrev

theorem exactBeliefUpdate_def {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    exactBeliefUpdate A B o sPrev =
      ExactBeliefTrajectory.exactUpdate A B o sPrev := rfl

/-! ## Expected information gain and the distinct engineering bonus -/

/-- Canonical expected parameter information gain, identified with its
existing carrier. -/
noncomputable def expectedInformationGain {PolicyIndex Parameter : Type*}
    {Obs : Vertex → Type*}
    (Q : PredictiveOutcomeKernel PolicyIndex Obs)
    (prior : ParameterPriorKernel PolicyIndex Parameter)
    (posterior : ParameterPosteriorKernel PolicyIndex Obs Parameter)
    (positivePrior : ∀ π o θ, θ ∈ posterior.support (π, o) → 0 < prior.mass π θ)
    (π : PolicyIndex) : ExpectedInformationGainValue :=
  Holes.expectedInformationGain Q prior posterior positivePrior π

theorem expectedInformationGain_def {PolicyIndex Parameter : Type*}
    {Obs : Vertex → Type*} (Q : PredictiveOutcomeKernel PolicyIndex Obs)
    (prior : ParameterPriorKernel PolicyIndex Parameter)
    (posterior : ParameterPosteriorKernel PolicyIndex Obs Parameter)
    (positivePrior : ∀ π o θ, θ ∈ posterior.support (π, o) → 0 < prior.mass π θ)
    (π : PolicyIndex) :
    expectedInformationGain Q prior posterior positivePrior π =
      Holes.expectedInformationGain Q prior posterior positivePrior π := rfl

/-- The live engineering model-uncertainty bonus: a sum of posterior standard
deviations. It is not expected information gain; see
`Holes.modelUncertaintyAndEIG`. -/
def modelUncertaintyBonus (posteriorStddevs : List NonnegativeReal) :
    NonnegativeReal :=
  Holes.modelUncertaintyBonus posteriorStddevs

theorem modelUncertaintyBonus_def (posteriorStddevs : List NonnegativeReal) :
    modelUncertaintyBonus posteriorStddevs =
      Holes.modelUncertaintyBonus posteriorStddevs := rfl

end DarkTower.AIF
