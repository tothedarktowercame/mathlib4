import DarkTower.AIF.Learning
import DarkTower.WarMachine.ModelReduction
import DarkTower.WarMachine.ScanModelReduction
import DarkTower.WarMachine.ModelReductionFreeEnergyChangeWitness

/-!
# Bayesian model reduction: census relations

Friston et al. 2018 says: “the change in free energy (i.e., log Bayes factor)
can be expressed in terms of posterior concentration parameters a , prior
concentration parameters a , the prior concentration parameters that define a
reduced or simpler model a and the ensuing reduced posterior a .”
(`refs/friston2018bmr.txt:355-359`). Eq. (12) gives the reduced posterior and
the four multivariate-Beta terms (`refs/friston2018bmr.txt:362-371`); Table 1
repeats the Dirichlet row (`refs/friston2018bmr.txt:425-428`).

The paper says “the models with the greatest increase in free energy were
retained” (`refs/friston2018bmr.txt:508-510`) and “If this log evidence is
greater than zero, the reduced model is accepted”
(`refs/friston2018bmr.txt:615-618`). The census uses the opposite
orientation: `full − reduced`, and therefore negative values favour reduction.
It additionally applies the declared strong-evidence threshold `ΔF ≤ -3`.

`ModelReduction.modelReductionDecision` is the census composite.  It calls
the frozen `Holes.bayesianModelReduction`,
`Holes.modelReductionFreeEnergyChange`, and `Holes.bayesFactorThreshold`
without changing their values, while adding positivity, common-coordinate
length, and the reduced-posterior equation.  The scan evaluator computes the
same signed delta for a tied-row reduction.  `scanBmrChoice` does not compute
that delta or a reduced posterior: it classifies a supplied tied delta together
with an independently supplied hand-set comparison.
-/

namespace DarkTower.AIF.ModelReductionRelations

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.ModelReduction
open DarkTower.WarMachine.ScanModelReduction

noncomputable section

/-! ## Frozen Holes functions and the census composite -/

theorem census_reduced_posterior_is_holes
    (a A aPrime APrime : DirichletConcentrations)
    (h : APrime.val = bayesianModelReduction A.val aPrime.val a.val)
    (hLen : A.val.length = a.val.length ∧
      aPrime.val.length = a.val.length ∧ APrime.val.length = a.val.length) :
    (modelReductionDecision a A aPrime APrime h hLen).reducedPosterior.val =
      bayesianModelReduction A.val aPrime.val a.val :=
  reducedPosterior_projection a A aPrime APrime h hLen

theorem census_evidence_is_holes
    (a A aPrime APrime : DirichletConcentrations)
    (h : APrime.val = bayesianModelReduction A.val aPrime.val a.val)
    (hLen : A.val.length = a.val.length ∧
      aPrime.val.length = a.val.length ∧ APrime.val.length = a.val.length) :
    (modelReductionDecision a A aPrime APrime h hLen).evidenceChange =
      modelReductionFreeEnergyChange A aPrime a APrime :=
  evidenceChange_projection a A aPrime APrime h hLen

theorem census_evidence_formula
    (a A aPrime APrime : DirichletConcentrations) :
    (modelReductionFreeEnergyChange A aPrime a APrime).value =
      logMultivariateBeta A + logMultivariateBeta aPrime -
        logMultivariateBeta a - logMultivariateBeta APrime := rfl

theorem census_acceptance_is_holes_threshold
    (a A aPrime APrime : DirichletConcentrations)
    (h : APrime.val = bayesianModelReduction A.val aPrime.val a.val)
    (hLen : A.val.length = a.val.length ∧
      aPrime.val.length = a.val.length ∧ APrime.val.length = a.val.length) :
    (modelReductionDecision a A aPrime APrime h hLen).accepted ↔
      (modelReductionFreeEnergyChange A aPrime a APrime).value ≤ -3 := by
  rw [acceptance_projection]
  rfl

/-- The raw list function is broader and can truncate; on the census domain
the equation and common length prove that no input coordinate is lost. -/
theorem census_reduction_no_truncation (d : ModelReductionDecision) :
    (bayesianModelReduction d.fullPosterior.val d.reducedPrior.val
      d.fullPrior.val).length = d.fullPrior.val.length :=
  bayesianModelReduction_length_of_decision d

theorem identity_census_and_holes_agree :
    identityDecision.reducedPosterior.val = [1] ∧
      identityDecision.evidenceChange.value = 0 ∧
      ¬ identityDecision.accepted :=
  identityFixture_endToEnd

/-! ## Scan evidence and choice -/

theorem scan_delta_is_census_delta
    (fullPrior fullPosterior reducedPrior reducedPosterior : DirichletConcentrations) :
    scanReductionDelta
      (logMultivariateBeta fullPosterior - logMultivariateBeta fullPrior)
      (logMultivariateBeta reducedPosterior - logMultivariateBeta reducedPrior) =
      modelReductionFreeEnergyChange fullPosterior reducedPrior fullPrior reducedPosterior :=
  scanReductionDelta_eq_modelReduction fullPrior fullPosterior reducedPrior reducedPosterior

/-- For the tied-row candidate, every hand-set arm chooses `tied` exactly when
the census Bayes-factor threshold accepts the supplied signed delta. -/
theorem scan_tied_iff_census_accepts (deltaTied : ℝ) (hand : HandSetResult) :
    scanBmrChoice deltaTied hand = .tied ↔
      bayesFactorThreshold ⟨deltaTied⟩ := by
  unfold scanBmrChoice bayesFactorThreshold
  by_cases h : deltaTied ≤ -3
  · simp [h]
  · cases hand <;> simp_all <;> split_ifs <;> simp_all

/-- A zero supplied delta is rejected by the census threshold, while the scan
choice records the strictly richer `inconclusive` outcome when no hand row is
available. -/
theorem scan_zero_is_rejected_but_inconclusive :
    ¬ bayesFactorThreshold ⟨0⟩ ∧ scanBmrChoice 0 .noRow = .inconclusive := by
  norm_num [bayesFactorThreshold, scanBmrChoice]

/-- The scan rule's +3 arm means evidence for retaining the learned/full row;
it is rejection of the tied reduction, not acceptance under an opposite sign. -/
theorem scan_positive_three_keeps_learned :
    ¬ bayesFactorThreshold ⟨3⟩ ∧ scanBmrChoice 3 .noRow = .learned := by
  norm_num [bayesFactorThreshold, scanBmrChoice]

end
end DarkTower.AIF.ModelReductionRelations

#print axioms DarkTower.AIF.ModelReductionRelations.census_reduced_posterior_is_holes
#print axioms DarkTower.AIF.ModelReductionRelations.census_evidence_is_holes
#print axioms DarkTower.AIF.ModelReductionRelations.census_acceptance_is_holes_threshold
#print axioms DarkTower.AIF.ModelReductionRelations.census_reduction_no_truncation
#print axioms DarkTower.AIF.ModelReductionRelations.scan_delta_is_census_delta
#print axioms DarkTower.AIF.ModelReductionRelations.scan_tied_iff_census_accepts
#print axioms DarkTower.AIF.ModelReductionRelations.scan_zero_is_rejected_but_inconclusive
