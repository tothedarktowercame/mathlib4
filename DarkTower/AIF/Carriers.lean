import Mathlib.Data.Real.Basic

namespace DarkTower.AIF.Carriers

noncomputable section

/-- Expected free energy, shared by the risk-minus-information-gain and
risk-plus-ambiguity decompositions.  It is deliberately not definitionally
equal to either per-tick variational F or BMR model-change evidence. -/
structure ExpectedFreeEnergyValue where
  value : ℝ

instance : LE ExpectedFreeEnergyValue := ⟨fun x y => x.value ≤ y.value⟩

structure ProbabilityKernel (S O : Type*) where
  support : S → List O
  mass : S → O → ℝ
  nonnegative : ∀ s o, 0 ≤ mass s o
  normalised : ∀ s, ((support s).map (mass s)).sum = 1
  support_nodup : ∀ s, (support s).Nodup
  mass_eq_zero_of_not_mem : ∀ s o, o ∉ support s → mass s o = 0

/-- CLOSED-BY-RECORD · owner: sec-glossary.tex:33 · P-glossary-mathematics · holder: by-record · evidence: ParameterPriorKernelWitness · falsifier: predictive outcome `Q(o∣π)` or unconditioned policy habit `Q(π)` is accepted as parameter prior `Q(θ∣π)` · `Q(θ∣π)` is the normalized parameter prior predicted by a policy. -/
abbrev ParameterPriorKernel (PolicyIndex Parameter : Type*) :=
  ProbabilityKernel PolicyIndex Parameter

structure NonnegativeReal where
  value : ℝ
  nonnegative : 0 ≤ value

/-- Expected information gain is kept distinct from free-energy values and from
the live engineering posterior-spread bonus. -/
structure ExpectedInformationGainValue where
  value : ℝ

/-- CLOSED-BY-RECORD · owner: sec-glossary.tex:35 · P-glossary-mathematics · holder: by-record · evidence: SoftmaxWitness · falsifier: weights fail to normalise or higher expected free energy receives higher probability at positive temperature · Q(π) ∝ exp(ln E(π) − G(π)/τ): both the log habit prior and grade term are retained. -/
def softmax {PolicyIndex : Type*} (exp log : ℝ → ℝ)
    (habit : PolicyIndex → ℝ) (grade : PolicyIndex → ExpectedFreeEnergyValue) (tau : ℝ)
    (policies : List PolicyIndex) : List ℝ :=
  let weights := policies.map fun π => exp (log (habit π) - (grade π).value / tau)
  let total := weights.foldl (· + ·) 0
  weights.map fun weight => weight / total

end

end DarkTower.AIF.Carriers
