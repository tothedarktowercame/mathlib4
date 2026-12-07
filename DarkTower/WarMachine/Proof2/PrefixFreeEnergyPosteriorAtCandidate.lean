import DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosterior
import DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate

/-!
# Policy weights at the candidate-model prefix free energy

The prefix term is the variational free energy of Parr et al. 2022, equations
B.1--B.2 (`refs/parr2022.txt:12499--12514`).  As in Friston et al. 2017
(`refs/friston2017.txt:358--372`), each allowable policy has its own expected
state history.  This module supplies those histories through the counted,
candidate-indexed model before the prefix term enters the policy posterior.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosteriorAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.PolicyPosteriorAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosterior

noncomputable section

variable {κ ι M P V U : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P]

/-- The counted kernel can be absent, or a candidate-built prefix can have the
same named absence already carried by `machineWeightsAtPrefixF`. -/
inductive CandidatePrefixWeightsAbsence (V M P : Type*) where
  | kernel (cause : KernelAbsence V)
  | prefix (cause : PrefixWeightsAbsence M P)

/-- **RETIRED 2026-12-07 — does not describe what a click computes.** Replaced
for that purpose by
`DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosterior.machineWeightsAtPrefixF`.
The successor takes the flight-ledger prefix-F values used by the click; this
candidate-counted model is a genuinely different F source, and no theorem
identifies them. Kept because other modules use it and it remains a true
statement about its own model.

The machine's policy weights with every policy's `F` computed from its
counted, candidate-indexed prefix.  No likelihood or transition is a free
parameter, and a refused counted kernel refuses the weights by name. -/
def machineWeightsAtCandidatePrefixF (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) :
    Except (CandidatePrefixWeightsAbsence V M P) (List ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineWeightsAtPrefixF habit grade
      (fun π => (data π).map (machineStepRecord k patternsOf)) tau policies with
    | .error a => .error (.prefix a)
    | .ok ws => .ok ws

/-- On the ok arm the weights are exactly `machineWeightsAtPrefixF` at the
candidate-built steps. -/
theorem machineWeightsAtCandidatePrefixF_eq (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (ws : List ℝ)
    (h : machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .ok ws) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineWeightsAtPrefixF habit grade
        (fun π => (data π).map (machineStepRecord k patternsOf)) tau policies = .ok ws := by
  unfold machineWeightsAtCandidatePrefixF at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hw : machineWeightsAtPrefixF habit grade
        (fun π => List.map (machineStepRecord k patternsOf) (data π)) tau policies with
    | error a => simp only [hw] at h; cases h
    | ok ws' => exact ⟨k, rfl, by simpa [hw] using h⟩

/-- A refused counted kernel refuses the candidate-prefix weights with the
same kernel absence. -/
theorem machineWeightsAtCandidatePrefixF_absentKernel (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .error (.kernel a) := by
  simp [machineWeightsAtCandidatePrefixF, h]

/-- A candidate-built policy prefix with no admitted history makes the weights
absent, retaining the policy named by the prefix posterior. -/
theorem candidateNotSuppliedIsAbsence (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (k : CountedKernel V)
    (hk : machineKernel records classOf kindOf = .ok k)
    (π : PolicyKey M P) (hπ : π ∈ policies)
    (hn : prefixF π ((data π).map (machineStepRecord k patternsOf)) =
      .error .noAdmittedSteps) :
    ∃ π', machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .error (.prefix (.notSupplied π')) := by
  obtain ⟨π', hw⟩ := notSuppliedIsAbsence habit grade
    (fun p => (data p).map (machineStepRecord k patternsOf)) tau policies π hπ hn
  exact ⟨π', by simp [machineWeightsAtCandidatePrefixF, hk, hw]⟩

/-- A candidate-built policy prefix ending in contradiction has weight zero. -/
theorem candidateContradictionHasZeroWeight (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (ws : List ℝ)
    (h : machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .ok ws) :
    ∀ p ∈ policies.zip ws,
      ∀ k, machineKernel records classOf kindOf = .ok k →
        prefixF p.1 ((data p.1).map (machineStepRecord k patternsOf)) =
          .error .contradiction → p.2 = 0 := by
  obtain ⟨k, hk, hw⟩ := machineWeightsAtCandidatePrefixF_eq records classOf kindOf patternsOf
    habit grade data tau policies ws h
  intro p hp k' hk' hc
  have : k' = k := by simpa [hk] using hk'.symm
  subst k'
  exact contradictionHasZeroWeight habit grade _ tau policies ws hw p hp hc

/-- On a nonempty menu, successful candidate-prefix weights are nonnegative
and normalise to one. -/
theorem machineWeightsAtCandidatePrefixF_isDistribution (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (ws : List ℝ)
    (k : CountedKernel V) (hk : machineKernel records classOf kindOf = .ok k)
    (hfin : finitePolicies
      (fun π => match prefixF π ((data π).map (machineStepRecord k patternsOf)) with
        | .ok f => f | .error _ => ⊤) policies ≠ [])
    (h : machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .ok ws) :
    (∀ x ∈ ws, 0 ≤ x) ∧ ws.sum = 1 := by
  obtain ⟨k', hk', hw⟩ := machineWeightsAtCandidatePrefixF_eq records classOf kindOf patternsOf
    habit grade data tau policies ws h
  have : k' = k := by simpa [hk] using hk'.symm
  subst k'
  obtain ⟨_, rfl⟩ := machineWeightsAtPrefixF_eq habit grade
    (fun π => (data π).map (machineStepRecord k patternsOf)) tau policies ws hw
  exact machineWeights_isDistribution habit grade _ tau policies hfin

#print axioms CandidatePrefixWeightsAbsence
#print axioms machineWeightsAtCandidatePrefixF
#print axioms machineWeightsAtCandidatePrefixF_eq
#print axioms machineWeightsAtCandidatePrefixF_absentKernel
#print axioms candidateNotSuppliedIsAbsence
#print axioms candidateContradictionHasZeroWeight
#print axioms machineWeightsAtCandidatePrefixF_isDistribution

end
end DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosteriorAtCandidate
