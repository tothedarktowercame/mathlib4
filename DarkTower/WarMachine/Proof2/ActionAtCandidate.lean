import DarkTower.WarMachine.Proof2.ActionAtMachine
import DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosteriorAtCandidate

/-!
# Bayes action at the candidate prefix-free-energy posterior

Da Costa et al. 2020 equation (11) selects
`u_t = argmax_u ∑_π δ(u, π_t) Q(π)`: “the probability of an action is the
summed probability of policies that prescribe that action”
(`refs/dacosta2020.txt:685-697`).  Here `Q` is the candidate-model
prefix-free-energy posterior produced by
`machineWeightsAtCandidatePrefixF`; the action is selected from its weights
by exactly that posterior-mass marginal.  No alternative posterior is
introduced.
-/

namespace DarkTower.WarMachine.Proof2.ActionAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.PolicyPosteriorAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.ActionAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyPosteriorAtCandidate

noncomputable section

variable {κ ι M P V U Action : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P] [LinearOrder Action]

/-- Why the candidate-prefix posterior produces no action: either its
weights were refused, with their cause retained, or its action menu was empty. -/
inductive CandidateActionAbsence (V M P : Type*) where
  | weights (cause : CandidatePrefixWeightsAbsence V M P)
  | noAction

/-- Equation (11) at the candidate prefix-free-energy posterior. -/
def machineActionAtCandidate (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → Action) :
    Except (CandidateActionAbsence V M P) Action :=
  match machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf
      habit grade data tau policies with
  | .error a => .error (.weights a)
  | .ok ws =>
    match chooseAction (machineActionMass ws policies head) (policies.map head) with
    | none => .error .noAction
    | some u => .ok u

/-- On success, the action is exactly the equation-(11) choice at the weights
returned by the candidate prefix-free-energy posterior. -/
theorem machineActionAtCandidate_eq (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → Action) (u : Action)
    (h : machineActionAtCandidate records classOf kindOf patternsOf habit grade data
      tau policies head = .ok u) :
    ∃ ws, machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
        tau policies = .ok ws ∧
      chooseAction (machineActionMass ws policies head) (policies.map head) = some u := by
  unfold machineActionAtCandidate at h
  cases hw : machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf
      habit grade data tau policies with
  | error a => simp [hw] at h
  | ok ws =>
    refine ⟨ws, rfl, ?_⟩
    simp only [hw] at h
    cases hc : chooseAction (machineActionMass ws policies head) (policies.map head) with
    | none => simp [hc] at h
    | some v => simp [hc] at h; simp [h]

/-- A successful action is a Bayes action for the certified candidate-prefix
posterior.  The finite-policy premise is exactly the domain needed by the
posterior's distribution theorem. -/
theorem machineActionAtCandidate_isBayesAction [Fintype Action]
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → Action) (u : Action) (k : CountedKernel V)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hfin : finitePolicies
      (fun π => match prefixF π ((data π).map (machineStepRecord k patternsOf)) with
        | .ok f => f | .error _ => ⊤) policies ≠ [])
    (h : machineActionAtCandidate records classOf kindOf patternsOf habit grade data
      tau policies head = .ok u) :
    ∃ ws, machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
        tau policies = .ok ws ∧
      ActionMarginal.IsBayesAction (stepAt policies head) (qAt ws policies) u := by
  obtain ⟨ws, hw, hc⟩ := machineActionAtCandidate_eq records classOf kindOf patternsOf
    habit grade data tau policies head u h
  refine ⟨ws, hw, ?_⟩
  obtain ⟨hwn, _⟩ := machineWeightsAtCandidatePrefixF_isDistribution records classOf kindOf
    patternsOf habit grade data tau policies ws k hk hfin hw
  obtain ⟨humem, humax, _⟩ := chooseAction_spec _ _ u hc
  intro u'
  rw [← mass_eq_actionMarginal, ← mass_eq_actionMarginal]
  by_cases hu' : u' ∈ policies.map head
  · exact humax u' hu'
  · rw [mass_of_not_taken ws policies head u' hu']
    exact mass_nonneg ws hwn policies head u

/-- A refused candidate-prefix posterior refuses the action with the same
cause, without choosing a default. -/
theorem machineActionAtCandidate_refusedWeights (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → Action) (a : CandidatePrefixWeightsAbsence V M P)
    (h : machineWeightsAtCandidatePrefixF records classOf kindOf patternsOf habit grade data
      tau policies = .error a) :
    machineActionAtCandidate records classOf kindOf patternsOf habit grade data
      tau policies head = .error (.weights a) := by
  simp [machineActionAtCandidate, h]

/-- The weights have operational force: if two weight lists have distinct
strict action-mass maximisers on the same nonempty menu, their selected actions
are different. -/
theorem differentStrictMaximizers_changeAction
    (ws₁ ws₂ : List ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → Action) (u₁ u₂ : Action)
    (hu₁ : u₁ ∈ policies.map head) (hu₂ : u₂ ∈ policies.map head)
    (hne : u₁ ≠ u₂)
    (hmax₁ : ∀ a ∈ policies.map head, a ≠ u₁ →
      machineActionMass ws₁ policies head a < machineActionMass ws₁ policies head u₁)
    (hmax₂ : ∀ a ∈ policies.map head, a ≠ u₂ →
      machineActionMass ws₂ policies head a < machineActionMass ws₂ policies head u₂) :
    chooseAction (machineActionMass ws₁ policies head) (policies.map head) ≠
      chooseAction (machineActionMass ws₂ policies head) (policies.map head) := by
  have hheads : policies.map head ≠ [] := by
    intro hnil
    rw [hnil] at hu₁
    simp at hu₁
  obtain ⟨a₁, ha₁⟩ := chooseAction_isSome
    (machineActionMass ws₁ policies head) (policies.map head) hheads
  obtain ⟨a₂, ha₂⟩ := chooseAction_isSome
    (machineActionMass ws₂ policies head) (policies.map head) hheads
  obtain ⟨ha₁mem, ha₁max, _⟩ := chooseAction_spec _ _ a₁ ha₁
  obtain ⟨ha₂mem, ha₂max, _⟩ := chooseAction_spec _ _ a₂ ha₂
  have ha₁u : a₁ = u₁ := by
    by_contra hne₁
    exact (not_lt_of_ge (ha₁max u₁ hu₁)) (hmax₁ a₁ ha₁mem hne₁)
  have ha₂u : a₂ = u₂ := by
    by_contra hne₂
    exact (not_lt_of_ge (ha₂max u₂ hu₂)) (hmax₂ a₂ ha₂mem hne₂)
  rw [ha₁, ha₂, ha₁u, ha₂u]
  exact fun hsome => hne (Option.some.inj hsome)

end


#print axioms CandidateActionAbsence
#print axioms machineActionAtCandidate
#print axioms machineActionAtCandidate_eq
#print axioms machineActionAtCandidate_isBayesAction
#print axioms machineActionAtCandidate_refusedWeights
#print axioms differentStrictMaximizers_changeAction

end DarkTower.WarMachine.Proof2.ActionAtCandidate
