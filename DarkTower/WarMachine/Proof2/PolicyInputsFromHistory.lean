import DarkTower.WarMachine.Proof2.StepDataFromHistory

/-!
# Certified policy inputs from the history ledger

Parr et al. 2022 frames action selection as inference over alternative policies
(`refs/parr2022.txt:12477-12483`) and associates each time point with a state
belief conditional on pursuing a policy (`refs/parr2022.txt:12528-12540`).  This
module turns the unreplayed, policy-indexed ledger into the inputs of that
selection and certifies the domain conditions needed by the candidate action.

Keeping recorded history unreplayed is this stack's rule, not a claim of the
paper.  The explicit bottom check remains because no general theorem
`prefixF = .ok f → f ≠ ⊥` has been proved; no value is silently substituted.
-/

namespace DarkTower.WarMachine.Proof2.PolicyInputsFromHistory

open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.ClosedLoopAtMachine
open DarkTower.WarMachine.Proof2.EnactmentHabit
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.PolicyPosteriorAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.ActionAtCandidate
open DarkTower.WarMachine.Proof2.StepDataFromHistory

noncomputable section

variable {κ ι M P V U : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P] [LinearOrder U]

/-- Every named reason why the ledger cannot supply certified policy inputs. -/
inductive HistoryInputsAbsence (V M P : Type*) where
  | kernel (cause : KernelAbsence V)
  | temperature (cause : TauAbsence)
  | noAdmittedSteps (policy : PolicyKey M P)
  | freeEnergyBot (policy : PolicyKey M P)
  | noFinitePolicy

/-- Build generic policy inputs and candidate prefix data from one ledger.
Kernel and temperature computations retain their typed refusals.  The three
prefix-domain guards are checked here, so a successful caller supplies no
additional admission, bottom, or finite-support hypothesis. -/
def policyInputsFromHistory
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P))
    (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts)
    (policies : List (PolicyKey M P)) (head : PolicyKey M P → U) :
    Except (HistoryInputsAbsence V M P)
      (PolicyInputs (PolicyKey M P) U ×
        (PolicyKey M P → List (MachineStepData M P V U))) := by
  let data := fun π => machineStepDataFromHistory history π
  match machineKernel countRecords classOf kindOf with
  | .error a => exact .error (.kernel a)
  | .ok k =>
    match machineTau opts with
    | .error a => exact .error (.temperature a)
    | .ok tau =>
      match policies.find? (fun π =>
          match prefixF π ((data π).map (machineStepRecord k patternsOf)) with
          | .error .noAdmittedSteps => true
          | _ => false) with
      | some π => exact .error (.noAdmittedSteps π)
      | none =>
        match firstBot (candidateF k patternsOf data) policies with
        | some π => exact .error (.freeEnergyBot π)
        | none =>
          if hf : finitePolicies (candidateF k patternsOf data) policies = [] then
            exact .error .noFinitePolicy
          else
            have hne : policies ≠ [] := by
              intro hp
              subst policies
              simp [finitePolicies] at hf
            let habit := habitAt habitRecords concentration policies hne
            exact .ok
              ({ habit := habit
                 grade := grade
                 F := candidateF k patternsOf data
                 opts := opts
                 policies := policies
                 head := head }, data)

/-- A refused counted kernel is retained as the constructor's first refusal. -/
theorem policyInputsFromHistory_kernel
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (a : KernelAbsence V)
    (h : machineKernel countRecords classOf kindOf = .error a) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .error (.kernel a) := by
  rw [policyInputsFromHistory, h]

/-- A refused positive temperature is retained by name. -/
theorem policyInputsFromHistory_temperature
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (k : CountedKernel V) (a : TauAbsence)
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .error a) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .error (.temperature a) := by
  rw [policyInputsFromHistory, hk]
  simp only
  rw [ht]

/-- A policy identified by the admission check is refused by name. -/
theorem policyInputsFromHistory_noAdmittedSteps
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (k : CountedKernel V) (tau : {t : ℝ // 0 < t})
    (π : PolicyKey M P)
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .ok tau)
    (hm : policies.find? (fun ρ =>
      match prefixF ρ ((machineStepDataFromHistory history ρ).map
        (machineStepRecord k patternsOf)) with
      | .error .noAdmittedSteps => true
      | _ => false) = some π) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .error (.noAdmittedSteps π) := by
  classical
  rw [policyInputsFromHistory, hk]
  simp only
  rw [ht]
  simp only
  rw [hm]

/-- Once the earlier checks pass, an empty finite-support list is refused. -/
theorem policyInputsFromHistory_noFinitePolicy
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (k : CountedKernel V) (tau : {t : ℝ // 0 < t})
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .ok tau)
    (hm : policies.find? (fun ρ =>
      match prefixF ρ ((machineStepDataFromHistory history ρ).map
        (machineStepRecord k patternsOf)) with
      | .error .noAdmittedSteps => true
      | _ => false) = none)
    (hb : firstBot (candidateF k patternsOf
      (fun ρ => machineStepDataFromHistory history ρ)) policies = none)
    (hf : finitePolicies (candidateF k patternsOf
      (fun ρ => machineStepDataFromHistory history ρ)) policies = []) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .error .noFinitePolicy := by
  classical
  rw [policyInputsFromHistory, hk]
  simp only
  rw [ht]
  simp only
  rw [hm]
  simp only
  rw [hb]
  simp [hf]

/-- Once kernel, temperature, and admission checks pass, the first bottom free
energy is refused with its policy key. -/
theorem policyInputsFromHistory_freeEnergyBot
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (k : CountedKernel V) (tau : {t : ℝ // 0 < t})
    (π : PolicyKey M P)
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .ok tau)
    (hm : policies.find? (fun ρ =>
      match prefixF ρ ((machineStepDataFromHistory history ρ).map
        (machineStepRecord k patternsOf)) with
      | .error .noAdmittedSteps => true
      | _ => false) = none)
    (hb : firstBot (candidateF k patternsOf
      (fun ρ => machineStepDataFromHistory history ρ)) policies = some π) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .error (.freeEnergyBot π) := by
  rw [policyInputsFromHistory, hk]
  simp only
  rw [ht]
  simp only
  rw [hm]
  simp only
  rw [hb]

/-- A successful construction carries every premise of
`actionAt_iff_machineActionAtCandidate_ok`; the selector bridge therefore has
no hypotheses beyond success of this constructor. -/
theorem policyInputsFromHistory_action_bridge
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (inputs : PolicyInputs (PolicyKey M P) U)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (u : U)
    (h : policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .ok (inputs, data)) :
    ∃ (k : CountedKernel V) (tau : ℝ) (htauPos : 0 < tau),
      machineKernel countRecords classOf kindOf = .ok k ∧
      machineTau opts = .ok ⟨tau, htauPos⟩ ∧
      (actionAt inputs = .ok u ↔
        machineActionAtCandidate countRecords classOf kindOf patternsOf
          inputs.habit grade data tau policies head = .ok u) := by
  classical
  unfold policyInputsFromHistory at h
  cases hk : machineKernel countRecords classOf kindOf with
  | error a => rw [hk] at h; cases h
  | ok k =>
    rw [hk] at h
    simp only at h
    cases ht : machineTau opts with
    | error a => rw [ht] at h; cases h
    | ok tau =>
      rw [ht] at h
      simp only at h
      cases hm : policies.find? (fun π =>
          match prefixF π ((machineStepDataFromHistory history π).map
            (machineStepRecord k patternsOf)) with
          | .error .noAdmittedSteps => true
          | _ => false) with
      | some π => rw [hm] at h; cases h
      | none =>
        rw [hm] at h
        simp only at h
        cases hb : firstBot (candidateF k patternsOf
            (fun π => machineStepDataFromHistory history π)) policies with
        | some π => rw [hb] at h; cases h
        | none =>
          rw [hb] at h
          simp only at h
          by_cases hf : finitePolicies (candidateF k patternsOf
              (fun π => machineStepDataFromHistory history π)) policies = []
          · simp [hf] at h
          · simp only [hf, ↓reduceDIte] at h
            rcases h with ⟨rfl, rfl⟩
            have hadmitted : ∀ π ∈ policies,
                prefixF π ((machineStepDataFromHistory history π).map
                  (machineStepRecord k patternsOf)) ≠ .error .noAdmittedSteps := by
              intro π hπ hp
              have hn := List.find?_eq_none.mp hm π hπ
              simp [hp] at hn
            have hk' : machineKernel countRecords classOf kindOf = .ok k := by
              simpa using hk
            have ht' : machineTau opts = .ok ⟨(tau : ℝ), tau.property⟩ := by
              simpa using ht
            refine ⟨k, tau, tau.property, rfl, ?_, ?_⟩
            · simp
            apply actionAt_iff_machineActionAtCandidate_ok countRecords classOf kindOf
              patternsOf _ _ grade _ tau policies head u k hk' rfl rfl rfl rfl rfl
              tau.property ht' hadmitted hb hf

/-- With one policy and no ledger rows, the admission check is the first prefix
guard to refuse after successful kernel and temperature computations. -/
theorem emptyHistory_refused_noAdmittedSteps
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (π : PolicyKey M P)
    (head : PolicyKey M P → U) (k : CountedKernel V) (tau : {t : ℝ // 0 < t})
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .ok tau) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf [] habitRecords
      concentration grade opts [π] head = .error (.noAdmittedSteps π) := by
  classical
  apply policyInputsFromHistory_noAdmittedSteps countRecords classOf kindOf patternsOf
    [] habitRecords concentration grade opts [π] head k tau π hk ht
  simp [prefixF_nil]

end


#print axioms HistoryInputsAbsence
#print axioms policyInputsFromHistory
#print axioms policyInputsFromHistory_kernel
#print axioms policyInputsFromHistory_temperature
#print axioms policyInputsFromHistory_noAdmittedSteps
#print axioms policyInputsFromHistory_noFinitePolicy
#print axioms policyInputsFromHistory_freeEnergyBot
#print axioms policyInputsFromHistory_action_bridge
#print axioms emptyHistory_refused_noAdmittedSteps

end DarkTower.WarMachine.Proof2.PolicyInputsFromHistory
