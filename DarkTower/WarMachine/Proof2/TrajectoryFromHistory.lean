import DarkTower.WarMachine.Proof2.PolicyInputsFromHistory
import DarkTower.WarMachine.Proof2.ActionIntoStepAtCandidate

/-!
# Candidate trajectory steps from the history ledger

Parr et al. 2022 frames action selection as inference over alternative policies
(`refs/parr2022.txt:12477-12483`) and records a state belief at each time point
conditional on pursuing each policy (`refs/parr2022.txt:12528-12540`).  Here the
ledger is indexed only by the step: it is the recorded history available up to
that time, independent of which reached belief is used to ask for the step's
other inputs.

The ledger is taken as given and is not replayed.  Success of
`policyInputsFromHistory` at every step and reached belief remains a premise: it
is a checked property of the run when the run is made.  The theorem below
turns that single per-step premise into all field equations and prefix-domain
conditions required by `machineTrajectoryAtCandidate_succ_candidateAction`.
-/

namespace DarkTower.WarMachine.Proof2.TrajectoryFromHistory

open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.ObservationProcess
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.ClosedLoopAtMachine
open DarkTower.WarMachine.Proof2.EnactmentHabit
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.PolicyPosteriorAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.ActionAtCandidate
open DarkTower.WarMachine.Proof2.ObservationLawAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.ActionIntoStepAtCandidate
open DarkTower.WarMachine.Proof2.StepDataFromHistory
open DarkTower.WarMachine.Proof2.PolicyInputsFromHistory

noncomputable section

variable {κ ι M P V U : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P] [LinearOrder U]

/-- Success of the history-input constructor contains the kernel, positive
temperature, field equations, and all three explicitly checked prefix guards. -/
theorem policyInputsFromHistory_certificate
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (inputs : PolicyInputs (PolicyKey M P) U)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (h : policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head = .ok (inputs, data)) :
    ∃ (k : CountedKernel V) (tau : ℝ) (htauPos : 0 < tau),
      machineKernel countRecords classOf kindOf = .ok k ∧
      machineTau inputs.opts = .ok ⟨tau, htauPos⟩ ∧
      inputs.F = candidateF k patternsOf data ∧
      inputs.policies = policies ∧ inputs.head = head ∧
      inputs.grade = grade ∧
      data = (fun π => machineStepDataFromHistory history π) ∧
      (∀ π ∈ policies,
        prefixF π ((data π).map (machineStepRecord k patternsOf)) ≠
          .error .noAdmittedSteps) ∧
      firstBot (candidateF k patternsOf data) policies = none ∧
      finitePolicies (candidateF k patternsOf data) policies ≠ [] := by
  classical
  unfold policyInputsFromHistory at h
  cases hk : machineKernel countRecords classOf kindOf with
  | error a => rw [hk] at h; cases h
  | ok k =>
    rw [hk] at h
    simp only at h ⊢
    cases ht : machineTau opts with
    | error a => rw [ht] at h; cases h
    | ok tau =>
      rw [ht] at h
      simp only at h ⊢
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i hb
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
            refine ⟨k, tau, tau.property, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
              hadmitted, hb, hf⟩
            exact ht

/-- A successful successor trajectory step uses inputs certified from the
step-indexed ledger.  The kernel and current-step temperature are exposed as
witnesses; no field or prefix-domain hypothesis remains. -/
theorem machineTrajectoryAtCandidate_succ_fromHistory
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (model : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs (PolicyKey M P) U)
    (data : ℕ → (Finset V → ℝ) →
      PolicyKey M P → List (MachineStepData M P V U))
    (historyAt : ℕ →
      List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecordsAt : ℕ → (Finset V → ℝ) → List (EnactmentHabit.Record M P))
    (concentrationAt : ℕ → (Finset V → ℝ) → Concentration)
    (gradeAt : ℕ → (Finset V → ℝ) →
      PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (optsAt : ℕ → (Finset V → ℝ) → MachineTemperature.TemperatureOpts)
    (policiesAt : ℕ → (Finset V → ℝ) → List (PolicyKey M P))
    (headAt : ℕ → (Finset V → ℝ) → PolicyKey M P → U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (hsuccess : ∀ j ν,
      policyInputsFromHistory countRecords classOf kindOf patternsOf (historyAt j)
        (habitRecordsAt j ν) (concentrationAt j ν) (gradeAt j ν) (optsAt j ν)
        (policiesAt j ν) (headAt j ν) = .ok (inputsAt j ν, data j ν))
    (htraj : machineTrajectoryAtCandidate countRecords classOf kindOf model patternsOf
      inputsAt world obs (n + 1) = .ok μ) :
    ∃ (k : CountedKernel V) (tau : ℝ) (μn : Finset V → ℝ) (u : U)
        (law : Finset V → ℝ),
      machineKernel countRecords classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate countRecords classOf kindOf model patternsOf
        inputsAt world obs n = .ok μn ∧
      machineActionAtCandidate countRecords classOf kindOf patternsOf
        (inputsAt n μn).habit (inputsAt n μn).grade (data n μn) tau
        (inputsAt n μn).policies (inputsAt n μn).head = .ok u ∧
      machineObservationLawAtCandidate countRecords classOf kindOf model patternsOf
        (inputsAt n μn) (world n) = .ok (u, law) ∧
      law (obs (n + 1)) ≠ 0 ∧
      exactUpdate (machineModel model k patternsOf).A
        (machineCoApplyKernel (patternsOf u)) (obs (n + 1)) μn = some μ := by
  classical
  have hcert : ∀ j ν, ∃ (k : CountedKernel V) (tau : ℝ) (ht : 0 < tau),
      machineKernel countRecords classOf kindOf = .ok k ∧
      machineTau (inputsAt j ν).opts = .ok ⟨tau, ht⟩ ∧
      (inputsAt j ν).F = candidateF k patternsOf (data j ν) ∧
      (inputsAt j ν).policies = policiesAt j ν ∧
      (inputsAt j ν).head = headAt j ν ∧
      (inputsAt j ν).grade = gradeAt j ν ∧
      data j ν = (fun π => machineStepDataFromHistory (historyAt j) π) ∧
      (∀ π ∈ policiesAt j ν,
        prefixF π (((data j ν) π).map (machineStepRecord k patternsOf)) ≠
          .error .noAdmittedSteps) ∧
      firstBot (candidateF k patternsOf (data j ν)) (policiesAt j ν) = none ∧
      finitePolicies (candidateF k patternsOf (data j ν)) (policiesAt j ν) ≠ [] := by
    intro j ν
    exact policyInputsFromHistory_certificate countRecords classOf kindOf patternsOf
      (historyAt j) (habitRecordsAt j ν) (concentrationAt j ν) (gradeAt j ν)
      (optsAt j ν) (policiesAt j ν) (headAt j ν) (inputsAt j ν) (data j ν)
      (hsuccess j ν)
  choose kAt tauAt htau hall using hcert
  let zeroBelief : Finset V → ℝ := fun _ => 0
  let k := kAt 0 zeroBelief
  have hkernel : machineKernel countRecords classOf kindOf = .ok k :=
    (hall 0 zeroBelief).1
  have hkEq : ∀ j ν, kAt j ν = k := by
    intro j ν
    have h₁ := (hall j ν).1
    rw [hkernel] at h₁
    exact (Except.ok.inj h₁).symm
  have hF : ∀ j ν, (inputsAt j ν).F = candidateF k patternsOf (data j ν) := by
    intro j ν
    simpa [hkEq j ν] using (hall j ν).2.2.1
  have htemperature : ∀ j ν,
      machineTau (inputsAt j ν).opts = .ok ⟨tauAt j ν, htau j ν⟩ :=
    fun j ν => (hall j ν).2.1
  have hadmitted : ∀ j ν π, π ∈ (inputsAt j ν).policies →
      prefixF π (((data j ν) π).map (machineStepRecord k patternsOf)) ≠
        .error .noAdmittedSteps := by
    intro j ν π hπ
    have hp := (hall j ν).2.2.2.1
    have ha := (hall j ν).2.2.2.2.2.2.2.1
    rw [hp] at hπ
    simpa [hkEq j ν] using ha π hπ
  have hnoBot : ∀ j ν,
      firstBot (candidateF k patternsOf (data j ν)) (inputsAt j ν).policies = none := by
    intro j ν
    have hp := (hall j ν).2.2.2.1
    have hb := (hall j ν).2.2.2.2.2.2.2.2.1
    simpa [hp, hkEq j ν] using hb
  have hfinite : ∀ j ν,
      finitePolicies (candidateF k patternsOf (data j ν)) (inputsAt j ν).policies ≠ [] := by
    intro j ν
    have hp := (hall j ν).2.2.2.1
    have hf := (hall j ν).2.2.2.2.2.2.2.2.2
    simpa [hp, hkEq j ν] using hf
  obtain ⟨μn, u, law, hn, ha, hlaw, hpos, hup⟩ :=
    machineTrajectoryAtCandidate_succ_candidateAction countRecords classOf kindOf model
      patternsOf inputsAt world obs n μ
      (fun j ν => (inputsAt j ν).habit)
      (fun j ν => (inputsAt j ν).grade) data tauAt
      (fun j ν => (inputsAt j ν).policies)
      (fun j ν => (inputsAt j ν).head) k hkernel hF
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      htau htemperature hadmitted hnoBot hfinite htraj
  exact ⟨k, tauAt n μn, μn, u, law, hkernel, hn, ha, hlaw, hpos, hup⟩

/-- If the constructor refuses at a step, its successful-premise equation at
that step is impossible. -/
theorem refusedStep_hasNoSuccessPremise
    {E A : Type*} (build : Except E A) (a : E) (x : A)
    (h : build = .error a) : build ≠ .ok x := by
  rw [h]
  simp

/-- In particular, with one policy and successful kernel and temperature
computations, an empty step-zero ledger cannot satisfy the trajectory
corollary's constructor-success premise. -/
theorem emptyHistory_hasNoSuccessPremise
    (countRecords : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V)
    (habitRecords : List (EnactmentHabit.Record M P)) (concentration : Concentration)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts) (π : PolicyKey M P)
    (head : PolicyKey M P → U) (k : CountedKernel V) (tau : {t : ℝ // 0 < t})
    (inputs : PolicyInputs (PolicyKey M P) U)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (hk : machineKernel countRecords classOf kindOf = .ok k)
    (ht : machineTau opts = .ok tau) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf [] habitRecords
      concentration grade opts [π] head ≠ .ok (inputs, data) := by
  apply refusedStep_hasNoSuccessPremise _ (.noAdmittedSteps π) _
  exact emptyHistory_refused_noAdmittedSteps countRecords classOf kindOf patternsOf
    habitRecords concentration grade opts π head k tau hk ht

end

#print axioms policyInputsFromHistory_certificate
#print axioms machineTrajectoryAtCandidate_succ_fromHistory
#print axioms refusedStep_hasNoSuccessPremise
#print axioms emptyHistory_hasNoSuccessPremise

end DarkTower.WarMachine.Proof2.TrajectoryFromHistory
