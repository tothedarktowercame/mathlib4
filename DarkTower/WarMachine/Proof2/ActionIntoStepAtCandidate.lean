import DarkTower.WarMachine.Proof2.ActionAtCandidate
import DarkTower.WarMachine.Proof2.ObservationLawAtCandidate
import DarkTower.WarMachine.Proof2.BeliefStepAtCandidate
import DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

/-!
# Candidate-prefix action in the observation law and belief step

Da Costa et al. 2020 equation (11) selects the most plausible action under
the policy posterior (`refs/dacosta2020.txt:685-697`), while Parr et al. 2022
equation (B.9) gives that posterior as `π = σ(ln E - F - G)`
(`refs/parr2022.txt:12657-12665`).  These results identify that action in the
candidate observation law, belief step, and successor trajectory.

The identification holds where the step's free input `I.F` is the candidate's
`candidateF` and the remaining bridge-domain hypotheses hold.  Nothing here
constructs the per-step prefix `data` from the executed history.
-/

namespace DarkTower.WarMachine.Proof2.ActionIntoStepAtCandidate

open Classical
open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.ObservationProcess
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.ObservationLawAtCandidate
open DarkTower.WarMachine.Proof2.BeliefStepAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.PolicyPosteriorAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.ActionAtCandidate

noncomputable section

variable { κ ι M P V U : Type* } [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P] [LinearOrder U]

/-- A successful candidate observation law uses the Bayes action selected from
the candidate-prefix posterior. -/
theorem machineObservationLawAtCandidate_action
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (model : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs (PolicyKey M P) U) (world : Finset V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (u : U) (law : Finset V → ℝ)
    (k : CountedKernel V)
    (hkernel : machineKernel records classOf kindOf = .ok k)
    (hF : I.F = candidateF k patternsOf data)
    (hpolicies : I.policies = policies) (hhead : I.head = head)
    (hhabit : I.habit = habit) (hgrade : I.grade = grade)
    (htauPos : 0 < tau)
    (htemperature : machineTau I.opts = .ok ⟨tau, htauPos⟩)
    (hadmitted : ∀ π ∈ policies,
      prefixF π ((data π).map (machineStepRecord k patternsOf)) ≠
        .error .noAdmittedSteps)
    (hnoBot : firstBot (candidateF k patternsOf data) policies = none)
    (hfinite : finitePolicies (candidateF k patternsOf data) policies ≠ [])
    (hlaw : machineObservationLawAtCandidate records classOf kindOf model patternsOf I world =
      .ok (u, law)) :
    machineActionAtCandidate records classOf kindOf patternsOf habit grade data
      tau policies head = .ok u := by
  obtain ⟨k', hk', hlaw'⟩ := machineObservationLawAtCandidate_eq records classOf kindOf
    model patternsOf I world u law hlaw
  have hkk : k' = k := by
    rw [hkernel] at hk'
    exact (Except.ok.inj hk').symm
  subst k'
  have ha : actionAt I = .ok u := by
    unfold machineObservationLaw at hlaw'
    cases haction : actionAt I with
    | error a => simp [haction] at hlaw'
    | ok v =>
      simp only [haction, Except.ok.injEq, Prod.mk.injEq] at hlaw'
      simp [hlaw'.1]
  exact (actionAt_iff_machineActionAtCandidate_ok records classOf kindOf patternsOf I
    habit grade data tau policies head u k hkernel hF hpolicies hhead hhabit hgrade
    htauPos htemperature hadmitted hnoBot hfinite).mp ha

/-- Conversely, a successful candidate-prefix action produces the candidate
model's observation law at exactly that action. -/
theorem machineObservationLawAtCandidate_ofCandidateAction
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (model : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs (PolicyKey M P) U) (world : Finset V)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P))
    (head : PolicyKey M P → U) (u : U) (k : CountedKernel V)
    (hkernel : machineKernel records classOf kindOf = .ok k)
    (hF : I.F = candidateF k patternsOf data)
    (hpolicies : I.policies = policies) (hhead : I.head = head)
    (hhabit : I.habit = habit) (hgrade : I.grade = grade)
    (htauPos : 0 < tau)
    (htemperature : machineTau I.opts = .ok ⟨tau, htauPos⟩)
    (hadmitted : ∀ π ∈ policies,
      prefixF π ((data π).map (machineStepRecord k patternsOf)) ≠
        .error .noAdmittedSteps)
    (hnoBot : firstBot (candidateF k patternsOf data) policies = none)
    (hfinite : finitePolicies (candidateF k patternsOf data) policies ≠ [])
    (ha : machineActionAtCandidate records classOf kindOf patternsOf habit grade data
      tau policies head = .ok u) :
    machineObservationLawAtCandidate records classOf kindOf model patternsOf I world =
      .ok (u, observationAfter (machineModel model k patternsOf) world u) := by
  have ha' : actionAt I = .ok u :=
    (actionAt_iff_machineActionAtCandidate_ok records classOf kindOf patternsOf I
      habit grade data tau policies head u k hkernel hF hpolicies hhead hhabit hgrade
      htauPos htemperature hadmitted hnoBot hfinite).mpr ha
  simp [machineObservationLawAtCandidate, hkernel,
    machineObservationLaw_ok (machineModel model k patternsOf) I world u ha']

/-- A successful candidate-model step uses the candidate-prefix Bayes action,
and its exact update follows that action's co-application transition row. -/
theorem machineStepAtCandidate_ok_candidateAction
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (model : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs (PolicyKey M P) U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ μ' : Finset V → ℝ)
    (habit : PolicyKey M P → ℝ)
    (grade : PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℝ) (policies : List (PolicyKey M P)) (head : PolicyKey M P → U)
    (k : CountedKernel V)
    (hkernel : machineKernel records classOf kindOf = .ok k)
    (hF : (inputsAt t μ).F = candidateF k patternsOf data)
    (hpolicies : (inputsAt t μ).policies = policies)
    (hhead : (inputsAt t μ).head = head)
    (hhabit : (inputsAt t μ).habit = habit)
    (hgrade : (inputsAt t μ).grade = grade)
    (htauPos : 0 < tau)
    (htemperature : machineTau (inputsAt t μ).opts = .ok ⟨tau, htauPos⟩)
    (hadmitted : ∀ π ∈ policies,
      prefixF π ((data π).map (machineStepRecord k patternsOf)) ≠
        .error .noAdmittedSteps)
    (hnoBot : firstBot (candidateF k patternsOf data) policies = none)
    (hfinite : finitePolicies (candidateF k patternsOf data) policies ≠ [])
    (hstep : machineStepAtCandidate records classOf kindOf model patternsOf
      inputsAt world obs t μ = .ok μ') :
    ∃ u law,
      machineActionAtCandidate records classOf kindOf patternsOf habit grade data
        tau policies head = .ok u ∧
      machineObservationLawAtCandidate records classOf kindOf model patternsOf
        (inputsAt t μ) (world t) = .ok (u, law) ∧
      law (obs (t + 1)) ≠ 0 ∧
      exactUpdate (machineModel model k patternsOf).A
        (machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ = some μ' := by
  obtain ⟨k', u, law, hk', hlaw, hpos, hup⟩ := machineStepAtCandidate_ok records
    classOf kindOf model patternsOf inputsAt world obs t μ μ' hstep
  have hkk : k' = k := by
    rw [hkernel] at hk'
    exact (Except.ok.inj hk').symm
  subst k'
  have ha := machineObservationLawAtCandidate_action records classOf kindOf model patternsOf
    (inputsAt t μ) (world t) habit grade data tau policies head u law k hkernel hF
    hpolicies hhead hhabit hgrade htauPos htemperature hadmitted hnoBot hfinite hlaw
  exact ⟨u, law, ha, hlaw, hpos, hup⟩

/-- Every successful successor trajectory step uses the candidate-prefix Bayes
action at the belief reached at the preceding index.  The action inputs and
prefix data are quantified as functions of both the step index and that
reached belief; the bridge hypotheses are required at every such pair. -/
theorem machineTrajectoryAtCandidate_succ_candidateAction
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (model : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs (PolicyKey M P) U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (habit : ℕ → (Finset V → ℝ) → PolicyKey M P → ℝ)
    (grade : ℕ → (Finset V → ℝ) →
      PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (data : ℕ → (Finset V → ℝ) →
      PolicyKey M P → List (MachineStepData M P V U))
    (tau : ℕ → (Finset V → ℝ) → ℝ)
    (policies : ℕ → (Finset V → ℝ) → List (PolicyKey M P))
    (head : ℕ → (Finset V → ℝ) → PolicyKey M P → U)
    (k : CountedKernel V)
    (hkernel : machineKernel records classOf kindOf = .ok k)
    (hF : ∀ j ν, (inputsAt j ν).F = candidateF k patternsOf (data j ν))
    (hpolicies : ∀ j ν, (inputsAt j ν).policies = policies j ν)
    (hhead : ∀ j ν, (inputsAt j ν).head = head j ν)
    (hhabit : ∀ j ν, (inputsAt j ν).habit = habit j ν)
    (hgrade : ∀ j ν, (inputsAt j ν).grade = grade j ν)
    (htauPos : ∀ j ν, 0 < tau j ν)
    (htemperature : ∀ j ν,
      machineTau (inputsAt j ν).opts = .ok ⟨tau j ν, htauPos j ν⟩)
    (hadmitted : ∀ (j : ℕ) (ν : Finset V → ℝ) (π : PolicyKey M P),
      π ∈ policies j ν →
        prefixF π (((data j ν) π).map (machineStepRecord k patternsOf)) ≠
          .error .noAdmittedSteps)
    (hnoBot : ∀ j ν,
      firstBot (candidateF k patternsOf (data j ν)) (policies j ν) = none)
    (hfinite : ∀ j ν,
      finitePolicies (candidateF k patternsOf (data j ν)) (policies j ν) ≠ [])
    (htraj : machineTrajectoryAtCandidate records classOf kindOf model patternsOf
      inputsAt world obs (n + 1) = .ok μ) :
    ∃ μn u law,
      machineTrajectoryAtCandidate records classOf kindOf model patternsOf
        inputsAt world obs n = .ok μn ∧
      machineActionAtCandidate records classOf kindOf patternsOf
        (habit n μn) (grade n μn) (data n μn) (tau n μn)
        (policies n μn) (head n μn) = .ok u ∧
      machineObservationLawAtCandidate records classOf kindOf model patternsOf
        (inputsAt n μn) (world n) = .ok (u, law) ∧
      law (obs (n + 1)) ≠ 0 ∧
      exactUpdate (machineModel model k patternsOf).A
        (machineCoApplyKernel (patternsOf u)) (obs (n + 1)) μn = some μ := by
  obtain ⟨μn, hn, hs⟩ := machineTrajectoryAtCandidate_succ_ok records classOf kindOf
    model patternsOf inputsAt world obs n μ htraj
  obtain ⟨u, law, ha, hlaw, hpos, hup⟩ :=
    machineStepAtCandidate_ok_candidateAction records classOf kindOf model patternsOf
      inputsAt world obs n μn μ (habit n μn) (grade n μn) (data n μn)
      (tau n μn) (policies n μn) (head n μn) k hkernel (hF n μn)
      (hpolicies n μn) (hhead n μn) (hhabit n μn) (hgrade n μn)
      (htauPos n μn) (htemperature n μn) (hadmitted n μn)
      (hnoBot n μn) (hfinite n μn) hs
  exact ⟨μn, u, law, hn, ha, hlaw, hpos, hup⟩

end

#print axioms machineObservationLawAtCandidate_action
#print axioms machineObservationLawAtCandidate_ofCandidateAction
#print axioms machineStepAtCandidate_ok_candidateAction
#print axioms machineTrajectoryAtCandidate_succ_candidateAction

end DarkTower.WarMachine.Proof2.ActionIntoStepAtCandidate
