import DarkTower.WarMachine.PolicyHorizon
import DarkTower.WarMachine.Proof2.RolloutAtMachine
import DarkTower.WarMachine.Proof2.TrialAtCandidate

/-!
# Horizon expected free energy at the candidate model

Friston et al. 2017 states `G(π) = Σ_τ G(π,τ)`
(`refs/friston2017.txt:293,483`) and decomposes each future-time term into
expected cost and ambiguity (`refs/friston2017.txt:487-501`).  Its preference
is time-indexed, `U_τ = ln P(o_τ)` (`refs/friston2017.txt:288-290`).  Da Costa
et al. 2020 gives the per-step outcome risk and ambiguity in equations 43--44
(`refs/dacosta2020.txt:1408-1423`).

This module evaluates `PolicyHorizon.horizonEFE` at the counted likelihood,
the candidate-indexed transition, and, in the trajectory binding, the
machine's current posterior belief.  The preference schedule remains an
explicit per-step input.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- Horizon EFE at counted `A`, candidate-indexed `B`, and an explicitly
supplied normalized current belief. -/
def machineHorizonEFEAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (μ : Finset V → ℝ) (h0 : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ) :
    Except (KernelAbsence V) EReal :=
  match machineKernel records classOf kindOf with
  | .error a => .error a
  | .ok k => .ok (machineHorizonEFE (machineModel M k patternsOf)
      μ h0 h1 hT π C)

/-- On the successful arm this is `PolicyHorizon.horizonEFE` at the model
started from `μ`. -/
theorem machineHorizonEFEAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (μ : Finset V → ℝ) (h0 : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ)
    (x : EReal)
    (h : machineHorizonEFEAtCandidate records classOf kindOf M patternsOf
      μ h0 h1 hT π C = .ok x) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      x = PolicyHorizon.horizonEFE
        (withBelief (machineModel M k patternsOf) μ h0 h1) hT π C := by
  unfold machineHorizonEFEAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk, Except.ok.injEq] at h
    exact ⟨k, rfl, h.symm⟩

/-- A refused counted kernel remains the horizon EFE refusal. -/
theorem machineHorizonEFEAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (μ : Finset V → ℝ) (h0 : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineHorizonEFEAtCandidate records classOf kindOf M patternsOf
      μ h0 h1 hT π C = .error a := by
  simp [machineHorizonEFEAtCandidate, h]

/-- A successful candidate trajectory is a normalized distribution. -/
theorem machineTrajectoryAtCandidate_isDistribution
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .ok μ) :
    (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 := by
  obtain ⟨k, _, hμ⟩ := machineTrajectoryAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs t μ h
  exact machineTrajectory_isDistribution (machineModel M k patternsOf)
    inputsAt world obs t μ hμ

/-- Why trajectory-bound horizon EFE has no value. -/
inductive HorizonEFEAtTrajectoryAbsence (V PolicyIndex : Type*) where
  | kernel (cause : KernelAbsence V)
  | trajectory (cause : StepAtCountsAbsence V PolicyIndex)

/-- Horizon EFE at the machine's successful current candidate-model
trajectory belief. -/
def machineHorizonEFEAtTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ) :
    Except (HorizonEFEAtTrajectoryAbsence V PolicyIndex) EReal :=
  match hk : machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t with
    | .error a => .error (.trajectory a)
    | .ok μ =>
      let hd := machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
        patternsOf inputsAt world obs t μ hμ
      .ok (PolicyHorizon.horizonEFE
        (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) hT π C)

/-- On successful kernel and trajectory arms, trajectory-bound horizon EFE
is exactly item one's candidate horizon at that posterior belief. -/
theorem machineHorizonEFEAtTrajectory_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ)
    (k : CountedKernel V) (μ : Finset V → ℝ)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .ok μ) :
    let hd := machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
      patternsOf inputsAt world obs t μ hμ
    machineHorizonEFEAtTrajectory records classOf kindOf M patternsOf
        inputsAt world obs t hT π C =
      (machineHorizonEFEAtCandidate records classOf kindOf M patternsOf
        μ hd.1 hd.2 hT π C).mapError HorizonEFEAtTrajectoryAbsence.kernel := by
  dsimp only
  unfold machineHorizonEFEAtTrajectory machineHorizonEFEAtCandidate
  split
  · rename_i a ha
    rw [hk] at ha
    cases ha
  · rename_i k' hk'
    rw [hk] at hk'
    cases hk'
    split
    · rename_i a ha
      rw [hμ] at ha
      cases ha
    · rename_i μ' hμ'
      rw [hμ] at hμ'
      cases hμ'
      simp only [hk, machineHorizonEFE]
      change (Except.ok _ : Except (HorizonEFEAtTrajectoryAbsence V PolicyIndex) EReal) =
        Except.ok _
      rfl

/-- A refused counted kernel is distinct from a trajectory refusal. -/
theorem machineHorizonEFEAtTrajectory_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineHorizonEFEAtTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t hT π C = .error (.kernel a) := by
  unfold machineHorizonEFEAtTrajectory
  split
  · rename_i a' ha
    rw [h] at ha
    cases ha
    rfl
  · rename_i k hk
    rw [h] at hk
    cases hk

/-- With a successful kernel, a refused trajectory remains the trajectory's
own named refusal. -/
theorem machineHorizonEFEAtTrajectory_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (C : ℕ → Finset V → ℝ)
    (k : CountedKernel V) (a : StepAtCountsAbsence V PolicyIndex)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .error a) :
    machineHorizonEFEAtTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t hT π C = .error (.trajectory a) := by
  unfold machineHorizonEFEAtTrajectory
  split
  · rename_i a' ha
    rw [hk] at ha
    cases ha
  · rename_i k' hk'
    rw [hk] at hk'
    cases hk'
    split
    · rename_i a' ha
      rw [hμ] at ha
      cases ha
      rfl
    · rename_i μ hμ'
      rw [hμ] at hμ'
      cases hμ'

/-- Candidate horizon EFE reads a preference schedule only at steps
`1, ..., T`. -/
theorem machineHorizonEFEAtCandidate_preference_congr
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (μ : Finset V → ℝ) (h0 : ∀ s, 0 ≤ μ s) (h1 : ∑ s, μ s = 1)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (C D : ℕ → Finset V → ℝ)
    (hCD : ∀ n, 1 ≤ n → n ≤ T → C n = D n) :
    machineHorizonEFEAtCandidate records classOf kindOf M patternsOf
        μ h0 h1 hT π C =
      machineHorizonEFEAtCandidate records classOf kindOf M patternsOf
        μ h0 h1 hT π D := by
  unfold machineHorizonEFEAtCandidate machineHorizonEFE
  cases machineKernel records classOf kindOf with
  | error a => rfl
  | ok k =>
    apply congrArg Except.ok
    unfold PolicyHorizon.horizonEFE
    apply Finset.sum_congr rfl
    intro i _
    unfold PolicyHorizon.stepTerm
    rw [hCD (i.val + 1) (by omega) (by omega)]

#print axioms machineHorizonEFEAtCandidate
#print axioms machineHorizonEFEAtCandidate_eq
#print axioms machineHorizonEFEAtCandidate_absentKernel
#print axioms machineTrajectoryAtCandidate_isDistribution
#print axioms HorizonEFEAtTrajectoryAbsence
#print axioms machineHorizonEFEAtTrajectory
#print axioms machineHorizonEFEAtTrajectory_eq
#print axioms machineHorizonEFEAtTrajectory_absentKernel
#print axioms machineHorizonEFEAtTrajectory_refused
#print axioms machineHorizonEFEAtCandidate_preference_congr

end
end DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate
