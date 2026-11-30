import DarkTower.WarMachine.Proof2.TransitionAtCandidate
import DarkTower.WarMachine.Proof2.BeliefAtMachine
import DarkTower.WarMachine.Proof2.ObservationAtMachine
import DarkTower.WarMachine.Proof2.BeliefStepAtMachine
import DarkTower.WarMachine.Proof2.StatePredictionErrorAtMachine

/-!
# The machine's counted, candidate-indexed forward model

This module supplies both formerly free parts of the forward model at token
grain: `A` is the likelihood measured from the adjudication counts, and `B u`
is the co-application kernel of the chosen candidate's patterns.  The only
component retained from the input model is its initial belief `q₀` (and its
normalisation facts).

Each receiving declaration refuses when the counted kernel is absent.  No
default likelihood or transition is substituted.
-/

namespace DarkTower.WarMachine.Proof2.MachineModelAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ObservationProcess
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.StatePredictionErrorAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The machine's forward model: counted `A`, candidate-indexed `B`, and only
`q₀` retained from `M`. -/
def machineModel (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) :
    ForwardModel (Finset V) (Finset V) U :=
  withCandidateTransition (withKernel M k) patternsOf

theorem machineModel_A (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) :
    (machineModel M k patternsOf).A = tokenLikelihood k.rates := rfl

theorem machineModel_B (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) (u : U) :
    (machineModel M k patternsOf).B u = machineCoApplyKernel (patternsOf u) := rfl

section Receivers

variable [LinearOrder U]

/-- The closed-loop trajectory at counted `A` and candidate-indexed `B`. -/
def machineTrajectoryAtCandidate (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) :
    Except (StepAtCountsAbsence V PolicyIndex) (Finset V → ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineTrajectory (machineModel M k patternsOf) inputsAt world obs n with
    | .error a => .error (.step a)
    | .ok μ => .ok μ

theorem machineTrajectoryAtCandidate_eq (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs n = .ok μ) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineTrajectory (machineModel M k patternsOf) inputsAt world obs n = .ok μ := by
  unfold machineTrajectoryAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases ht : machineTrajectory (machineModel M k patternsOf) inputsAt world obs n with
    | error a => simp only [ht] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [ht] using h⟩

theorem machineTrajectoryAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt world obs n =
      .error (.kernel a) := by
  simp [machineTrajectoryAtCandidate, h]

/-- The observation law at counted `A` and candidate-indexed `B`. -/
def machineObservationLawAtCandidate (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs PolicyIndex U) (world : Finset V) :
    Except (ObservationAtCountsAbsence V PolicyIndex) (U × (Finset V → ℝ)) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineObservationLaw (machineModel M k patternsOf) I world with
    | .error a => .error (.law a)
    | .ok law => .ok law

theorem machineObservationLawAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs PolicyIndex U) (world : Finset V) (u : U) (law : Finset V → ℝ)
    (h : machineObservationLawAtCandidate records classOf kindOf M patternsOf I world =
      .ok (u, law)) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineObservationLaw (machineModel M k patternsOf) I world = .ok (u, law) := by
  unfold machineObservationLawAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hl : machineObservationLaw (machineModel M k patternsOf) I world with
    | error a => simp only [hl] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [hl] using h⟩

theorem machineObservationLawAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs PolicyIndex U) (world : Finset V) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineObservationLawAtCandidate records classOf kindOf M patternsOf I world =
      .error (.kernel a) := by
  simp [machineObservationLawAtCandidate, h]

/-- The observation-law binding visibly contains both installed kernels. -/
theorem machineObservationLaw_machineModel_ok
    (M : ForwardModel (Finset V) (Finset V) U) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V)
    (I : PolicyInputs PolicyIndex U) (world : Finset V) (u : U)
    (h : actionAt I = .ok u) :
    machineObservationLaw (machineModel M k patternsOf) I world =
      .ok (u, fun o => ∑ s', machineCoApplyKernel (patternsOf u) world s' *
        tokenLikelihood k.rates s' o) := by
  rw [machineObservationLaw_ok _ _ _ _ h]
  rfl

/-- One belief update at counted `A` and candidate-indexed `B`. -/
def machineStepAtCandidate (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ) :
    Except (StepAtCountsAbsence V PolicyIndex) (Finset V → ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineStep (machineModel M k patternsOf) inputsAt world obs t μ with
    | .error a => .error (.step a)
    | .ok μ' => .ok μ'

theorem machineStepAtCandidate_eq (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ μ' : Finset V → ℝ)
    (h : machineStepAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t μ = .ok μ') :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineStep (machineModel M k patternsOf) inputsAt world obs t μ = .ok μ' := by
  unfold machineStepAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hs : machineStep (machineModel M k patternsOf) inputsAt world obs t μ with
    | error a => simp only [hs] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [hs] using h⟩

theorem machineStepAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineStepAtCandidate records classOf kindOf M patternsOf inputsAt world obs t μ =
      .error (.kernel a) := by
  simp [machineStepAtCandidate, h]

/-- Why the state prediction error is absent at the bound model.  The existing
error absence has no kernel arm, so this sum adds exactly that missing cause. -/
inductive ErrorAtCandidateAbsence (V PolicyIndex : Type*) where
  | kernel (a : KernelAbsence V)
  | error (a : ErrorAbsence PolicyIndex)

variable [DecidableEq PolicyIndex]

/-- State prediction error at counted `A` and candidate-indexed `B`. -/
def machineStatePredictionErrorAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (τ : ℕ) :
    Except (ErrorAtCandidateAbsence V PolicyIndex) (Finset V → ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineStatePredictionError (machineModel M k patternsOf)
        inputsAt world obs t T π plan τ with
    | .error a => .error (.error a)
    | .ok ε => .ok ε

theorem machineStatePredictionErrorAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (τ : ℕ) (ε : Finset V → ℝ)
    (h : machineStatePredictionErrorAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan τ = .ok ε) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineStatePredictionError (machineModel M k patternsOf)
        inputsAt world obs t T π plan τ = .ok ε := by
  unfold machineStatePredictionErrorAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases he : machineStatePredictionError (machineModel M k patternsOf)
        inputsAt world obs t T π plan τ with
    | error a => simp only [he] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [he] using h⟩

theorem machineStatePredictionErrorAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (τ : ℕ) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineStatePredictionErrorAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan τ = .error (.kernel a) := by
  simp [machineStatePredictionErrorAtCandidate, h]

end Receivers

end

#print axioms machineModel
#print axioms machineModel_A
#print axioms machineModel_B
#print axioms machineTrajectoryAtCandidate
#print axioms machineTrajectoryAtCandidate_eq
#print axioms machineTrajectoryAtCandidate_absentKernel
#print axioms machineObservationLawAtCandidate
#print axioms machineObservationLawAtCandidate_eq
#print axioms machineObservationLawAtCandidate_absentKernel
#print axioms machineObservationLaw_machineModel_ok
#print axioms machineStepAtCandidate
#print axioms machineStepAtCandidate_eq
#print axioms machineStepAtCandidate_absentKernel
#print axioms ErrorAtCandidateAbsence
#print axioms machineStatePredictionErrorAtCandidate
#print axioms machineStatePredictionErrorAtCandidate_eq
#print axioms machineStatePredictionErrorAtCandidate_absentKernel

end DarkTower.WarMachine.Proof2.MachineModelAtCandidate
