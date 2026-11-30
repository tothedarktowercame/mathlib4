import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.StatePredictionErrorAtMachine

/-! # State prediction error at the counted, candidate-indexed model -/

namespace DarkTower.WarMachine.Proof2.StatePredictionErrorAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.StatePredictionErrorAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]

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

end


#print axioms ErrorAtCandidateAbsence
#print axioms machineStatePredictionErrorAtCandidate
#print axioms machineStatePredictionErrorAtCandidate_eq
#print axioms machineStatePredictionErrorAtCandidate_absentKernel

end DarkTower.WarMachine.Proof2.StatePredictionErrorAtCandidate
