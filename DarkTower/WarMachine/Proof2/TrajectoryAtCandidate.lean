import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.BeliefAtMachine

/-! # The belief trajectory at the counted, candidate-indexed model -/

namespace DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]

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

end


#print axioms machineTrajectoryAtCandidate
#print axioms machineTrajectoryAtCandidate_eq
#print axioms machineTrajectoryAtCandidate_absentKernel

end DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
