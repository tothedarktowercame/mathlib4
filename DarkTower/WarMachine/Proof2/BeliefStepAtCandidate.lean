import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.BeliefStepAtMachine

/-! # One belief step at the counted, candidate-indexed model -/

namespace DarkTower.WarMachine.Proof2.BeliefStepAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]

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

end


#print axioms machineStepAtCandidate
#print axioms machineStepAtCandidate_eq
#print axioms machineStepAtCandidate_absentKernel

end DarkTower.WarMachine.Proof2.BeliefStepAtCandidate
