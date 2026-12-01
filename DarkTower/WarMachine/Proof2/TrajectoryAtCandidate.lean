import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.BeliefAtMachine
import DarkTower.WarMachine.Proof2.BeliefStepAtCandidate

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
open DarkTower.WarMachine.Proof2.BeliefStepAtCandidate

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

/-- One successful successor of the candidate-model trajectory is exactly one
candidate-model belief step from the preceding candidate-model belief. -/
theorem machineTrajectoryAtCandidate_succ_ok
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs (n + 1) = .ok μ) :
    ∃ μn, machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs n = .ok μn ∧
      machineStepAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs n μn = .ok μ := by
  obtain ⟨k, hk, ht⟩ := machineTrajectoryAtCandidate_eq records classOf kindOf
    M patternsOf inputsAt world obs (n + 1) μ h
  obtain ⟨μn, hn, hs⟩ := machineTrajectory_succ_ok
    (machineModel M k patternsOf) inputsAt world obs n μ ht
  refine ⟨μn, ?_, ?_⟩
  · simp [machineTrajectoryAtCandidate, hk, hn]
  · simp [machineStepAtCandidate, hk, hs]

/-- A successful successor trajectory used the candidate observation law at
its preceding belief, and the realised observation had positive probability. -/
theorem machineTrajectoryAtCandidate_succ_observation
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs (n + 1) = .ok μ) :
    ∃ μn k u law,
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs n = .ok μn ∧
      machineKernel records classOf kindOf = .ok k ∧
      ObservationLawAtCandidate.machineObservationLawAtCandidate records classOf kindOf
        M patternsOf (inputsAt n μn) (world n) = .ok (u, law) ∧
      law (obs (n + 1)) ≠ 0 := by
  obtain ⟨μn, hn, hs⟩ := machineTrajectoryAtCandidate_succ_ok records classOf kindOf
    M patternsOf inputsAt world obs n μ h
  obtain ⟨k, u, law, hk, hlaw, hpos, _⟩ := machineStepAtCandidate_ok records classOf
    kindOf M patternsOf inputsAt world obs n μn μ hs
  exact ⟨μn, k, u, law, hn, hk, hlaw, hpos⟩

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

/-- A successful candidate trajectory belief is a distribution
(nonnegative, summing to one). -/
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
  obtain ⟨k, _, htraj⟩ := machineTrajectoryAtCandidate_eq records classOf kindOf
    M patternsOf inputsAt world obs t μ h
  exact machineTrajectory_isDistribution (machineModel M k patternsOf)
    inputsAt world obs t μ htraj

end


#print axioms machineTrajectoryAtCandidate
#print axioms machineTrajectoryAtCandidate_eq
#print axioms machineTrajectoryAtCandidate_succ_ok
#print axioms machineTrajectoryAtCandidate_succ_observation
#print axioms machineTrajectoryAtCandidate_absentKernel
#print axioms machineTrajectoryAtCandidate_isDistribution

end DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
