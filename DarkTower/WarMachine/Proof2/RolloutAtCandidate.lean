import DarkTower.WarMachine.Proof2.RolloutAtCounts
import DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

/-!
# The rollout at the candidate-indexed machine model

The predicted-outcome rollout follows Da Costa et al. 2020, equations
(42)--(44), through `PolicyRollout`: hidden-state beliefs are advanced by the
action-indexed transition `B`, then mapped to outcomes by `A`.  Here `A` is
the counted token likelihood and `B u` is the co-application kernel of the
patterns belonging to candidate `u`.

The rollout begins at `machineTrajectoryAtCandidate`, so its current belief
and its later prediction use the same counted, candidate-indexed model.
-/

namespace DarkTower.WarMachine.Proof2.RolloutAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.RolloutAtCounts

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- The machine rollout at counted `A` and candidate-indexed `B`.  Kernel
refusal is preserved as the counted rollout's existing absence type. -/
def machineRolloutAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) :
    Except (RolloutAtCountsAbsence V PolicyIndex)
      (Fin (T + 1) → Finset V → ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineRollout (machineModel M k patternsOf)
        inputsAt world obs t T π plan with
    | .error a => .error (.rollout a)
    | .ok f => .ok f

/-- On the successful arm this is exactly `machineRollout` at the counted,
candidate-indexed model. -/
theorem machineRolloutAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineRollout (machineModel M k patternsOf)
        inputsAt world obs t T π plan = .ok f := by
  unfold machineRolloutAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hr : machineRollout (machineModel M k patternsOf)
        inputsAt world obs t T π plan with
    | error a => simp only [hr] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [hr] using h⟩

/-- A successful rollout starts at the candidate-model trajectory, rather
than at a separately supplied belief. -/
theorem machineRolloutAtCandidate_startsAtTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ := by
  obtain ⟨k, hk, hr⟩ := machineRolloutAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs t T π plan f h
  obtain ⟨μ, -, hμ, -, -, -⟩ := machineRollout_eq_predictedOutcome
    (machineModel M k patternsOf) inputsAt world obs t T π plan f hr
  refine ⟨k, μ, hk, ?_⟩
  simp [machineTrajectoryAtCandidate, hk, hμ]

/-- Every successful candidate-model rollout is a distribution at every
step, inherited from `machineRollout_isDistribution`. -/
theorem machineRolloutAtCandidate_isDistribution
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) (τ : Fin (T + 1)) :
    (∀ o, 0 ≤ f τ o) ∧ ∑ o, f τ o = 1 := by
  obtain ⟨k, _, hr⟩ := machineRolloutAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs t T π plan f h
  exact machineRollout_isDistribution (machineModel M k patternsOf)
    inputsAt world obs t T π plan f hr τ

/-- A refused counted kernel gives no candidate-model rollout. -/
theorem machineRolloutAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .error (.kernel a) := by
  simp [machineRolloutAtCandidate, h]

/-- **The rollout is the predicted outcome from the candidate-model trajectory.**
`machineRolloutAtCandidate_startsAtTrajectory` says only that a trajectory exists;
this keeps the rest: every entry of a successful rollout is `predictedOutcome` of
the machine's model started at that same trajectory belief `μ`
(review of 837280d23a). -/
theorem machineRolloutAtCandidate_fromTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, ∃ hd : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1,
      machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ ∧
      ∀ τ o, f τ o = predictedOutcome
        (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) (plan π) τ o := by
  obtain ⟨k, hk, hr⟩ := machineRolloutAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs t T π plan f h
  obtain ⟨μ, hd, hμ, -, -, hf⟩ := machineRollout_eq_predictedOutcome
    (machineModel M k patternsOf) inputsAt world obs t T π plan f hr
  exact ⟨k, μ, hd, hk, by simp [machineTrajectoryAtCandidate, hk, hμ], hf⟩

#print axioms machineRolloutAtCandidate_fromTrajectory
#print axioms machineRolloutAtCandidate
#print axioms machineRolloutAtCandidate_eq
#print axioms machineRolloutAtCandidate_startsAtTrajectory
#print axioms machineRolloutAtCandidate_isDistribution
#print axioms machineRolloutAtCandidate_absentKernel

end
end DarkTower.WarMachine.Proof2.RolloutAtCandidate
