import DarkTower.WarMachine.Proof2.RolloutAtCandidate
import DarkTower.WarMachine.Proof2.StartingBeliefAtMachine

/-!
# Hidden-state rollout at the candidate-indexed machine model

Da Costa et al. describe a POMDP in which the agent has beliefs about the
initial state, “specified as D”, and transitions “defined as matrix B”
(`refs/dacosta2020.txt:250-259`).  Equation (7) couples the first state belief
to `D` and later state beliefs through `B` (`refs/dacosta2020.txt:575-589`);
equations (42)--(44) then use the policy-conditioned state belief and its
outcome image under `A` (`refs/dacosta2020.txt:1403-1423`).

This module makes the stack's horizon-relative replanning step explicit: the
rollout starts at the current filtered posterior
`machineTrajectoryAtCandidate ... t`, installed as time zero by `withBelief`.
That current-posterior replanning step is the stack's reduction, not a sentence
of the paper.  Success then rolls that belief forward with the selected
candidate's transition.  The transition indices are previous state first and
next state second, exactly as in `PolicyRollout.rolloutState`.
-/

namespace DarkTower.WarMachine.Proof2.StateRolloutAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.RolloutAtCounts
open DarkTower.WarMachine.Proof2.RolloutAtCandidate
open DarkTower.WarMachine.Proof2.StartingBeliefAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- The hidden-state belief rollout from the machine's current filtered
belief, at counted `A` and candidate-indexed `B`. -/
def machineStateRolloutAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) :
    Except (RolloutAtCountsAbsence V PolicyIndex)
      (Fin (T + 1) → Finset V → ℝ) :=
  match hk : machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match hμ : machineTrajectory (machineModel M k patternsOf)
        inputsAt world obs t with
    | .error a => .error (.rollout (.belief a))
    | .ok μ =>
      if T = 0 then .error (.rollout .zeroDepth)
      else if π ∈ (inputsAt t μ).policies then
        .ok fun τ => rolloutState
          (withBelief (machineModel M k patternsOf) μ
            (machineTrajectory_isDistribution (machineModel M k patternsOf)
              inputsAt world obs t μ hμ).1
            (machineTrajectory_isDistribution (machineModel M k patternsOf)
              inputsAt world obs t μ hμ).2)
          (plan π) τ
      else .error (.rollout .notInPolicySet)

/-- Successful state rollout, exposing the counted kernel, current trajectory
belief, and the exact `rolloutState` family returned. -/
theorem machineStateRolloutAtCandidate_fromTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, ∃ hd : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1,
      machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ ∧
      ∀ τ s, f τ s = rolloutState
        (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) (plan π) τ s := by
  unfold machineStateRolloutAtCandidate at h
  split at h
  · simp at h
  · rename_i k hk
    split at h
    · simp at h
    · rename_i μ hμ
      by_cases hT : T = 0
      · rw [if_pos hT] at h; cases h
      · by_cases hπ : π ∈ (inputsAt t μ).policies
        · rw [if_neg hT, if_pos hπ] at h
          have hf := Except.ok.inj h
          subst hf
          let hd := machineTrajectory_isDistribution (machineModel M k patternsOf)
            inputsAt world obs t μ hμ
          exact ⟨k, μ, hd, hk, by simp [machineTrajectoryAtCandidate, hk, hμ],
            fun τ s => rfl⟩
        · rw [if_neg hT, if_neg hπ] at h; cases h

/-- On success, time zero is the current filtered belief and each successor
uses the candidate transition, with previous-state/next-state index order. -/
theorem machineStateRolloutAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (f : Fin (T + 1) → Finset V → ℝ)
    (h : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ ∧
      (∀ s, f 0 s = μ s) ∧
      ∀ (τ : Fin T) s', f τ.succ s' =
        ∑ s, machineCoApplyKernel (patternsOf (plan π τ)) s s' * f τ.castSucc s := by
  obtain ⟨k, μ, hd, hk, hμ, hf⟩ :=
    machineStateRolloutAtCandidate_fromTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t T π plan f h
  refine ⟨k, μ, hk, hμ, ?_, ?_⟩
  · intro s
    rw [hf]
    rfl
  · intro τ s'
    rw [hf τ.succ s']
    change (∑ s, machineCoApplyKernel (patternsOf (plan π τ)) s s' *
      rolloutState _ (plan π) τ s) = _
    apply Finset.sum_congr rfl
    intro s _
    rw [hf τ.castSucc s]
    rfl

/-- A refused counted kernel gives no hidden-state rollout. -/
theorem machineStateRolloutAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .error (.kernel a) := by
  unfold machineStateRolloutAtCandidate
  rw [h]

/-- A refused current trajectory gives no hidden-state rollout and preserves
the trajectory refusal. -/
theorem machineStateRolloutAtCandidate_absentTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (k : CountedKernel V)
    (a : StepAbsence PolicyIndex)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hμ : machineTrajectory (machineModel M k patternsOf)
      inputsAt world obs t = .error a) :
    machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .error (.rollout (.belief a)) := by
  unfold machineStateRolloutAtCandidate
  rw [hk]
  simp only
  split
  · rename_i a' ha
    rw [hμ] at ha
    cases ha
    rfl
  · rename_i μ ha
    rw [hμ] at ha
    cases ha

/-- The existing outcome rollout is `A` applied to this hidden-state rollout
at the same horizon row. -/
theorem machineRolloutAtCandidate_fromStateRollout
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U)
    (states outcomes : Fin (T + 1) → Finset V → ℝ)
    (hs : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok states)
    (ho : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok outcomes) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      ∀ τ o, outcomes τ o = ∑ s, tokenLikelihood k.rates s o * states τ s := by
  obtain ⟨k, μ, hd, hk, hμ, hstates⟩ :=
    machineStateRolloutAtCandidate_fromTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t T π plan states hs
  obtain ⟨k', μ', hd', hk', hμ', houtcomes⟩ :=
    machineRolloutAtCandidate_fromTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t T π plan outcomes ho
  rw [hk] at hk'
  cases hk'
  rw [hμ] at hμ'
  cases hμ'
  refine ⟨k, hk, fun τ o => ?_⟩
  rw [houtcomes]
  unfold predictedOutcome
  apply Finset.sum_congr rfl
  intro s _
  change tokenLikelihood k.rates s o * rolloutState _ (plan π) τ s = _
  rw [hstates]

end

#print axioms machineStateRolloutAtCandidate
#print axioms machineStateRolloutAtCandidate_fromTrajectory
#print axioms machineStateRolloutAtCandidate_eq
#print axioms machineStateRolloutAtCandidate_absentKernel
#print axioms machineStateRolloutAtCandidate_absentTrajectory
#print axioms machineRolloutAtCandidate_fromStateRollout

end DarkTower.WarMachine.Proof2.StateRolloutAtCandidate
