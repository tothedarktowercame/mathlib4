import DarkTower.WarMachine.Proof2.CostAtCandidate

/-!
# Outcome risk at the preference for the predicted step

Friston et al. 2017 indexes preferences by future time:
`U_τ = ln P(o_τ)` (`refs/friston2017.txt:288-290`).  Its equation 2.5 writes
`G(π) = Σ_τ G(π,τ)` and the risk in each summand as
`D[Q(o_τ|π) || P(o_τ)]` (`refs/friston2017.txt:483-500`).  Da Costa et al.
2020 equation 44 gives the same outcome-risk term as
`(A s^π_τ) · (log (A s^π_τ) - log C)`
(`refs/dacosta2020.txt:1418-1423`).

Accordingly, this module selects `C τ` from a supplied schedule at exactly
the step whose predicted outcome distribution is scored.  It does not
construct a concrete schedule.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.CostAtSchedule

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.OutcomeRiskKL
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtCandidate
open DarkTower.WarMachine.Proof2.MissionPreference
open DarkTower.WarMachine.Proof2.OutcomeRiskAtMachine
open DarkTower.WarMachine.Proof2.CostAtMission
open DarkTower.WarMachine.Proof2.CostAtCandidate

noncomputable section

variable {S O U PolicyIndex : Type*} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [LinearOrder U] [DecidableEq PolicyIndex]

/-- Outcome risk at step `τ`, against the preference distribution selected
for that same step. -/
def machineOutcomeRiskAtSchedule
    (M : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => O)) :
    Except (OutcomeRiskAbsence PolicyIndex) EReal :=
  machineOutcomeRisk M inputsAt world obs t T π plan v τ (C τ.val)

/-- On a successful rollout, scheduled risk is `outcomeRisk` of that
rollout's row against `C τ`. -/
theorem machineOutcomeRiskAtSchedule_equation
    (M : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => O))
    (f : Fin (T + 1) → O → ℝ)
    (hrun : machineRollout M inputsAt world obs t T π plan = .ok f) :
    ∃ μ, ∃ hd : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1,
      machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ C =
        .ok (outcomeRisk (machineOutcomeKernel M μ hd.1 hd.2 plan v τ)
          (C τ.val) π) ∧
      ∀ o, (machineOutcomeKernel M μ hd.1 hd.2 plan v τ).mass π ⟨v, o⟩ = f τ o := by
  obtain ⟨μ, hd, hμ, hT, hπ, hf⟩ :=
    machineRollout_eq_predictedOutcome M inputsAt world obs t T π plan f hrun
  refine ⟨μ, hd, ?_, fun o => ?_⟩
  · unfold machineOutcomeRiskAtSchedule machineOutcomeRisk
    split
    · rename_i a ha
      rw [hμ] at ha
      cases ha
    · rename_i μ' hμ'
      rw [hμ] at hμ'
      cases hμ'
      rw [if_neg hT, if_pos hπ]
  · simp [machineOutcomeKernel, machineOutcomeMass]
    exact (hf τ o).symm

/-- The mission-read cost is exactly the constant-schedule case, with its
existing reading/risk absence tagging. -/
theorem machineOutcomeRiskAtSchedule_constant
    (M : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (r : Reading (fun _ : Vertex => O))
    (C : PreferenceDistribution (fun _ : Vertex => O))
    (hC : missionPreference r = .ok C) :
    machineOutcomeRiskAtReading M inputsAt world obs t T π plan v τ r =
      (machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ
        (fun _ => C)).mapError CostAtMissionAbsence.risk := by
  simp [machineOutcomeRiskAtReading, machineOutcomeRiskAtSchedule, hC]

/-- Selecting different schedule entries is observable whenever those two
selected outcome-risk computations differ. -/
theorem machineOutcomeRiskAtSchedule_step_matters
    (M : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ₁ τ₂ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => O))
    (h : machineOutcomeRisk M inputsAt world obs t T π plan v τ₁ (C τ₁.val) ≠
      machineOutcomeRisk M inputsAt world obs t T π plan v τ₂ (C τ₂.val)) :
    machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ₁ C ≠
      machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ₂ C := h

section Candidate

variable {κ ι V : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- Scheduled outcome risk at the counted, candidate-indexed model.  Kernel
refusal and rollout-risk refusal retain the same names as candidate cost. -/
def machineOutcomeRiskAtCandidateSchedule
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => Finset V)) :
    Except (CostAtCandidateAbsence V PolicyIndex) EReal :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    (machineOutcomeRiskAtSchedule (machineModel M k patternsOf)
      inputsAt world obs t T π plan v τ C).mapError
        (fun a => .cost (.risk a))

/-- On the successful arm, candidate-scheduled risk used one successfully
counted kernel and the schedule at the requested step. -/
theorem machineOutcomeRiskAtCandidateSchedule_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => Finset V)) (risk : EReal)
    (h : machineOutcomeRiskAtCandidateSchedule records classOf kindOf M patternsOf
      inputsAt world obs t T π plan v τ C = .ok risk) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineOutcomeRiskAtSchedule (machineModel M k patternsOf)
        inputsAt world obs t T π plan v τ C = .ok risk := by
  unfold machineOutcomeRiskAtCandidateSchedule at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hc : machineOutcomeRiskAtSchedule (machineModel M k patternsOf)
        inputsAt world obs t T π plan v τ C with
    | error a => simp only [hc, Except.mapError] at h; cases h
    | ok x =>
      simp only [hc] at h
      change (Except.ok x : Except (CostAtCandidateAbsence V PolicyIndex) EReal) =
        Except.ok risk at h
      injection h with hxr
      subst risk
      exact ⟨k, rfl, hc⟩

/-- A refused counted kernel remains the named kernel absence. -/
theorem machineOutcomeRiskAtCandidateSchedule_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => Finset V))
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineOutcomeRiskAtCandidateSchedule records classOf kindOf M patternsOf
      inputsAt world obs t T π plan v τ C = .error (.kernel a) := by
  simp [machineOutcomeRiskAtCandidateSchedule, h]

/-- On a successful candidate rollout, scheduled candidate cost is
`outcomeRisk` against `C τ`, and its kernel row is the returned rollout row. -/
theorem machineOutcomeRiskAtCandidateSchedule_equation
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (C : ℕ → PreferenceDistribution (fun _ : Vertex => Finset V))
    (f : Fin (T + 1) → Finset V → ℝ)
    (hrun : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, ∃ hd : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1,
      machineKernel records classOf kindOf = .ok k ∧
      machineOutcomeRiskAtCandidateSchedule records classOf kindOf M patternsOf
        inputsAt world obs t T π plan v τ C =
          .ok (outcomeRisk
            (machineOutcomeKernel (machineModel M k patternsOf) μ
              hd.1 hd.2 plan v τ) (C τ.val) π) ∧
      ∀ o, (machineOutcomeKernel (machineModel M k patternsOf) μ
        hd.1 hd.2 plan v τ).mass π ⟨v, o⟩ = f τ o := by
  obtain ⟨k, hk, hr⟩ := machineRolloutAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs t T π plan f hrun
  obtain ⟨μ, hd, hμ, hT, hπ, hf⟩ := machineRollout_eq_predictedOutcome
    (machineModel M k patternsOf) inputsAt world obs t T π plan f hr
  refine ⟨k, μ, hd, hk, ?_, fun o => ?_⟩
  · simp only [machineOutcomeRiskAtCandidateSchedule, hk,
      machineOutcomeRiskAtSchedule]
    unfold machineOutcomeRisk
    split
    · rename_i a ha
      rw [hμ] at ha
      cases ha
    · rename_i μ' hμ'
      rw [hμ] at hμ'
      cases hμ'
      rw [if_neg hT, if_pos hπ]
      rfl
  · simp [machineOutcomeKernel, machineOutcomeMass]
    exact (hf τ o).symm

/-- Candidate mission cost is the constant-schedule candidate cost whenever
the mission reading supplies that constant preference. -/
theorem machineOutcomeRiskAtCandidateSchedule_constant
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (r : Reading (fun _ : Vertex => Finset V))
    (C : PreferenceDistribution (fun _ : Vertex => Finset V))
    (hC : missionPreference r = .ok C) :
    machineOutcomeRiskAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan v τ r =
    machineOutcomeRiskAtCandidateSchedule records classOf kindOf M patternsOf
      inputsAt world obs t T π plan v τ (fun _ => C) := by
  unfold machineOutcomeRiskAtCandidate machineOutcomeRiskAtCandidateSchedule
  cases hk : machineKernel records classOf kindOf with
  | error a => rfl
  | ok k =>
    simp only [machineOutcomeRiskAtReading, hC, machineOutcomeRiskAtSchedule]
    cases machineOutcomeRisk (machineModel M k patternsOf)
        inputsAt world obs t T π plan v τ C <;> rfl

end Candidate

#print axioms machineOutcomeRiskAtSchedule
#print axioms machineOutcomeRiskAtSchedule_equation
#print axioms machineOutcomeRiskAtSchedule_constant
#print axioms machineOutcomeRiskAtSchedule_step_matters
#print axioms machineOutcomeRiskAtCandidateSchedule
#print axioms machineOutcomeRiskAtCandidateSchedule_eq
#print axioms machineOutcomeRiskAtCandidateSchedule_absentKernel
#print axioms machineOutcomeRiskAtCandidateSchedule_equation
#print axioms machineOutcomeRiskAtCandidateSchedule_constant

end
end DarkTower.WarMachine.Proof2.CostAtSchedule
