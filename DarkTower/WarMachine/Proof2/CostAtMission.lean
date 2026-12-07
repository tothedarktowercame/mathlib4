import DarkTower.WarMachine.Proof2.OutcomeRiskAtMachine
import DarkTower.WarMachine.Proof2.MissionPreference
import DarkTower.WarMachine.Proof2.TargetUniverse

/-!
**RETIRED 2026-12-07 — about code no click runs.** Mission-reading preference
extraction is retired; live scoring reads the preference registry/class model.
No statement replaces it. Kept because other modules use it.

# Cost at the mission (R19 → R5)

This module closes the receiving side of the R19 → R5 join.  The
`:mission-preference` source supplies the free preference `C` of
`OutcomeRiskAtMachine.machineOutcomeRisk`: it is the distribution returned by
`MissionPreference.missionPreference`, or that reading's typed absence.  The
`:target-universe` source supplies the free finite set `U(t)` of
`TargetGrainG.localDelta`: it is already bound, without a default, by
`TargetUniverse.localDeltaAt`, which is re-exposed here at the cost part.

For the literature record, the existing registry row cited by
`MissionPreference.lean` gives `:ref :parr2022` for `C`, explaining that it is
Da Costa/Parr's preference over outcomes while the reading of its content is
the stack's own construction.  The existing `:target-universe` row gives
`:ref :dacosta2020` for `U(t)`; selecting the recorded universe and typing its
absence is the stack's own construction.  No further citation is asserted.
-/

namespace DarkTower.WarMachine.Proof2.CostAtMission

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.OutcomeRiskKL
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.MissionPreference
open DarkTower.WarMachine.Proof2.OutcomeRiskAtMachine
open DarkTower.WarMachine.Proof2.TargetUniverse
open DarkTower.WarMachine.Proof2.TargetGrainG

noncomputable section

variable {S O U PolicyIndex : Type*} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O]

/-- Why mission-bound risk has no value.  Reading refusal and rollout refusal
remain distinct constructors, each carrying the source module's absence. -/
inductive CostAtMissionAbsence (PolicyIndex : Type*) where
  | reading (a : ReadAbsence)
  | risk (a : OutcomeRiskAbsence PolicyIndex)

/-- The machine's outcome risk with its free `C` supplied by the mission
reading.  Neither source absence is replaced by a preference or a risk. -/
def machineOutcomeRiskAtReading [LinearOrder U] [DecidableEq PolicyIndex]
    (M : ForwardModel S O U) (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (r : Reading (fun _ : Vertex => O)) :
    Except (CostAtMissionAbsence PolicyIndex) EReal :=
  match missionPreference r with
  | .error a => .error (.reading a)
  | .ok C =>
      (machineOutcomeRisk M inputsAt world obs t T π plan v τ C).mapError
        CostAtMissionAbsence.risk

/-- On the reading's ok arm the new term is exactly `machineOutcomeRisk` at
the preference supplied by that reading, with only the risk absence tagged. -/
theorem machineOutcomeRiskAtReading_eq [LinearOrder U] [DecidableEq PolicyIndex]
    (M : ForwardModel S O U) (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (r : Reading (fun _ : Vertex => O))
    (C : PreferenceDistribution (fun _ : Vertex => O))
    (hC : missionPreference r = .ok C) :
    machineOutcomeRiskAtReading M inputsAt world obs t T π plan v τ r =
      (machineOutcomeRisk M inputsAt world obs t T π plan v τ C).mapError
        CostAtMissionAbsence.risk := by
  simp [machineOutcomeRiskAtReading, hC]

/-- An unstated weighting remains the reading's refusal.  In particular this
arm never calls `machineOutcomeRisk` with a default preference. -/
theorem machineOutcomeRiskAtReading_unstatedWeighting
    [LinearOrder U] [DecidableEq PolicyIndex]
    (M : ForwardModel S O U) (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (r : Reading (fun _ : Vertex => O)) (h : r.weighting = none) :
    machineOutcomeRiskAtReading M inputsAt world obs t T π plan v τ r =
      .error (.reading .unstatedWeighting) := by
  simp [machineOutcomeRiskAtReading, missionPreference, h]

/-! ## A bad case: changing the reading changes the risk -/

/-- A second stated preference on the existing bad-model fixture: all mass is
on `true` at the nouns vertex, rather than `badPrefNouns`'s mass on `false`. -/
def badPrefTrue : PreferenceDistribution (fun _ : Vertex => Bool) where
  support := fun _ => [⟨Vertex.nouns, true⟩]
  mass := fun _ o => match o with
    | ⟨.nouns, true⟩ => 1
    | _ => 0
  nonnegative := by
    intro _ o; rcases o with ⟨v, b⟩; cases v <;> cases b <;> norm_num
  support_nodup := by intro; simp
  mass_eq_zero_of_not_mem := by
    intro _ o h
    rcases o with ⟨v, b⟩; cases v <;> cases b <;> simp_all
  normalised := by intro; norm_num

/-- Turn a concrete preference into a stated mission weighting. -/
def statedFromPreference (C : PreferenceDistribution (fun _ : Vertex => Bool)) :
    StatedWeighting (fun _ : Vertex => Bool) where
  support := C.support ()
  mass := C.mass ()
  nonneg := C.nonnegative ()
  normalised := C.normalised ()
  nodup := C.support_nodup ()
  zero_off := C.mass_eq_zero_of_not_mem ()

def badReadingFalse : Reading (fun _ : Vertex => Bool) :=
  ⟨[], some (statedFromPreference badPrefNouns)⟩

def badReadingTrue : Reading (fun _ : Vertex => Bool) :=
  ⟨[], some (statedFromPreference badPrefTrue)⟩

theorem badReadingFalse_preference :
    missionPreference badReadingFalse = .ok badPrefNouns := by
  rfl

theorem badReadingTrue_preference :
    missionPreference badReadingTrue = .ok badPrefTrue := by
  rfl

/-- Against the same `badModel` rollout from `q₀`, the reading that prefers
`true` assigns zero preference to the positively predicted `false` outcome, so
its risk is top; the reading that prefers `false` has non-top risk. -/
theorem machineOutcomeRiskAtReading_changes_with_the_reading
    (inputsAt : ℕ → (Bool → ℝ) → PolicyInputs Unit Bool)
    (world obs : ℕ → Bool)
    (hπ : () ∈ (inputsAt 0 badModel.q₀).policies) :
    machineOutcomeRiskAtReading badModel inputsAt world obs 0 1 ()
        (fun _ _ => true) Vertex.nouns 1 badReadingFalse ≠
      machineOutcomeRiskAtReading badModel inputsAt world obs 0 1 ()
        (fun _ _ => true) Vertex.nouns 1 badReadingTrue := by
  have hfalse : outcomeRisk badKernelQ0 badPrefNouns () ≠ ⊤ :=
    machineOutcomeRisk_changes_with_the_source.2
  have htrue : outcomeRisk badKernelQ0 badPrefTrue () = ⊤ := by
    rw [OutcomeRiskKL.outcomeRisk_eq_top_iff]
    refine ⟨⟨Vertex.nouns, false⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_, rfl⟩
    show (0 : ℝ) < predictedOutcome
      (RolloutAtMachine.withBelief badModel badModel.q₀ badModel.q₀_nonneg badModel.q₀_sum)
      (fun _ => true) 1 false
    rw [badModel_q0_predict_false]
    norm_num
  have hreadFalse :
      machineOutcomeRiskAtReading badModel inputsAt world obs 0 1 ()
          (fun _ _ => true) Vertex.nouns 1 badReadingFalse =
        .ok (outcomeRisk badKernelQ0 badPrefNouns ()) := by
    simp [machineOutcomeRiskAtReading, badReadingFalse_preference,
      machineOutcomeRisk, BeliefAtMachine.machineTrajectory, hπ, badKernelQ0]
    rfl
  have hreadTrue :
      machineOutcomeRiskAtReading badModel inputsAt world obs 0 1 ()
          (fun _ _ => true) Vertex.nouns 1 badReadingTrue =
        .ok (outcomeRisk badKernelQ0 badPrefTrue ()) := by
    simp [machineOutcomeRiskAtReading, badReadingTrue_preference,
      machineOutcomeRisk, BeliefAtMachine.machineTrajectory, hπ, badKernelQ0]
    rfl
  intro heq
  rw [hreadFalse, hreadTrue] at heq
  injection heq with heq'
  exact hfalse (heq'.trans htrue)

/-! ## The target universe at the receiving part -/

/-- The machine cost's target-local delta.  This is the sending part's
`localDeltaAt`, re-stated here rather than reconstructed. -/
def machineLocalDelta {V : Type*} [Fintype V] [DecidableEq V]
    (t : Target V) (q₁ q₂ : Finset V → ℝ) (cIn cOut : V → ℝ) :
    Except UniverseAbsence ℝ :=
  localDeltaAt t q₁ q₂ cIn cOut

theorem machineLocalDelta_eq_localDeltaAt {V : Type*} [Fintype V] [DecidableEq V]
    (t : Target V) (q₁ q₂ : Finset V → ℝ) (cIn cOut : V → ℝ) :
    machineLocalDelta t q₁ q₂ cIn cOut = localDeltaAt t q₁ q₂ cIn cOut := rfl

/-- A recorded universe supplies exactly the `U` passed to `localDelta`. -/
theorem machineLocalDelta_ok {V : Type*} [Fintype V] [DecidableEq V]
    (t : Target V) (u : Finset V) (h : t.recordedUniverse = some u)
    (q₁ q₂ : Finset V → ℝ) (cIn cOut : V → ℝ) :
    machineLocalDelta t q₁ q₂ cIn cOut = .ok (localDelta u q₁ q₂ cIn cOut) :=
  localDeltaAt_ok t u h q₁ q₂ cIn cOut

/-- A missing universe remains the target's typed absence, never `∅`. -/
theorem machineLocalDelta_absent {V : Type*} [Fintype V] [DecidableEq V]
    (t : Target V) (h : t.recordedUniverse = none)
    (q₁ q₂ : Finset V → ℝ) (cIn cOut : V → ℝ) :
    machineLocalDelta t q₁ q₂ cIn cOut = .error (.noUniverse t.id) :=
  localDeltaAt_absent t h q₁ q₂ cIn cOut

#print axioms CostAtMissionAbsence
#print axioms machineOutcomeRiskAtReading
#print axioms machineOutcomeRiskAtReading_eq
#print axioms machineOutcomeRiskAtReading_unstatedWeighting
#print axioms machineOutcomeRiskAtReading_changes_with_the_reading
#print axioms machineLocalDelta
#print axioms machineLocalDelta_eq_localDeltaAt
#print axioms machineLocalDelta_ok
#print axioms machineLocalDelta_absent

end
end DarkTower.WarMachine.Proof2.CostAtMission
