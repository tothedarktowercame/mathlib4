import DarkTower.WarMachine.Proof2.CostAtTokenSchedule
import DarkTower.WarMachine.Proof2.TokenPreferenceAtMission

/-!
**RETIRED 2026-12-07 — about code no click runs.** Its mission-derived token
schedule was replaced by the authorised class schedule. No statement replaces
it. Kept as a record.

# Outcome risk at the preference read from the mission's record

Friston et al. 2017 give the preference at future time τ as `U_τ = ln P(o_τ)`
(`refs/friston2017.txt:288-290`) and Da Costa et al. 2020 equation 44 writes
the risk summand with the preference `C` as a given logarithm term
(`refs/dacosta2020.txt:1418-1423`): in both, the preference is supplied by the
modeller and its source is not stated.  This module takes the mission's record
(`RecordedPreference`) as an input given as it is — it is NOT a derivation of
the preference from the mission's text — and scores the outcome risk
(`CostAtTokenSchedule.machineOutcomeRiskAtTokenSchedule`) against the schedule
read from that record (`TokenPreferenceAtMission.missionTokenSchedule`, whose
horizon is the rollout's `T`).

Every refusal propagates by name: a record refusal
(`PreferenceSpecAbsence`) is carried in the `recordRefused` arm and a rollout
refusal (`OutcomeRiskAbsence PolicyIndex`) in the `rolloutRefused` arm.  No
refusal is merged, renamed, or defaulted: when the record does not determine
a schedule, no risk is produced against any default preference
(`emptyWant_atMission_refused`, `noWant_atMission_refused`).

This module is a mathematical model, not a correspondence claim about the
live machine.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.OutcomeRiskKL
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open DarkTower.WarMachine.Proof2.OutcomeRiskAtMachine
open DarkTower.WarMachine.Proof2.CostAtSchedule
open DarkTower.WarMachine.Proof2.CostAtTokenSchedule
open DarkTower.WarMachine.Proof2.TokenPreferenceAtMission

noncomputable section

variable {S U PolicyIndex V : Type*} [Fintype S] [DecidableEq S]
  [LinearOrder U] [DecidableEq PolicyIndex] [Fintype V] [DecidableEq V]

/-- The refusals of the mission-read risk, one arm per stage that can fail.
The record arm wraps `PreferenceSpecAbsence` (the record refused to determine
a schedule); the rollout arm wraps `OutcomeRiskAbsence PolicyIndex` (the
rollout refused at the schedule read).  The causes are not merged or
renamed. -/
inductive MissionScheduleRiskAbsence (PolicyIndex : Type*) where
  /-- The mission's record refused to determine a preference schedule. -/
  | recordRefused (a : PreferenceSpecAbsence)
  /-- The rollout refused at the schedule read from the record. -/
  | rolloutRefused (a : OutcomeRiskAbsence PolicyIndex)

/-- **The outcome risk at the preference read from the mission's record.**
Reads `missionTokenSchedule rec T placement` — the schedule's horizon IS the
rollout's `T` — refuses with the record arm if the record refuses, and
otherwise is `machineOutcomeRiskAtTokenSchedule` at the schedule read, its
refusal carried in the rollout arm. -/
def machineOutcomeRiskAtMissionTokenSchedule
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (rec : RecordedPreference V) (placement : Placement) :
    Except (MissionScheduleRiskAbsence PolicyIndex) EReal :=
  (match missionTokenSchedule rec T placement with
  | .error a => .error (.recordRefused a)
  | .ok s =>
    Except.mapError MissionScheduleRiskAbsence.rolloutRefused
      (machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ s) : Except (MissionScheduleRiskAbsence PolicyIndex) EReal)

/-- **The ok-arm equation.**  When the record determines a schedule, the
mission-read risk is the token-scheduled risk at that schedule, with the
rollout refusal carried in the rollout arm. -/
theorem machineOutcomeRiskAtMissionTokenSchedule_ok
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (rec : RecordedPreference V) (placement : Placement)
    (s : PreferenceSchedule V)
    (h : missionTokenSchedule rec T placement = .ok s) :
    machineOutcomeRiskAtMissionTokenSchedule M inputsAt world obs t T π plan v τ
        rec placement =
      Except.mapError MissionScheduleRiskAbsence.rolloutRefused
        (machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ s) := by
  unfold machineOutcomeRiskAtMissionTokenSchedule
  rw [h]

/-- **The record-refusal equation.**  When the record refuses, the mission-read
risk is the record refusal, named: no risk is produced from an unread
preference. -/
theorem machineOutcomeRiskAtMissionTokenSchedule_recordRefused
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (rec : RecordedPreference V) (placement : Placement)
    (a : PreferenceSpecAbsence)
    (h : missionTokenSchedule rec T placement = .error a) :
    machineOutcomeRiskAtMissionTokenSchedule M inputsAt world obs t T π plan v τ
        rec placement =
      .error (.recordRefused a) := by
  unfold machineOutcomeRiskAtMissionTokenSchedule
  rw [h]

/-! ### Bad cases: missing and empty wants are record refusals for any rollout -/

/-- For ANY model and rollout arguments, the risk at `emptyWantRecord` is the
record refusal `emptyWant`: an empty want is never scored against a default
preference.  No model fixture is needed — the refusal happens before any
rollout is consulted. -/
theorem emptyWant_atMission_refused
    (M : ForwardModel S (Finset (Fin 3)) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset (Fin 3)) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (placement : Placement) :
    machineOutcomeRiskAtMissionTokenSchedule M inputsAt world obs t T π plan v τ
        emptyWantRecord placement =
      .error (.recordRefused .emptyWant) :=
  machineOutcomeRiskAtMissionTokenSchedule_recordRefused
    M inputsAt world obs t T π plan v τ emptyWantRecord placement .emptyWant
    (missionTokenSchedule_absent emptyWantRecord T placement .emptyWant
      (missionTokenSpec_absent_emptyWant emptyWantRecord rfl))

/-- For ANY model and rollout arguments, the risk at `noWantRecord` is the
record refusal `noWant`: a missing want is never scored against a default
preference. -/
theorem noWant_atMission_refused
    (M : ForwardModel S (Finset (Fin 3)) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset (Fin 3)) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (placement : Placement) :
    machineOutcomeRiskAtMissionTokenSchedule M inputsAt world obs t T π plan v τ
        noWantRecord placement =
      .error (.recordRefused .noWant) :=
  machineOutcomeRiskAtMissionTokenSchedule_recordRefused
    M inputsAt world obs t T π plan v τ noWantRecord placement .noWant
    (missionTokenSchedule_absent noWantRecord T placement .noWant
      (missionTokenSpec_absent_noWant noWantRecord rfl))

#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.MissionScheduleRiskAbsence
#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.machineOutcomeRiskAtMissionTokenSchedule
#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.machineOutcomeRiskAtMissionTokenSchedule_ok
#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.machineOutcomeRiskAtMissionTokenSchedule_recordRefused
#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.emptyWant_atMission_refused
#print axioms DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule.noWant_atMission_refused

end
end DarkTower.WarMachine.Proof2.CostAtMissionTokenSchedule
