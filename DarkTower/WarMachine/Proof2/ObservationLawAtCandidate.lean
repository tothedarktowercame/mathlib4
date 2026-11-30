import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.ObservationAtMachine

/-! # The observation law at the counted, candidate-indexed model -/

namespace DarkTower.WarMachine.Proof2.ObservationLawAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ObservationProcess
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]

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

end


#print axioms machineObservationLawAtCandidate
#print axioms machineObservationLawAtCandidate_eq
#print axioms machineObservationLawAtCandidate_absentKernel
#print axioms machineObservationLaw_machineModel_ok

end DarkTower.WarMachine.Proof2.ObservationLawAtCandidate
