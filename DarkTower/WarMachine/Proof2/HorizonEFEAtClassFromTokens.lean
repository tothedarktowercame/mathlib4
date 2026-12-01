import DarkTower.WarMachine.ClassModality
import DarkTower.WarMachine.HorizonEFEAtClassPreference
import DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate

/-!
# Candidate horizon free energy in the ending-class modality

Parr et al. 2022 treat distinct outcome modalities with “a separate A tensor
for each modality” (`refs/parr2022.txt:6532-6543`), and index preferences `C`
like their corresponding `A`, with the same outcome rows
(`refs/parr2022.txt:13534-13541`).  Here the candidate model's token outcome
modality is pushed through a stochastic class kernel before horizon expected
free energy is evaluated against the class preference schedule.

The acceptance set, the target ending class, and any stop-the-line evidence
are inputs taken as given.  Whether the machine's total cost adds this class
modality to the token modality is not decided here.
-/

namespace DarkTower.WarMachine.Proof2.HorizonEFEAtClassFromTokens

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.ClassModality
open DarkTower.WarMachine.HorizonEFEAtClassPreference
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate
open scoped Classical

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- Trajectory-bound horizon EFE after pushing the candidate model's token
outcomes through the class kernel.  Its refusal boundary is exactly that of
`machineHorizonEFEAtTrajectory`: counted-kernel or trajectory refusal. -/
def machineHorizonEFEAtClassKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass) :
    Except (HorizonEFEAtTrajectoryAbsence V PolicyIndex) EReal :=
  match hk : machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t with
    | .error a => .error (.trajectory a)
    | .ok μ =>
      let hd := machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
        patternsOf inputsAt world obs t μ hμ
      .ok (horizonEFEAtClassPreference
        (classModel (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) K) hT π)

/-- On successful kernel and trajectory arms, the value is class-schedule
horizon EFE at the pushed-forward candidate model and the filtered belief. -/
theorem machineHorizonEFEAtClassKernel_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (k : CountedKernel V) (μ : Finset V → ℝ)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .ok μ) :
    let hd := machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
      patternsOf inputsAt world obs t μ hμ
    machineHorizonEFEAtClassKernel records classOf kindOf M patternsOf
        inputsAt world obs t hT π K =
      .ok (horizonEFEAtClassPreference
        (classModel (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) K) hT π) := by
  dsimp only
  unfold machineHorizonEFEAtClassKernel
  split
  · rename_i a ha
    rw [hk] at ha
    cases ha
  · rename_i k' hk'
    rw [hk] at hk'
    cases hk'
    split
    · rename_i a ha
      rw [hμ] at ha
      cases ha
    · rename_i μ' hμ'
      rw [hμ] at hμ'
      cases hμ'
      rfl

/-- A refused counted kernel remains the kernel arm, with no default class
horizon value. -/
theorem machineHorizonEFEAtClassKernel_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineHorizonEFEAtClassKernel records classOf kindOf M patternsOf
      inputsAt world obs t hT π K = .error (.kernel a) := by
  unfold machineHorizonEFEAtClassKernel
  split
  · rename_i a' ha
    rw [h] at ha
    cases ha
    rfl
  · rename_i k hk
    rw [h] at hk
    cases hk

/-- With a successful counted kernel, a refused trajectory remains the
trajectory arm, with no default class horizon value. -/
theorem machineHorizonEFEAtClassKernel_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (k : CountedKernel V) (a : StepAtCountsAbsence V PolicyIndex)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hμ : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .error a) :
    machineHorizonEFEAtClassKernel records classOf kindOf M patternsOf
      inputsAt world obs t hT π K = .error (.trajectory a) := by
  unfold machineHorizonEFEAtClassKernel
  split
  · rename_i a' ha
    rw [hk] at ha
    cases ha
  · rename_i k' hk'
    rw [hk] at hk'
    cases hk'
    split
    · rename_i a' ha
      rw [hμ] at ha
      cases ha
      rfl
    · rename_i μ hμ'
      rw [hμ] at hμ'
      cases hμ'

/-- Every class outcome row used by the class horizon is the pushforward
through `K` of the corresponding token row of the candidate model. -/
theorem machineHorizonEFEAtClassKernel_rows
    (M : ForwardModel (Finset V) (Finset V) U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (σ : ℕ → U) (n : ℕ) (c : EndingClass) :
    predictedOutcome (classModel M K) σ n c =
      ∑ o, predictedOutcome M σ n o * K.mass o c :=
  predictedOutcome_classModel M K σ n c

/-- The acceptance-gated deterministic class modality instance. -/
def machineHorizonEFEAtClassFromTokens
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (target : EndingClass) (acceptance : Finset V) :
    Except (HorizonEFEAtTrajectoryAbsence V PolicyIndex) EReal :=
  machineHorizonEFEAtClassKernel records classOf kindOf M patternsOf
    inputsAt world obs t hT π (classObservation target acceptance)

/-- If accepted token outcomes have positive mass, choosing `focused` versus
`related` as their class changes the pushed-forward class row. -/
theorem classKernel_target_matters
    (M : ForwardModel (Finset V) (Finset V) U)
    (acceptance : Finset V) (σ : ℕ → U) (n : ℕ)
    (hpos : 0 < ∑ o, if acceptance ⊆ o then predictedOutcome M σ n o else 0) :
    (fun c => predictedOutcome
      (classModel M (classObservation .focused acceptance)) σ n c) ≠
    (fun c => predictedOutcome
      (classModel M (classObservation .related acceptance)) σ n c) := by
  intro h
  have hf := congrFun h EndingClass.focused
  simp only [predictedOutcome_classObservation] at hf
  have hleft : (∑ o, if classFromTokenSet EndingClass.focused acceptance o =
      EndingClass.focused then predictedOutcome M σ n o else 0) =
      ∑ o, if acceptance ⊆ o then predictedOutcome M σ n o else 0 := by
    apply Finset.sum_congr rfl
    intro o _
    by_cases ha : acceptance ⊆ o <;> simp [classFromTokenSet, ha]
  have hright : (∑ o, if classFromTokenSet EndingClass.related acceptance o =
      EndingClass.focused then predictedOutcome M σ n o else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro o _
    by_cases ha : acceptance ⊆ o <;> simp [classFromTokenSet, ha]
  rw [hleft, hright] at hf
  linarith

#print axioms machineHorizonEFEAtClassKernel
#print axioms machineHorizonEFEAtClassKernel_eq
#print axioms machineHorizonEFEAtClassKernel_absentKernel
#print axioms machineHorizonEFEAtClassKernel_refused
#print axioms machineHorizonEFEAtClassKernel_rows
#print axioms machineHorizonEFEAtClassFromTokens
#print axioms classKernel_target_matters

end

end DarkTower.WarMachine.Proof2.HorizonEFEAtClassFromTokens
