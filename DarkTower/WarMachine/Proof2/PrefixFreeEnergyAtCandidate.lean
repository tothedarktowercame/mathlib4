import DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.ObservationLawAtCandidate

/-!
# Prefix free energy at the counted, candidate-indexed model

The variational free energy used here is Parr et al. 2022, equations B.1--B.2
(`refs/parr2022.txt:12499--12514`):
`F(pi) = E_Q[ln Q - ln P(o,s|pi)] >= -ln P(o|pi)`, with equality at the exact
posterior.  As described in `PrefixFreeEnergyAtMachine`, Friston et al. 2017
(`refs/friston2017.txt:358--372`) treats the policy as a random variable and
keeps a separate record of expected states for each allowable policy.

This module installs the counted token likelihood and the chosen candidate's
co-application transition in every prefix step.  The observation `o`, previous
state belief `sPrev`, and posterior `q` are still supplied from outside for
each step; this module does not bind them.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyVariationalFreeEnergy
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)

noncomputable section

variable {κ ι M P V U : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [DecidableEq M] [DecidableEq P]

/-- The data supplied for one executed step.  Its likelihood and transition
are deliberately absent: `machineStepRecord` installs those from the counted
kernel and the selected candidate. -/
structure MachineStepData (M P V U : Type*) where
  policy : PolicyKey M P
  occurrence : String × String
  supply : Supply
  u : U
  o : Finset V
  sPrev : Finset V → ℝ
  q : Finset V → ℝ

/-- One prefix step whose observation and transition laws come from the
machine's counted, candidate-indexed model. -/
def machineStepRecord (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (d : MachineStepData M P V U) :
    Step M P (Finset V) (Finset V) where
  policy := d.policy
  occurrence := d.occurrence
  supply := d.supply
  o := d.o
  A := tokenLikelihood k.rates
  B := machineCoApplyKernel (patternsOf d.u)
  sPrev := d.sPrev
  q := d.q

theorem machineStepRecord_A (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (d : MachineStepData M P V U) :
    (machineStepRecord k patternsOf d).A = tokenLikelihood k.rates := rfl

theorem machineStepRecord_B (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (d : MachineStepData M P V U) :
    (machineStepRecord k patternsOf d).B =
      machineCoApplyKernel (patternsOf d.u) := rfl

/-- A prefix can be absent because the counted kernel refused or because the
ordinary prefix calculation itself is absent. -/
inductive CandidatePrefixAbsence (V : Type*) where
  | kernel (cause : KernelAbsence V)
  | prefix (cause : PrefixAbsence)

/-- Prefix free energy with every step built from the same counted likelihood
and from the transition of the candidate selected at that step. -/
def machinePrefixF (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V) (π : PolicyKey M P)
    (data : List (MachineStepData M P V U)) :
    Except (CandidatePrefixAbsence V) EReal :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match prefixF π (data.map (machineStepRecord k patternsOf)) with
    | .error a => .error (.prefix a)
    | .ok f => .ok f

theorem machinePrefixF_eq (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V) (π : PolicyKey M P)
    (data : List (MachineStepData M P V U)) (f : EReal)
    (h : machinePrefixF records classOf kindOf patternsOf π data = .ok f) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      prefixF π (data.map (machineStepRecord k patternsOf)) = .ok f := by
  unfold machinePrefixF at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hp : prefixF π (List.map (machineStepRecord k patternsOf) data) with
    | error a => simp only [hp] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [hp] using h⟩

theorem machinePrefixF_absentKernel (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (patternsOf : U → ι → InterpretedPattern V) (π : PolicyKey M P)
    (data : List (MachineStepData M P V U)) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machinePrefixF records classOf kindOf patternsOf π data =
      .error (.kernel a) := by
  simp [machinePrefixF, h]

/-- The free-energy calculation for a produced step visibly uses the counted
likelihood; callers cannot replace it by a free likelihood argument. -/
theorem stepF_machineStepRecord (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (d : MachineStepData M P V U) :
    stepF (machineStepRecord k patternsOf d) =
      variationalFreeEnergy (fun x => tokenLikelihood k.rates x d.o)
        (predictedState (machineCoApplyKernel (patternsOf d.u)) d.sPrev) d.q := rfl

#print axioms MachineStepData
#print axioms machineStepRecord
#print axioms machineStepRecord_A
#print axioms machineStepRecord_B
#print axioms CandidatePrefixAbsence
#print axioms machinePrefixF
#print axioms machinePrefixF_eq
#print axioms machinePrefixF_absentKernel
#print axioms stepF_machineStepRecord

end
end DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
