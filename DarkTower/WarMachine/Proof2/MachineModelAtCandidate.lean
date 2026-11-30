import DarkTower.WarMachine.Proof2.TransitionAtCandidate

/-!
# The machine's counted, candidate-indexed forward model

This module constructs the forward model at token grain: `A` is the likelihood
measured from the adjudication counts, and `B u` is the co-application kernel
of the chosen candidate's patterns. The only component retained from the input
model is its initial belief `q₀` (and its normalisation facts). Receivers of the
model live in their own modules so each War Machine join has one module.
-/

namespace DarkTower.WarMachine.Proof2.MachineModelAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate

noncomputable section

variable {ι V U : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The machine's forward model: counted `A`, candidate-indexed `B`, and only
`q₀` retained from `M`. -/
def machineModel (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) :
    ForwardModel (Finset V) (Finset V) U :=
  withCandidateTransition (withKernel M k) patternsOf

theorem machineModel_A (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) :
    (machineModel M k patternsOf).A = tokenLikelihood k.rates := rfl

theorem machineModel_B (M : ForwardModel (Finset V) (Finset V) U)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V) (u : U) :
    (machineModel M k patternsOf).B u = machineCoApplyKernel (patternsOf u) := rfl

end

#print axioms machineModel
#print axioms machineModel_A
#print axioms machineModel_B

end DarkTower.WarMachine.Proof2.MachineModelAtCandidate
