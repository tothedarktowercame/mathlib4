import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.TokenState
import DarkTower.WarMachine.WantFreeEnergy

/-!
# The machine's observed starting belief

The initial-state prior `D`, or `q₀`, is part of the generative model in Da
Costa et al. 2020, Table 2 (`refs/dacosta2020.txt:316-322`).  This module makes
the stack's additional choice explicit: when the current token state `s₀` has
been observed, the machine starts from the point mass `observedBelief s₀`.
That point-mass choice belongs to the stack; it is not asserted by the cited
literature.

Together with the counted observation kernel and the candidate-indexed
co-application transition, this supplies every field of the forward model.
-/

namespace DarkTower.WarMachine.Proof2.StartingBeliefAtMachine

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.TokenState
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate

noncomputable section

variable {ι V U : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype V] [DecidableEq V]

/-- The machine's complete forward model at observed state `s₀`: initial
belief from the observation, `A` from adjudication counts, and `B` from the
candidate's co-applied patterns. -/
def ownModel (s₀ : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) :
    ForwardModel (Finset V) (Finset V) U where
  B := fun u => machineCoApplyKernel (patternsOf u)
  B_nonneg := fun u s s' => machineCoApplyKernel_nonneg (patternsOf u) s s'
  B_rowsum := fun u s => machineCoApplyKernel_rowsum (patternsOf u) s
  A := tokenLikelihood k.rates
  A_nonneg := tokenLikelihood_nonneg k.rates
  A_colsum := tokenLikelihood_colsum k.rates
  q₀ := observedBelief s₀
  q₀_nonneg := observedBelief_nonneg s₀
  q₀_sum := observedBelief_sum s₀

theorem ownModel_A (s₀ : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) :
    (ownModel s₀ k patternsOf).A = tokenLikelihood k.rates := rfl

theorem ownModel_B (s₀ : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (u : U) :
    (ownModel s₀ k patternsOf).B u = machineCoApplyKernel (patternsOf u) := rfl

theorem ownModel_q₀ (s₀ : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) :
    (ownModel s₀ k patternsOf).q₀ = observedBelief s₀ := rfl

/-- Supplying an input model with the same observed initial belief gives the
same fully bound model. -/
theorem machineModel_eq_ownModel
    (M : ForwardModel (Finset V) (Finset V) U) (s₀ : Finset V)
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V)
    (hq : M.q₀ = observedBelief s₀) :
    machineModel M k patternsOf = ownModel s₀ k patternsOf := by
  cases M
  simp_all [machineModel, KernelAtCounts.withKernel,
    TransitionAtCandidate.withCandidateTransition, ownModel]

/-- The rollout starts at the observed point mass. -/
theorem rolloutState_ownModel_zero (s₀ : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (π : ℕ → U) :
    rolloutState (ownModel s₀ k patternsOf) π 0 = observedBelief s₀ := rfl

/-- After one chosen candidate, the point mass at `s₀` has become exactly
that candidate's co-application row out of `s₀`. -/
theorem rolloutState_ownModel_one (s₀ s' : Finset V) (k : CountedKernel V)
    (patternsOf : U → ι → InterpretedPattern V) (π : ℕ → U) :
    rolloutState (ownModel s₀ k patternsOf) π 1 s' =
      machineCoApplyKernel (patternsOf (π 0)) s₀ s' := by
  rw [rolloutState_succ, rolloutState_ownModel_zero]
  rw [ownModel_B]
  simp [observedBelief]

/-- The observed starting belief as a normalized finite probability kernel. -/
def startingKernel (s₀ : Finset V) : ProbabilityKernel Unit (Finset V) :=
  finiteKernel (fun _ => observedBelief s₀)
    (fun _ => observedBelief_nonneg s₀) (fun _ => observedBelief_sum s₀)

theorem startingKernel_mass (s₀ s : Finset V) :
    (startingKernel s₀).mass () s = observedBelief s₀ s := rfl

/-- Expected free energy from the machine's observed starting state.  The
transition and observation kernels remain explicit parameters here. -/
def machineTotalG' {O : Type} [Fintype O] (s₀ : Finset V)
    (b : ProbabilityKernel (Finset V) (Finset V))
    (a : ProbabilityKernel (Finset V) O) (T : ℕ)
    (w : Fin T → WantEffect O) : ℝ :=
  totalG' (startingKernel s₀) b a T w

theorem machineTotalG'_eq {O : Type} [Fintype O] (s₀ : Finset V)
    (b : ProbabilityKernel (Finset V) (Finset V))
    (a : ProbabilityKernel (Finset V) O) (T : ℕ)
    (w : Fin T → WantEffect O) :
    machineTotalG' s₀ b a T w = totalG' (startingKernel s₀) b a T w := rfl

/-- Different observed states give different starting kernels; the binding of
`s₀` is therefore observable. -/
theorem startingKernel_ne {s₀ s₁ : Finset V} (h : s₀ ≠ s₁) :
    startingKernel s₀ ≠ startingKernel s₁ := by
  intro heq
  have hm := congrArg (fun q : ProbabilityKernel Unit (Finset V) => q.mass () s₀) heq
  change observedBelief s₀ s₀ = observedBelief s₁ s₀ at hm
  simp [observedBelief, h] at hm

#print axioms ownModel
#print axioms ownModel_A
#print axioms ownModel_B
#print axioms ownModel_q₀
#print axioms machineModel_eq_ownModel
#print axioms rolloutState_ownModel_zero
#print axioms rolloutState_ownModel_one
#print axioms startingKernel
#print axioms startingKernel_mass
#print axioms machineTotalG'
#print axioms machineTotalG'_eq
#print axioms startingKernel_ne

end
end DarkTower.WarMachine.Proof2.StartingBeliefAtMachine
