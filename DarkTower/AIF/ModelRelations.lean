import DarkTower.AIF.PredictedOutcomeRelations
import DarkTower.WarMachine.Proof2.Revision3Rates
import DarkTower.WarMachine.Proof2.CoApplicationAtMachine

/-!
# Observation model A and transition model B: census relations

Da Costa et al. 2020 introduces the discrete generative model at
`refs/dacosta2020.txt:257-264`:

> namely, a POMDP where the agent holds beliefs about the probability of the
> initial state (specified as D), the transition probabilities from one state
> to the next (defined as matrix B) and the probability of states given
> outcomes (i.e., the likelihood matrix A); see Figure 2.

Table 2 gives the definitions (`refs/dacosta2020.txt:316-322`):

> A               Likelihood matrix. The probability of the
> state-outcome pair oτ , sτ is given by oτ · Asτ .
>
> B        Matrix of transition probabilities from one state to the
> next state given action πτ −1 . The probability of
> possible state sτ , given sτ −1 and action πτ −1 is
> sτ · Bπτ −1 sτ −1 .

The census entries `AIF.likelihood M := M.A` and
`AIF.transition M := M.B` use the corresponding row-stochastic orientation.
This file proves mass-function round trips between those fields and the two
kernel carriers. It also identifies both co-application transition names and
the `.ok` branch of the counted Revision-3 likelihood.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.PolicyRollout

noncomputable section

/-! ## Observation model A -/

/-- Read a census likelihood field as a normalized observation kernel. -/
def likelihoodKernel
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) : observationKernel S O :=
  finiteKernel M.A M.A_nonneg M.A_colsum

/-- Model-to-kernel preserves the census likelihood mass pointwise. -/
theorem likelihoodKernel_mass
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) :
    (likelihoodKernel M).mass = likelihood M := rfl

/-- Kernel-to-model-to-kernel is the identity on the kernel's mass function. -/
theorem observationKernel_roundtrip_mass
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transitionK : ProbabilityKernel S S)
    (A : observationKernel S O) :
    (likelihoodKernel (kernelForwardModel initial transitionK A)).mass = A.mass := rfl

/-- Model-to-kernel-to-model is the identity on the census likelihood field. -/
theorem likelihood_roundtrip
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) (initial : ProbabilityKernel Unit S)
    (transitionK : ProbabilityKernel S S) :
    likelihood (kernelForwardModel initial transitionK (likelihoodKernel M)) =
      likelihood M := rfl

/-! ## Controlled transition model B -/

/-- Read a census controlled transition field as a kernel on `(state, action)`. -/
def transitionKernel
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) : TransitionKernel S U :=
  finiteKernel (fun su s' => M.B su.2 su.1 s')
    (fun su s' => M.B_nonneg su.2 su.1 s')
    (fun su => M.B_rowsum su.2 su.1)

/-- Package a controlled transition kernel as a census forward model. -/
def controlledKernelForwardModel
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (B : TransitionKernel S U)
    (A : observationKernel S O) : ForwardModel S O U where
  B := fun u s s' => B.mass (s, u) s'
  B_nonneg := fun u s s' => B.nonnegative (s, u) s'
  B_rowsum := fun u s => kernel_sum B (s, u)
  A := A.mass
  A_nonneg := A.nonnegative
  A_colsum := kernel_sum A
  q₀ := initial.mass ()
  q₀_nonneg := initial.nonnegative ()
  q₀_sum := kernel_sum initial ()

/-- Kernel-to-model-to-kernel is the identity on controlled transition mass. -/
theorem transitionKernel_roundtrip_mass
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (B : TransitionKernel S U)
    (A : observationKernel S O) :
    (transitionKernel (controlledKernelForwardModel initial B A)).mass = B.mass := rfl

/-- Model-to-kernel-to-model is the identity on the census transition field. -/
theorem transition_roundtrip
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) (initial : ProbabilityKernel Unit S)
    (A : observationKernel S O) :
    transition (controlledKernelForwardModel initial (transitionKernel M) A) =
      transition M := rfl

/-! ## Cascade and machine co-application B -/

/-- The click's `coKernel pat` is the census transition at the unique action
of its mass-preserving forward model. -/
theorem coKernel_eq_transition
    {ι V O : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] (pat : ι → CascadeTransition.InterpretedPattern V)
    (initial : ProbabilityKernel Unit (Finset V))
    (observation : ProbabilityKernel (Finset V) O) (s s' : Finset V) :
    (coKernel pat).mass s s' =
      transition (kernelForwardModel initial (coKernel pat) observation) () s s' := rfl

/-- The Proof2 machine kernel and the click kernel are the same transition
mass, both fixed at the machine containment order. -/
theorem machineCoApplyKernel_eq_coKernel
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (pat : ι → CascadeTransition.InterpretedPattern V) (s s' : Finset V) :
    Proof2.CoApplicationAtMachine.machineCoApplyKernel pat s s' =
      (coKernel pat).mass s s' := rfl

/-- Hence the machine co-application kernel is itself the census transition
at the unique action of the packaged click model. -/
theorem machineCoApplyKernel_eq_transition
    {ι V O : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [Fintype O] [DecidableEq O] (pat : ι → CascadeTransition.InterpretedPattern V)
    (initial : ProbabilityKernel Unit (Finset V))
    (observation : ProbabilityKernel (Finset V) O) (s s' : Finset V) :
    Proof2.CoApplicationAtMachine.machineCoApplyKernel pat s s' =
      transition (kernelForwardModel initial (coKernel pat) observation) () s s' := by
  rw [machineCoApplyKernel_eq_coKernel]
  exact coKernel_eq_transition pat initial observation s s'

/-- Existing small machine fixture: jointly producing both tokens has mass
`(4/5)^2 = 16/25` in the census transition. -/
theorem coKernel_transition_concrete_instance :
    transition
        (kernelForwardModel
          (point (∅ : Finset Proof2.CoApplicationKernel.ConflictFixture.Tok))
          (coKernel Proof2.CoApplicationAtMachine.fixturePat)
          (coKernel Proof2.CoApplicationAtMachine.fixturePat))
        () ∅ {Proof2.CoApplicationKernel.ConflictFixture.Tok.a,
          Proof2.CoApplicationKernel.ConflictFixture.Tok.b} = 16 / 25 := by
  rw [← machineCoApplyKernel_eq_transition]
  rw [Proof2.CoApplicationAtMachine.machineKernel_fixture_both]
  norm_num

/-! ## Revision-3 counted A -/

/-- On the successful acquisition branch, `Revision3Rates.likelihood` is
exactly the census likelihood of the existing model update `withKernel`. -/
theorem revision3Rates_likelihood_eq_census
    {κ V U : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
    (loaded : κ → Proof2.ChannelIdentity.Mechanism)
    (labels : List (Proof2.ChannelIdentity.Label κ V)) (classOf : V → κ)
    (kindOf : κ → Proof2.AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (k : Proof2.KernelAtCounts.CountedKernel V)
    (h : Proof2.Revision3Rates.machineKernel loaded labels classOf kindOf = .ok k)
    (s o : Finset V) :
    Proof2.Revision3Rates.likelihood loaded labels classOf kindOf s o =
      .ok (likelihood (Proof2.KernelAtCounts.withKernel M k) s o) := by
  unfold Proof2.Revision3Rates.likelihood
  rw [h]
  rfl

#print axioms likelihoodKernel_mass
#print axioms observationKernel_roundtrip_mass
#print axioms likelihood_roundtrip
#print axioms transitionKernel_roundtrip_mass
#print axioms transition_roundtrip
#print axioms coKernel_eq_transition
#print axioms machineCoApplyKernel_eq_coKernel
#print axioms machineCoApplyKernel_eq_transition
#print axioms coKernel_transition_concrete_instance
#print axioms revision3Rates_likelihood_eq_census

end
end DarkTower.AIF
