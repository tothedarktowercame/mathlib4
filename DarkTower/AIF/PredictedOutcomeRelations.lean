import DarkTower.AIF.Terms
import DarkTower.WarMachine.PolicyExpectedFreeEnergy
import DarkTower.WarMachine.CascadeCoApplyG

/-!
# Predictive outcomes: the census entry and the other definitions

Da Costa et al. 2020 first writes expected free energy using predicted states
in eq. (42) (`refs/dacosta2020.txt:1403-1408`).  For preferences over outcomes,
the paper then says exactly (`refs/dacosta2020.txt:1417-1423`):

> when the agent’s preferences C are expressed in terms of preferences over
> states. When preferences are expressed in terms of outcomes (as is currently
> implemented in spm_MDP_VB_X.m), the risk term instead becomes
>
> `(A sπτ) · (log(A sπτ) − log C)` (44)

Thus `A sπτ` is the predicted outcome distribution: the likelihood applied to
the policy-predicted state.  The census carrier
`PolicyRollout.predictedOutcome` is exactly that finite sum.

`PolicyExpectedFreeEnergy.predictedOutcome` is the same matrix multiplication
with the likelihood indexed outcome-first.  The cascade scorer's
`CascadeEFE.push (prediction initial transition n) observation` is also the
same distribution, after packaging the three kernels as a `ForwardModel` with
one dummy action.  The packaging preserves every mass used by either side;
only finite-support list representations are not copied into `ForwardModel`,
which has no such fields.

An arbitrary `PredictiveOutcomeKernel PolicyIndex Obs` is already a family of
outcome distributions, but it does not supply a common initial state,
transition model, likelihood, action type, or map from `PolicyIndex` to action
sequences.  Therefore it cannot in general be identified with the census
rollout.  Its strongest model-independent statement here is row
normalisation; constructing a separate degenerate model for each row would
erase precisely the shared-policy dynamics the census definition records.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeEFE

noncomputable section

/-- The matrix-form definition is the census definition with the likelihood
transposed to its outcome-first argument order. -/
theorem policyExpectedFreeEnergy_predictedOutcome_eq
    {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) (π : ℕ → U) (n : ℕ) (o : O) :
    PolicyExpectedFreeEnergy.predictedOutcome
        (fun o s => M.A s o) (rolloutState M π n) o =
      PolicyRollout.predictedOutcome M π n o := rfl

/-- Package the mass functions of cascade kernels as a census forward model.
The action is `Unit` because the cascade transition kernel is fixed. -/
def kernelForwardModel
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) : ForwardModel S O Unit where
  B := fun _ => transition.mass
  B_nonneg := fun _ => transition.nonnegative
  B_rowsum := fun _ => kernel_sum transition
  A := observation.mass
  A_nonneg := observation.nonnegative
  A_colsum := kernel_sum observation
  q₀ := initial.mass ()
  q₀_nonneg := initial.nonnegative ()
  q₀_sum := kernel_sum initial ()

/-- The adapter preserves the initial, transition, and observation mass
functions pointwise; these are all inputs used by predictive outcomes. -/
theorem kernelForwardModel_preserves_mass
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) :
    (kernelForwardModel initial transition observation).q₀ = initial.mass () ∧
    (∀ s s', (kernelForwardModel initial transition observation).B () s s' =
      transition.mass s s') ∧
    (kernelForwardModel initial transition observation).A = observation.mass := by
  exact ⟨rfl, fun _ _ => rfl, rfl⟩

/-- Census state rollout of the packaged model equals cascade prediction at
every depth. -/
theorem rolloutState_kernelForwardModel
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) (π : ℕ → Unit) (n : ℕ) (s : S) :
    rolloutState (kernelForwardModel initial transition observation) π n s =
      (prediction initial transition n).mass () s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [rolloutState_succ]
      change (∑ x, transition.mass x s *
        rolloutState (kernelForwardModel initial transition observation) π n x) = _
      simp only [prediction, push, finiteKernel]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih x]
      ring

/-- The click scorer's pushed predictive observation kernel is the census
predictive outcome of the mass-preserving forward model. -/
theorem push_prediction_eq_predictedOutcome
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) (π : ℕ → Unit) (n : ℕ) (o : O) :
    (push (prediction initial transition n) observation).mass () o =
      PolicyRollout.predictedOutcome
        (kernelForwardModel initial transition observation) π n o := by
  unfold PolicyRollout.predictedOutcome push
  simp only [finiteKernel]
  change (∑ s, (prediction initial transition n).mass () s * observation.mass s o) =
    ∑ s, observation.mass s o *
      rolloutState (kernelForwardModel initial transition observation) π n s
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rolloutState_kernelForwardModel initial transition observation π n s]
  ring

/-- Consequently the exact form used by `WantFreeEnergy.scoreWithKernel'` at
epoch `t` is the census outcome at depth `t + 1`. -/
theorem scoreWithKernel_prediction_eq_predictedOutcome
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) (t : ℕ) (o : O) :
    (push (prediction initial transition (t + 1)) observation).mass () o =
      PolicyRollout.predictedOutcome
        (kernelForwardModel initial transition observation) (fun _ => ()) (t + 1) o :=
  push_prediction_eq_predictedOutcome initial transition observation _ _ _

/-- The strongest carrier-independent fact supplied by an arbitrary
vertex-indexed predictive-outcome kernel: every policy row is normalised. -/
theorem predictiveOutcomeKernel_row_normalised
    {PolicyIndex : Type*} {Obs : Vertex → Type*}
    [Fintype (Outcome Obs)] (Q : PredictiveOutcomeKernel PolicyIndex Obs)
    (π : PolicyIndex) :
    ∑ o, Q.mass π o = 1 :=
  kernel_sum Q π

/-! A concrete kernel model: initial probability `3/4` on `true`, with
identity transition and observation. -/

def predoutInitial : ProbabilityKernel Unit Bool :=
  finiteKernel (fun _ s => if s then 3 / 4 else 1 / 4)
    (by intro _ s; cases s <;> norm_num)
    (by intro _; norm_num)

def predoutIdentity : ProbabilityKernel Bool Bool :=
  finiteKernel (fun s s' => if s' = s then 1 else 0)
    (by intro s s'; split <;> norm_num)
    (by intro s; cases s <;> simp)

/-- A model-level, not bare-arithmetic, exact witness: both the pushed kernel
and the census model assign probability `3/4` to `true`. -/
theorem predout_concrete_instance :
    (push (prediction predoutInitial predoutIdentity 2) predoutIdentity).mass () true = 3 / 4 ∧
    PolicyRollout.predictedOutcome
        (kernelForwardModel predoutInitial predoutIdentity predoutIdentity)
        (fun _ => ()) 2 true = 3 / 4 := by
  constructor <;>
    norm_num [push, prediction, finiteKernel, predoutInitial, predoutIdentity,
      PolicyRollout.predictedOutcome, rolloutState, kernelForwardModel]

#print axioms policyExpectedFreeEnergy_predictedOutcome_eq
#print axioms kernelForwardModel_preserves_mass
#print axioms rolloutState_kernelForwardModel
#print axioms push_prediction_eq_predictedOutcome
#print axioms scoreWithKernel_prediction_eq_predictedOutcome
#print axioms predictiveOutcomeKernel_row_normalised
#print axioms predout_concrete_instance

end
end DarkTower.AIF
