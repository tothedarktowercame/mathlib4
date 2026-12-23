import DarkTower.WarMachine.LifecycleCountSlice
import DarkTower.WarMachine.CascadeEFE

/-! # One-step planning kernels for the count slice

The predicted-state and observation kernels expose the rollout, ambiguity,
and state information of a one-step planning model. The receipt-aware first
turn's belief, free energy, and choice results live in `LifecycleCountSliceStart`.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceEFE

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.AIF.PolicyRollout
open DarkTower.AIF.PolicyHorizon
open DarkTower.WarMachine.LifecycleCountSlice

noncomputable def predictedStateKernel
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) : ProbabilityKernel Unit (Fin StateN) :=
  CascadeEFE.finiteKernel
    (fun _ s => rolloutState M (policySeq Nat.one_pos policy) 1 s)
    (fun _ s => rolloutState_nonneg M _ _ s)
    (fun _ => rolloutState_sum M _ _)

noncomputable def observationKernel
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN)) :
    ProbabilityKernel (Fin StateN) (Fin ObservationN) :=
  CascadeEFE.finiteKernel M.A M.A_nonneg M.A_colsum

noncomputable def stateInformation
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) : ℝ :=
  CascadeEFE.information (predictedStateKernel M policy) (observationKernel M)

theorem push_eq_predictedOutcome
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) :
    (CascadeEFE.push (predictedStateKernel M policy) (observationKernel M)).mass () =
      predictedOutcome M (policySeq Nat.one_pos policy) 1 := by
  funext o
  simp [CascadeEFE.push, predictedStateKernel, observationKernel,
    CascadeEFE.finiteKernel, predictedOutcome]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem ambiguity_eq_stepAmbiguity
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) :
    CascadeEFE.ambiguity (predictedStateKernel M policy) (observationKernel M) =
      stepAmbiguity M (policySeq Nat.one_pos policy) 1 := by
  simp [CascadeEFE.ambiguity, predictedStateKernel, observationKernel,
    CascadeEFE.finiteKernel, stepAmbiguity, rowEntropy, CascadeEFE.entropy]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  by_cases h : M.A s o = 0 <;> simp [h]

theorem stateInformation_nonnegative
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) : 0 ≤ stateInformation M policy :=
  CascadeEFE.information_nonnegative _ _

theorem stateInformation_entropy_form
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) :
    stateInformation M policy =
      CascadeEFE.entropy
          ((CascadeEFE.push (predictedStateKernel M policy) (observationKernel M)).mass ()) -
        ∑ s, (predictedStateKernel M policy).mass () s *
          CascadeEFE.entropy ((observationKernel M).mass s) := by
  exact CascadeEFE.information_entropy_identity _ _

end DarkTower.WarMachine.LifecycleCountSliceEFE
