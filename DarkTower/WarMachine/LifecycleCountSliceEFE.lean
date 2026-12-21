import DarkTower.WarMachine.LifecycleCountSlice
import DarkTower.WarMachine.CascadeEFE

/-! # Expected free energy of the count-derived lifecycle slice

## Departures and assumptions

D is handed down; positive leak counts replace structural zeros; the
not-probed A row is shared; there is one residual and horizon one. Preferences
are normalized positive count reads, fuel remains an adapter cap, generic
count novelty is present, and policy temperature is free.

## Not yet proved

The truth-indexed information decomposition, information identities, policy
ordering and posterior.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceEFE

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice

noncomputable def initialObservations (cost : CostBucket) : ℕ → Fin ObservationN :=
  fun _ => observationEquiv (none, cost)

/-- Full-support A makes the step-zero posterior exist for either policy. -/
theorem initial_belief_exists (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    ∃ q, (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) policy 0 = some q := by
  exact Option.isSome_iff_exists.mp
    ((trial counts β b hb0 hb1).beliefUnder_isSome_of_pos (initialObservations cost)
      (trial_A_pos counts β b hb0 hb1) policy 0)

/-- The actual generic one-step G, conditional on its generic step-zero
posterior, is risk plus ambiguity minus the count trial's generic novelty. -/
theorem expectedFreeEnergy_one_step (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    ∃ q, (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) policy 0 = some q ∧
      (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) policy 0 =
        stepRisk (planningModel (trial counts β b hb0 hb1).gen.model q)
            (policySeq Nat.one_pos policy) 1
            ((trial counts β b hb0 hb1).gen.C.mass 1) +
          (stepAmbiguity (planningModel (trial counts β b hb0 hb1).gen.model q)
            (policySeq Nat.one_pos policy) 1 : EReal) -
          ((trial counts β b hb0 hb1).noveltyFrom q policy 0 (by norm_num) : EReal) := by
  obtain ⟨q, hq⟩ := initial_belief_exists counts β b hb0 hb1 cost policy
  refine ⟨q, hq, ?_⟩
  rw [Trial.expectedFreeEnergy, hq]
  simp only [Nat.zero_lt_one, dite_true]
  rw [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one]
  rfl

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

noncomputable def preferenceKernel (counts : SliceCounts) :
    ProbabilityKernel Unit (Fin ObservationN) :=
  CascadeEFE.finiteKernel (fun _ o => (concentrations counts).preference.mass 1 o)
    (fun _ o => (concentrations counts).preference.nonneg 1 o)
    (fun _ => (concentrations counts).preference_isCanonical 1)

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

theorem riskAdmissible (counts : SliceCounts)
    (q : ProbabilityKernel Unit (Fin ObservationN)) :
    PreferenceRiskSeparation.riskAdmissible q (preferenceKernel counts) := by
  intro _ o _ _
  change 0 < (concentrations counts).preference.mass 1 o
  exact (concentrations counts).preference_pos 1 o

theorem stepRisk_eq_cascadeRisk (counts : SliceCounts)
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) :
    stepRisk M (policySeq Nat.one_pos policy) 1
        ((concentrations counts).preference.mass 1) =
      (CascadeEFE.risk
        (CascadeEFE.push (predictedStateKernel M policy) (observationKernel M))
        (preferenceKernel counts) (riskAdmissible counts _) : EReal) := by
  unfold stepRisk CascadeEFE.risk
  rw [if_neg]
  · norm_cast
    apply Finset.sum_congr rfl
    intro o _
    rw [push_eq_predictedOutcome]
    by_cases hz : predictedOutcome M (policySeq Nat.one_pos policy) 1 o = 0
    · simp [hz, CascadeEFE.klTerm]
    · have hp : 0 < predictedOutcome M (policySeq Nat.one_pos policy) 1 o :=
        lt_of_le_of_ne (predictedOutcome_nonneg M _ _ _) (Ne.symm hz)
      simp [hp, hz, CascadeEFE.klTerm, preferenceKernel, CascadeEFE.finiteKernel]
  · push_neg
    intro o _
    exact ne_of_gt ((concentrations counts).preference_pos 1 o)

/-- Round-2 step 4b: for any policy, the generic count-trial G is pragmatic
cost minus generic state information minus the trial's own novelty. Positivity
of count preferences discharges risk admissibility without a support premise. -/
theorem expectedFreeEnergy_eq_pragmaticCost_sub_stateInformation
    (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (cost : CostBucket)
    (policy : Policy (Fin ActionN) 1) :
    ∃ q, (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) policy 0 = some q ∧
      (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) policy 0 =
        ((CascadeEFE.pragmaticCost
            (CascadeEFE.push
              (predictedStateKernel (planningModel (trial counts β b hb0 hb1).gen.model q) policy)
              (observationKernel (planningModel (trial counts β b hb0 hb1).gen.model q)))
            (preferenceKernel counts) -
          stateInformation (planningModel (trial counts β b hb0 hb1).gen.model q) policy : ℝ) : EReal) -
          ((trial counts β b hb0 hb1).noveltyFrom q policy 0 (by norm_num) : EReal) := by
  obtain ⟨q, hq, hG⟩ := expectedFreeEnergy_one_step counts β b hb0 hb1 cost policy
  refine ⟨q, hq, ?_⟩
  rw [hG]
  change stepRisk _ _ 1 ((concentrations counts).preference.mass 1) + _ - _ = _
  rw [stepRisk_eq_cascadeRisk, ← ambiguity_eq_stepAmbiguity, ← EReal.coe_add]
  change ((CascadeEFE.stepG _ _ _ (riskAdmissible counts _) : ℝ) : EReal) - _ = _
  rw [CascadeEFE.step_decomposition]
  rfl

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

theorem expectedFreeEnergy_ne_top (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    (trial counts β b hb0 hb1).expectedFreeEnergy
      (initialObservations cost) policy 0 ≠ ⊤ := by
  obtain ⟨q, _, hG⟩ := expectedFreeEnergy_eq_pragmaticCost_sub_stateInformation
    counts β b hb0 hb1 cost policy
  rw [hG]
  norm_cast
  exact EReal.coe_ne_top _

end DarkTower.WarMachine.LifecycleCountSliceEFE
