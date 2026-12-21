import DarkTower.WarMachine.LifecycleCountSlice
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.LifecycleTurnReturnGround

/-! # Expected free energy of the count-derived lifecycle slice

## Departures and assumptions

D is handed down; positive leak counts replace structural zeros; the
not-probed A row is shared; there is one residual and horizon one. Preferences
are normalized positive count reads, fuel remains an adapter cap, generic
count novelty is present, and policy temperature is free.

## Not yet proved

Strict positivity of state information, its claim-truth marginal, and a full
adapter instance.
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

/-! ## The choice -/

/-- The finite real expression exposed by the generic decomposition. This is
not a second definition of G: `expectedFreeEnergy_eq_choiceScore` below proves
that the trial's generic G is its coercion. -/
noncomputable def choiceScore (counts : SliceCounts)
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (policy : Policy (Fin ActionN) 1) (novelty : ℝ) : ℝ :=
  CascadeEFE.pragmaticCost
      (CascadeEFE.push (predictedStateKernel M policy) (observationKernel M))
      (preferenceKernel counts) - stateInformation M policy - novelty

theorem expectedFreeEnergy_eq_choiceScore (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    ∃ q, (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) policy 0 = some q ∧
      (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) policy 0 =
        (choiceScore counts
          (planningModel (trial counts β b hb0 hb1).gen.model q) policy
          ((trial counts β b hb0 hb1).noveltyFrom q policy 0 (by norm_num)) : EReal) := by
  obtain ⟨q, hq, hG⟩ := expectedFreeEnergy_eq_pragmaticCost_sub_stateInformation
    counts β b hb0 hb1 cost policy
  refine ⟨q, hq, ?_⟩
  rw [hG]
  norm_cast

/-- The difference of the two generic G values is the pragmatic-cost
difference minus the state-information difference minus the novelty
difference, evaluated at the policies' actual generic step-zero beliefs. -/
theorem attempt_sub_return_expectedFreeEnergy (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) :
    ∃ qa qr,
      (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) attemptPolicy 0 = some qa ∧
      (trial counts β b hb0 hb1).beliefUnder (initialObservations cost) returnPolicy 0 = some qr ∧
      (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) attemptPolicy 0 -
        (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) returnPolicy 0 =
        ((choiceScore counts
            (planningModel (trial counts β b hb0 hb1).gen.model qa) attemptPolicy
            ((trial counts β b hb0 hb1).noveltyFrom qa attemptPolicy 0 (by norm_num)) -
          choiceScore counts
            (planningModel (trial counts β b hb0 hb1).gen.model qr) returnPolicy
            ((trial counts β b hb0 hb1).noveltyFrom qr returnPolicy 0 (by norm_num)) : ℝ) : EReal) := by
  obtain ⟨qa, hqa, ha⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost attemptPolicy
  obtain ⟨qr, hqr, hr⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost returnPolicy
  refine ⟨qa, qr, hqa, hqr, ?_⟩
  rw [ha, hr, ← EReal.coe_sub]

theorem attempt_expectedFreeEnergy_lt_return_of_score_lt (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (qa qr : Belief (Fin StateN))
    (hqa : (trial counts β b hb0 hb1).beliefUnder
      (initialObservations cost) attemptPolicy 0 = some qa)
    (hqr : (trial counts β b hb0 hb1).beliefUnder
      (initialObservations cost) returnPolicy 0 = some qr)
    (hscore : choiceScore counts
        (planningModel (trial counts β b hb0 hb1).gen.model qa) attemptPolicy
        ((trial counts β b hb0 hb1).noveltyFrom qa attemptPolicy 0 (by norm_num)) <
      choiceScore counts
        (planningModel (trial counts β b hb0 hb1).gen.model qr) returnPolicy
        ((trial counts β b hb0 hb1).noveltyFrom qr returnPolicy 0 (by norm_num))) :
    (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) attemptPolicy 0 <
      (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0 := by
  obtain ⟨qa', hqa', ha⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost attemptPolicy
  obtain ⟨qr', hqr', hr⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost returnPolicy
  rw [hqa] at hqa'; injection hqa' with hqa_eq; subst qa'
  rw [hqr] at hqr'; injection hqr' with hqr_eq; subst qr'
  rw [ha, hr]
  exact_mod_cast hscore

theorem return_expectedFreeEnergy_lt_attempt_of_score_lt (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (qa qr : Belief (Fin StateN))
    (hqa : (trial counts β b hb0 hb1).beliefUnder
      (initialObservations cost) attemptPolicy 0 = some qa)
    (hqr : (trial counts β b hb0 hb1).beliefUnder
      (initialObservations cost) returnPolicy 0 = some qr)
    (hscore : choiceScore counts
        (planningModel (trial counts β b hb0 hb1).gen.model qr) returnPolicy
        ((trial counts β b hb0 hb1).noveltyFrom qr returnPolicy 0 (by norm_num)) <
      choiceScore counts
        (planningModel (trial counts β b hb0 hb1).gen.model qa) attemptPolicy
        ((trial counts β b hb0 hb1).noveltyFrom qa attemptPolicy 0 (by norm_num))) :
    (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0 <
      (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) attemptPolicy 0 := by
  obtain ⟨qa', hqa', ha⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost attemptPolicy
  obtain ⟨qr', hqr', hr⟩ := expectedFreeEnergy_eq_choiceScore
    counts β b hb0 hb1 cost returnPolicy
  rw [hqa] at hqa'; injection hqa' with hqa_eq; subst qa'
  rw [hqr] at hqr'; injection hqr' with hqr_eq; subst qr'
  rw [ha, hr]
  exact_mod_cast hscore

/-- At the first turn the generic variational free energy is finite and common
to all policies, hence it cancels from the generic policy posterior. -/
theorem policyPosterior_zero_eq_policyPrior (counts : SliceCounts)
    (β γ : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    (trial counts β b hb0 hb1).policyPosterior
        (initialObservations cost) γ 0 policy =
      (trial counts β b hb0 hb1).policyPrior
        (initialObservations cost) γ 0 policy := by
  let x := trial counts β b hb0 hb1
  obtain ⟨q, hq⟩ := initial_belief_exists counts β b hb0 hb1 cost attemptPolicy
  have hbelief (rho : Policy (Fin ActionN) 1) :
      x.beliefUnder (initialObservations cost) rho 0 = some q := by
    rw [Trial.beliefUnder_zero x (initialObservations cost) rho attemptPolicy]
    exact hq
  let c : ℝ := -Real.log (ExactBeliefTrajectory.observationProbability
    x.gen.model.A noTransition
    ((initialObservations cost) 0) x.gen.model.q₀)
  have hF (rho : Policy (Fin ActionN) 1) :
      x.freeEnergy (initialObservations cost) rho 0 = (c : EReal) := by
    change x.stepFreeEnergy (initialObservations cost) rho 0 = (c : EReal)
    exact Trial.stepFreeEnergy_zero x (initialObservations cost) rho (hbelief rho)
  unfold Trial.policyPosterior Trial.policyPrior
  rw [show (fun rho => x.freeEnergy (initialObservations cost) rho 0) =
      fun _ => (c : EReal) by funext rho; exact hF rho]
  exact extendedPolicyPosterior_const γ x.gen.E c
    (fun rho => x.expectedFreeEnergy (initialObservations cost) rho 0) policy

/-- With the count slice's uniform habit, its first-turn generic posterior is
the two-way softmax of the attempt and return generic G values. -/
theorem policyPosterior_zero_eq_two_G_softmax (counts : SliceCounts)
    (β γ : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (cost : CostBucket) (policy : Policy (Fin ActionN) 1) :
    (trial counts β b hb0 hb1).policyPosterior
        (initialObservations cost) γ 0 policy =
      EReal.exp (-((PolicyPrecision.policyPrecision γ : EReal) *
        (trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) policy 0)) /
      (EReal.exp (-((PolicyPrecision.policyPrecision γ : EReal) *
          (trial counts β b hb0 hb1).expectedFreeEnergy
            (initialObservations cost) attemptPolicy 0)) +
       EReal.exp (-((PolicyPrecision.policyPrecision γ : EReal) *
          (trial counts β b hb0 hb1).expectedFreeEnergy
            (initialObservations cost) returnPolicy 0))) := by
  rw [policyPosterior_zero_eq_policyPrior counts β γ b hb0 hb1 cost policy]
  let x := trial counts β b hb0 hb1
  have hpol : (Finset.univ : Finset (Policy (Fin ActionN) 1)) =
      {attemptPolicy, returnPolicy} := by
    ext rho
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hs : actionEquiv.symm (rho 0) <;> [left; right]
    · funext j
      fin_cases j
      have h := actionEquiv.apply_symm_apply (rho 0)
      rw [hs] at h
      simpa [attemptPolicy] using h.symm
    · funext j
      fin_cases j
      have h := actionEquiv.apply_symm_apply (rho 0)
      rw [hs] at h
      simpa [returnPolicy] using h.symm
  have hne : attemptPolicy ≠ returnPolicy := by
    intro h
    have := congrFun h 0
    simp [attemptPolicy, returnPolicy] at this
  unfold Trial.policyPrior extendedPolicyPosterior extendedPolicyWeight
  rw [hpol, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  rw [show (trial counts β b hb0 hb1).gen.E.weight policy = 1 by rfl]
  rw [show (trial counts β b hb0 hb1).gen.E.weight attemptPolicy = 1 by rfl]
  rw [show (trial counts β b hb0 hb1).gen.E.weight returnPolicy = 1 by rfl]
  simp

open DarkTower.WarMachine.LifecycleTurnReturnGround in
/-- The singleton local-attempt obligation is exactly the ordering of the
count trial's two generic G values. -/
theorem local_attempt_obligation_iff (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (residual : ResidualId) (cost : CostBucket) :
    LocalReturnEFEObligation (attemptInsufficientRequest residual)
      ((trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0)
      (consideredAttemptEFE residual
        ((trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) attemptPolicy 0)) ↔
    (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0 ≤
      (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) attemptPolicy 0 := by
  simp [LocalReturnEFEObligation, attemptInsufficientRequest, consideredAttemptEFE]

open DarkTower.WarMachine.LifecycleTurnReturnGround in
/-- If the generic count trial strictly prefers attempting, the adapter
refuses a return grounded on the claim that this attempt is insufficient. -/
theorem local_attempt_obligation_refused_of_attempt_preferred (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (residual : ResidualId) (cost : CostBucket)
    (hbetter : (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) attemptPolicy 0 <
      (trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0) :
    ¬ LocalReturnEFEObligation (attemptInsufficientRequest residual)
      ((trial counts β b hb0 hb1).expectedFreeEnergy
        (initialObservations cost) returnPolicy 0)
      (consideredAttemptEFE residual
        ((trial counts β b hb0 hb1).expectedFreeEnergy
          (initialObservations cost) attemptPolicy 0)) := by
  rw [local_attempt_obligation_iff]
  exact not_le_of_gt hbetter

end DarkTower.WarMachine.LifecycleCountSliceEFE
