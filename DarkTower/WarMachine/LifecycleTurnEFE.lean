import DarkTower.WarMachine.LifecycleTurnPerception

/-! # Expected free energy of the first lifecycle slice

The initial observation is explicitly the modelled not-run outcome
`(none, k₀)`.  Its positive return-cost mass is required: without it generic
perception has zero evidence and consequently generic G is `⊤`.

Preferences in this file remain arbitrary nonnegative declared masses.  The
generic risk therefore retains its `EReal` unsupported branch; finite
corollaries state positive-support hypotheses explicitly.
-/

namespace DarkTower.WarMachine.LifecycleTurnEFE

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel

variable (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
  (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
  (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
  (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (preference : DeclaredPreference)

abbrev M := forwardModel instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
abbrev X := trial instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference

def initialObservations (k₀ : CostBucket) : ℕ → SliceObservation := fun _ => (none, k₀)
def attemptPolicy : Policy SliceAction 1 := fun _ => .attempt
def returnPolicy : Policy SliceAction 1 := fun _ => .returnToOperator

private theorem state_univ : (Finset.univ : Finset SliceState) =
    {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide

private theorem initial_none_evidence (k₀ : CostBucket) :
    observationProbability
      (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).A
      noTransition (none, k₀)
      (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)).p =
      returnCostMass k₀ := by
  simp only [observationProbability]
  simp_rw [state_univ]
  simp [M, forwardModel, noTransition, LifecycleTurnModel.likelihood,
    adapterLikelihood, predictedState, initialBeliefAsBelief, initial]
  ring

/-- E0: the positive not-run observation preserves the truth prior and leaves
all posterior mass in `notProbed`. -/
theorem step_zero_belief (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀) :
    ∃ q, (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).beliefUnder
        (initialObservations k₀) attemptPolicy 0 = some q ∧
      q.p (.holds,.notProbed) = b ∧ q.p (.fails,.notProbed) = 1-b ∧
      q.p (.holds,.probed) = 0 ∧ q.p (.fails,.probed) = 0 := by
  let m := M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
  have hprob : observationProbability m.A noTransition (none,k₀)
      (initialBeliefAsBelief m).p ≠ 0 := by
    rw [initial_none_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
    exact_mod_cast ne_of_gt hk₀
  cases hq : bayesUpdate m noTransition noTransition_nonneg (none,k₀)
      (initialBeliefAsBelief m) with
  | none => exact (hprob ((bayesUpdate_eq_none_iff m _ _ _ _).mp hq)).elim
  | some q =>
    refine ⟨q, ?_, ?_⟩
    · change bayesUpdate m noTransition noTransition_nonneg (none,k₀)
        (initialBeliefAsBelief m) = some q
      exact hq
    have hp := bayesUpdate_eq_some m noTransition noTransition_nonneg
      (none,k₀) (initialBeliefAsBelief m) q hq
    rw [exactBeliefUpdate_def] at hp
    unfold ExactBeliefTrajectory.exactUpdate at hp
    rw [if_neg hprob] at hp
    injection hp with hp
    rw [← hp, initial_none_evidence instrument attemptCostMass returnCostMass
      ha0 ha1 hr0 hr1 b hb0 hb1]
    simp [m, M, forwardModel, noTransition, LifecycleTurnModel.likelihood,
      adapterLikelihood, predictedState, initialBeliefAsBelief, initial]
    field_simp
    simp

theorem step_zero_belief_eq_initial (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).beliefUnder
      (initialObservations k₀) attemptPolicy 0 =
      some (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) := by
  obtain ⟨q, hq, hh, hf, hhp, hfp⟩ := step_zero_belief instrument attemptCostMass
    returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀
  rw [hq]
  congr 1
  cases q with
  | mk qp qn qs =>
    generalize hi : initialBeliefAsBelief
      (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1) = i
    cases i with
    | mk ip inn isum =>
      have hip := congrArg (fun z : Belief SliceState => z.p) hi
      change initial b = ip at hip
      congr 1
      funext s
      rcases s with ⟨truth, probe⟩
      rw [← hip]
      cases truth <;> cases probe
      · simpa [initial] using hhp
      · simpa [initial] using hh
      · simpa [initial] using hfp
      · simpa [initial] using hf

/-- E0 necessity: zero mass for the initial not-run observation gives generic
perception no belief. -/
theorem step_zero_belief_none (k₀ : CostBucket) (hk₀ : returnCostMass k₀ = 0) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).beliefUnder
      (initialObservations k₀) attemptPolicy 0 = none := by
  change bayesUpdate
      (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      noTransition noTransition_nonneg (none,k₀)
      (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = none
  rw [bayesUpdate_eq_none_iff,
    initial_none_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1,
    hk₀]
  norm_num

theorem expectedFreeEnergy_top_without_initial_evidence (k₀ : CostBucket)
    (hk₀ : returnCostMass k₀ = 0) (policy : Policy SliceAction 1) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
      (initialObservations k₀) policy 0 = ⊤ := by
  rw [Trial.expectedFreeEnergy]
  rw [Trial.beliefUnder_zero
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference)
    (initialObservations k₀) policy attemptPolicy,
    step_zero_belief_none instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
      b hb0 hb1 preference k₀ hk₀]

/-- The predicted distribution after an attempt, written as the explicit
finite sum used by generic risk and ambiguity. -/
def attemptPrediction (o : SliceObservation) : ℝ :=
  ∑ s : SliceState,
    likelihood instrument attemptCostMass returnCostMass s o *
      (if s = (.holds,.probed) then b else if s = (.fails,.probed) then 1-b else 0)

/-- The predicted distribution after returning to the operator. -/
def returnPrediction (o : SliceObservation) : ℝ :=
  ∑ s : SliceState,
    likelihood instrument attemptCostMass returnCostMass s o *
      (if s = (.holds,.notProbed) then b else if s = (.fails,.notProbed) then 1-b else 0)

theorem attempt_predictedOutcome (o : SliceObservation) :
    predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos attemptPolicy) 1 o =
      attemptPrediction instrument attemptCostMass returnCostMass b o := by
  simp [predictedOutcome, rolloutState, policySeq, attemptPolicy, M, forwardModel,
    LifecycleTurnModel.transition, attemptPrediction, state_univ, initial]

theorem return_predictedOutcome (o : SliceObservation) :
    predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos returnPolicy) 1 o =
      returnPrediction instrument attemptCostMass returnCostMass b o := by
  simp [predictedOutcome, rolloutState, policySeq, returnPolicy, M, forwardModel,
    LifecycleTurnModel.transition, returnPrediction, state_univ, initial]

/-- E1: generic G for the attempt policy is exactly its one future generic
risk plus generic ambiguity. -/
theorem attempt_expectedFreeEnergy (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
      (initialObservations k₀) attemptPolicy 0 =
      stepRisk (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1 (preference.mass 1) +
      (stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1 : EReal) := by
  rw [Trial.expectedFreeEnergy]
  rw [step_zero_belief_eq_initial instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1 preference k₀ hk₀]
  simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, X, trial,
    planningModel_initial, Preference.shift, Trial.noveltyFrom, Trial.noveltyStep]
  rw [show (generativeModel instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1 preference).model =
      M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 from rfl,
    planningModel_initial]
  rfl

/-- E1: the corresponding generic identity for returning to the operator. -/
theorem return_expectedFreeEnergy (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
      (initialObservations k₀) returnPolicy 0 =
      stepRisk (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1 (preference.mass 1) +
      (stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1 : EReal) := by
  have hbelief := step_zero_belief_eq_initial instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀
  rw [Trial.expectedFreeEnergy]
  rw [Trial.beliefUnder_zero
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference)
    (initialObservations k₀) returnPolicy attemptPolicy, hbelief]
  simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, X, trial,
    planningModel_initial, Preference.shift, Trial.noveltyFrom, Trial.noveltyStep]
  rw [show (generativeModel instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1 preference).model =
      M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 from rfl,
    planningModel_initial]
  rfl

/-- A declared never rules out a policy in the generic risk. -/
theorem stepRisk_eq_top_of_declared_never (prediction : SliceObservation → ℝ)
    (M' : ForwardModel SliceState SliceObservation SliceAction) (σ : ℕ → SliceAction)
    (hprediction : ∀ o, predictedOutcome M' σ 1 o = prediction o)
    (o : SliceObservation) (hpred : 0 < prediction o)
    (hnever : preference.mass 1 o = 0) :
    stepRisk M' σ 1 (preference.mass 1) = ⊤ := by
  unfold stepRisk
  rw [if_pos]
  exact ⟨o, by simpa [hprediction o] using hpred, hnever⟩

/-- C1: a declared-never outcome predicted by attempt makes the whole generic G top. -/
theorem attempt_expectedFreeEnergy_eq_top_of_declared_never
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (o : SliceObservation)
    (hpred : 0 < attemptPrediction instrument attemptCostMass returnCostMass b o)
    (hnever : preference.mass 1 o = 0) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
      (initialObservations k₀) attemptPolicy 0 = ⊤ := by
  rw [attempt_expectedFreeEnergy instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1 preference k₀ hk₀]
  rw [stepRisk_eq_top_of_declared_never preference
    (attemptPrediction instrument attemptCostMass returnCostMass b)
    (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
    (policySeq Nat.one_pos attemptPolicy)
    (attempt_predictedOutcome instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
      b hb0 hb1) o hpred hnever]
  simp

/-- C1: the corresponding hard-limit corollary for return-to-operator. -/
theorem return_expectedFreeEnergy_eq_top_of_declared_never
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (o : SliceObservation)
    (hpred : 0 < returnPrediction instrument attemptCostMass returnCostMass b o)
    (hnever : preference.mass 1 o = 0) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
      (initialObservations k₀) returnPolicy 0 = ⊤ := by
  rw [return_expectedFreeEnergy instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1 preference k₀ hk₀]
  rw [stepRisk_eq_top_of_declared_never preference
    (returnPrediction instrument attemptCostMass returnCostMass b)
    (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
    (policySeq Nat.one_pos returnPolicy)
    (return_predictedOutcome instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
      b hb0 hb1) o hpred hnever]
  simp

/-- Positive support is the exact hypothesis making the generic risk finite. -/
def SupportsPrediction (prediction : SliceObservation → ℝ) : Prop :=
  ∀ o, 0 < prediction o → preference.mass 1 o ≠ 0

def NormalizedAtOne : Prop := ∑ o, preference.mass 1 o = 1

/-! ## E2: ambiguity -/

/-- Shannon entropy in the exact sign convention used by generic
`PolicyHorizon.rowEntropy`: `-Σ p log p`; `Real.log 0 = 0`. -/
noncomputable def massEntropy (p : CostBucket → ℚ) : ℝ :=
  -∑ k, (p k : ℝ) * Real.log (p k)

/-- The generic attempt ambiguity, before factoring the product likelihood. -/
theorem attempt_stepAmbiguity_closed :
    stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos attemptPolicy) 1 =
      (b : ℝ) * rowEntropy
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (.holds,.probed) +
      (1-b : ℝ) * rowEntropy
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (.fails,.probed) := by
  simp [stepAmbiguity, rolloutState, policySeq, attemptPolicy, M, forwardModel,
    LifecycleTurnModel.transition, initial, state_univ]

/-- The generic return ambiguity is the entropy of its declared cost mass. -/
theorem return_stepAmbiguity_eq_costEntropy :
    stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos returnPolicy) 1 = massEntropy returnCostMass := by
  simp [stepAmbiguity, rowEntropy, rolloutState, policySeq, returnPolicy, M, forwardModel,
    LifecycleTurnModel.transition, LifecycleTurnModel.likelihood, adapterLikelihood,
    initial, state_univ, massEntropy, Fintype.sum_prod_type]
  ring

/-- The instrument's two-valued conditional entropy. Both truth values have
the same entropy because the likelihood rows are mirrors. -/
noncomputable def instrumentEntropy : ℝ := Real.binEntropy instrument.reliability.probability

theorem instrumentEntropy_pos_of_lt_one
    (hperfect : instrument.reliability.probability < 1) :
    0 < instrumentEntropy instrument := by
  apply Real.binEntropy_pos
  · exact_mod_cast lt_trans (by norm_num : (0:ℚ) < 1/2) instrument.reliability.informative
  · exact_mod_cast hperfect

theorem instrumentEntropy_eq_zero_of_eq_one
    (hperfect : instrument.reliability.probability = 1) :
    instrumentEntropy instrument = 0 := by
  simp [instrumentEntropy, hperfect]

/-- E1 finite corollary. Normalization makes this the canonical KL risk;
positive support is what excludes the generic `⊤` branch. -/
theorem stepRisk_finite_of_support (M' : ForwardModel SliceState SliceObservation SliceAction)
    (σ : ℕ → SliceAction) (prediction : SliceObservation → ℝ)
    (hprediction : ∀ o, predictedOutcome M' σ 1 o = prediction o)
    (_hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference prediction) :
    stepRisk M' σ 1 (preference.mass 1) =
      (↑(∑ o, if 0 < prediction o then
        prediction o * Real.log (prediction o / preference.mass 1 o) else 0) : EReal) := by
  unfold stepRisk
  rw [if_neg]
  · congr 2
    funext o
    rw [hprediction o]
  · push_neg
    intro o ho
    exact hsupport o (by simpa [hprediction o] using ho)

end DarkTower.WarMachine.LifecycleTurnEFE
