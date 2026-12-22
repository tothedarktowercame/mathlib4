import DarkTower.WarMachine.LifecycleTurnPerception
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.PreferenceRiskSeparation

/-! # Expected free energy of the first lifecycle slice

The initial observation is explicitly the modelled not-run outcome
`(none, k₀)`.  Its positive return-cost mass is required: without it generic
perception has zero evidence and consequently generic G is `⊤`.

Preferences in this file remain arbitrary nonnegative declared masses.  The
generic risk therefore retains its `EReal` unsupported branch; finite
corollaries state positive-support hypotheses explicitly.

## Departures and assumptions of this slice

* The likelihood `A` is fixed, so the trial has no novelty or
  parameter-learning contribution.
* The initial observation is `(none, k₀)` and its return-cost mass is assumed
  positive whenever a finite generic first-turn score is used.
* Conditional on the action, cost is independent of claim truth.
* This slice models a single residual.
* The planning horizon is one.
* Returning gains no information (`returnInformation_eq_zero`).
* Preferences are declared directly in this slice rather than handed down
  from a higher level.
* Fuel is represented only by a declared-never preference, not by a budget
  state or budget transition.
* The habit `E` is uniform over the two policies.
* Policy temperature is a free positive parameter, not a derived quantity.
* Finite decompositions additionally require normalized preferences and
  positive preference support for every positively predicted outcome.

## Not yet proved

* Concrete numeric policy-ordering examples.
-/

namespace DarkTower.WarMachine.LifecycleTurnEFE

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.Holes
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

private theorem mul_log_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y * Real.log (x * y) =
      y * (x * Real.log x) + x * (y * Real.log y) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases hy.eq_or_lt with rfl | hy
  · simp
  rw [Real.log_mul hx.ne' hy.ne']
  ring

private theorem likelihood_value_sum (truth : ClaimTruth) :
    ∑ value, instrumentLikelihood instrument truth value = 1 := by
  have hv : (Finset.univ : Finset ObservationValue) =
      {.passingWitness,.recordedMismatch} := by decide
  rw [hv]
  cases truth <;> simp [instrumentLikelihood]

private theorem likelihood_value_nonneg (truth : ClaimTruth) (value : ObservationValue) :
    0 ≤ instrumentLikelihood instrument truth value := by
  have hp : (0 : ℝ) ≤ instrument.reliability.probability := by
    exact_mod_cast le_trans (by norm_num : (0:ℚ) ≤ 1/2) instrument.reliability.informative.le
  have h1 : (instrument.reliability.probability : ℝ) ≤ 1 := by
    exact_mod_cast instrument.reliability.atMostOne
  cases truth <;> cases value <;> simp [instrumentLikelihood, hp, sub_nonneg.mpr h1]

private theorem reading_entropy (truth : ClaimTruth) :
    -∑ value, instrumentLikelihood instrument truth value *
        Real.log (instrumentLikelihood instrument truth value) = instrumentEntropy instrument := by
  have hv : (Finset.univ : Finset ObservationValue) =
      {.passingWitness,.recordedMismatch} := by decide
  rw [hv]
  cases truth <;>
    simp [instrumentLikelihood, instrumentEntropy,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, neg_mul]
  · ring
  · ring

/-- A probed product likelihood has entropy equal to reading entropy plus
attempt-cost entropy, including cost buckets of mass zero. -/
theorem attempt_rowEntropy (truth : ClaimTruth) :
    rowEntropy (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (truth,.probed) = instrumentEntropy instrument + massEntropy attemptCostMass := by
  rw [rowEntropy]
  rw [Fintype.sum_prod_type]
  have ho : (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} := by decide
  rw [ho]
  simp [M, forwardModel, LifecycleTurnModel.likelihood, adapterLikelihood]
  have hac : ∀ k, (0 : ℝ) ≤ attemptCostMass k := by
    intro k
    exact_mod_cast ha0 k
  simp_rw [mul_log_mul _ _ (likelihood_value_nonneg instrument truth _)
    (hac _)]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hc : (∑ k, (attemptCostMass k : ℝ)) = 1 := by exact_mod_cast ha1
  rw [hc]
  have hl := reading_entropy instrument truth
  have hv : (Finset.univ : Finset ObservationValue) =
      {.passingWitness,.recordedMismatch} := by decide
  rw [hv] at hl
  simp at hl
  have hs := likelihood_value_sum instrument truth
  rw [hv] at hs
  simp at hs
  simp [massEntropy]
  linear_combination hl - (∑ k, (attemptCostMass k : ℝ) *
    Real.log (attemptCostMass k)) * hs

theorem attempt_stepAmbiguity_eq_entropies :
    stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos attemptPolicy) 1 =
      instrumentEntropy instrument + massEntropy attemptCostMass := by
  rw [attempt_stepAmbiguity_closed instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1]
  rw [attempt_rowEntropy instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1,
    attempt_rowEntropy instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
  ring

theorem attempt_stepAmbiguity_gt_costEntropy
    (hperfect : instrument.reliability.probability < 1) :
    massEntropy attemptCostMass <
      stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1 := by
  rw [attempt_stepAmbiguity_eq_entropies instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1]
  exact lt_add_of_pos_left _ (instrumentEntropy_pos_of_lt_one instrument hperfect)

theorem attempt_stepAmbiguity_eq_costEntropy_of_perfect
    (hperfect : instrument.reliability.probability = 1) :
    stepAmbiguity (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos attemptPolicy) 1 = massEntropy attemptCostMass := by
  rw [attempt_stepAmbiguity_eq_entropies instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1,
    instrumentEntropy_eq_zero_of_eq_one instrument hperfect, zero_add]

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

/-! ## Q2: information gain through the existing `CascadeEFE.information` -/

noncomputable def truthPrior : ProbabilityKernel Unit ClaimTruth :=
  CascadeEFE.finiteKernel (fun _ truth => match truth with
    | .holds => b | .fails => 1-b)
    (by intro _ truth; cases truth
        · simp; exact_mod_cast hb0
        · simp
          have h : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
          exact h)
    (by intro; have hu : (Finset.univ : Finset ClaimTruth) = {.holds,.fails} := by decide
        rw [hu]; simp)

noncomputable def attemptInformationKernel : ProbabilityKernel ClaimTruth SliceObservation :=
  CascadeEFE.finiteKernel
    (fun truth observation => likelihood instrument attemptCostMass returnCostMass
      (truth,.probed) observation)
    (by intro truth observation
        exact likelihood_nonneg instrument attemptCostMass returnCostMass ha0 hr0
          (truth,.probed) observation)
    (by intro truth
        exact likelihood_rowsum_probed instrument attemptCostMass returnCostMass ha1 truth)

noncomputable def returnInformationKernel : ProbabilityKernel ClaimTruth SliceObservation :=
  CascadeEFE.finiteKernel
    (fun truth observation => likelihood instrument attemptCostMass returnCostMass
      (truth,.notProbed) observation)
    (by intro truth observation
        exact likelihood_nonneg instrument attemptCostMass returnCostMass ha0 hr0
          (truth,.notProbed) observation)
    (by intro truth
        exact likelihood_rowsum_notProbed instrument attemptCostMass returnCostMass hr1 truth)

noncomputable def attemptInformation : ℝ :=
  CascadeEFE.information (truthPrior b hb0 hb1)
    (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0)

noncomputable def returnInformation : ℝ :=
  CascadeEFE.information (truthPrior b hb0 hb1)
    (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1)

/-! ### Q2d: the information kernels are the generic one-step kernels -/

/-- B1: pushing the truth prior through the attempt information kernel is
the generic trial's step-1 predicted observation distribution. -/
theorem attempt_push_eq_predictedOutcome :
    (CascadeEFE.push (truthPrior b hb0 hb1)
      (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0)).mass () =
      predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1 := by
  funext o
  rw [attempt_predictedOutcome instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1]
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  change (∑ x : ClaimTruth,
      (truthPrior b hb0 hb1).mass () x *
        (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0).mass x o) = _
  rw [hu]
  simp [CascadeEFE.push, CascadeEFE.finiteKernel, truthPrior, attemptInformationKernel,
    attemptPrediction, state_univ, initial]
  ring

/-- B1: pushing the truth prior through the return information kernel is
the generic trial's step-1 predicted observation distribution. -/
theorem return_push_eq_predictedOutcome :
    (CascadeEFE.push (truthPrior b hb0 hb1)
      (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1)).mass () =
      predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1 := by
  funext o
  rw [return_predictedOutcome instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    b hb0 hb1]
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  change (∑ x : ClaimTruth,
      (truthPrior b hb0 hb1).mass () x *
        (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1).mass x o) = _
  rw [hu]
  simp [CascadeEFE.push, CascadeEFE.finiteKernel, truthPrior, returnInformationKernel,
    returnPrediction, state_univ, initial]
  ring

/-- B2: deterministic probing transports the truth prior to the two probed
slice states, so kernel ambiguity is exactly generic step ambiguity. -/
theorem attempt_ambiguity_eq_stepAmbiguity :
    CascadeEFE.ambiguity (truthPrior b hb0 hb1)
      (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0) =
      stepAmbiguity
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1 := by
  rw [attempt_stepAmbiguity_closed instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1]
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  unfold CascadeEFE.ambiguity
  rw [hu]
  simp [truthPrior, attemptInformationKernel, CascadeEFE.finiteKernel,
    CascadeEFE.entropy_eq, rowEntropy, M, forwardModel]
  ring

/-- B2: deterministic return transports the truth prior to the two not-probed
slice states, so kernel ambiguity is exactly generic step ambiguity. -/
theorem return_ambiguity_eq_stepAmbiguity :
    CascadeEFE.ambiguity (truthPrior b hb0 hb1)
      (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1) =
      stepAmbiguity
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1 := by
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  unfold CascadeEFE.ambiguity stepAmbiguity
  rw [hu]
  simp [truthPrior, returnInformationKernel, CascadeEFE.finiteKernel,
    CascadeEFE.entropy_eq, rowEntropy, rolloutState, policySeq, returnPolicy,
    M, forwardModel, LifecycleTurnModel.transition, initial, state_univ]

/-- The declared step-1 preference as the normalized finite kernel required by
`CascadeEFE.risk` and `CascadeEFE.step_decomposition`. -/
noncomputable def preferenceKernel (hnormal : NormalizedAtOne preference) :
    ProbabilityKernel Unit SliceObservation :=
  CascadeEFE.finiteKernel (fun _ o => preference.mass 1 o)
    (by intro _ o; exact preference.nonneg 1 o) (by intro; exact hnormal)

/-- B3: support of every positive prediction, together with declared
preference nonnegativity, is exactly the admissibility obligation for the
normalized preference kernel. -/
theorem riskAdmissible_of_support (prediction : SliceObservation → ℝ)
    (q : ProbabilityKernel Unit SliceObservation)
    (hq : q.mass () = prediction)
    (hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference prediction) :
    PreferenceRiskSeparation.riskAdmissible q (preferenceKernel preference hnormal) := by
  intro _ o _ hqo
  have hpred : 0 < prediction o := by
    rw [← hq]
    exact lt_of_le_of_ne (q.nonnegative () o) (Ne.symm hqo)
  have hne := hsupport o hpred
  exact lt_of_le_of_ne (preference.nonneg 1 o) (Ne.symm hne)

/-- B3: once finite support excludes the `⊤` branch, generic step risk is the
same finite KL risk used by `CascadeEFE.step_decomposition`. -/
theorem stepRisk_eq_cascadeRisk
    (M' : ForwardModel SliceState SliceObservation SliceAction)
    (σ : ℕ → SliceAction) (q : ProbabilityKernel Unit SliceObservation)
    (hq : q.mass () = predictedOutcome M' σ 1)
    (hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference (predictedOutcome M' σ 1)) :
    stepRisk M' σ 1 (preference.mass 1) =
      (CascadeEFE.risk q (preferenceKernel preference hnormal)
        (riskAdmissible_of_support preference (predictedOutcome M' σ 1) q hq
          hnormal hsupport) : EReal) := by
  unfold stepRisk CascadeEFE.risk
  rw [if_neg]
  · norm_cast
    apply Finset.sum_congr rfl
    intro o _
    rw [hq]
    by_cases hz : predictedOutcome M' σ 1 o = 0
    · simp [hz, CascadeEFE.klTerm]
    · have hp : 0 < predictedOutcome M' σ 1 o :=
        lt_of_le_of_ne (predictedOutcome_nonneg M' σ 1 o) (Ne.symm hz)
      simp [hp, hz, CascadeEFE.klTerm, preferenceKernel, CascadeEFE.finiteKernel]
  · push_neg
    intro o ho
    exact hsupport o ho

/-- B4: the built trial's generic one-step expected free energy for attempting
is pragmatic cost minus the information carried by its actual observation
kernel. Initial evidence makes generic perception defined; normalization and
support discharge the finite-risk admission. -/
theorem attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1)) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).expectedFreeEnergy (initialObservations k₀) attemptPolicy 0 =
      (CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0))
          (preferenceKernel preference hnormal) -
        attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0
          b hb0 hb1 : ℝ) := by
  let q := CascadeEFE.push (truthPrior b hb0 hb1)
    (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0)
  let c := preferenceKernel preference hnormal
  have hq : q.mass () = predictedOutcome
      (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos attemptPolicy) 1 :=
    attempt_push_eq_predictedOutcome instrument attemptCostMass returnCostMass
      ha0 ha1 hr0 hr1 b hb0 hb1
  have hadm : PreferenceRiskSeparation.riskAdmissible q c :=
    riskAdmissible_of_support preference _ q hq hnormal hsupport
  rw [attempt_expectedFreeEnergy instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀]
  rw [stepRisk_eq_cascadeRisk preference _ _ q hq hnormal hsupport]
  rw [← attempt_ambiguity_eq_stepAmbiguity instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1]
  rw [← EReal.coe_add]
  change (CascadeEFE.stepG (truthPrior b hb0 hb1)
    (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0)
    c hadm : EReal) = _
  rw [CascadeEFE.step_decomposition]
  rfl

/-- B4: the built trial's generic one-step expected free energy for returning
is pragmatic cost minus the (zero) return information. -/
theorem return_expectedFreeEnergy_eq_pragmaticCost_sub_information
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1)) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).expectedFreeEnergy (initialObservations k₀) returnPolicy 0 =
      (CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
          (preferenceKernel preference hnormal) -
        returnInformation instrument attemptCostMass returnCostMass ha0 hr0 hr1
          b hb0 hb1 : ℝ) := by
  let q := CascadeEFE.push (truthPrior b hb0 hb1)
    (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1)
  let c := preferenceKernel preference hnormal
  have hq : q.mass () = predictedOutcome
      (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (policySeq Nat.one_pos returnPolicy) 1 :=
    return_push_eq_predictedOutcome instrument attemptCostMass returnCostMass
      ha0 ha1 hr0 hr1 b hb0 hb1
  have hadm : PreferenceRiskSeparation.riskAdmissible q c :=
    riskAdmissible_of_support preference _ q hq hnormal hsupport
  rw [return_expectedFreeEnergy instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀]
  rw [stepRisk_eq_cascadeRisk preference _ _ q hq hnormal hsupport]
  rw [← return_ambiguity_eq_stepAmbiguity instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1]
  rw [← EReal.coe_add]
  change (CascadeEFE.stepG (truthPrior b hb0 hb1)
    (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1)
    c hadm : EReal) = _
  rw [CascadeEFE.step_decomposition]
  rfl

theorem attemptInformation_nonnegative :
    0 ≤ attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 :=
  CascadeEFE.information_nonnegative _ _

/-- Q2c-i: attempt information is the entropy of the mixed instrument report
minus the instrument's conditional entropy.  The truth-independent attempt
cost entropy cancels from the two sides. -/
theorem attemptInformation_eq_binEntropy_sub_instrumentEntropy
    (hr1' : ∑ k, returnCostMass k = 1) :
    attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 =
      Real.binEntropy
        ((b : ℝ) * instrument.reliability.probability +
          (1 - b : ℝ) * (1 - instrument.reliability.probability)) -
        instrumentEntropy instrument := by
  rw [attemptInformation, CascadeEFE.information_entropy_identity]
  rw [attempt_ambiguity_eq_stepAmbiguity instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1' b hb0 hb1]
  rw [attempt_stepAmbiguity_eq_entropies instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1' b hb0 hb1]
  have hp0 : (0 : ℝ) ≤ instrument.reliability.probability := by
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2)
      instrument.reliability.informative.le
  have hp1 : (instrument.reliability.probability : ℝ) ≤ 1 := by
    exact_mod_cast instrument.reliability.atMostOne
  have hb0' : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  have hb1' : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  let p : ℝ := (b : ℝ) * instrument.reliability.probability +
    (1 - b : ℝ) * (1 - instrument.reliability.probability)
  have hp : 0 ≤ p := add_nonneg (mul_nonneg hb0' hp0)
    (mul_nonneg (sub_nonneg.mpr hb1') (sub_nonneg.mpr hp1))
  have hp_le : p ≤ 1 := by
    dsimp [p]
    nlinarith
  rw [CascadeEFE.entropy_eq, attempt_push_eq_predictedOutcome instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 hr1' b hb0 hb1]
  simp_rw [attempt_predictedOutcome instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1' b hb0 hb1]
  rw [Fintype.sum_prod_type]
  have ho : (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} := by decide
  rw [ho]
  have hac : ∀ k, (0 : ℝ) ≤ attemptCostMass k := by
    intro k; exact_mod_cast ha0 k
  have hc : (∑ k, (attemptCostMass k : ℝ)) = 1 := by exact_mod_cast ha1
  have hnone (k : CostBucket) :
      attemptPrediction instrument attemptCostMass returnCostMass b (none, k) = 0 := by
    simp [attemptPrediction, state_univ, LifecycleTurnModel.likelihood, adapterLikelihood]
  have hpass (k : CostBucket) :
      attemptPrediction instrument attemptCostMass returnCostMass b
        (some .passingWitness, k) = p * attemptCostMass k := by
    simp [attemptPrediction, state_univ, LifecycleTurnModel.likelihood,
      adapterLikelihood, instrumentLikelihood, p]
    ring
  have hmismatch (k : CostBucket) :
      attemptPrediction instrument attemptCostMass returnCostMass b
        (some .recordedMismatch, k) = (1 - p) * attemptCostMass k := by
    simp [attemptPrediction, state_univ, LifecycleTurnModel.likelihood,
      adapterLikelihood, instrumentLikelihood, p]
    ring
  simp [hnone, hpass, hmismatch]
  simp_rw [mul_log_mul _ _ hp (hac _),
    mul_log_mul _ _ (sub_nonneg.mpr hp_le) (hac _)]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hc]
  simp [massEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog]
  ring

/-- Q2c-ii: every nondegenerate truth prior gains strictly positive
information from the informative instrument.  This covers both imperfect
reliability and the endpoint of perfect reliability. -/
theorem attemptInformation_pos (hr1norm : ∑ k, returnCostMass k = 1)
    (hbpos : 0 < b) (hblt : b < 1) :
    0 < attemptInformation instrument attemptCostMass returnCostMass
      ha0 ha1 hr0 b hb0 hb1 := by
  have hr0' : (0 : ℝ) ≤ instrument.reliability.probability := by
    exact_mod_cast le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2)
      instrument.reliability.informative.le
  have hr1' : (instrument.reliability.probability : ℝ) ≤ 1 := by
    exact_mod_cast instrument.reliability.atMostOne
  have hbpos' : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hblt' : (b : ℝ) < 1 := by exact_mod_cast hblt
  have hne : (instrument.reliability.probability : ℝ) ≠
      1 - instrument.reliability.probability := by
    intro h
    have hq : instrument.reliability.probability =
        1 - instrument.reliability.probability := by exact_mod_cast h
    linarith [instrument.reliability.informative]
  have hc := Real.strictConcave_binEntropy.2
    ⟨hr0', hr1'⟩ ⟨sub_nonneg.mpr hr1', by linarith⟩ hne
    hbpos' (sub_pos.mpr hblt') (by ring : (b : ℝ) + (1 - b) = 1)
  simp only [smul_eq_mul, Real.binEntropy_one_sub] at hc
  have hweighted :
      (b : ℝ) * Real.binEntropy instrument.reliability.probability +
        (1 - b : ℝ) * Real.binEntropy instrument.reliability.probability =
        Real.binEntropy instrument.reliability.probability := by ring
  rw [hweighted] at hc
  rw [attemptInformation_eq_binEntropy_sub_instrumentEntropy instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 hr1norm]
  unfold instrumentEntropy
  linarith

/-- Q2a: returning is state-independent, hence conveys zero information about
claim truth for every prior `b`. -/
theorem returnInformation_eq_zero :
    returnInformation instrument attemptCostMass returnCostMass ha0 hr0 hr1 b hb0 hb1 = 0 := by
  let q := truthPrior b hb0 hb1
  let a := returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1
  have hind : ∀ truth observation, a.mass truth observation = a.mass .holds observation := by
    intro truth observation
    rcases observation with ⟨value, cost⟩
    cases truth <;> cases value <;>
      simp [a, returnInformationKernel, CascadeEFE.finiteKernel,
        LifecycleTurnModel.likelihood, adapterLikelihood]
  have hrow : ∀ truth, a.mass truth = a.mass .holds := by
    intro truth
    funext observation
    exact hind truth observation
  unfold returnInformation
  rw [CascadeEFE.information_entropy_identity]
  have hpush : (CascadeEFE.push q a).mass () = a.mass .holds := by
    funext observation
    simp only [CascadeEFE.push, CascadeEFE.finiteKernel]
    simp_rw [hind]
    rw [← Finset.sum_mul, CascadeEFE.kernel_sum]
    rw [one_mul]
  rw [hpush]
  unfold CascadeEFE.ambiguity
  change CascadeEFE.entropy (a.mass .holds) -
    ∑ s, q.mass () s * CascadeEFE.entropy (a.mass s) = 0
  simp_rw [hrow]
  rw [← Finset.sum_mul, CascadeEFE.kernel_sum]
  ring

/-- For return-to-operator the information term vanishes, leaving only
pragmatic cost in the generic expected free energy. -/
theorem return_expectedFreeEnergy_eq_pragmaticCost
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hsupport : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1)) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).expectedFreeEnergy (initialObservations k₀) returnPolicy 0 =
      (CascadeEFE.pragmaticCost
        (CascadeEFE.push (truthPrior b hb0 hb1)
          (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
        (preferenceKernel preference hnormal) : ℝ) := by
  rw [return_expectedFreeEnergy_eq_pragmaticCost_sub_information instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
    k₀ hk₀ hnormal hsupport]
  rw [returnInformation_eq_zero instrument attemptCostMass returnCostMass
    ha0 hr0 hr1 b hb0 hb1, sub_zero]

/-- Q3: the difference of the two generic trial expected free energies is the
difference of pragmatic costs, less the information gained by attempting. -/
theorem attempt_sub_return_expectedFreeEnergy
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hattempt : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1))
    (hreturn : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1)) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).expectedFreeEnergy (initialObservations k₀) attemptPolicy 0 -
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).expectedFreeEnergy (initialObservations k₀) returnPolicy 0 =
      (((CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0))
          (preferenceKernel preference hnormal) -
        CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
          (preferenceKernel preference hnormal)) -
        attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0
          b hb0 hb1 : ℝ) : EReal) := by
  rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
    k₀ hk₀ hnormal hattempt]
  rw [return_expectedFreeEnergy_eq_pragmaticCost instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀ hnormal hreturn]
  norm_cast
  ring

/-- Q5a: information outweighing the attempt policy's excess pragmatic cost
makes the generic trial prefer attempting. -/
theorem attempt_expectedFreeEnergy_lt_return
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hattempt : SupportsPrediction preference
      (predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1))
    (hreturn : SupportsPrediction preference
      (predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1))
    (hcost : CascadeEFE.pragmaticCost
        (CascadeEFE.push (truthPrior b hb0 hb1)
          (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0))
        (preferenceKernel preference hnormal) -
      CascadeEFE.pragmaticCost
        (CascadeEFE.push (truthPrior b hb0 hb1)
          (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
        (preferenceKernel preference hnormal) <
      attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) attemptPolicy 0 <
      (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0 := by
  rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
    k₀ hk₀ hnormal hattempt]
  rw [return_expectedFreeEnergy_eq_pragmaticCost instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀ hnormal hreturn]
  norm_cast
  linarith

/-- Q5b: excess pragmatic attempt cost outweighing information makes the
generic trial prefer returning to the operator. -/
theorem return_expectedFreeEnergy_lt_attempt
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hattempt : SupportsPrediction preference
      (predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1))
    (hreturn : SupportsPrediction preference
      (predictedOutcome (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1))
    (hcost : attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 <
      CascadeEFE.pragmaticCost
        (CascadeEFE.push (truthPrior b hb0 hb1)
          (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0))
        (preferenceKernel preference hnormal) -
      CascadeEFE.pragmaticCost
        (CascadeEFE.push (truthPrior b hb0 hb1)
          (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
        (preferenceKernel preference hnormal)) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0 <
      (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) attemptPolicy 0 := by
  rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information instrument
    attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
    k₀ hk₀ hnormal hattempt]
  rw [return_expectedFreeEnergy_eq_pragmaticCost instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀ hnormal hreturn]
  norm_cast
  linarith

/-! ## Q4: the first-turn policy posterior -/

/-- Positive initial evidence makes first-turn variational free energy finite
and common to every policy, so the generic posterior is exactly its `F = 0`
policy prior and is decided only by generic expected free energy. -/
theorem policyPosterior_zero_eq_policyPrior (β : PolicyPrecision.PolicyTemperature)
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (π : Policy SliceAction 1) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).policyPosterior (initialObservations k₀) β 0 π =
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).policyPrior (initialObservations k₀) β 0 π := by
  let x := X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
  let s := initialBeliefAsBelief
    (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
  have hbelief (ρ : Policy SliceAction 1) :
      x.beliefUnder (initialObservations k₀) ρ 0 = some s := by
    rw [Trial.beliefUnder_zero x (initialObservations k₀) ρ attemptPolicy]
    exact step_zero_belief_eq_initial instrument attemptCostMass returnCostMass
      ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀
  let c : ℝ := -Real.log (observationProbability x.gen.model.A noTransition
    ((initialObservations k₀) 0) x.gen.model.q₀)
  have hF (ρ : Policy SliceAction 1) :
      x.freeEnergy (initialObservations k₀) ρ 0 = (c : EReal) := by
    change x.stepFreeEnergy (initialObservations k₀) ρ 0 = (c : EReal)
    exact Trial.stepFreeEnergy_zero x (initialObservations k₀) ρ (hbelief ρ)
  unfold Trial.policyPosterior Trial.policyPrior
  rw [show (fun ρ => x.freeEnergy (initialObservations k₀) ρ 0) =
      fun _ => (c : EReal) by funext ρ; exact hF ρ]
  exact extendedPolicyPosterior_const β x.gen.E c
    (fun ρ => x.expectedFreeEnergy (initialObservations k₀) ρ 0) π

/-- With the built trial's uniform habit, the exact generic posterior is the
two-way softmax of the attempt and return generic `G` values. -/
theorem policyPosterior_zero_eq_two_G_softmax (β : PolicyPrecision.PolicyTemperature)
    (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (π : Policy SliceAction 1) :
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
      preference).policyPosterior (initialObservations k₀) β 0 π =
      EReal.exp (-((PolicyPrecision.policyPrecision β : EReal) *
        (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
          preference).expectedFreeEnergy (initialObservations k₀) π 0)) /
      (EReal.exp (-((PolicyPrecision.policyPrecision β : EReal) *
          (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
            preference).expectedFreeEnergy (initialObservations k₀) attemptPolicy 0)) +
       EReal.exp (-((PolicyPrecision.policyPrecision β : EReal) *
          (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
            preference).expectedFreeEnergy (initialObservations k₀) returnPolicy 0))) := by
  rw [policyPosterior_zero_eq_policyPrior instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference β k₀ hk₀ π]
  let x := X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference
  have hpol : (Finset.univ : Finset (Policy SliceAction 1)) =
      {attemptPolicy, returnPolicy} := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h : ρ 0
    · apply Or.inl
      funext j
      fin_cases j
      exact h
    · apply Or.inr
      funext j
      fin_cases j
      exact h
  have hne : attemptPolicy ≠ returnPolicy := by
    intro h
    have := congrFun h 0
    simp [attemptPolicy, returnPolicy] at this
  unfold Trial.policyPrior extendedPolicyPosterior extendedPolicyWeight
  rw [hpol]
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  simp [x, X, trial, generativeModel, Habit.uniform]

theorem attemptInformation_eq_zero_of_prior_zero (hzero : b = 0) :
    attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 = 0 := by
  subst b
  let q := truthPrior (0 : ℚ) hb0 hb1
  let a := attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0
  unfold attemptInformation
  rw [CascadeEFE.information_entropy_identity]
  have hpush : (CascadeEFE.push q a).mass () = a.mass .fails := by
    funext observation
    simp only [q, truthPrior, a, CascadeEFE.push, CascadeEFE.finiteKernel]
    have hu : (Finset.univ : Finset ClaimTruth) = {.holds,.fails} := by decide
    rw [hu]
    simp
  rw [hpush]
  unfold CascadeEFE.ambiguity
  change CascadeEFE.entropy (a.mass .fails) -
    ∑ s, q.mass () s * CascadeEFE.entropy (a.mass s) = 0
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds,.fails} := by decide
  rw [hu]
  simp [q, truthPrior, CascadeEFE.finiteKernel]

theorem attemptInformation_eq_zero_of_prior_one (hone : b = 1) :
    attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0 b hb0 hb1 = 0 := by
  subst b
  let q := truthPrior (1 : ℚ) hb0 hb1
  let a := attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0
  unfold attemptInformation
  rw [CascadeEFE.information_entropy_identity]
  have hpush : (CascadeEFE.push q a).mass () = a.mass .holds := by
    funext observation
    simp only [q, truthPrior, a, CascadeEFE.push, CascadeEFE.finiteKernel]
    have hu : (Finset.univ : Finset ClaimTruth) = {.holds,.fails} := by decide
    rw [hu]
    simp
  rw [hpush]
  unfold CascadeEFE.ambiguity
  change CascadeEFE.entropy (a.mass .holds) -
    ∑ s, q.mass () s * CascadeEFE.entropy (a.mass s) = 0
  have hu : (Finset.univ : Finset ClaimTruth) = {.holds,.fails} := by decide
  rw [hu]
  simp [q, truthPrior, CascadeEFE.finiteKernel]

end DarkTower.WarMachine.LifecycleTurnEFE
