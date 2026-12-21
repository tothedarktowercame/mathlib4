import DarkTower.WarMachine.LifecycleTurnModel

/-! # Perception for the first lifecycle slice

This module identifies the adapter's claim update with the generic exact
Bayes update.  `Trial.beliefUnder` uses `bayesUpdate` after predicting through
the policy's action; the lemmas below expose that one-step calculation.
-/

namespace DarkTower.WarMachine.LifecycleTurnPerception

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel

variable (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
  (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
  (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
  (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

abbrev M := forwardModel instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1

private theorem state_univ : (Finset.univ : Finset SliceState) =
    {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide

private theorem predicted_attempt (state : SliceState) :
    predictedState (LifecycleTurnModel.transition .attempt) (initial b) state =
      match state with
      | (truth, .probed) => initial b (truth, .notProbed)
      | (_, .notProbed) => 0 := by
  rcases state with ⟨truth, probe⟩
  cases truth <;> cases probe <;>
    simp [predictedState, LifecycleTurnModel.transition, initial, state_univ]

private theorem predicted_return (state : SliceState) :
    predictedState (LifecycleTurnModel.transition .returnToOperator) (initial b) state =
      match state with
      | (truth, .notProbed) => initial b (truth, .notProbed)
      | (_, .probed) => 0 := by
  rcases state with ⟨truth, probe⟩
  cases truth <;> cases probe <;>
    simp [predictedState, LifecycleTurnModel.transition, initial, state_univ]

private theorem attempt_evidence (v : ObservationValue) (k : CostBucket) :
    observationProbability (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).A
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .attempt)
      (some v, k) (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)).p =
      (attemptCostMass k : ℝ) *
        (instrumentLikelihood instrument .holds v * b +
          instrumentLikelihood instrument .fails v * (1 - b)) := by
  simp only [observationProbability]
  simp_rw [state_univ]
  simp [M, forwardModel, observationProbability,
    LifecycleTurnModel.likelihood,
    adapterLikelihood, initialBeliefAsBelief, initial,
    predicted_attempt b]
  ring

private theorem return_evidence (k : CostBucket) :
    observationProbability (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).A
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .returnToOperator)
      (none, k) (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)).p =
      returnCostMass k := by
  simp only [observationProbability]
  simp_rw [state_univ]
  simp [M, forwardModel, observationProbability,
    LifecycleTurnModel.likelihood,
    adapterLikelihood, initialBeliefAsBelief, initial,
    predicted_return b]
  ring

/-- T1: the generic update after an attempt has the adapter's posterior claim mass. -/
theorem attempt_posterior_claim (v : ObservationValue) (k : CostBucket)
    (hk : 0 < attemptCostMass k)
    (he : 0 < instrumentLikelihood instrument .holds v * b +
      instrumentLikelihood instrument .fails v * (1 - b)) :
    ∃ q, bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .attempt)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg _)
        (some v, k) (initialBeliefAsBelief
          (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) = bayesClaim instrument v b := by
  let m := M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
  have hprob : observationProbability m.A (m.B .attempt) (some v, k)
      (initialBeliefAsBelief m).p ≠ 0 := by
    rw [attempt_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
    exact mul_ne_zero (by exact_mod_cast ne_of_gt hk) (ne_of_gt he)
  cases hq : bayesUpdate m (m.B .attempt) (m.B_nonneg _) (some v, k)
      (initialBeliefAsBelief m) with
  | none => exact (hprob ((bayesUpdate_eq_none_iff m _ _ _ _).mp hq)).elim
  | some q =>
    refine ⟨q, by simpa using hq, ?_⟩
    have hp := bayesUpdate_eq_some m (m.B .attempt) (m.B_nonneg _)
      (some v, k) (initialBeliefAsBelief m) q hq
    rw [exactBeliefUpdate_def] at hp
    unfold ExactBeliefTrajectory.exactUpdate at hp
    rw [if_neg hprob] at hp
    injection hp with hp
    rw [← hp]
    rw [attempt_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
    simp only [predictedState]
    simp_rw [state_univ]
    simp [m, forwardModel, LifecycleTurnModel.transition, LifecycleTurnModel.likelihood,
      adapterLikelihood, initialBeliefAsBelief, initial, bayesClaim,
      ]
    field_simp

/-- T2: positive cost mass cancels from the generic posterior. -/
theorem attempt_posterior_cost_independent (v : ObservationValue) (k₁ k₂ : CostBucket)
    (hk₁ : 0 < attemptCostMass k₁) (hk₂ : 0 < attemptCostMass k₂)
    (he : 0 < instrumentLikelihood instrument .holds v * b +
      instrumentLikelihood instrument .fails v * (1 - b)) :
    ∃ q₁ q₂,
      bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .attempt)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg _)
        (some v, k₁) (initialBeliefAsBelief
          (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = some q₁ ∧
      bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .attempt)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg _)
        (some v, k₂) (initialBeliefAsBelief
          (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = some q₂ ∧
      q₁.p (.holds, .probed) + q₁.p (.holds, .notProbed) =
        q₂.p (.holds, .probed) + q₂.p (.holds, .notProbed) := by
  obtain ⟨q₁, hq₁, hm₁⟩ := attempt_posterior_claim instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 v k₁ hk₁ he
  obtain ⟨q₂, hq₂, hm₂⟩ := attempt_posterior_claim instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 v k₂ hk₂ he
  exact ⟨q₁, q₂, hq₁, hq₂, hm₁.trans hm₂.symm⟩

/-- T3: a return observation carries no information about claim truth. -/
theorem return_posterior_claim (k : CostBucket) (hk : 0 < returnCostMass k) :
    ∃ q, bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .returnToOperator)
        ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg _)
        (none, k) (initialBeliefAsBelief
          (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = some q ∧
      q.p (.holds, .notProbed) + q.p (.holds, .probed) = b := by
  let m := M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1
  have hprob : observationProbability m.A (m.B .returnToOperator) (none, k)
      (initialBeliefAsBelief m).p ≠ 0 := by
    rw [return_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
    exact_mod_cast ne_of_gt hk
  cases hq : bayesUpdate m (m.B .returnToOperator) (m.B_nonneg _) (none, k)
      (initialBeliefAsBelief m) with
  | none => exact (hprob ((bayesUpdate_eq_none_iff m _ _ _ _).mp hq)).elim
  | some q =>
    refine ⟨q, by simpa using hq, ?_⟩
    have hp := bayesUpdate_eq_some m (m.B .returnToOperator) (m.B_nonneg _)
      (none, k) (initialBeliefAsBelief m) q hq
    rw [exactBeliefUpdate_def] at hp
    unfold ExactBeliefTrajectory.exactUpdate at hp
    rw [if_neg hprob] at hp
    injection hp with hp
    rw [← hp]
    rw [return_evidence instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1]
    simp only [predictedState]
    simp_rw [state_univ]
    simp [m, forwardModel, LifecycleTurnModel.transition, LifecycleTurnModel.likelihood,
      adapterLikelihood, initialBeliefAsBelief, initial,
      ]
    field_simp

/-- T4a: `none` after attempt has zero evidence and generic perception refuses it. -/
theorem impossible_none_after_attempt (k : CostBucket) :
    bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .attempt)
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg .attempt)
      (none, k) (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = none := by
  rw [bayesUpdate_eq_none_iff]
  simp only [observationProbability]
  simp_rw [state_univ]
  simp [M, forwardModel, observationProbability,
    LifecycleTurnModel.likelihood,
    adapterLikelihood, initialBeliefAsBelief, initial,
    predicted_attempt b]

/-- T4b: an instrument value after return has zero evidence and generic perception refuses it. -/
theorem impossible_value_after_return (v : ObservationValue) (k : CostBucket) :
    bayesUpdate (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B .returnToOperator)
      ((M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1).B_nonneg .returnToOperator)
      (some v, k) (initialBeliefAsBelief
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)) = none := by
  rw [bayesUpdate_eq_none_iff]
  simp only [observationProbability]
  simp_rw [state_univ]
  simp [M, forwardModel, observationProbability,
    LifecycleTurnModel.likelihood,
    adapterLikelihood, initialBeliefAsBelief, initial,
    predicted_return b]

/-- T5: an adapter transition and generic perception compute the same observed-residual belief. -/
theorem adapter_transition_agrees (before after : LifecycleState) (o : ResidualObservation)
    (htransition : ClaimBeliefTransition before after o)
    (hbounded : ClaimBeliefsBounded before)
    (hk : 0 < attemptCostMass o.cost) :
    ∃ q, bayesUpdate
        (M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2)
        ((M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2).B .attempt)
        ((M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2).B_nonneg _)
        (some o.value, o.cost)
        (initialBeliefAsBelief (M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) = after.claimBelief o.residual := by
  obtain ⟨q, hq, hm⟩ := attempt_posterior_claim o.instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 (before.claimBelief o.residual) (hbounded o.residual).1
    (hbounded o.residual).2 o.value o.cost hk htransition.1
  exact ⟨q, hq, hm.trans htransition.2.1.symm⟩

/-- T5 in click-record form: the observed residual belief retained by the
adapter is the mass computed by generic perception. -/
theorem click_transition_agrees (c : LifecycleClickFacts) (o : ResidualObservation)
    (_hreceived : c.received = .observed o)
    (htransition : ClaimBeliefTransition c.before c.after o)
    (hbounded : ClaimBeliefsBounded c.before)
    (hk : 0 < attemptCostMass o.cost) :
    ∃ q, bayesUpdate
        (M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (c.before.claimBelief o.residual) (hbounded o.residual).1 (hbounded o.residual).2)
        ((M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (c.before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2).B .attempt)
        ((M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (c.before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2).B_nonneg .attempt)
        (some o.value, o.cost)
        (initialBeliefAsBelief (M o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1
          (c.before.claimBelief o.residual) (hbounded o.residual).1
          (hbounded o.residual).2)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) = c.after.claimBelief o.residual := by
  exact adapter_transition_agrees attemptCostMass returnCostMass ha0 ha1 hr0 hr1
    c.before c.after o htransition hbounded hk

namespace Numeric

def numericInstrument : Instrument :=
  LifecycleTurn.Examples.instrument (9/10) (by norm_num) (by norm_num)
def costMass (_ : CostBucket) : ℚ := 1/4
theorem costMass_nonneg : ∀ k, 0 ≤ costMass k := by intro; norm_num [costMass]
theorem costMass_sum : ∑ k, costMass k = 1 := by
  have hu : (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} := by decide
  rw [hu]
  have hc : ({.low,.medium,.high,.overBudget} : Finset CostBucket).card = 4 := by decide
  simp only [costMass, Finset.sum_const, hc]
  norm_num

/-- A fully numeric generic update: prior `1/2`, reliability `9/10`, and a
passing witness produce posterior claim mass `9/10`. -/
theorem passingWitness_posterior :
    ∃ q, bayesUpdate
        (M numericInstrument costMass costMass costMass_nonneg costMass_sum
          costMass_nonneg costMass_sum (1/2) (by norm_num) (by norm_num))
        ((M numericInstrument costMass costMass costMass_nonneg costMass_sum
          costMass_nonneg costMass_sum (1/2) (by norm_num) (by norm_num)).B .attempt)
        ((M numericInstrument costMass costMass costMass_nonneg costMass_sum
          costMass_nonneg costMass_sum (1/2) (by norm_num) (by norm_num)).B_nonneg .attempt)
        (some .passingWitness, .low)
        (initialBeliefAsBelief (M numericInstrument costMass costMass costMass_nonneg costMass_sum
          costMass_nonneg costMass_sum (1/2) (by norm_num) (by norm_num))) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) = 9/10 := by
  obtain ⟨q, hq, hm⟩ := attempt_posterior_claim numericInstrument costMass costMass
    costMass_nonneg costMass_sum costMass_nonneg costMass_sum
    (1/2) (by norm_num) (by norm_num) .passingWitness .low (by norm_num [costMass])
    (by norm_num [numericInstrument, LifecycleTurn.Examples.instrument, instrumentLikelihood])
  refine ⟨q, hq, ?_⟩
  rw [hm]
  norm_num [bayesClaim, numericInstrument, LifecycleTurn.Examples.instrument, instrumentLikelihood]

end Numeric

end DarkTower.WarMachine.LifecycleTurnPerception
