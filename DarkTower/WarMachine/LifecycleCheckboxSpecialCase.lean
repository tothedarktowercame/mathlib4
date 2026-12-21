import DarkTower.WarMachine.ExecutionWantModality
import DarkTower.WarMachine.LifecycleTurnEFE

/-!
# Checkbox completion as a perfect-instrument special case

This file proves the shared decision content of the retired checkbox rule and
the exact lifecycle slice.  It interprets “all want tokens are present” as a
passing witness and a missing token as a recorded mismatch.  That interpretation
is chosen here; the old modules do not state it.

No embedding of records is claimed.  The old modules have no record from which
the following `ModelAdapterConsistent` clauses could be obtained without
inventing values:

* a pinned fresh reading (`LifecycleClickModel.lean:105-107`);
* conformance to the published live field (`LifecycleClickModel.lean:107`);
* an independent judge and evidence provenance (`LifecycleTurn.lean:224-236`);
* fuel use and cost arithmetic (`LifecycleClickModel.lean:109`,
  `LifecycleTurn.lean:222-223,238-243`);
* a valid breadcrumb (`LifecycleTurn.lean:238-243`);
* selected/enacted agreement and a grounded commit (`LifecycleTurn.lean:224-236`);
* a resolution threshold with an owner (`LifecycleTurn.lean:56-60`).

Theorems below concern only completion, the interpreted observation, exact
Bayesian belief, resolution, and the corresponding exact-slice information
quantities.  In particular, old `.notCompleted` records no proposition about a
claim because the old carrier has no belief field; under the interpretation
here, a perfect-instrument mismatch instead gives belief zero and resolves the
claim as false.  Nothing here was run on live data.
-/

namespace DarkTower.WarMachine.LifecycleCheckboxSpecialCase

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.ExecutionWantModality

/-- The old checkbox reports completion exactly when all wanted tokens occur. -/
theorem observedCompletion_eq_completed_iff {V : Type*} [DecidableEq V]
    (wants s : Finset V) :
    observedCompletion wants s = .completed ↔ wants ⊆ s := by
  simp [observedCompletion]

/-- Interpret the old token-subset check as a binary instrument reading.
This interpretation is chosen in this file; neither old module states it. -/
def checkboxReading {V : Type*} [DecidableEq V] (wants s : Finset V) :
    ObservationValue :=
  if wants ⊆ s then .passingWitness else .recordedMismatch

/-- A perfect binary instrument sends a nondegenerate prior to the endpoint
named by its reading. -/
theorem perfectInstrument_bayesClaim
    (i : Instrument) (hperfect : i.reliability.probability = 1)
    (b : ℚ) (hb0 : 0 < b) (hb1 : b < 1) :
    bayesClaim i .passingWitness b = 1 ∧
    bayesClaim i .recordedMismatch b = 0 := by
  constructor
  · simp [bayesClaim, instrumentLikelihood, hperfect]
    exact_mod_cast hb0.ne'
  · simp [bayesClaim, instrumentLikelihood, hperfect]

/-- At prior zero a passing witness under the perfect model has zero evidence;
Lean's total division therefore assigns the undefined `0 / 0` update value 0. -/
theorem perfectInstrument_passing_zeroEvidence_at_prior_zero
    (i : Instrument) (hperfect : i.reliability.probability = 1) :
    instrumentLikelihood i .holds .passingWitness * (0 : ℚ) +
      instrumentLikelihood i .fails .passingWitness * (1 - (0 : ℚ)) = 0 := by
  simp [instrumentLikelihood, hperfect]

theorem perfectInstrument_passing_bayesClaim_at_prior_zero
    (i : Instrument) (hperfect : i.reliability.probability = 1) :
    bayesClaim i .passingWitness 0 = 0 := by
  simp [bayesClaim, instrumentLikelihood, hperfect]

/-- At prior one a mismatch under the perfect model likewise has zero evidence. -/
theorem perfectInstrument_mismatch_zeroEvidence_at_prior_one
    (i : Instrument) (hperfect : i.reliability.probability = 1) :
    instrumentLikelihood i .holds .recordedMismatch * (1 : ℚ) +
      instrumentLikelihood i .fails .recordedMismatch * (1 - (1 : ℚ)) = 0 := by
  simp [instrumentLikelihood, hperfect]

theorem perfectInstrument_mismatch_bayesClaim_at_prior_one
    (i : Instrument) (hperfect : i.reliability.probability = 1) :
    bayesClaim i .recordedMismatch 1 = 0 := by
  simp [bayesClaim, instrumentLikelihood, hperfect]

/-- The rational endpoint belief represented by the interpreted checkbox reading. -/
def checkboxBelief {V : Type*} [DecidableEq V] (wants s : Finset V) : ℚ :=
  if wants ⊆ s then 1 else 0

/-- With a perfect instrument and nondegenerate prior, checkbox completion is
equivalent to posterior belief one.  Either endpoint settles the claim at every
admissible lifecycle threshold. -/
theorem checkbox_is_perfect_belief_rule {V : Type*} [DecidableEq V]
    (wants s : Finset V) (i : Instrument)
    (hperfect : i.reliability.probability = 1)
    (b : ℚ) (hb0 : 0 < b) (hb1 : b < 1)
    (τ : ℚ) (hτhalf : 1 / 2 < τ) (hτone : τ ≤ 1) :
    (observedCompletion wants s = .completed ↔
      bayesClaim i (checkboxReading wants s) b = 1) ∧
    bayesClaim i (checkboxReading wants s) b = checkboxBelief wants s ∧
    Resolved τ (checkboxBelief wants s) := by
  have hp := perfectInstrument_bayesClaim i hperfect b hb0 hb1
  by_cases h : wants ⊆ s
  · simp [observedCompletion, checkboxReading, checkboxBelief, h, hp.1,
      Resolved, hτone]
  · simp [observedCompletion, checkboxReading, checkboxBelief, h, hp.2,
      Resolved, hτone]

/-- A merely reliable instrument need not settle the claim after one passing
witness: reliability `9/10`, prior `1/2`, and threshold `19/20` are a concrete
counterexample. -/
theorem imperfect_passingWitness_not_resolved :
    let i := LifecycleTurn.Examples.instrument (9 / 10) (by norm_num) (by norm_num)
    ¬ Resolved (19 / 20) (9 / 10) ∧
      bayesClaim i .passingWitness (1 / 2) = (9 / 10 : ℚ) := by
  dsimp [LifecycleTurn.Examples.instrument]
  constructor
  · norm_num [Resolved]
  · norm_num [bayesClaim, instrumentLikelihood]

/-! ## Exact-slice expected-free-energy corollaries -/

/-- A perfect instrument contributes zero conditional entropy. -/
theorem perfectInstrument_zero_instrumentEntropy (i : Instrument)
    (hperfect : i.reliability.probability = 1) :
    LifecycleTurnEFE.instrumentEntropy i = 0 :=
  LifecycleTurnEFE.instrumentEntropy_eq_zero_of_eq_one i hperfect

/-- With a perfect instrument there is no instrument ambiguity; the remaining
step ambiguity is exactly the entropy of the attempt-cost distribution. -/
theorem perfectInstrument_stepAmbiguity_eq_costEntropy
    (i : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hperfect : i.reliability.probability = 1) :
    PolicyHorizon.stepAmbiguity
      (LifecycleTurnEFE.M i attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
      (PolicyRollout.policySeq Nat.one_pos LifecycleTurnEFE.attemptPolicy) 1 =
      LifecycleTurnEFE.massEntropy attemptCostMass :=
  LifecycleTurnEFE.attempt_stepAmbiguity_eq_costEntropy_of_perfect
    i attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 hperfect

/-- A perfect instrument still provides positive information for every
interior truth prior. -/
theorem perfectInstrument_attemptInformation_pos
    (i : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hperfect : i.reliability.probability = 1)
    (hbpos : 0 < b) (hblt : b < 1) :
    0 < LifecycleTurnEFE.attemptInformation i attemptCostMass returnCostMass
      ha0 ha1 hr0 b hb0 hb1 := by
  exact LifecycleTurnEFE.attemptInformation_pos i attemptCostMass returnCostMass
    ha0 ha1 hr0 b hb0 hb1 hr1 hbpos hblt

/-- Unlike old `.notCompleted`, the interpreted perfect-instrument mismatch
has epistemic content: it sends an interior prior to belief zero, which is a
resolved endpoint. -/
theorem notCompleted_as_perfect_mismatch {V : Type*} [DecidableEq V]
    (wants s : Finset V) (i : Instrument)
    (hperfect : i.reliability.probability = 1)
    (b : ℚ) (hb0 : 0 < b) (hb1 : b < 1)
    (τ : ℚ) (hτone : τ ≤ 1) :
    observedCompletion wants s = .notCompleted ↔
      checkboxReading wants s = .recordedMismatch ∧
      bayesClaim i (checkboxReading wants s) b = 0 ∧
      Resolved τ 0 := by
  have hp := perfectInstrument_bayesClaim i hperfect b hb0 hb1
  by_cases h : wants ⊆ s
  · simp [observedCompletion, checkboxReading, h]
  · simp [observedCompletion, checkboxReading, h, hp.2, Resolved, hτone]

end DarkTower.WarMachine.LifecycleCheckboxSpecialCase
