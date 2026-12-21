import DarkTower.WarMachine.LifecycleTurnEFE

/-! # Model grounding for a lifecycle return

This module ties the adapter's named local attempt to the two generic expected
free energies of the first lifecycle slice.  The free-text reason remains an
operator-facing explanation; the obligation itself compares the model scores.
-/

namespace DarkTower.WarMachine.LifecycleTurnReturnGround

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleTurnEFE

variable (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
  (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
  (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
  (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (preference : DeclaredPreference)

/-- The single local action whose insufficiency is asserted by this ground. -/
def consideredAttempt (residual : ResidualId) : ConsideredLocalAction :=
  ⟨residual, "attempt", "the model scores returning no higher than this attempt"⟩

/-- A request whose local-insufficiency ground names exactly the slice attempt. -/
def attemptInsufficientRequest (residual : ResidualId) : OperatorReturnRequest :=
  ⟨"Which non-local step can settle this residual?", "pinned-reading-hash", [⟨0, 1⟩],
    .localStepsInsufficient [consideredAttempt residual]⟩

/-- Only the named attempt is assigned its generic G; any action not present in
the singleton ground is irrelevant to `LocalReturnEFEObligation`. -/
noncomputable def consideredAttemptEFE (residual : ResidualId) (attemptG : EReal) :
    ConsideredLocalAction → EReal :=
  fun item => if item = consideredAttempt residual then attemptG else ⊤

/-- For the singleton `attempt` ground, the adapter obligation is exactly the
ordering of the built trial's two generic expected free energies. -/
theorem local_attempt_obligation_iff (residual : ResidualId) (k₀ : CostBucket) :
    LocalReturnEFEObligation (attemptInsufficientRequest residual)
      ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0)
      (consideredAttemptEFE residual
        ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
          (initialObservations k₀) attemptPolicy 0)) ↔
    (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0 ≤
      (X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) attemptPolicy 0 := by
  simp [LocalReturnEFEObligation, attemptInsufficientRequest, consideredAttemptEFE]

/-- When information is smaller than the attempt's excess pragmatic cost, the
generic model certifies the singleton attempt as insufficient. -/
theorem local_attempt_obligation_of_return_preferred
    (residual : ResidualId) (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hattempt : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1))
    (hreturn : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos returnPolicy) 1))
    (hcost : attemptInformation instrument attemptCostMass returnCostMass ha0 ha1 hr0
        b hb0 hb1 <
      CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (attemptInformationKernel instrument attemptCostMass returnCostMass ha0 ha1 hr0))
          (preferenceKernel preference hnormal) -
        CascadeEFE.pragmaticCost
          (CascadeEFE.push (truthPrior b hb0 hb1)
            (returnInformationKernel instrument attemptCostMass returnCostMass ha0 hr0 hr1))
          (preferenceKernel preference hnormal)) :
    LocalReturnEFEObligation (attemptInsufficientRequest residual)
      ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0)
      (consideredAttemptEFE residual
        ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
          (initialObservations k₀) attemptPolicy 0)) := by
  rw [local_attempt_obligation_iff]
  exact le_of_lt (return_expectedFreeEnergy_lt_attempt instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀ hnormal hattempt hreturn hcost)

/-- Conversely, when information outweighs excess attempt cost, the model
refuses a return grounded on the claim that this attempt is insufficient. -/
theorem local_attempt_obligation_refused_of_attempt_preferred
    (residual : ResidualId) (k₀ : CostBucket) (hk₀ : 0 < returnCostMass k₀)
    (hnormal : NormalizedAtOne preference)
    (hattempt : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
        (policySeq Nat.one_pos attemptPolicy) 1))
    (hreturn : SupportsPrediction preference
      (predictedOutcome
        (M instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1)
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
    ¬ LocalReturnEFEObligation (attemptInsufficientRequest residual)
      ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
        (initialObservations k₀) returnPolicy 0)
      (consideredAttemptEFE residual
        ((X instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1 b hb0 hb1 preference).expectedFreeEnergy
          (initialObservations k₀) attemptPolicy 0)) := by
  rw [local_attempt_obligation_iff]
  exact not_le_of_gt (attempt_expectedFreeEnergy_lt_return instrument attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 b hb0 hb1 preference k₀ hk₀ hnormal hattempt hreturn hcost)

end DarkTower.WarMachine.LifecycleTurnReturnGround
