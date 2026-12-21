import DarkTower.WarMachine.LifecycleCountSlice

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

end DarkTower.WarMachine.LifecycleCountSliceEFE
