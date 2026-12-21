import DarkTower.AIF.TrialRecordOfRun
import DarkTower.WarMachine.LifecycleTurnModel

/-! # Count-derived first lifecycle slice

## Departures and assumptions

The initial distribution is handed down. Every likelihood, transition and
preference count is positive; `leak` is the pseudo-count in cells idealised as
impossible by `LifecycleTurnModel`. The not-probed likelihood row is shared
between claim truths. There is one residual and a horizon of one. Preferences
come from counts declared in this slice, while the hard fuel cap remains in
the lifecycle adapter. Generic count novelty is retained and policy
temperature is free.

## Not yet proved

Perception formulae, EFE decomposition and information, policy choice, a
generic run record, and a full lifecycle instance.
-/

namespace DarkTower.WarMachine.LifecycleCountSlice

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel

/-- Positive seeds for the count-derived slice. The instrument table is the
learned truth/reading relation; action-specific costs factor from it. -/
structure SliceCounts where
  instrument : ClaimTruth → ObservationValue → ℝ
  instrument_pos : ∀ truth value, 0 < instrument truth value
  attemptCost : CostBucket → ℝ
  attemptCost_pos : ∀ cost, 0 < attemptCost cost
  returnCost : CostBucket → ℝ
  returnCost_pos : ∀ cost, 0 < returnCost cost
  leak : ℝ
  leak_pos : 0 < leak
  preference : SliceObservation → ℝ
  preference_pos : ∀ observation, 0 < preference observation

/-- Likelihood counts. Probed reading cells factor as instrument×cost; the
three families idealised as impossible receive `leak`. Both not-probed truth
states use this same expression. -/
def aCount (counts : SliceCounts) : SliceObservation → SliceState → ℝ
  | (some value, cost), (truth, .probed) =>
      counts.instrument truth value * counts.attemptCost cost
  | (none, _), (_, .probed) => counts.leak
  | (none, cost), (_, .notProbed) => counts.returnCost cost
  | (some _, _), (_, .notProbed) => counts.leak

theorem aCount_pos (counts : SliceCounts) (observation : SliceObservation)
    (state : SliceState) : 0 < aCount counts observation state := by
  rcases observation with ⟨value, cost⟩
  rcases state with ⟨truth, probe⟩
  cases value with
  | none =>
      cases probe with
      | probed => exact counts.leak_pos
      | notProbed => exact counts.returnCost_pos cost
  | some value =>
      cases probe with
      | probed => exact mul_pos (counts.instrument_pos truth value) (counts.attemptCost_pos cost)
      | notProbed => exact counts.leak_pos

/-- The two not-probed columns are definitionally the same shared return row. -/
theorem aCount_notProbed_shared (counts : SliceCounts) :
    (fun observation => aCount counts observation (.holds, .notProbed)) =
      fun observation => aCount counts observation (.fails, .notProbed) := by
  funext observation
  rcases observation with ⟨value, cost⟩
  cases value <;> rfl

/-- Transition counts put unit count on the intended successor and `leak` on
every wrong successor. -/
def bCount (counts : SliceCounts) (action : SliceAction)
    (state next : SliceState) : ℝ :=
  if next = (state.1, match action with
      | .attempt => .probed
      | .returnToOperator => .notProbed)
  then 1 else counts.leak

theorem bCount_pos (counts : SliceCounts) (action : SliceAction)
    (state next : SliceState) : 0 < bCount counts action state next := by
  cases action
  · simp only [bCount]
    split
    · norm_num
    · exact counts.leak_pos
  · simp only [bCount]
    split
    · norm_num
    · exact counts.leak_pos

def aParams (counts : SliceCounts) :
    DirichletLearning.DirichletParams SliceObservation SliceState :=
  ⟨aCount counts, aCount_pos counts⟩

theorem preferenceCount_pos (counts : SliceCounts) (observation : SliceObservation) :
    0 < counts.preference observation := counts.preference_pos observation

end DarkTower.WarMachine.LifecycleCountSlice
