import DarkTower.AIF.Stopping

/-!
# Stopping tests over a selected state estimate

Friston et al. 2018 pass upward the expected initial lower state
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`, `:847`).
Their uncertainty stopping rule is described at lines 318-324 of the same
source.  Reading and passing upward the last state is the War Machine's choice
(Joe, 2026-12-28): its handed-down first situation is fixed, while the last
state can reflect what the action run did.

This module adds a sibling of `Trial.Stopped`; it changes neither that record
nor existing stopped runs.  The selector says which state index the stopping
test reads at each step.  Selector zero recovers the old record, while selector
identity tests the same last-state estimate that the level passes upward.
-/

namespace DarkTower.AIF

open PolicyPrecision

universe u

namespace Trial

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
  (ξ : ℕ → Ω → ℝ)

/-- A stopped reading whose test chooses the state index inspected at each
step. -/
structure StoppedReading (sel : ℕ → ℕ) (test : (S → ℝ) → Prop) where
  stop : ℕ
  stop_le : stop ≤ T
  turn : ∀ t, t < stop → TurnOutput U
  stopTemperature : PolicyTemperature
  yields : ∀ t (h : t < stop),
    x.SoftYields K hK ξ t (lt_of_lt_of_le h stop_le) (turn t h)
  settled : x.SettledFrom (x.softBeliefUnder K hK ξ)
    (x.softFreeEnergy K hK ξ) stopTemperature stop
  not_before : ∀ t (h : t < stop),
    ¬ test (x.softStateEstimateUpTo K hK ξ (turn t h).temperature t (sel t))
  met : stop < T →
    test (x.softStateEstimateUpTo K hK ξ stopTemperature stop (sel stop))

namespace StoppedReading

variable {x K hK ξ} {test : (S → ℝ) → Prop}

/-- The old first-state stopping record is selector-zero. -/
def ofStopped (r : x.Stopped K hK ξ test) :
    x.StoppedReading K hK ξ (fun _ => 0) test where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  met := r.met

/-- Selector-zero converts back to the old first-state stopping record. -/
def toStopped (r : x.StoppedReading K hK ξ (fun _ => 0) test) :
    x.Stopped K hK ξ test where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  met := r.met

theorem toStopped_ofStopped (r : x.Stopped K hK ξ test) :
    (ofStopped r).toStopped = r := by cases r; rfl

theorem ofStopped_toStopped
    (r : x.StoppedReading K hK ξ (fun _ => 0) test) :
    ofStopped r.toStopped = r := by cases r; rfl

/-- The estimate of the state at the stopping index. -/
noncomputable def lastEstimate {sel : ℕ → ℕ}
    (r : x.StoppedReading K hK ξ sel test) (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ r.stopTemperature r.stop r.stop s

theorem lastEstimate_nonneg {sel : ℕ → ℕ}
    (r : x.StoppedReading K hK ξ sel test) (s : S) :
    0 ≤ r.lastEstimate s :=
  x.softStateEstimateUpTo_nonneg K hK ξ _ _ _ s

/-- With selector identity, an early stop's test is exactly the test of the
last-state estimate passed upward. -/
theorem test_lastEstimate
    (r : x.StoppedReading K hK ξ id test) (hlt : r.stop < T) :
    test r.lastEstimate := by
  exact r.met hlt

end StoppedReading
end Trial

end DarkTower.AIF
