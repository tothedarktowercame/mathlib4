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

section Hard

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ}

/-- A hard-observation run stopped by a test over the selected state index. -/
structure StoppedReadingRun (x : Trial S O U T) (sel : ℕ → ℕ)
    (test : (S → ℝ) → Prop) where
  obs : ℕ → O
  halt : x.StoppedReading x.gen.model.A x.gen.model.A_nonneg
    (pointStream obs) sel test

/-- Selector-zero hard runs convert to the existing hard stopped runs. -/
def StoppedReadingRun.toStoppedRun
    {x : Trial S O U T} {test : (S → ℝ) → Prop}
    (r : StoppedReadingRun x (fun _ => 0) test) : StoppedRun x test :=
  ⟨r.obs, r.halt.toStopped⟩

/-- A complete trial run is a selected-index stopped run whenever its test
fails at every turn before the full horizon. -/
def TrialRun.toStoppedReading {x : Trial S O U T} (r : TrialRun x)
    (sel : ℕ → ℕ) (test : (S → ℝ) → Prop)
    (hnot : ∀ t (ht : t < T),
      ¬ test (x.softStateEstimateUpTo x.gen.model.A x.gen.model.A_nonneg
        (pointStream r.obs) (r.out ⟨t, ht⟩).temperature t (sel t))) :
    StoppedReadingRun x sel test where
  obs := r.obs
  halt :=
    { stop := T
      stop_le := le_rfl
      turn := fun t h => r.out ⟨t, h⟩
      stopTemperature := x.betaPrior
      yields := fun t h => (x.softYields_point r.obs t h _).mpr (r.yields ⟨t, h⟩)
      settled := (x.settledFrom_last_iff _ _ _).mpr rfl
      not_before := hnot
      met := fun hlt => absurd hlt (lt_irrefl _) }

variable [Nonempty S] [Nonempty O]

/-- Learning reads only the observation stream, stopping temperature, and
stopping index; the selected test index is not part of learning. -/
noncomputable def Concentrations.learnFromStoppedReading
    (c : Concentrations S O U T) {x : Trial S O U T}
    {sel : ℕ → ℕ} {test : (S → ℝ) → Prop}
    (η : ℝ) (hη : 0 ≤ η) (r : StoppedReadingRun x sel test) :
    Concentrations S O U T :=
  c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg
    (pointStream r.obs) (pointStream r.obs) (pointStream_nonneg r.obs)
    r.halt.stopTemperature r.halt.stop

theorem Concentrations.learnFromStoppedReading_eq_learnFromStopped
    (c : Concentrations S O U T) {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (η : ℝ) (hη : 0 ≤ η)
    (r : StoppedReadingRun x (fun _ => 0) test) :
    c.learnFromStoppedReading η hη r =
      c.learnFromStopped η hη r.toStoppedRun := rfl

/-- A stopping trial whose test and upward estimate both read the state at the
stopping index. -/
noncomputable def Level.ofStoppingTrialLastTest
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop) : Level S where
  State := Concentrations S O U T
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    StoppedReadingRun ((c.trial β hT).withInitial
      h.first.p h.first.nonneg h.first.sum_one) id test
  estimate := fun r => r.halt.lastEstimate
  estimate_nonneg := fun r s => r.halt.lastEstimate_nonneg s
  steps := fun r => r.halt.stop + 1
  totalSteps := fun r => r.halt.stop + 1
  next := fun {c} {_} r => c.learnFromStoppedReading η hη r

/-- Elaboration check: the generic stopped deep-run record accepts the new
last-state-tested level without modification. -/
example {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (J : Join O₂ S₁ S₂ Ω) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : Concentrations S₁ O₁ U₁ T₁) : Type u :=
  StoppedDeepRunOver (Level.ofStoppingTrialLastTest β hT η hη lowerTest)
    J x₂ c₁ upperTest

end Hard

end DarkTower.AIF
