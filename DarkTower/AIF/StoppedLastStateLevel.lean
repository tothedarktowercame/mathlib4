import DarkTower.AIF.Stopping
import DarkTower.AIF.LastStateLevel

/-!
# A stopped trial level that passes up its last-state estimate

Friston et al. 2018 describe evidence passed upward “for the current state at
the level above” while the upper level sets the lower initial state
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`; see also
lines 178 and 847).  Passing the state reached at the stopping step upward is
the War Machine's variation: unlike the cited models, its action run changes
the situation and its fixed initial situation is not informative about where
the run arrived.

This module changes only what a stopped action level reports upward.  The
stopping test in `Trial.Stopped.not_before` and `Trial.Stopped.met` continues
to read the existing first-state estimate.  Whether that test should instead
read the last state is a separate decision.
-/

namespace DarkTower.AIF

open DarkTower.AIF.PolicyPrecision

universe u

variable {S O U Ω : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  [Fintype Ω] {T : ℕ}

/-- At the stopping step, the estimate about the state at that same step. -/
noncomputable def Trial.Stopped.lastEstimate
    {x : Trial S O U T} {K : S → Ω → ℝ} {hK : ∀ s o, 0 ≤ K s o}
    {ξ : ℕ → Ω → ℝ} {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop h.stop s

/-- The state estimate at the stopping step is nonnegative. -/
theorem Trial.Stopped.lastEstimate_nonneg
    {x : Trial S O U T} {K : S → Ω → ℝ} {hK : ∀ s o, 0 ≤ K s o}
    {ξ : ℕ → Ω → ℝ} {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (s : S) :
    0 ≤ h.lastEstimate s :=
  x.softStateEstimateUpTo_nonneg K hK ξ _ _ _ s

/-- If a stopped run reached the full horizon, its last-state estimate is the
complete trial's estimate about its final indexed state. -/
theorem Trial.Stopped.lastEstimate_eq_softStateEstimate_of_stop_eq
    {x : Trial S O U T} {K : S → Ω → ℝ} {hK : ∀ s o, 0 ≤ K s o}
    {ξ : ℕ → Ω → ℝ} {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (hstop : h.stop = T) :
    h.lastEstimate = x.softStateEstimate K hK ξ T := by
  funext s
  unfold Trial.Stopped.lastEstimate
  rw [h.stopTemperature_of_last hstop, hstop]
  rfl

/-- At stop zero, the last-state estimate and the existing first-state
estimate coincide. -/
theorem Trial.Stopped.lastEstimate_eq_estimate_of_stop_zero
    {x : Trial S O U T} {K : S → Ω → ℝ} {hK : ∀ s o, 0 ≤ K s o}
    {ξ : ℕ → Ω → ℝ} {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (hstop : h.stop = 0) :
    h.lastEstimate = h.estimate := by
  funext s
  unfold Trial.Stopped.lastEstimate Trial.Stopped.estimate
  rw [hstop]

/-- A stopping trial read from counts as a level that reports the state
estimate at its stopping step.  All other fields agree with
`Level.ofStoppingTrial`. -/
noncomputable def Level.ofStoppingTrialLast
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    [Nonempty S] [Nonempty O] {T : ℕ}
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop) : Level S where
  State := Concentrations S O U T
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    StoppedRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) test
  estimate := fun r => r.halt.lastEstimate
  estimate_nonneg := fun r s => r.halt.lastEstimate_nonneg s
  steps := fun r => r.halt.stop + 1
  totalSteps := fun r => r.halt.stop + 1
  next := fun {c} {_} r => c.learnFromStopped η hη r

/-- The new stopping level's upward estimate unfolds to the halt's
last-state estimate. -/
theorem Level.ofStoppingTrialLast_estimate
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    [Nonempty S] [Nonempty O] {T : ℕ}
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop)
    {c : Concentrations S O U T} {hd : HandedDown S}
    (r : StoppedRun ((c.trial β hT).withInitial
      hd.first.p hd.first.nonneg hd.first.sum_one) test) :
    (Level.ofStoppingTrialLast β hT η hη test).estimate r =
      r.halt.lastEstimate := rfl

/-- The carried-state type agrees with `Level.ofStoppingTrial`. -/
theorem Level.ofStoppingTrialLast_State
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    [Nonempty S] [Nonempty O] {T : ℕ}
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop) :
    (Level.ofStoppingTrialLast (S := S) (O := O) (U := U)
      β hT η hη test).State =
    (Level.ofStoppingTrial (S := S) (O := O) (U := U)
      β hT η hη test).State := rfl

/-- The prior and run type agree pointwise with `Level.ofStoppingTrial`. -/
theorem Level.ofStoppingTrialLast_prior_Run
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    [Nonempty S] [Nonempty O] {T : ℕ}
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop) (c : Concentrations S O U T)
    (hd : HandedDown S) :
    (Level.ofStoppingTrialLast β hT η hη test).prior c =
        (Level.ofStoppingTrial β hT η hη test).prior c ∧
    (Level.ofStoppingTrialLast β hT η hη test).Run c hd =
        (Level.ofStoppingTrial β hT η hη test).Run c hd :=
  ⟨rfl, rfl⟩

/-- Step counts, bottom-level step counts, and carried learning agree with
`Level.ofStoppingTrial`. -/
theorem Level.ofStoppingTrialLast_operational_fields
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    [Nonempty S] [Nonempty O] {T : ℕ}
    (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
    (test : (S → ℝ) → Prop)
    {c : Concentrations S O U T} {hd : HandedDown S}
    (r : StoppedRun ((c.trial β hT).withInitial
      hd.first.p hd.first.nonneg hd.first.sum_one) test) :
    (Level.ofStoppingTrialLast β hT η hη test).steps r =
        (Level.ofStoppingTrial β hT η hη test).steps r ∧
    (Level.ofStoppingTrialLast β hT η hη test).totalSteps r =
        (Level.ofStoppingTrial β hT η hη test).totalSteps r ∧
    (Level.ofStoppingTrialLast β hT η hη test).next r =
        (Level.ofStoppingTrial β hT η hη test).next r :=
  ⟨rfl, rfl, rfl⟩

/-- Elaboration check: the generic stopped deep-run record accepts the
last-state stopping level without any change. -/
example {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (J : Join O₂ S₁ S₂ Ω) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : Concentrations S₁ O₁ U₁ T₁) : Type u :=
  StoppedDeepRunOver (Level.ofStoppingTrialLast β hT η hη lowerTest)
    J x₂ c₁ upperTest

#print axioms Trial.Stopped.lastEstimate_nonneg
#print axioms Trial.Stopped.lastEstimate_eq_softStateEstimate_of_stop_eq
#print axioms Trial.Stopped.lastEstimate_eq_estimate_of_stop_zero
#print axioms Level.ofStoppingTrialLast_estimate

end DarkTower.AIF
