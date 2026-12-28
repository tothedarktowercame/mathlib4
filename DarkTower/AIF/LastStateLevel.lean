import DarkTower.AIF.Levels

/-!
# A trial level that passes up its last-state estimate

Friston et al. 2018 describe the lower level as supplying evidence “for the
current state at the level above” while the upper level sets the lower
initial state (`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`;
see also lines 178 and 847).  In those models the lower initial state depends
on the upper state, so the posterior over the lower level's first state is
informative about the upper state.

The War Machine makes a different choice.  Its action run starts at a point
mass on a situation that does not depend on the plan state.  Consequently the
first-state estimate cannot report where the action run arrived; the support
restriction is made explicit by
`TrialRun.lower_stateEstimate_zero_of_descend_zero` in
`DarkTower.AIF.StateEstimateSupport`.  This module instead exposes the
estimate of the action trial's last state.  This is the War Machine's choice,
not a claim made by the cited papers.
-/

namespace DarkTower.AIF

open DarkTower.AIF.PolicyPrecision

universe u

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] {T : ℕ}

/-- What a complete trial run estimates about its final indexed state. -/
noncomputable def TrialRun.lastStateEstimate {x : Trial S O U T}
    (r : TrialRun x) : S → ℝ :=
  r.stateEstimate T

/-- The final-state estimate is nonnegative. -/
theorem TrialRun.lastStateEstimate_nonneg {x : Trial S O U T}
    (r : TrialRun x) (s : S) : 0 ≤ r.lastStateEstimate s :=
  r.stateEstimate_nonneg T s

/-- A trial read from counts as a level that reports its final-state estimate.
All carried state, run, step-count, and learning fields agree with
`Level.ofTrial`; only the upward estimate differs. -/
noncomputable def Level.ofTrialLast {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η) : Level S₁ where
  State := Concentrations S₁ O₁ U₁ T₁
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    TrialRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one)
  estimate := fun r => r.lastStateEstimate
  estimate_nonneg := fun r s => r.lastStateEstimate_nonneg s
  steps := fun _ => T₁ + 1
  totalSteps := fun _ => T₁ + 1
  next := fun {c} {_} r => c.learnFrom η hη r

/-- The new level's upward estimate is precisely the run's last-state
estimate. -/
theorem Level.ofTrialLast_estimate {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η)
    {c : Concentrations S₁ O₁ U₁ T₁} {h : HandedDown S₁}
    (r : TrialRun ((c.trial β hT).withInitial
      h.first.p h.first.nonneg h.first.sum_one)) :
    (Level.ofTrialLast β hT η hη).estimate r = r.lastStateEstimate := rfl

/-- The carried-state type agrees with `Level.ofTrial`. -/
theorem Level.ofTrialLast_State {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η) :
    (Level.ofTrialLast (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).State =
      (Level.ofTrial (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).State := rfl

/-- The prior agrees pointwise with `Level.ofTrial`. -/
theorem Level.ofTrialLast_prior {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η) (c : Concentrations S₁ O₁ U₁ T₁) :
    (Level.ofTrialLast (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).prior c =
      (Level.ofTrial (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).prior c := rfl

/-- The run type agrees pointwise with `Level.ofTrial`. -/
theorem Level.ofTrialLast_Run {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η) (c : Concentrations S₁ O₁ U₁ T₁)
    (h : HandedDown S₁) :
    (Level.ofTrialLast (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).Run c h =
      (Level.ofTrial (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) β hT η hη).Run c h := rfl

/-- Step counts, bottom-level step counts, and carried learning agree with
`Level.ofTrial`. -/
theorem Level.ofTrialLast_operational_fields {S₁ O₁ U₁ : Type u}
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁)
    (η : ℝ) (hη : 0 ≤ η)
    {c : Concentrations S₁ O₁ U₁ T₁} {h : HandedDown S₁}
    (r : TrialRun ((c.trial β hT).withInitial
      h.first.p h.first.nonneg h.first.sum_one)) :
    (Level.ofTrialLast β hT η hη).steps r =
        (Level.ofTrial β hT η hη).steps r ∧
    (Level.ofTrialLast β hT η hη).totalSteps r =
        (Level.ofTrial β hT η hη).totalSteps r ∧
    (Level.ofTrialLast β hT η hη).next r =
        (Level.ofTrial β hT η hη).next r :=
  ⟨rfl, rfl, rfl⟩

/-- At horizon zero, “last” and “first” name the same indexed estimate. -/
theorem TrialRun.lastStateEstimate_eq_first_of_length_zero
    {x : Trial S O U T} (r : TrialRun x) (hT : T = 0) :
    r.lastStateEstimate = r.stateEstimate 0 := by
  subst T
  rfl

/-- Elaboration check: the generic deep-run record accepts the last-state
trial level without any change to `DeepRunOver`. -/
example {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η)
    (J : Join O₂ S₁ S₂ Ω) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : Concentrations S₁ O₁ U₁ T₁) : Type u :=
  DeepRunOver (Level.ofTrialLast β hT η hη) J x₂ c₁

#print axioms TrialRun.lastStateEstimate_nonneg
#print axioms Level.ofTrialLast_estimate
#print axioms TrialRun.lastStateEstimate_eq_first_of_length_zero

end DarkTower.AIF
