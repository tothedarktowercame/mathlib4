import DarkTower.WarMachine.ActiveInferenceProfileDeep

/-!
# Open three-level runs for the War Machine

The construction plan remains open.  Every task step contains a whole
construction run; every construction step, including step zero, contains a
whole action trial.  The horizons are therefore the recursion bound.

This file uses a direct record rather than `Level.stack`: `Level.HandedDown`
can replace a lower initial belief, but cannot carry the outcome-conditioned
habit required by `DeepRunWithHabit`.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

namespace DeepRunWithHabit

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]
  {L : Link O₂ S₁} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}

/-- Learning/carry for a lower run whose habit was supplied from above.
`Concentrations.learnFrom` is the same update used by `Link.carry`, but is
polymorphic in the trial that produced the run. -/
noncomputable def carryWithHabit (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (η : ℝ) (hη : 0 ≤ η) (t : Fin (T₂ + 1)) : Concentrations S₁ O₁ U₁ T₁ :=
  (R.lower t.val).learnFrom η hη (R.run t)

/-- Even at habit-learning rate zero, the initial-state counts learn from
the lower estimate.  Thus zero `η` alone does not make cross-task carry
constant. -/
theorem carryWithHabit_zero_d (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (t : Fin (T₂ + 1)) (s : S₁) :
    (R.carryWithHabit 0 (le_refl 0) t).d s =
      (R.lower t.val).d s + (R.run t).stateEstimate 0 s := rfl

/-- Counts at the next upper step are learned from the habit-conditioned
lower run at the present step. -/
def Carried (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (η : ℝ) (hη : 0 ≤ η) : Prop :=
  ∀ t : Fin (T₂ + 1), R.lower (t.val + 1) = R.carryWithHabit η hη t

/-- The upper counts learned from the soft lower estimates, exactly as
`DeepRun.learnUpper`. -/
noncomputable def learnUpper (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (hX : ∀ t s₁, 0 ≤ R.passedState t s₁)
    (c₂ : Concentrations S₂ O₂ U₂ T₂) (η₂ : ℝ) (hη₂ : 0 ≤ η₂) :
    Concentrations S₂ O₂ U₂ T₂ :=
  c₂.learnSoft x₂ η₂ hη₂ (L.kernel x₂.gen.model.A)
    (L.kernel_nonneg _ x₂.gen.model.A_nonneg) R.passedState
    (fun t => L.ascend (R.passedState t))
    (fun t o => L.ascend_nonneg _ (hX t) o)

theorem passedState_nonneg (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (t : Fin (T₂ + 1)) (s₁ : S₁) : 0 ≤ R.passedState t.val s₁ := by
  rw [R.ascended t]
  exact (R.run t).stateEstimate_nonneg 0 s₁

private theorem transported_stateEstimate
    {x y : Trial S₁ O₁ U₁ T₁} (h : x = y) (r : TrialRun x) (τ : ℕ) :
    (h ▸ r).stateEstimate τ = r.stateEstimate τ := by
  subst y
  rfl

private theorem transported_learnFrom
    (c : Concentrations S₁ O₁ U₁ T₁) {x y : Trial S₁ O₁ U₁ T₁}
    (h : x = y) (η : ℝ) (hη : 0 ≤ η) (r : TrialRun x) :
    c.learnFrom η hη (h ▸ r) = c.learnFrom η hη r := by
  subst y
  rfl

private noncomputable def plainRun
    (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (hhabit : ∀ t : Fin (T₂ + 1),
      LE.descend (R.predicted t.val) (R.predicted_nonneg t.val) =
        (R.lower t.val).e)
    (t : Fin (T₂ + 1)) :
    TrialRun (L.lowerTrialFrom (R.lower t.val) β₁ hT₁ (R.predicted t.val)
      (R.predicted_nonneg t.val) (R.predicted_sum t.val)) := by
  have heq :
      ((L.lowerTrialFrom (R.lower t.val) β₁ hT₁ (R.predicted t.val)
        (R.predicted_nonneg t.val) (R.predicted_sum t.val)).withHabit
          (LE.descend (R.predicted t.val) (R.predicted_nonneg t.val))) =
      L.lowerTrialFrom (R.lower t.val) β₁ hT₁ (R.predicted t.val)
        (R.predicted_nonneg t.val) (R.predicted_sum t.val) := by
    rw [hhabit t]
    rfl
  exact heq ▸ R.run t

/-- When descending the habit changes nothing, a carried run is an ordinary
`DeepRun`. -/
noncomputable def toDeepRunOfHabitEq
    (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁) (η : ℝ) (hη : 0 ≤ η)
    (hcarry : R.Carried η hη)
    (hhabit : ∀ t : Fin (T₂ + 1),
      LE.descend (R.predicted t.val) (R.predicted_nonneg t.val) =
        (R.lower t.val).e) :
    DeepRun L x₂ c₁ β₁ hT₁ η hη where
  passedState := R.passedState
  out := R.out
  yields := R.yields
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := R.predicted_eq
  lower := R.lower
  lower_zero := R.lower_zero
  run := fun t => plainRun R hhabit t
  ascended := fun t => by
    rw [plainRun]
    rw [transported_stateEstimate]
    exact R.ascended t
  carried := fun t => by
    rw [hcarry t]
    unfold carryWithHabit Link.carry
    rw [plainRun]
    rw [transported_learnFrom]

end DeepRunWithHabit

/-! ## All three levels -/

namespace ActiveInferenceProfileDeep

variable {S₃ O₃ U₃ S₂ U₂ O₁ V I : Type*} {T₃ T₂ T₁ : ℕ}
  [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
  [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Nonempty S₂] [Nonempty (HandedOver V I)] [Nonempty (Finset V)] [Nonempty O₁]

/-- A run of all three levels.  At each task step, the task prediction starts
a construction trial; that construction trial in turn runs an action trial
at each of its steps with both state and habit descended. -/
structure ThreeLevelRun
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (η₁ η₂ : ℝ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) where
  taskPassedState : ℕ → S₂ → ℝ
  taskOut : Fin T₃ → TurnOutput U₃
  taskYields : ∀ t : Fin T₃,
    p.taskTrial.SoftYields
      (p.taskConstructionLink.kernel p.taskTrial.gen.model.A)
      (p.taskConstructionLink.kernel_nonneg _ p.taskTrial.gen.model.A_nonneg)
      taskPassedState t.val t.isLt (taskOut t)
  taskPredicted : ℕ → O₃ → ℝ
  taskPredicted_nonneg : ∀ t o, 0 ≤ taskPredicted t o
  taskPredicted_sum : ∀ t, ∑ o, taskPredicted t o = 1
  taskPredicted_eq : ∀ t, t ≤ T₃ → ∀ o,
    taskPredicted t o = p.taskTrial.predictedOutcomeAt
      (p.taskConstructionLink.kernel p.taskTrial.gen.model.A)
      (p.taskConstructionLink.kernel_nonneg _ p.taskTrial.gen.model.A_nonneg)
      taskPassedState taskOut t o
  constructionCounts : ℕ → Concentrations S₂ (HandedOver V I) U₂ T₂
  constructionCounts_zero : constructionCounts 0 = p.constructionCounts
  construction : ∀ t : Fin (T₃ + 1),
    DeepRunWithHabit p.constructionActionLink p.constructionActionHabit
      (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
        p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
        (taskPredicted_nonneg t.val) (taskPredicted_sum t.val))
      p.actionCounts p.actionBeta p.actionLengthPositive
  actionCarried : ∀ t : Fin (T₃ + 1), (construction t).Carried η₁ hη₁
  actionPassed_nonneg : ∀ t : Fin (T₃ + 1), ∀ τ s,
    0 ≤ (construction t).passedState τ s
  taskAscended : ∀ t : Fin (T₃ + 1), taskPassedState t.val =
    ((p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
      p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
      (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).softStateEstimate
        (p.constructionActionLink.kernel
          (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
            p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
            (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).gen.model.A)
        (p.constructionActionLink.kernel_nonneg _
          (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
            p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
            (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).gen.model.A_nonneg)
        (construction t).passedState 0)
  constructionCarried : ∀ t : Fin (T₃ + 1),
    constructionCounts (t.val + 1) = (construction t).learnUpper
      (actionPassed_nonneg t)
      (constructionCounts t.val) η₂ hη₂

/-- The action trials of a three-level run are indexed by a task step and a
construction step within it (both counted from the first, included). -/
abbrev ActionRunIndex (T₃ T₂ : ℕ) := Fin (T₃ + 1) × Fin (T₂ + 1)

/-- The run record holds one action-trial run at every index. -/
noncomputable def actionRunAt
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) (i : ActionRunIndex T₃ T₂) :=
  (R.construction i.1).run i.2

/-- The number of complete action trials nested in a three-level run: the
number of indices at which the record holds an action run. -/
def actionTrialRunCount
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (_R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) : ℕ :=
  Fintype.card (ActionRunIndex T₃ T₂)

/-- Full action trials contribute exactly their horizon in action steps. -/
def actionStepCount
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) : ℕ :=
  actionTrialRunCount R * T₁

theorem actionTrialRunCount_eq
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) :
    actionTrialRunCount R = (T₃ + 1) * (T₂ + 1) := by
  simp [actionTrialRunCount, ActionRunIndex]

theorem actionStepCount_eq
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) :
    actionStepCount R = (T₃ + 1) * (T₂ + 1) * T₁ := by
  simp [actionStepCount, actionTrialRunCount, ActionRunIndex]

/-- The open-plan dependency equation at the construction/action boundary. -/
theorem nextActionTrial_depends_on_passedState
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) (outer : Fin (T₃ + 1))
    (t : ℕ) (ht : t + 1 ≤ T₂) (h : HandedOver V I) :
    (R.construction outer).predicted (t + 1) h =
      (p.taskConstructionLink.lowerTrialFrom (R.constructionCounts outer.val)
        p.constructionBeta p.constructionLengthPositive (R.taskPredicted outer.val)
        (R.taskPredicted_nonneg outer.val) (R.taskPredicted_sum outer.val)).predictedOutcomeAt
          (p.constructionActionLink.kernel
            (p.taskConstructionLink.lowerTrialFrom (R.constructionCounts outer.val)
              p.constructionBeta p.constructionLengthPositive (R.taskPredicted outer.val)
              (R.taskPredicted_nonneg outer.val) (R.taskPredicted_sum outer.val)).gen.model.A)
          (p.constructionActionLink.kernel_nonneg _
            (p.taskConstructionLink.lowerTrialFrom (R.constructionCounts outer.val)
              p.constructionBeta p.constructionLengthPositive (R.taskPredicted outer.val)
              (R.taskPredicted_nonneg outer.val) (R.taskPredicted_sum outer.val)).gen.model.A_nonneg)
          (R.construction outer).passedState (R.construction outer).out (t + 1) h :=
  (R.construction outer).predicted_eq (t + 1) ht h

/-- A point-mass hand-over preserves the profile's leaky cascade transition
formula and its cellwise error bound. -/
theorem pointActionTrial_leakyTransition
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    (h : HandedOver V I) (u : Finset I) (s s' : Finset V) :
    let x := p.actionTrialAt (fun h' => if h' = h then 1 else 0)
      (fun h' => by split_ifs <;> norm_num) (by simp)
    x.gen.model.B u s s' =
        (cascadeStep p.squares u s s' + p.actionLeak) /
          (1 + Fintype.card (Finset V) * p.actionLeak) ∧
      |x.gen.model.B u s s' - cascadeStep p.squares u s s'| ≤
        Fintype.card (Finset V) * p.actionLeak /
          (1 + Fintype.card (Finset V) * p.actionLeak) := by
  dsimp
  constructor
  · simpa [ActiveInferenceProfileDeep.actionTrialAt, ActiveInferenceProfileDeep.constructionActionLink,
      Trial.withHabit, Link.lowerTrial, Link.lowerTrialFrom, Trial.withInitial] using
      p.actionTransition_formula u s s'
  · simpa [ActiveInferenceProfileDeep.actionTrialAt, ActiveInferenceProfileDeep.constructionActionLink,
      Trial.withHabit, Link.lowerTrial, Link.lowerTrialFrom, Trial.withInitial] using
      p.actionTransition_error_le u s s'

/-- The `T₂ = 1` point-prediction run has the same leaky transition formula
and bound at its included first construction step. -/
theorem oneStep_point_run_leakyTransition
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ 1 T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRun p η₁ η₂ hη₁ hη₂) (outer : Fin (T₃ + 1))
    (h : HandedOver V I)
    (_hp : (R.construction outer).predicted 0 = fun h' => if h' = h then 1 else 0)
    (u : Finset I) (s s' : Finset V) :
    (p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s s' =
        (cascadeStep p.squares u s s' + p.actionLeak) /
          (1 + Fintype.card (Finset V) * p.actionLeak) ∧
      |(p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s s' -
        cascadeStep p.squares u s s'| ≤
          Fintype.card (Finset V) * p.actionLeak /
            (1 + Fintype.card (Finset V) * p.actionLeak) :=
  ⟨p.actionTransition_formula u s s', p.actionTransition_error_le u s s'⟩

/-! ## Carrying action counts between task steps -/

/-- The open three-level run with action learning retained across successive
task steps.  The action counts at task step `t+1` are the final lower counts
of the construction run at task step `t`. -/
structure ThreeLevelRunCarried
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (η₁ η₂ : ℝ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) where
  taskPassedState : ℕ → S₂ → ℝ
  taskOut : Fin T₃ → TurnOutput U₃
  taskYields : ∀ t : Fin T₃,
    p.taskTrial.SoftYields
      (p.taskConstructionLink.kernel p.taskTrial.gen.model.A)
      (p.taskConstructionLink.kernel_nonneg _ p.taskTrial.gen.model.A_nonneg)
      taskPassedState t.val t.isLt (taskOut t)
  taskPredicted : ℕ → O₃ → ℝ
  taskPredicted_nonneg : ∀ t o, 0 ≤ taskPredicted t o
  taskPredicted_sum : ∀ t, ∑ o, taskPredicted t o = 1
  taskPredicted_eq : ∀ t, t ≤ T₃ → ∀ o,
    taskPredicted t o = p.taskTrial.predictedOutcomeAt
      (p.taskConstructionLink.kernel p.taskTrial.gen.model.A)
      (p.taskConstructionLink.kernel_nonneg _ p.taskTrial.gen.model.A_nonneg)
      taskPassedState taskOut t o
  constructionCounts : ℕ → Concentrations S₂ (HandedOver V I) U₂ T₂
  constructionCounts_zero : constructionCounts 0 = p.constructionCounts
  actionCounts : ℕ → Concentrations (Finset V) O₁ (Finset I) T₁
  actionCounts_zero : actionCounts 0 = p.actionCounts
  construction : ∀ t : Fin (T₃ + 1),
    DeepRunWithHabit p.constructionActionLink p.constructionActionHabit
      (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
        p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
        (taskPredicted_nonneg t.val) (taskPredicted_sum t.val))
      (actionCounts t.val) p.actionBeta p.actionLengthPositive
  actionCarried : ∀ t : Fin (T₃ + 1), (construction t).Carried η₁ hη₁
  actionCounts_next : ∀ t : Fin (T₃ + 1),
    actionCounts (t.val + 1) = (construction t).lower (T₂ + 1)
  actionPassed_nonneg : ∀ t : Fin (T₃ + 1), ∀ τ s,
    0 ≤ (construction t).passedState τ s
  taskAscended : ∀ t : Fin (T₃ + 1), taskPassedState t.val =
    ((p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
      p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
      (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).softStateEstimate
        (p.constructionActionLink.kernel
          (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
            p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
            (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).gen.model.A)
        (p.constructionActionLink.kernel_nonneg _
          (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
            p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
            (taskPredicted_nonneg t.val) (taskPredicted_sum t.val)).gen.model.A_nonneg)
        (construction t).passedState 0)
  constructionCarried : ∀ t : Fin (T₃ + 1),
    constructionCounts (t.val + 1) = (construction t).learnUpper
      (actionPassed_nonneg t) (constructionCounts t.val) η₂ hη₂

abbrev CarriedActionRunIndex (T₃ T₂ : ℕ) := Fin (T₃ + 1) × Fin (T₂ + 1)

noncomputable def carriedActionRunAt
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRunCarried p η₁ η₂ hη₁ hη₂)
    (i : CarriedActionRunIndex T₃ T₂) := (R.construction i.1).run i.2

def carriedActionTrialRunCount
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (_R : ThreeLevelRunCarried p η₁ η₂ hη₁ hη₂) : ℕ :=
  Fintype.card (CarriedActionRunIndex T₃ T₂)

def carriedActionStepCount
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRunCarried p η₁ η₂ hη₁ hη₂) : ℕ :=
  carriedActionTrialRunCount R * T₁

theorem carriedActionTrialRunCount_eq
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRunCarried p η₁ η₂ hη₁ hη₂) :
    carriedActionTrialRunCount R = (T₃ + 1) * (T₂ + 1) := by
  simp [carriedActionTrialRunCount, CarriedActionRunIndex]

theorem carriedActionStepCount_eq
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : ThreeLevelRunCarried p η₁ η₂ hη₁ hη₂) :
    carriedActionStepCount R = (T₃ + 1) * (T₂ + 1) * T₁ := by
  simp [carriedActionStepCount, carriedActionTrialRunCount, CarriedActionRunIndex]

end ActiveInferenceProfileDeep
end DarkTower.WarMachine
