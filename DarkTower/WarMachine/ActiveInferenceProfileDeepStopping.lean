import DarkTower.WarMachine.ActiveInferenceProfileDeepRun
import DarkTower.AIF.Stopping

/-!
# Condition-ended runs in the deep War Machine profile

The generic stopping rule is Friston et al. 2018's deep-temporal rule: a
lower process terminates when uncertainty about the state prescribed above
is at most `1/64` nats
(`holes/labs/wm-contract/refs/friston2018deep.pdf.txt:318-324`, cited with the
executable lines `spm_MDP_VB_X.m:1005-1018` in `Stopping.lean`).
The nesting follows Da Costa et al. 2020,
`holes/labs/wm-contract/refs/dacosta2020.txt:1289-1301`.

The generic parts reused here are `Trial.Stopped`, `StoppedRun`, and their
first-satisfying-step semantics.  The War Machine additions are the habit
handed down with exact cascade support and the typed distinction between a
settled ending and exhaustion of the declared length.  Operator hand-back
and construction-level fuel exhaustion are not modeled here.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

universe u

/-- A deep two-level run whose upper process and every lower process may end
on their respective conditions. -/
structure StoppedDeepRunWithHabit {S₂ O₂ U₂ : Type*} {S₁ O₁ U₁ : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Nonempty S₁] [Nonempty O₁]
    (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (η : ℝ) (hη : 0 ≤ η) where
  passedState : ℕ → S₁ → ℝ
  halt : x₂.Stopped (L.kernel x₂.gen.model.A)
    (L.kernel_nonneg _ x₂.gen.model.A_nonneg)
    passedState upperTest
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  predicted_eq : ∀ t, t ≤ halt.stop → ∀ out : Fin T₂ → TurnOutput U₂,
    halt.Agrees out → ∀ o,
      predicted t o = x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) passedState out t o
  lower : ℕ → Concentrations S₁ O₁ U₁ T₁
  lower_zero : lower 0 = c₁
  run : ∀ t, t ≤ halt.stop → StoppedRun
    ((L.lowerTrialFrom (lower t) β₁ hT₁ (predicted t)
      (predicted_nonneg t) (predicted_sum t)).withHabit
        (LE.descend (predicted t) (predicted_nonneg t))) lowerTest
  ascended : ∀ t (ht : t ≤ halt.stop), passedState t = (run t ht).halt.estimate
  carried : ∀ t (ht : t ≤ halt.stop), lower (t + 1) =
    (lower t).learnFromStopped η hη (run t ht)

namespace StoppedDeepRunWithHabit

variable {S₂ O₂ U₂ : Type*} {S₁ O₁ U₁ : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]
  {L : Link O₂ S₁} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}

/-- Upper learning restricted to the steps actually read before the upper
condition stopped the run. -/
noncomputable def learnUpperStopped
    {lowerTest : (S₁ → ℝ) → Prop} {upperTest : (S₂ → ℝ) → Prop}
    {η : ℝ} {hη : 0 ≤ η}
    (R : StoppedDeepRunWithHabit L LE x₂ c₁ β₁ hT₁ lowerTest upperTest η hη)
    (hX : ∀ t s₁, 0 ≤ R.passedState t s₁)
    (c₂ : Concentrations S₂ O₂ U₂ T₂) (η₂ : ℝ) (hη₂ : 0 ≤ η₂) :
    Concentrations S₂ O₂ U₂ T₂ :=
  c₂.learnSoftUpTo x₂ η₂ hη₂ (L.kernel x₂.gen.model.A)
    (L.kernel_nonneg _ x₂.gen.model.A_nonneg) R.passedState
    (fun t => L.ascend (R.passedState t))
    (fun t o => L.ascend_nonneg _ (hX t) o)
    R.halt.stopTemperature R.halt.stop

/-- A carried full run is the never-stopping special case, with identical
estimates and learned counts. -/
noncomputable def ofFull (R : DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)
    (η : ℝ) (hη : 0 ≤ η) (hcarry : R.Carried η hη) :
    StoppedDeepRunWithHabit L LE x₂ c₁ β₁ hT₁ (fun _ => False)
      (fun _ => False) η hη where
  passedState := R.passedState
  halt :=
    { stop := T₂
      stop_le := le_rfl
      turn := fun t ht => R.out ⟨t, ht⟩
      stopTemperature := x₂.betaPrior
      yields := fun t ht => R.yields ⟨t, ht⟩
      settled := (x₂.settledFrom_last_iff _ _ _).mpr rfl
      not_before := fun _ _ hf => hf
      met := fun hlt => absurd hlt (lt_irrefl _) }
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := fun t ht out hout o => by
    have ho : out = R.out := funext fun τ => hout τ.val τ.isLt
    rw [ho]
    exact R.predicted_eq t ht o
  lower := R.lower
  lower_zero := R.lower_zero
  run := fun t ht => (R.run ⟨t, Nat.lt_succ_of_le ht⟩).toStopped
  ascended := fun t ht => by
    rw [TrialRun.toStopped_estimate]
    exact R.ascended ⟨t, Nat.lt_succ_of_le ht⟩
  carried := fun t ht => by
    rw [Concentrations.learnFromStopped_toStopped]
    exact hcarry ⟨t, Nat.lt_succ_of_le ht⟩

end StoppedDeepRunWithHabit

/-! ## Typed endings -/

inductive ActionRunEnding where
  | settled
  | lengthReached
deriving DecidableEq, Repr

def actionRunEnding {S O U : Type u} {T : ℕ} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    {x : Trial S O U T} {test : (S → ℝ) → Prop} (r : StoppedRun x test) :
    ActionRunEnding :=
  if r.halt.stop < T then .settled else .lengthReached

theorem actionRunEnding_settled_iff {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (r : StoppedRun x test) :
    actionRunEnding r = .settled ↔ r.halt.stop < T := by
  simp [actionRunEnding]

theorem actionRunEnding_lengthReached_iff {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (r : StoppedRun x test) :
    actionRunEnding r = .lengthReached ↔ r.halt.stop = T := by
  unfold actionRunEnding
  split_ifs with hlt
  · simp [Nat.ne_of_lt hlt]
  · have heq : r.halt.stop = T :=
      Nat.le_antisymm r.halt.stop_le (Nat.le_of_not_gt hlt)
    simp [heq]

theorem actionRunEnding_disjoint : ActionRunEnding.settled ≠ .lengthReached := by decide

theorem actionRunEnding_exhaustive {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (r : StoppedRun x test) :
    actionRunEnding r = .settled ∨ actionRunEnding r = .lengthReached := by
  unfold actionRunEnding
  split_ifs <;> simp

theorem actionRunEnding_settled_meets_test {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (r : StoppedRun x test)
    (h : actionRunEnding r = .settled) : test r.halt.estimate :=
  r.halt.test_estimate ((actionRunEnding_settled_iff r).mp h)

/-! ## Three stopped levels and their fuel bound -/

namespace ActiveInferenceProfileDeep

variable {S₃ O₃ U₃ S₂ U₂ : Type*} {O₁ V I : Type u} {T₃ T₂ T₁ : ℕ}
  [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
  [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Nonempty S₂] [Nonempty (HandedOver V I)] [Nonempty (Finset V)] [Nonempty O₁]

/-- A three-level record with a condition at action and construction level.
The task horizon remains the outer recursion bound. -/
structure StoppedThreeLevelRun
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (actionTest : (Finset V → ℝ) → Prop) (constructionTest : (S₂ → ℝ) → Prop)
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
    StoppedDeepRunWithHabit p.constructionActionLink p.constructionActionHabit
      (p.taskConstructionLink.lowerTrialFrom (constructionCounts t.val)
        p.constructionBeta p.constructionLengthPositive (taskPredicted t.val)
        (taskPredicted_nonneg t.val) (taskPredicted_sum t.val))
      p.actionCounts p.actionBeta p.actionLengthPositive actionTest constructionTest η₁ hη₁
  actionPassed_nonneg : ∀ t : Fin (T₃ + 1), ∀ τ s,
    0 ≤ (construction t).passedState τ s
  taskAscended : ∀ t : Fin (T₃ + 1),
    taskPassedState t.val = (construction t).halt.estimate
  constructionCarried : ∀ t : Fin (T₃ + 1),
    constructionCounts (t.val + 1) = (construction t).learnUpperStopped
      (actionPassed_nonneg t) (constructionCounts t.val) η₂ hη₂

/-- Actual action-run indices: one for each task step and each construction
step that was reached before that construction run stopped. -/
abbrev StoppedActionRunIndex
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {actionTest constructionTest η₁ η₂ hη₁ hη₂}
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂) :=
  Σ outer : Fin (T₃ + 1), Fin ((R.construction outer).halt.stop + 1)

noncomputable def stoppedActionRunAt
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {actionTest constructionTest η₁ η₂ hη₁ hη₂}
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂)
    (i : StoppedActionRunIndex R) :=
  (R.construction i.1).run i.2.val (Nat.le_of_lt_succ i.2.isLt)

/-- Fuel actually used by action trials: the sum of their recorded stops. -/
noncomputable def stoppedActionStepCount
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {actionTest constructionTest η₁ η₂ hη₁ hη₂}
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂) : ℕ :=
  ∑ i : StoppedActionRunIndex R, (stoppedActionRunAt R i).halt.stop

theorem stoppedActionStepCount_le
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {actionTest constructionTest η₁ η₂ hη₁ hη₂}
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂) :
    stoppedActionStepCount R ≤ (T₃ + 1) * (T₂ + 1) * T₁ := by
  unfold stoppedActionStepCount
  calc
    _ ≤ ∑ _i : StoppedActionRunIndex R, T₁ :=
      Finset.sum_le_sum fun i _ => (stoppedActionRunAt R i).halt.stop_le
    _ = ∑ outer : Fin (T₃ + 1), ((R.construction outer).halt.stop + 1) * T₁ := by
      simp [StoppedActionRunIndex, ← Finset.sum_mul]
    _ ≤ ∑ _outer : Fin (T₃ + 1), (T₂ + 1) * T₁ := by
      apply Finset.sum_le_sum
      intro outer _
      exact Nat.mul_le_mul_right T₁ (Nat.add_le_add_right (R.construction outer).halt.stop_le 1)
    _ = (T₃ + 1) * (T₂ + 1) * T₁ := by simp [Nat.mul_assoc]

/-- Equality when neither condition ever holds: every construction run and
every action run reaches its declared length. -/
theorem stoppedActionStepCount_eq_of_never
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {η₁ η₂ : ℝ} {hη₁ : 0 ≤ η₁} {hη₂ : 0 ≤ η₂}
    (R : StoppedThreeLevelRun p (fun _ => False) (fun _ => False) η₁ η₂ hη₁ hη₂) :
    stoppedActionStepCount R = (T₃ + 1) * (T₂ + 1) * T₁ := by
  unfold stoppedActionStepCount
  have ha : ∀ i : StoppedActionRunIndex R,
      (stoppedActionRunAt R i).halt.stop = T₁ :=
    fun i => (stoppedActionRunAt R i).halt.stop_eq_of_never
  have hc : ∀ outer : Fin (T₃ + 1), (R.construction outer).halt.stop = T₂ :=
    fun outer => (R.construction outer).halt.stop_eq_of_never
  simp_rw [ha]
  simp [StoppedActionRunIndex, hc, Nat.mul_assoc]

/-- Stopping changes how much of a trial is read, not the cascade-supported
policy prior.  This is the turn-level support obligation awaiting a generic
support lemma for `StoppedRun` with evolved lower counts. -/
def stoppedSelectedOccurrenceSupportedStatement : Prop :=
  ∀ (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (actionTest : (Finset V → ℝ) → Prop) (constructionTest : (S₂ → ℝ) → Prop)
    (η₁ η₂ : ℝ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂)
    (idx : StoppedActionRunIndex R) (t : ℕ)
    (ht : t < (stoppedActionRunAt R idx).halt.stop) (i : I),
    i ∈ ((stoppedActionRunAt R idx).halt.turn t ht).action →
    ∃ h : HandedOver V I, 0 < (R.construction idx.1).predicted idx.2.val h ∧
      i ∈ h.cascade

end ActiveInferenceProfileDeep
end DarkTower.WarMachine
