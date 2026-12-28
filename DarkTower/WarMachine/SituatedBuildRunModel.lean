import DarkTower.AIF.CascadeBuildSituatedModel
import DarkTower.WarMachine.CascadeBuildSituatedHabit
import DarkTower.WarMachine.SituatedBuildRun
import DarkTower.WarMachine.CascadeBuildDeep

/-!
# Situated open-model build runs

This specializes the situated run record to the situated forward model and
restates its predicted-snapshot and handed-habit support properties.  Sending
the outcome's start downward while reading the lower last-state message as
evidence about its finish is the War Machine's choice.  Friston et al. 2018
instead pass up the expected initial lower state
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`).
-/

namespace DarkTower.WarMachine.CascadeBuild

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision

noncomputable local instance situatedStateDecidableEq {V I J X : Type} :
    DecidableEq (SituatedBuildState V I J X) := Classical.decEq _

/-- A plan-level trial whose generative model is the situated open model. -/
noncomputable def situatedOpenBuildTrial
    {V I J E X : Type} [Fintype E]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {T₂ : ℕ}
    (Rd : Readers I J E X) (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1)
    (C : Preference (SituatedOpenOutcome V I J))
    (E₂ : Habit (Policy (Move I J) T₂))
    (β₂ : PolicyTemperature) (hT₂ : 0 < T₂) :
    Trial (SituatedBuildState V I J X) (SituatedOpenOutcome V I J)
      (Move I J) T₂ where
  gen := { model := Rd.situatedOpenModel Q σ₀ d d_nonneg d_sum, C := C, E := E₂ }
  betaPrior := β₂
  horizon_pos := hT₂
  novelty := fun _ _ => 0
  novelty_nonneg := by intros; rfl

/-- The plan trial uses exactly the situated open likelihood. -/
theorem situatedOpenBuildTrial_A
    {V I J E X : Type} [Fintype E]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {T₂ : ℕ}
    (Rd : Readers I J E X) (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) (C : Preference (SituatedOpenOutcome V I J))
    (E₂ : Habit (Policy (Move I J) T₂))
    (β₂ : PolicyTemperature) (hT₂ : 0 < T₂) :
    (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C E₂ β₂ hT₂).gen.model.A =
      Rd.situatedOpenA := rfl

/-- The plan trial uses exactly the situated build transition. -/
theorem situatedOpenBuildTrial_B
    {V I J E X : Type} [Fintype E]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {T₂ : ℕ}
    (Rd : Readers I J E X) (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) (C : Preference (SituatedOpenOutcome V I J))
    (E₂ : Habit (Policy (Move I J) T₂))
    (β₂ : PolicyTemperature) (hT₂ : 0 < T₂) :
    (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C E₂ β₂ hT₂).gen.model.B =
      situatedBuildKernel Q := rfl

/-- The stopped situated run with its model and outcome-dependent action
habit fixed. -/
abbrev SituatedModelBuildRun
    {V I J E X O₁ : Type} {T₂ T₁ : ℕ}
    [Fintype E] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁]
    (leak : ℝ) (hleak : 0 < leak) (squares : I → DoubleSquare V)
    (actionHabit : Habit (Policy (Finset I) T₁))
    (Rd : Readers I J E X) (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) (C : Preference (SituatedOpenOutcome V I J))
    (buildHabit : Habit (Policy (Move I J) T₂))
    (β₂ : PolicyTemperature) (hT₂ : 0 < T₂)
    (c₁ : Concentrations (Finset V) O₁ (Finset I) T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (Finset V → ℝ) → Prop)
    (upperTest : (SituatedBuildState V I J X → ℝ) → Prop)
    (η : ℝ) (hη : 0 ≤ η) :=
  SituatedBuildRun leak hleak (situatedCascadeHabitLink squares actionHabit)
    (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂)
    c₁ β₁ hT₁ lowerTest upperTest η hη

/-! ## Finite type-level fixture -/

private noncomputable def fixtureTrial :
    Trial (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) 1 where
  gen :=
    { model := Readers.situatedOpenModelFixture
      C := Preference.constant (fun _ => 1) (fun _ => by norm_num)
      E := Habit.uniform _ }
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by norm_num
  novelty := fun _ _ => 0
  novelty_nonneg := by intros; rfl

example : fixtureTrial.gen.model.A = Readers.situatedReadersFixture.situatedOpenA := rfl

example
    (LE : HabitLink (SituatedOpenOutcome Bool (Fin 2) (Fin 2))
      (Policy (Finset (Fin 2)) 1))
    (c₁ : Concentrations (Finset Bool) Bool (Finset (Fin 2)) 1)
    (lowerTest : (Finset Bool → ℝ) → Prop)
    (upperTest : (SituatedBuildState Bool (Fin 2) (Fin 2) Bool → ℝ) → Prop) : Type :=
  SituatedBuildRun (1 / 10) (by norm_num) LE fixtureTrial c₁ ⟨1, by norm_num⟩
    (by norm_num) lowerTest upperTest 0 (by norm_num)

/-! ## Predicted snapshots and handed-habit support -/

section Support

variable {V I J E X O₁ : Type} {T₂ T₁ : ℕ}
  [Fintype E] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype O₁] [DecidableEq O₁] [Nonempty O₁]
  {leak : ℝ} {hleak : 0 < leak} {squares : I → DoubleSquare V}
  {actionHabit : Habit (Policy (Finset I) T₁)}
  {Rd : Readers I J E X} {Q : EndPrediction V I J} {σ₀ : Finset V}
  {d : Hidden I X → ℝ} {d_nonneg : ∀ h, 0 ≤ d h}
  {d_sum : ∑ h, d h = 1} {C : Preference (SituatedOpenOutcome V I J)}
  {buildHabit : Habit (Policy (Move I J) T₂)}
  {β₂ : PolicyTemperature} {hT₂ : 0 < T₂}
  {c₁ : Concentrations (Finset V) O₁ (Finset I) T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}
  {lowerTest : (Finset V → ℝ) → Prop}
  {upperTest : (SituatedBuildState V I J X → ℝ) → Prop}
  {η : ℝ} {hη : 0 ≤ η}

/-- Positive predicted outcome mass comes from a positive predicted plan
state whose exposed start and partial cascade are that outcome's snapshot. -/
theorem situatedModelBuildRun_predicted_snapshot
    (R : SituatedModelBuildRun leak hleak squares actionHabit Rd Q σ₀ d
      d_nonneg d_sum C buildHabit β₂ hT₂ c₁ β₁ hT₁
      lowerTest upperTest η hη)
    (t : ℕ) (ht : t ≤ R.halt.stop) (out : Fin T₂ → TurnOutput (Move I J))
    (hout : R.halt.Agrees out) (o : SituatedOpenOutcome V I J)
    (ho : 0 < R.predicted t o) :
    ∃ s : SituatedBuildState V I J X,
      o.1 = (s.start, s.build.1) ∧
      0 < (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).predictedStateAt
        ((situatedJoin (X := X) leak hleak).kernel
          (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).gen.model.A)
        ((situatedJoin (X := X) leak hleak).kernel_nonneg _
          (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).gen.model.A_nonneg)
        (fun τ => (situatedJoin (V := V) (I := I) (J := J) (X := X)
          leak hleak).up (R.passedState τ)) out t s := by
  rw [R.predicted_eq t ht out hout o] at ho
  obtain ⟨s, hA, hs⟩ := CascadeBuildDeep.predictedOutcomeAt_pos_exists _ _ _ _ _ _ _ ho
  exact ⟨s, Rd.situatedOpenA_snapshot_of_pos hA, hs⟩

/-- Every step predicts at least one situated open outcome with positive
mass. -/
theorem situatedModelBuildRun_predicted_pos_exists
    (R : SituatedModelBuildRun leak hleak squares actionHabit Rd Q σ₀ d
      d_nonneg d_sum C buildHabit β₂ hT₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) (t : ℕ) :
    ∃ o, 0 < R.predicted t o := by
  by_contra hn
  push Not at hn
  have hz : ∑ o, R.predicted t o = 0 :=
    Finset.sum_eq_zero fun o _ => le_antisymm (hn o) (R.predicted_nonneg t o)
  have := R.predicted_sum t
  linarith

/-- Exact support of the policy habit handed to the action run at plan step
`t`. -/
theorem situatedModelBuildRun_habit_support
    (R : SituatedModelBuildRun leak hleak squares actionHabit Rd Q σ₀ d
      d_nonneg d_sum C buildHabit β₂ hT₂ c₁ β₁ hT₁
      lowerTest upperTest η hη)
    (hE : ∀ π, 0 < actionHabit.weight π) (t : ℕ)
    (π : Policy (Finset I) T₁) :
    0 < ((situatedCascadeHabitLink squares actionHabit).descend
        (R.predicted t) (R.predicted_nonneg t)).weight π ↔
      ∃ o : SituatedOpenOutcome V I J, 0 < R.predicted t o ∧
        GeneratesUnits squares o.1.1 o.1.2.squares π :=
  situatedCascadeHabitLink_positiveSupport squares actionHabit
    (R.predicted t) (R.predicted_nonneg t) hE π

/-- Positive handed habit support is generated by the start and squares of a
plan state with positive predicted mass. -/
theorem situatedModelBuildRun_habit_support_state
    (R : SituatedModelBuildRun leak hleak squares actionHabit Rd Q σ₀ d
      d_nonneg d_sum C buildHabit β₂ hT₂ c₁ β₁ hT₁
      lowerTest upperTest η hη)
    (hE : ∀ π, 0 < actionHabit.weight π) (t : ℕ)
    (ht : t ≤ R.halt.stop) (out : Fin T₂ → TurnOutput (Move I J))
    (hout : R.halt.Agrees out) (π : Policy (Finset I) T₁)
    (hπ : 0 < ((situatedCascadeHabitLink squares actionHabit).descend
      (R.predicted t) (R.predicted_nonneg t)).weight π) :
    ∃ s : SituatedBuildState V I J X,
      GeneratesUnits squares s.start s.build.1.squares π ∧
      0 < (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).predictedStateAt
        ((situatedJoin (X := X) leak hleak).kernel
          (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).gen.model.A)
        ((situatedJoin (X := X) leak hleak).kernel_nonneg _
          (situatedOpenBuildTrial Rd Q σ₀ d d_nonneg d_sum C buildHabit β₂ hT₂).gen.model.A_nonneg)
        (fun τ => (situatedJoin (V := V) (I := I) (J := J) (X := X)
          leak hleak).up (R.passedState τ)) out t s := by
  obtain ⟨o, ho, hgen⟩ := (situatedModelBuildRun_habit_support R hE t π).mp hπ
  obtain ⟨s, hs, hpos⟩ := situatedModelBuildRun_predicted_snapshot R t ht out hout o ho
  exact ⟨s, by simpa [hs] using hgen, hpos⟩

end Support

end DarkTower.WarMachine.CascadeBuild
