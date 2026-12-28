import DarkTower.WarMachine.ReturnStoppedReading
import DarkTower.WarMachine.SituatedBuildRun

/-!
# Situated deep runs with return-aware last-state action stopping

Friston et al. 2018 pass the expected initial lower state upward
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`, `:847`).
The outcome-dependent habit, last-state message, and operator return are War
Machine choices.

A return ends the current lower action run.  It does not end the upper plan
run: the upper process remains the same ordinary `Trial.Stopped` used by
`StoppedReadingDeepRunWithHabit`, and may continue with the returned lower
run's last-state estimate and learned counts.  This is the rule already used
by `ReturnStoppedDeepRunWithHabit`; this file changes only the tested and
passed state index from zero to the stopping index.
-/

namespace DarkTower.AIF

universe u

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  [Nonempty S] [Nonempty O] {T : ℕ}

/-- Learning reads observations, stop temperature, and stop.  The selector
and the reason for stopping do not enter the count update. -/
noncomputable def Concentrations.learnFromReturnStoppedReading
    (c : Concentrations S O U T) {x : Trial S O U T}
    {sel : ℕ → ℕ} {test : (S → ℝ) → Prop} {isReturn : U → Prop}
    (η : ℝ) (hη : 0 ≤ η)
    (r : ReturnStoppedReadingRun x sel test isReturn) :
    Concentrations S O U T :=
  c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg
    (pointStream r.obs) (pointStream r.obs) (pointStream_nonneg r.obs)
    r.halt.stopTemperature r.halt.stop

namespace ReturnStoppedReadingRun

/-- An ordinary selected-index run with no return becomes return-aware. -/
def ofStoppedReadingFalse {x : Trial S O U T} {sel : ℕ → ℕ}
    {test : (S → ℝ) → Prop} (r : StoppedReadingRun x sel test) :
    ReturnStoppedReadingRun x sel test (fun _ => False) where
  obs := r.obs
  halt := Trial.ReturnStoppedReading.ofStoppedReadingFalse r.halt

end ReturnStoppedReadingRun

omit [Nonempty S] [Nonempty O] in
theorem Concentrations.learnFromReturnStoppedReading_ofStoppedReadingFalse
    (c : Concentrations S O U T) {x : Trial S O U T}
    {sel : ℕ → ℕ} {test : (S → ℝ) → Prop}
    (η : ℝ) (hη : 0 ≤ η) (r : StoppedReadingRun x sel test) :
    c.learnFromReturnStoppedReading η hη
      (ReturnStoppedReadingRun.ofStoppedReadingFalse r) =
        c.learnFromStoppedReading η hη r := rfl

end DarkTower.AIF

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

universe u

/-- A situated deep run whose lower action runs test and report their last
state and may end on an enacted return. -/
structure ReturnStoppedReadingDeepRunWithHabit
    {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (J : Join O₂ S₁ S₂ Ω) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (isReturn : U₁ → Prop) (η : ℝ) (hη : 0 ≤ η) where
  passedState : ℕ → S₁ → ℝ
  halt : x₂.Stopped (J.kernel x₂.gen.model.A)
    (J.kernel_nonneg _ x₂.gen.model.A_nonneg)
    (fun τ => J.up (passedState τ)) upperTest
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  predicted_eq : ∀ t, t ≤ halt.stop → ∀ out : Fin T₂ → TurnOutput U₂,
    halt.Agrees out → ∀ o,
      predicted t o = x₂.predictedOutcomeAt (J.kernel x₂.gen.model.A)
        (J.kernel_nonneg _ x₂.gen.model.A_nonneg)
        (fun τ => J.up (passedState τ)) out t o
  lower : ℕ → Concentrations S₁ O₁ U₁ T₁
  lower_zero : lower 0 = c₁
  run : ∀ t, t ≤ halt.stop → ReturnStoppedReadingRun
    (lowerTrialWithHandedHabit J LE (lower t) β₁ hT₁
      (predicted t) (predicted_nonneg t) (predicted_sum t)) id lowerTest isReturn
  ascended : ∀ t (ht : t ≤ halt.stop),
    passedState t = (run t ht).halt.lastEstimate
  carried : ∀ t (ht : t ≤ halt.stop), lower (t + 1) =
    (lower t).learnFromReturnStoppedReading η hη (run t ht)

namespace ReturnStoppedReadingDeepRunWithHabit

variable {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
  {J : Join O₂ S₁ S₂ Ω} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}
  {lowerTest : (S₁ → ℝ) → Prop} {upperTest : (S₂ → ℝ) → Prop}
  {isReturn : U₁ → Prop} {η : ℝ} {hη : 0 ≤ η}

/-- Ordinary last-state stopped runs are the no-return special case. -/
noncomputable def ofStoppedReading
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) :
    ReturnStoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest (fun _ => False) η hη where
  passedState := R.passedState
  halt := R.halt
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := R.predicted_eq
  lower := R.lower
  lower_zero := R.lower_zero
  run := fun t ht => ReturnStoppedReadingRun.ofStoppedReadingFalse (R.run t ht)
  ascended := fun t ht => by
    rw [R.ascended t ht]
    rfl
  carried := fun t ht => by
    rw [Concentrations.learnFromReturnStoppedReading_ofStoppedReadingFalse]
    exact R.carried t ht

/-- Actual action steps are the sum of stops of all reached lower runs. -/
noncomputable def actionStepCount
    (R : ReturnStoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest isReturn η hη) : ℕ :=
  ∑ t : Fin (R.halt.stop + 1),
    (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop

theorem actionStepCount_ofStoppedReading
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) :
    (ofStoppedReading R).actionStepCount = R.actionStepCount := by
  unfold actionStepCount StoppedReadingDeepRunWithHabit.actionStepCount
  apply Finset.sum_congr rfl
  intro t _
  rfl

theorem actionStepCount_le_stop
    (R : ReturnStoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest isReturn η hη) :
    R.actionStepCount ≤ (R.halt.stop + 1) * T₁ := by
  unfold actionStepCount
  calc
    _ ≤ ∑ _t : Fin (R.halt.stop + 1), T₁ :=
      Finset.sum_le_sum fun t _ =>
        (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop_le
    _ = (R.halt.stop + 1) * T₁ := by simp

theorem actionStepCount_le_horizons
    (R : ReturnStoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest isReturn η hη) :
    R.actionStepCount ≤ (T₂ + 1) * T₁ :=
  le_trans R.actionStepCount_le_stop
    (Nat.mul_le_mul_right T₁ (Nat.add_le_add_right R.halt.stop_le 1))

end ReturnStoppedReadingDeepRunWithHabit

namespace CascadeBuild

open DarkTower.AIF.CascadeBuild

/-- Situated open construction with return-aware, last-state-tested action
runs. -/
abbrev SituatedReturnBuildRun
    {V I K X O₁ : Type} {T₂ T₁ : ℕ}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype O₁] [DecidableEq O₁] [Nonempty O₁]
    [DecidableEq (SituatedBuildState V I K X)]
    (leak : ℝ) (hleak : 0 < leak)
    (LE : HabitLink (SituatedOpenOutcome V I K) (Policy (Finset I) T₁))
    (x₂ : Trial (SituatedBuildState V I K X) (SituatedOpenOutcome V I K)
      (Move I K) T₂)
    (c₁ : Concentrations (Finset V) O₁ (Finset I) T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (Finset V → ℝ) → Prop)
    (upperTest : (SituatedBuildState V I K X → ℝ) → Prop)
    (isReturn : Finset I → Prop) (η : ℝ) (hη : 0 ≤ η) :=
  ReturnStoppedReadingDeepRunWithHabit
    (situatedJoin (X := X) leak hleak) LE x₂ c₁ β₁ hT₁
      lowerTest upperTest isReturn η hη

end CascadeBuild
end DarkTower.WarMachine
