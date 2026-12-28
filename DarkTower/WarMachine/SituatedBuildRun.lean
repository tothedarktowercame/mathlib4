import DarkTower.AIF.StoppedReading
import DarkTower.AIF.SituatedBuildJoin

/-!
# Situated plan runs with last-state-tested action runs

This record differs from `StoppedDeepRunWithHabit` at the construction/action
join.  A general `Join` hands the predicted **start** situation down and reads
the action run's estimate as evidence about the plan state's **finish**.  Each
action run is stopped by a test of, and passes upward, its **last** state.

Those distinctions are the War Machine's choices (Joe, 2026-12-28).  Friston
et al. 2018 instead pass up the expected initial lower state
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`, `:847`).
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

universe u

/-- The lower trial after installing both parts handed down by the upper
prediction: its initial belief through the join and its habit through the
habit link. -/
noncomputable def lowerTrialWithHandedHabit
    {S₂ O₂ S₁ O₁ U₁ Ω : Type u} {T₁ : ℕ}
    [Fintype O₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (J : Join O₂ S₁ S₂ Ω) (LE : HabitLink O₂ (Policy U₁ T₁))
    (c : Concentrations S₁ O₁ U₁ T₁) (β : PolicyTemperature) (hT : 0 < T₁)
    (P : O₂ → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :
    Trial S₁ O₁ U₁ T₁ :=
  let hand := J.hand P hP hsum (initialBeliefAsBelief (c.trial β hT).gen.model)
  ((c.trial β hT).withInitial hand.first.p hand.first.nonneg hand.first.sum_one).withHabit
    (LE.descend P hP)

/-- A condition-ended two-level run in which a general join hands down the
lower initial belief, a habit link hands down its policy prior, and every
lower run both tests and reports its last-state estimate. -/
structure StoppedReadingDeepRunWithHabit
    {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
    (J : Join O₂ S₁ S₂ Ω) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (η : ℝ) (hη : 0 ≤ η) where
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
  run : ∀ t, t ≤ halt.stop → StoppedReadingRun
    (lowerTrialWithHandedHabit J LE (lower t) β₁ hT₁
      (predicted t) (predicted_nonneg t) (predicted_sum t)) id lowerTest
  ascended : ∀ t (ht : t ≤ halt.stop),
    passedState t = (run t ht).halt.lastEstimate
  carried : ∀ t (ht : t ≤ halt.stop), lower (t + 1) =
    (lower t).learnFromStoppedReading η hη (run t ht)

namespace StoppedReadingDeepRunWithHabit

variable {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
  {J : Join O₂ S₁ S₂ Ω} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}
  {lowerTest : (S₁ → ℝ) → Prop} {upperTest : (S₂ → ℝ) → Prop}
  {η : ℝ} {hη : 0 ≤ η}

/-- Action steps actually taken: the sum of each reached lower run's stopping
index. -/
noncomputable def actionStepCount
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) : ℕ :=
  ∑ t : Fin (R.halt.stop + 1),
    (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop

/-- The reached action runs consume at most their number times the action
horizon. -/
theorem actionStepCount_le_stop
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) :
    R.actionStepCount ≤ (R.halt.stop + 1) * T₁ := by
  unfold actionStepCount
  calc
    _ ≤ ∑ _t : Fin (R.halt.stop + 1), T₁ :=
      Finset.sum_le_sum fun t _ =>
        (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop_le
    _ = (R.halt.stop + 1) * T₁ := by simp

/-- The two declared horizons bound all action steps. -/
theorem actionStepCount_le_horizons
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη) :
    R.actionStepCount ≤ (T₂ + 1) * T₁ :=
  le_trans R.actionStepCount_le_stop
    (Nat.mul_le_mul_right T₁ (Nat.add_le_add_right R.halt.stop_le 1))

/-- Given one completion of both stopped upper prefixes, their prediction at
`t` depends only on messages passed before `t`. -/
theorem predicted_congr_before
    (R R' : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη)
    (t : ℕ) (ht : t ≤ R.halt.stop) (ht' : t ≤ R'.halt.stop)
    (out : Fin T₂ → TurnOutput U₂) (hout : R.halt.Agrees out)
    (hout' : R'.halt.Agrees out)
    (hpassed : ∀ τ < t, R.passedState τ = R'.passedState τ) :
    R.predicted t = R'.predicted t := by
  funext o
  rw [R.predicted_eq t ht out hout o, R'.predicted_eq t ht' out hout' o]
  exact x₂.predictedOutcomeAt_congr_before _ _ _ _ out out t
    (fun τ hτ => by simp only [hpassed τ hτ]) (fun _ _ => rfl) o

/-- An early lower stop tests exactly the last-state vector passed to the
upper run. -/
theorem test_passed_at_early_stop
    (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη)
    (t : ℕ) (ht : t ≤ R.halt.stop)
    (hlt : (R.run t ht).halt.stop < T₁) :
    lowerTest (R.passedState t) := by
  rw [R.ascended t ht]
  exact (R.run t ht).halt.test_lastEstimate hlt

end StoppedReadingDeepRunWithHabit

namespace CascadeBuild

open DarkTower.AIF.CascadeBuild

/-- Situated open construction specialized to the start/finish join.  The
habit link remains a parameter supplied by S5. -/
abbrev SituatedBuildRun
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
    (η : ℝ) (hη : 0 ≤ η) :=
  StoppedReadingDeepRunWithHabit
    (situatedJoin (X := X) leak hleak) LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη

/-! This fixture checks the finite specialization's type only.  It does not
fabricate a run witness; existence is a later step. -/
private noncomputable instance fixtureSituatedDecidableEq :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

example {T₂ T₁ : ℕ}
    (LE : HabitLink (SituatedOpenOutcome Bool (Fin 2) (Fin 2))
      (Policy (Finset (Fin 2)) T₁))
    (x₂ : Trial (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) T₂)
    (c₁ : Concentrations (Finset Bool) Bool (Finset (Fin 2)) T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (lowerTest : (Finset Bool → ℝ) → Prop)
    (upperTest : (SituatedBuildState Bool (Fin 2) (Fin 2) Bool → ℝ) → Prop)
    (η : ℝ) (hη : 0 ≤ η) : Type :=
  SituatedBuildRun (1 / 10) (by norm_num) LE x₂ c₁ β₁ hT₁
      lowerTest upperTest η hη

end CascadeBuild

end DarkTower.WarMachine
