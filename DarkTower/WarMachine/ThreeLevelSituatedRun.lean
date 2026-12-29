import DarkTower.WarMachine.SituatedReturnBuildRunModel

/-! # A task trial over a situated, return-aware construction level -/

namespace DarkTower.WarMachine.ThreeLevelSituatedRun

open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

set_option autoImplicit false
noncomputable section

variable {S O M W V I J X R : Type} {T U A : ℕ}
  [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype M] [DecidableEq M] [Fintype W]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [Nonempty R] [DecidableEq (SituatedBuildState V I J X)]

/-- Keep the plan model fixed and carry the action tables past the last reached slot. -/
def planLevel (leak : ℝ) (pos : 0 < leak)
    (habit : HabitLink (SituatedOpenOutcome V I J) (Policy (Finset I) A))
    (p : Trial (SituatedBuildState V I J X) (SituatedOpenOutcome V I J) (Move I J) U)
    (β : PolicyTemperature) (ha : 0 < A)
    (low : (Finset V → ℝ) → Prop) (test : (SituatedBuildState V I J X → ℝ) → Prop)
    (ret : Finset I → Prop) (η : ℝ) (hη : 0 ≤ η) : Level (SituatedBuildState V I J X) where
  State := Concentrations (Finset V) R (Finset I) A
  prior := fun _ => initialBeliefAsBelief p.gen.model
  Run := fun c h => SituatedReturnBuildRun leak pos habit
    (p.withInitial h.first.p h.first.nonneg h.first.sum_one) c β ha low test ret η hη
  estimate := fun r => r.halt.estimate
  estimate_nonneg := fun r => r.halt.estimate_nonneg
  steps := fun r => r.halt.stop
  totalSteps := fun r => r.actionStepCount
  next := fun r => r.lower (r.halt.stop + 1)

abbrev TaskRun (l : Level (SituatedBuildState V I J X))
    (j : Join O (SituatedBuildState V I J X) S W) (x : Trial S O M T)
    (c : l.State) (test : (S → ℝ) → Prop) := StoppedDeepRunOver l j x c test

namespace Example

open ActiveInferenceProfileDeepExample SituatedBuildRunExists

local instance : DecidableEq PlanState := Classical.decEq _

def plan : Level PlanState :=
  planLevel (R := Fin 3) (1 / 10) (by norm_num)
    (situatedCascadeHabitLink squares actionHabit) SituatedFixtureSettlesUpper.x
    ⟨1, by norm_num⟩ Nat.one_pos (fun _ => False) upperTest (fun _ => False) 0 le_rfl

def c : plan.State := actionCounts

def task : Trial PUnit PUnit PUnit 1 :=
  taskCounts.trial ⟨1, by norm_num⟩ Nat.one_pos

/-- The single task outcome leaves the plan prior intact and reads unit evidence. -/
def join : Join PUnit PlanState PUnit PUnit where
  descend := fun _ q => q
  descend_nonneg := fun _ _ _ h => h
  descend_sum := fun _ _ _ h => h
  up := fun _ _ => 1
  kernel := fun a => a
  kernel_nonneg := fun _ h => h

private theorem settles (ξ : ℕ → PUnit → ℝ) :
    ∃ β, task.SettledFrom (task.softBeliefUnder task.gen.model.A task.gen.model.A_nonneg ξ)
      (task.softFreeEnergy task.gen.model.A task.gen.model.A_nonneg ξ) β 0 := by
  let k := task.gen.model.A
  let hk := task.gen.model.A_nonneg
  let π : Policy PUnit 1 := fun _ => ()
  have pos : ∀ s o, 0 < k s o := by
    intro s o
    change 0 < 1 / ∑ _ : PUnit, (1 : ℝ)
    simp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (task.softBeliefUnder_isSome_of_pos k hk ξ pos π 0)
  apply task.exists_settledFrom _ _ _ (fun p => task.softFreeEnergy_ne_bot k hk ξ p 0)
  refine ⟨π, ?_, task.softFreeEnergy_ne_top_of_some k hk ξ π 0 hb, ?_⟩
  · norm_num [task, taskCounts, Concentrations.trial, Habit.uniform]
  · unfold Trial.gFrom
    rw [hb]
    simp only [dif_pos Nat.one_pos, expectedFreeEnergy, PolicyHorizon.horizonEFE_one]
    unfold PolicyHorizon.stepTerm PolicyHorizon.stepRisk
    rw [if_neg]
    · simp only [← EReal.coe_add, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    · rintro ⟨o, _, ho⟩
      norm_num [task, Concentrations.trial, Concentrations.preference, taskCounts,
        Preference.shift, Preference.constant] at ho

def zeroRun : TaskRun plan join task c (fun _ => True) where
  passedState := fun _ => SituatedReturnBuildRunModelExample.run.halt.estimate
  halt := task.stoppedZero _ _ _ _ (Classical.choose (settles _))
    (Classical.choose_spec (settles _)) trivial
  predicted := fun _ => task.gen.model.A ()
  predicted_nonneg := fun _ => task.gen.model.A_nonneg ()
  predicted_sum := fun _ => task.gen.model.A_colsum ()
  predicted_eq := by
    intro t ht out _ o
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rw [Trial.predictedOutcomeAt_zero_eq]
    have h : task.gen.model.q₀ () = 1 := by simpa using task.gen.model.q₀_sum
    simp [h]
  lowerState := fun t => SituatedReturnBuildRunModelExample.run.lower t
  lowerState_zero := rfl
  run := by
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact SituatedReturnBuildRunModelExample.run
  ascended := by
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rfl
  carried := by
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rfl

theorem taskStop : zeroRun.halt.stop = 0 := rfl

theorem planStop : plan.steps (zeroRun.run 0 (by rw [taskStop])) = 0 := rfl

theorem actionSteps : plan.totalSteps (zeroRun.run 0 (by rw [taskStop])) = 1 :=
  SituatedReturnBuildRunModelExample.run_actionStepCount

theorem received : zeroRun.passedState 0 = SituatedReturnBuildRunModelExample.run.halt.estimate :=
  zeroRun.ascended 0 (by rw [taskStop])

end Example
end
end DarkTower.WarMachine.ThreeLevelSituatedRun
