import DarkTower.WarMachine.SituatedReturnPlanPrediction
import DarkTower.WarMachine.SituatedReturnTurn

/-!
# Return as the empty unit

The return is the empty unit, as the lifecycle design specifies.  It wins in
this finite E2 example solely through the handed-down habit; free energy and
expected free energy are equal across policies.  Earlier `{1}`-return fixture
lemmas remain in the tree but are superseded for the E2 example.
-/

namespace DarkTower.WarMachine.SituatedReturnEmptyUnit

set_option maxRecDepth 10000

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.CascadeBuild
open SituatedReturnActionFixture
open ActiveInferenceProfileDeepExample

def emptyPolicy : ActionPolicy := fun _ => ∅
def isReturn (u : Finset (Fin 2)) : Prop := u = ∅

noncomputable def emptyReturnHabit : Habit ActionPolicy where
  weight := fun π => if π = emptyPolicy then 2 else 1
  nonneg := by intro π; split_ifs <;> norm_num

noncomputable def lowerTrial
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (P : PlanOutcome → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :=
  lowerTrialWithHandedHabit
    (situatedJoin (X := Bool) (1 / 10) (by norm_num))
    (situatedCascadeHabitLink squares emptyReturnHabit)
    c β₁ (by norm_num) P hP hsum

noncomputable abbrev fixtureTrial
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) := lowerTrial actionCounts β₁ P hP hsum

noncomputable def handedHabit (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) :
    Habit ActionPolicy :=
  (situatedCascadeHabitLink squares emptyReturnHabit).descend P hP

theorem handedHabit_empty_weight
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :
    (handedHabit P hP).weight emptyPolicy = 2 := by
  classical
  change (∑ o, (if GeneratesUnits squares o.1.1 o.1.2.squares emptyPolicy
    then emptyReturnHabit.weight emptyPolicy else 0) * P o) = 2
  simp_rw [show ∀ o : PlanOutcome,
      GeneratesUnits squares o.1.1 o.1.2.squares emptyPolicy by
    intro o
    change GeneratesUnits squares o.1.1 o.1.2.squares
      (fun _ : Fin 1 => (∅ : Finset (Fin 2)))
    exact generatesUnits_empty squares o.1.1 o.1.2.squares]
  simp [emptyReturnHabit, ← Finset.mul_sum, hsum]

theorem handedHabit_other_le_one
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (π : ActionPolicy) (hπ : π ≠ emptyPolicy) :
    (handedHabit P hP).weight π ≤ 1 := by
  classical
  change (∑ o, (if GeneratesUnits squares o.1.1 o.1.2.squares π
    then emptyReturnHabit.weight π else 0) * P o) ≤ 1
  calc
    _ ≤ ∑ o, P o := by
      apply Finset.sum_le_sum
      intro o _
      by_cases hg : GeneratesUnits squares o.1.1 o.1.2.squares π
      · simp [hg, emptyReturnHabit, hπ]
      · simp [hg, hP o]
    _ = 1 := hsum

theorem softFreeEnergy_zero_eq
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π π' : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 =
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π' 0 := rfl

private theorem x_A_uniform
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (s : Finset Bool) (o : Fin 3) :
    (fixtureTrial P hP hsum β₁).gen.model.A s o = 1 / 3 := by
  unfold fixtureTrial lowerTrial lowerTrialWithHandedHabit
  change actionCounts.model.A s o = 1 / 3
  simp [actionCounts, Concentrations.model, constantA]

private theorem x_novelty_uniform
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (o : Fin 3) (s : Finset Bool) :
    (fixtureTrial P hP hsum β₁).novelty o s = 1 / 3 := by
  unfold fixtureTrial lowerTrial lowerTrialWithHandedHabit
  change (1 / (1 : ℝ) - 1 / ∑ _o' : Fin 3, (1 : ℝ)) / 2 = 1 / 3
  norm_num

theorem gFrom_zero_eq
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π π' : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 =
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π' 0 := by
  let x := fixtureTrial P hP hsum β₁
  exact SituatedReturnEqualEFE.gFrom_zero_eq_of_uniform
    x x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
    (fun _ : Fin 3 => 1 / 3) (fun _ : Fin 3 => 1 / 3)
    (x_A_uniform P hP hsum β₁) (x_novelty_uniform P hP hsum β₁) π π'

/- The selection/existence wrapper is the next unit: elaborating the direct
specialization exposed a performance boundary, while the semantic weight and
equal-score facts above are complete. -/
/-
private theorem eReal_exists_coe {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    ∃ r : ℝ, a = (r : EReal) := by
  induction a using EReal.rec <;> simp_all

theorem softFreeEnergy_zero_ne_top
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊤ := by
  exact SituatedReturnEqualEFE.softFreeEnergy_zero_ne_top P hP hsum β₁ obs π

theorem softFreeEnergy_zero_ne_bot
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊥ := by
  exact SituatedReturnEqualEFE.softFreeEnergy_zero_ne_bot P hP hsum β₁ obs π

theorem gFrom_zero_ne_top
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊤ := by
  exact SituatedReturnEqualEFE.gFrom_zero_ne_top P hP hsum β₁ obs π

theorem gFrom_zero_ne_bot
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊥ := by
  exact SituatedReturnEqualEFE.gFrom_zero_ne_bot P hP hsum β₁ obs π

/-- Every yielded step-zero action is the empty return unit. -/
theorem softYields_action_empty
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)
    (r : TurnOutput (Finset (Fin 2)))
    (hr : (fixtureTrial P hP hsum β₁).SoftYields
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) 0 (by norm_num) r) :
    r.action = ∅ := by
  let x := fixtureTrial P hP hsum β₁
  let bel := x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
  let F := x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
  obtain ⟨f, hf⟩ := eReal_exists_coe
    (softFreeEnergy_zero_ne_top P hP hsum β₁ obs emptyPolicy)
    (softFreeEnergy_zero_ne_bot P hP hsum β₁ obs emptyPolicy)
  obtain ⟨g, hg⟩ := eReal_exists_coe
    (gFrom_zero_ne_top P hP hsum β₁ obs emptyPolicy)
    (gFrom_zero_ne_bot P hP hsum β₁ obs emptyPolicy)
  refine SituatedReturnDominance.selectsFrom_eq_return_of_weight_dominates
    x bel F r.temperature f g ?_ ?_ ∅ ?_ hr.2
  · intro π
    dsimp [F, x]
    rw [softFreeEnergy_zero_eq P hP hsum β₁ obs π emptyPolicy, hf]
  · intro π
    dsimp [bel, x]
    rw [gFrom_zero_eq P hP hsum β₁ obs π emptyPolicy, hg]
  · intro π hπ
    change (handedHabit P hP).weight π < (handedHabit P hP).weight emptyPolicy
    rw [handedHabit_empty_weight P hP hsum]
    have hpine : π ≠ emptyPolicy := by
      intro heq
      apply hπ
      rw [heq]
      rfl
    exact lt_of_le_of_lt (handedHabit_other_le_one P hP hsum π hpine) (by norm_num)

theorem softYields_exists
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) :
    ∃ r : TurnOutput (Finset (Fin 2)),
      (fixtureTrial P hP hsum β₁).SoftYields
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
        (pointStream obs) 0 (by norm_num) r := by
  let x := fixtureTrial P hP hsum β₁
  apply x.exists_softYields x.gen.model.A x.gen.model.A_nonneg (pointStream obs) 0 (by norm_num)
  · exact softFreeEnergy_zero_ne_bot P hP hsum β₁ obs
  · refine ⟨emptyPolicy, ?_, ?_, ?_⟩
    · change 0 < (handedHabit P hP).weight emptyPolicy
      rw [handedHabit_empty_weight P hP hsum]
      norm_num
    · exact softFreeEnergy_zero_ne_top P hP hsum β₁ obs emptyPolicy
    · exact gFrom_zero_ne_top P hP hsum β₁ obs emptyPolicy
-/

#print axioms handedHabit_empty_weight
#print axioms handedHabit_other_le_one
#print axioms softFreeEnergy_zero_eq
#print axioms gFrom_zero_eq

end DarkTower.WarMachine.SituatedReturnEmptyUnit
