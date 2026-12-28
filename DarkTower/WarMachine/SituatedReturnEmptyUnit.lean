import DarkTower.WarMachine.SituatedReturnPlanPrediction
import DarkTower.WarMachine.SituatedReturnTurn
import DarkTower.WarMachine.SelectsOfEqualScores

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

theorem softFreeEnergy_zero_ne_top
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊤ := by
  let x := fixtureTrial P hP hsum β₁
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.softBeliefUnder_isSome_of_pos
      (K := x.gen.model.A) (hK := x.gen.model.A_nonneg) (ξ := pointStream obs)
      (fun s o => by rw [x_A_uniform P hP hsum β₁]; norm_num) π 0)
  exact x.softFreeEnergy_ne_top_of_some x.gen.model.A x.gen.model.A_nonneg
    (pointStream obs) π 0 hb

theorem softFreeEnergy_zero_ne_bot
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊥ := by
  exact (fixtureTrial P hP hsum β₁).softFreeEnergy_ne_bot
    (fixtureTrial P hP hsum β₁).gen.model.A
    (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0

theorem gFrom_zero_ne_top
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊤ := by
  let x := fixtureTrial P hP hsum β₁
  rw [gFrom_zero_eq P hP hsum β₁ obs π emptyPolicy]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.softBeliefUnder_isSome_of_pos
      (K := x.gen.model.A) (hK := x.gen.model.A_nonneg) (ξ := pointStream obs)
      (fun s o => by rw [x_A_uniform P hP hsum β₁]; norm_num) emptyPolicy 0)
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel x.gen.model b) (by norm_num)
    (restOfPolicy emptyPolicy 0) (x.gen.C.shift 0)
    (by intro τ o; change 0 < actionCounts.c o / ∑ o', actionCounts.c o';
        norm_num [actionCounts])
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

theorem gFrom_zero_ne_bot
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊥ := by
  exact (fixtureTrial P hP hsum β₁).gFrom_ne_bot _ π 0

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
  apply SelectsOfEqualScores.softYields_action_eq
    (fixtureTrial P hP hsum β₁)
    (fixtureTrial P hP hsum β₁).gen.model.A
    (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
    (pointStream obs) ∅
  · exact softFreeEnergy_zero_eq P hP hsum β₁ obs
  · exact softFreeEnergy_zero_ne_top P hP hsum β₁ obs emptyPolicy
  · exact softFreeEnergy_zero_ne_bot P hP hsum β₁ obs emptyPolicy
  · exact gFrom_zero_eq P hP hsum β₁ obs
  · exact gFrom_zero_ne_top P hP hsum β₁ obs emptyPolicy
  · exact gFrom_zero_ne_bot P hP hsum β₁ obs emptyPolicy
  · intro π hπ
    change (handedHabit P hP).weight π < (handedHabit P hP).weight emptyPolicy
    rw [handedHabit_empty_weight P hP hsum]
    have hpine : π ≠ emptyPolicy := by
      intro heq
      apply hπ
      rw [heq]
      rfl
    exact lt_of_le_of_lt (handedHabit_other_le_one P hP hsum π hpine) (by norm_num)
  · exact hr

theorem softYields_exists
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) :
    ∃ r : TurnOutput (Finset (Fin 2)),
      (fixtureTrial P hP hsum β₁).SoftYields
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
        (pointStream obs) 0 (by norm_num) r := by
  apply SelectsOfEqualScores.softYields_exists
    (fixtureTrial P hP hsum β₁)
    (fixtureTrial P hP hsum β₁).gen.model.A
    (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
    (pointStream obs) ∅
  · exact softFreeEnergy_zero_eq P hP hsum β₁ obs
  · exact softFreeEnergy_zero_ne_top P hP hsum β₁ obs emptyPolicy
  · exact softFreeEnergy_zero_ne_bot P hP hsum β₁ obs emptyPolicy
  · exact gFrom_zero_eq P hP hsum β₁ obs
  · exact gFrom_zero_ne_top P hP hsum β₁ obs emptyPolicy
  · exact gFrom_zero_ne_bot P hP hsum β₁ obs emptyPolicy
  · intro π hπ
    change (handedHabit P hP).weight π < (handedHabit P hP).weight emptyPolicy
    rw [handedHabit_empty_weight P hP hsum]
    have hpine : π ≠ emptyPolicy := by
      intro heq
      apply hπ
      rw [heq]
      rfl
    exact lt_of_le_of_lt (handedHabit_other_le_one P hP hsum π hpine) (by norm_num)

/-- At the point prediction the empty return has a genuinely nonempty competitor. -/
theorem point_nonempty_competitor_pos :
    ∃ π : ActionPolicy, π 0 ≠ ∅ ∧
      0 < (handedHabit SituatedReturnActionFixture.pointPrediction
        SituatedReturnActionFixture.pointPrediction_nonneg).weight π := by
  let π := SituatedReturnActionFixture.returnPolicy
  refine ⟨π, by simp [π, SituatedReturnActionFixture.returnPolicy], ?_⟩
  have hold :
      0 < SituatedReturnActionFixture.handedHabit.weight π := by
    rw [SituatedReturnActionFixture.handedHabit_return_weight]
    norm_num
  have hex := (situatedCascadeHabitLink_positiveSupport
    squares SituatedReturnActionFixture.returnHabit
    SituatedReturnActionFixture.pointPrediction
    SituatedReturnActionFixture.pointPrediction_nonneg
    SituatedReturnActionFixture.returnHabit_positive π).mp hold
  rcases hex with ⟨o, ho, hgen⟩
  apply (situatedCascadeHabitLink_positiveSupport
    squares emptyReturnHabit
    SituatedReturnActionFixture.pointPrediction
    SituatedReturnActionFixture.pointPrediction_nonneg
    (by intro ρ; by_cases h : ρ = emptyPolicy <;> simp [emptyReturnHabit, h]) π).2
  exact ⟨o, ho, hgen⟩

#print axioms handedHabit_empty_weight
#print axioms handedHabit_other_le_one
#print axioms softFreeEnergy_zero_eq
#print axioms gFrom_zero_eq
#print axioms softYields_action_empty
#print axioms softYields_exists
#print axioms point_nonempty_competitor_pos

end DarkTower.WarMachine.SituatedReturnEmptyUnit
