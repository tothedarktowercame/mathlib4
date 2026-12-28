import DarkTower.WarMachine.SituatedReturnDominance

/-!
# The situated fixture enacts return at step zero

The return wins here solely through the handed-down habit.  Step-zero free
energy and expected free energy are equal across policies, so neither score
distinguishes the return policy from its competitors.
-/

namespace DarkTower.WarMachine.SituatedReturnTurn

set_option maxRecDepth 2000

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open SituatedReturnActionFixture
open SituatedReturnEqualEFE

private theorem eReal_exists_coe {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    ∃ r : ℝ, a = (r : EReal) := by
  induction a using EReal.rec <;> simp_all

/-- Equal finite scores and strict handed-habit dominance force every
step-zero soft turn of the fixture-shaped trial to enact return. -/
theorem softYields_action_return
    (P : SituatedReturnActionFixture.PlanOutcome → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)
    (hw : ∀ π, π ≠ returnPolicy →
      (fixtureTrial P hP hsum β₁).gen.E.weight π <
        (fixtureTrial P hP hsum β₁).gen.E.weight returnPolicy)
    (r : TurnOutput (Finset (Fin 2)))
    (hr : (fixtureTrial P hP hsum β₁).SoftYields
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) 0 (by norm_num) r) :
    r.action = {1} := by
  let x := fixtureTrial P hP hsum β₁
  let bel := x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
  let F := x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
  obtain ⟨f, hf⟩ := eReal_exists_coe
    (softFreeEnergy_zero_ne_top P hP hsum β₁ obs returnPolicy)
    (softFreeEnergy_zero_ne_bot P hP hsum β₁ obs returnPolicy)
  obtain ⟨g, hg⟩ := eReal_exists_coe
    (gFrom_zero_ne_top P hP hsum β₁ obs returnPolicy)
    (gFrom_zero_ne_bot P hP hsum β₁ obs returnPolicy)
  refine SituatedReturnDominance.selectsFrom_eq_return_of_weight_dominates
    x bel F r.temperature f g ?_ ?_ {1} ?_ hr.2
  · intro π
    dsimp [F, x]
    rw [softFreeEnergy_zero_eq P hP hsum β₁ obs π returnPolicy, hf]
  · intro π
    dsimp [bel, x]
    rw [gFrom_zero_eq P hP hsum β₁ obs π returnPolicy, hg]
  · intro π hπ
    apply hw π
    intro heq
    apply hπ
    funext k
    simpa [returnPolicy, Subsingleton.elim k 0] using congrFun heq k

private theorem point_habit_dominates (β₁ : PolicyTemperature) :
    ∀ π, π ≠ returnPolicy →
      (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.E.weight π <
        (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.E.weight
          returnPolicy := by
  intro π hπ
  change handedHabit.weight π < handedHabit.weight returnPolicy
  rw [handedHabit_return_weight]
  by_cases hg : GeneratesUnits ActiveInferenceProfileDeepExample.squares ∅ {1} π
  · rw [handedHabit_weight_of_generated π hg]
    simp [hπ]
  · rw [handedHabit_weight_of_not_generated π hg]
    norm_num

/-- Premise-free fixture result: every yielded step-zero turn enacts return. -/
theorem point_softYields_action_return
    (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)
    (r : TurnOutput (Finset (Fin 2)))
    (hr : (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).SoftYields
      (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.model.A
      (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.model.A_nonneg
      (pointStream obs) 0 (by norm_num) r) :
    r.action = {1} :=
  softYields_action_return pointPrediction pointPrediction_nonneg pointPrediction_sum β₁ obs
    (point_habit_dominates β₁) r hr

/-- A step-zero turn exists, so the return theorem is non-vacuous. -/
theorem point_softYields_exists (β₁ : PolicyTemperature) (obs : ℕ → Fin 3) :
    ∃ r : TurnOutput (Finset (Fin 2)),
      (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).SoftYields
        (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.model.A
        (fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁).gen.model.A_nonneg
        (pointStream obs) 0 (by norm_num) r := by
  let x := fixtureTrial pointPrediction pointPrediction_nonneg pointPrediction_sum β₁
  apply x.exists_softYields x.gen.model.A x.gen.model.A_nonneg (pointStream obs) 0 (by norm_num)
  · exact softFreeEnergy_zero_ne_bot pointPrediction pointPrediction_nonneg pointPrediction_sum β₁ obs
  · refine ⟨returnPolicy, ?_, ?_, ?_⟩
    · change 0 < handedHabit.weight returnPolicy
      rw [handedHabit_return_weight]
      norm_num
    · exact softFreeEnergy_zero_ne_top pointPrediction pointPrediction_nonneg pointPrediction_sum β₁ obs returnPolicy
    · exact gFrom_zero_ne_top pointPrediction pointPrediction_nonneg pointPrediction_sum β₁ obs returnPolicy

#print axioms point_softYields_action_return
#print axioms point_softYields_exists

end DarkTower.WarMachine.SituatedReturnTurn
