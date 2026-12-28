import DarkTower.WarMachine.SituatedReturnPlanPrediction
import DarkTower.WarMachine.SituatedReturnTurn

/-!
# A blocker for square-membership-only return support

Containing square `1` is not sufficient to generate the return policy.  If
the handed-down start already contains the square's produced fact `true`, the
square is not in `actionsNow`.  This finite counterexample records why the
proposed general handed-habit theorem needs a stronger support predicate.
-/

namespace DarkTower.WarMachine.SituatedReturnHandedHabit

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open SituatedReturnActionFixture
open ActiveInferenceProfileDeepExample

def blockedPartial : Partial (Fin 2) (Fin 2) :=
  ⟨{1}, ∅, .building, some 1⟩

def blockedOutcome : PlanOutcome := (({true}, blockedPartial), none, none)

def blockedPrediction (o : PlanOutcome) : ℝ := if o = blockedOutcome then 1 else 0

theorem blockedPrediction_nonneg (o : PlanOutcome) : 0 ≤ blockedPrediction o := by
  unfold blockedPrediction
  split_ifs <;> norm_num

theorem blockedPrediction_sum : ∑ o, blockedPrediction o = 1 := by
  simp [blockedPrediction]

theorem blockedPrediction_support (o : PlanOutcome)
    (h : 1 ∉ o.1.2.squares) : blockedPrediction o = 0 := by
  unfold blockedPrediction
  split_ifs with ho
  · subst o
    simp [blockedOutcome, blockedPartial] at h
  · rfl

private theorem returnPolicy_not_generated_blocked :
    ¬ GeneratesUnits squares {true} {1} returnPolicy := by
  intro hgen
  let k : Fin 1 := 0
  have hsub := hgen.enabled k
  have hmem : (1 : Fin 2) ∈ actionsNow squares {1} {true} := by
    have hm : (1 : Fin 2) ∈ actionsNow squares (returnPolicy k)
        (unitAvailable squares {true} returnPolicy k.val) := by
      rw [hsub]
      simp [returnPolicy]
    simpa [k, returnPolicy, unitAvailable] using hm
  have hg := guard_of_mem_actionsNow squares {1} {true} hmem
  simp [squares, Cascade.CascadeTransition.guard, DoubleSquare.applied] at hg

noncomputable def blockedHabit : Habit ActionPolicy :=
  (situatedCascadeHabitLink squares returnHabit).descend
    blockedPrediction blockedPrediction_nonneg

/-- Despite normalized mass one on snapshots containing square `1`, the
return policy has handed weight zero because it is not enabled at the start. -/
theorem blockedHabit_return_weight : blockedHabit.weight returnPolicy = 0 := by
  unfold blockedHabit blockedPrediction
  rw [situatedCascadeHabitLink_point]
  simp [generatedUnitHabit, blockedOutcome, blockedPartial,
    returnPolicy_not_generated_blocked]

theorem requested_return_weight_two_is_false :
    blockedHabit.weight returnPolicy ≠ 2 := by
  rw [blockedHabit_return_weight]
  norm_num

#print axioms blockedPrediction_support
#print axioms blockedHabit_return_weight
#print axioms requested_return_weight_two_is_false

end DarkTower.WarMachine.SituatedReturnHandedHabit
