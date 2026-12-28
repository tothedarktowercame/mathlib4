import DarkTower.WarMachine.CascadeBuildSituatedHabit

/-!
# A situated snapshot whose action habit favours return

This finite fixture reuses the established two-square action vocabulary.  Its
partial cascade contains the distinguished return occurrence `1`, and its base
habit gives the singleton return policy weight two and every other policy
weight one.  This preference for return is a choice made for the example.  The
fixture's constant likelihood and preference do not distinguish policies by
expected free energy, so the example will prefer return by habit only.

`HabitLink.descend` is a nonnormalised weighted sum.  Consequently a point
prediction preserves the base weights, while a mixed prediction scales the
return policy by the mass of snapshots that generate it.
-/

namespace DarkTower.WarMachine.SituatedReturnActionFixture

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.Cascade
open ActiveInferenceProfileDeepExample

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev ActionPolicy := Policy (Finset (Fin 2)) 1

def returnPartial : Partial (Fin 2) (Fin 2) :=
  ⟨{1}, ∅, .building, some 1⟩

def returnOutcome : PlanOutcome := ((∅, returnPartial), none, none)
def emptyOutcome : PlanOutcome := ((∅, start), none, none)

def pointPrediction (o : PlanOutcome) : ℝ := if o = returnOutcome then 1 else 0

theorem pointPrediction_nonneg (o : PlanOutcome) : 0 ≤ pointPrediction o := by
  unfold pointPrediction
  split_ifs <;> norm_num

theorem pointPrediction_sum : ∑ o, pointPrediction o = 1 := by
  simp [pointPrediction]

def returnPolicy : ActionPolicy := fun _ => {1}
def emptyPolicy : ActionPolicy := fun _ => ∅

noncomputable def returnHabit : Habit ActionPolicy where
  weight := fun π => if π = returnPolicy then 2 else 1
  nonneg := by intro π; split_ifs <;> norm_num

theorem returnHabit_positive (π : ActionPolicy) : 0 < returnHabit.weight π := by
  change 0 < if π = returnPolicy then 2 else 1
  split_ifs <;> norm_num

private theorem returnNoOrder (a b : Fin 2) :
    ¬ cascadeOrder squares {1} a b := by
  intro h
  fin_cases a <;> fin_cases b <;>
    simp [cascadeOrder, Cascade.ContainmentOrder.containmentOrder, memberPattern,
      squares, inert, DoubleSquare.applied] at h

private theorem returnNoReach (a b : Fin 2) :
    ¬ Reach (cascadeOrder squares {1}) a b := by
  intro h
  induction h with
  | single h => exact returnNoOrder _ _ h
  | tail _ h _ => exact returnNoOrder _ _ h

private theorem actionsNow_return : actionsNow squares {1} ∅ = {1} := by
  ext i
  fin_cases i <;>
    simp [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, memberPattern,
      squares, inert, Cascade.CascadeTransition.guard, DoubleSquare.applied,
      DoubleSquare.needs, returnNoReach]

private theorem returnPolicy_generated :
    GeneratesUnits squares ∅ {1} returnPolicy where
  member := by intro k; simp [returnPolicy]
  once := by intro k k'; exact Or.inr (Subsingleton.elim _ _)
  supplied := by
    intro k
    simp [returnPolicy, unitNeed, unitAvailable, DoubleSquare.needs, squares]
  enabled := by
    intro k
    simpa [returnPolicy, unitAvailable] using actionsNow_return

private theorem emptyPolicy_generated (c : Finset (Fin 2)) :
    GeneratesUnits squares ∅ c emptyPolicy := by
  change GeneratesUnits squares ∅ c (fun _ : Fin 1 => (∅ : Finset (Fin 2)))
  exact generatesUnits_empty squares ∅ c

private theorem emptyPolicy_ne_returnPolicy : emptyPolicy ≠ returnPolicy := by
  intro h
  have := congrFun h (0 : Fin 1)
  simp [emptyPolicy, returnPolicy] at this

private theorem returnPolicy_not_generated_empty :
    ¬ GeneratesUnits squares ∅ ∅ returnPolicy := by
  intro h
  have hm := h.member (0 : Fin 1)
  have : (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) := hm (by simp [returnPolicy])
  simp at this

noncomputable def handedHabit : Habit ActionPolicy :=
  (situatedCascadeHabitLink squares returnHabit).descend
    pointPrediction pointPrediction_nonneg

/-- The point snapshot hands down the return policy with its base weight two. -/
theorem handedHabit_return_weight : handedHabit.weight returnPolicy = 2 := by
  unfold handedHabit pointPrediction
  rw [situatedCascadeHabitLink_point]
  simp [returnOutcome, returnPartial]
  simp [generatedUnitHabit, returnHabit, returnPolicy_generated]

/-- The all-empty policy is generated and retains base weight one. -/
theorem handedHabit_empty_weight : handedHabit.weight emptyPolicy = 1 := by
  unfold handedHabit pointPrediction
  rw [situatedCascadeHabitLink_point]
  simp [generatedUnitHabit, returnHabit, returnOutcome, returnPartial,
    emptyPolicy_generated, emptyPolicy_ne_returnPolicy]

/-- Every policy's handed weight: its base `2/1` weight when the return
snapshot generates it, and zero otherwise. -/
theorem handedHabit_weight (π : ActionPolicy) :
    handedHabit.weight π =
      (generatedUnitHabit squares returnHabit ∅ {1}).weight π := by
  unfold handedHabit pointPrediction
  rw [situatedCascadeHabitLink_point]
  simp [returnOutcome, returnPartial]

theorem handedHabit_weight_of_generated (π : ActionPolicy)
    (hπ : GeneratesUnits squares ∅ {1} π) :
    handedHabit.weight π = if π = returnPolicy then 2 else 1 := by
  rw [handedHabit_weight]
  simp [generatedUnitHabit, hπ, returnHabit]

theorem handedHabit_weight_of_not_generated (π : ActionPolicy)
    (hπ : ¬ GeneratesUnits squares ∅ {1} π) :
    handedHabit.weight π = 0 := by
  rw [handedHabit_weight]
  simp [generatedUnitHabit, hπ]

/-! ## A return/empty mixture -/

def mixedPrediction (p : ℝ) (o : PlanOutcome) : ℝ :=
  p * (if o = returnOutcome then 1 else 0) +
    (1 - p) * (if o = emptyOutcome then 1 else 0)

theorem returnOutcome_ne_emptyOutcome : returnOutcome ≠ emptyOutcome := by
  decide

theorem mixedPrediction_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (o : PlanOutcome) : 0 ≤ mixedPrediction p o := by
  unfold mixedPrediction
  positivity

theorem mixedPrediction_sum (p : ℝ) : ∑ o, mixedPrediction p o = 1 := by
  classical
  simp [mixedPrediction, Finset.sum_add_distrib]

noncomputable def mixedHabit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Habit ActionPolicy :=
  (situatedCascadeHabitLink squares returnHabit).descend
    (mixedPrediction p) (mixedPrediction_nonneg hp0 hp1)

/-- In the two-snapshot mixture, only the return snapshot generates the
return policy, so its handed weight is `2p`. -/
theorem mixedHabit_return_weight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mixedHabit p hp0 hp1).weight returnPolicy = 2 * p := by
  classical
  unfold mixedHabit HabitLink.descend mixedPrediction
  simp only [mul_add, Finset.sum_add_distrib]
  simp [situatedCascadeHabitLink, cascadeHabitLinkOver,
    cascadeHabitLink, situatedHanded, returnOutcome, emptyOutcome, returnPartial,
    start, returnPolicy_generated, returnPolicy_not_generated_empty, returnHabit]

/-- The empty policy is generated by both snapshots, so their masses sum to
one and its handed weight remains one. -/
theorem mixedHabit_empty_weight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mixedHabit p hp0 hp1).weight emptyPolicy = 1 := by
  classical
  unfold mixedHabit HabitLink.descend mixedPrediction
  simp only [mul_add, Finset.sum_add_distrib]
  simp [situatedCascadeHabitLink, cascadeHabitLinkOver,
    cascadeHabitLink, situatedHanded, returnOutcome, emptyOutcome, returnPartial,
    start, emptyPolicy_generated, emptyPolicy_ne_returnPolicy, returnHabit]

#print axioms handedHabit_return_weight
#print axioms handedHabit_empty_weight
#print axioms handedHabit_weight
#print axioms handedHabit_weight_of_generated
#print axioms handedHabit_weight_of_not_generated
#print axioms mixedHabit_return_weight
#print axioms mixedHabit_empty_weight

end DarkTower.WarMachine.SituatedReturnActionFixture
