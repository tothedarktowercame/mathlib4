import DarkTower.WarMachine.CascadeBuildSituatedHabit

/-!
# A situated habit that genuinely depends on its start

This finite witness gives one selected square a nonempty prerequisite.  The
same one-step policy is generated when that prerequisite is in the situated
outcome's start and rejected when it is absent.  Thus the outcome-dependent
habit from `CascadeBuildSituatedHabit` retains operational information about
the start rather than merely carrying it as unused data.
-/

namespace DarkTower.WarMachine.SituatedHabitWitness

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild

/-- Square `false` requires `true` and yields `false`.  The second library
square is not selected by the fixture cascade. -/
def squares (i : Bool) : DoubleSquare Bool where
  ifHolds := if i then ∅ else {true}
  howeverHolds := ∅
  becauseHolds := ∅
  thenYields := if i then {true} else {false}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := by norm_num
  inEffect_le_one := by norm_num

private theorem noOrder (a b : Bool) :
    ¬ cascadeOrder squares {false} a b := by
  rintro ⟨_, t, ht⟩
  cases a <;> cases b <;>
    simp [memberPattern, inert, DoubleSquare.applied, DoubleSquare.needs, squares] at ht

private theorem noReach (a b : Bool) :
    ¬ Reach (cascadeOrder squares {false}) a b := by
  intro h
  induction h with
  | single h => exact noOrder _ _ h
  | tail _ h _ => exact noOrder _ _ h

private theorem enabledFromTrue :
    false ∈ actionsNow squares {false} {true} := by
  simp only [actionsNow, Cascade.CoApplicationKernel.enabledFrontier,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun q _ => noReach false q⟩
  simp [Cascade.CascadeTransition.guard, memberPattern, DoubleSquare.applied,
    DoubleSquare.needs, squares]

private theorem disabledFromEmpty :
    false ∉ actionsNow squares {false} ∅ := by
  intro h
  have hg := guard_of_mem_actionsNow squares {false} ∅ h
  simp [Cascade.CascadeTransition.guard, DoubleSquare.applied,
    DoubleSquare.needs, squares] at hg

private def fixturePartial : Partial Bool Bool :=
  ⟨{false}, ∅, .building, some false⟩

def policy : Policy (Finset Bool) 1 := fun _ => {false}

def goodOutcome : SituatedOpenOutcome Bool Bool Bool :=
  (({true}, fixturePartial), none, none)

def badOutcome : SituatedOpenOutcome Bool Bool Bool :=
  ((∅, fixturePartial), none, none)

private theorem generatedFromTrue :
    GeneratesUnits squares {true} {false} policy where
  member := by intro k; simp [policy]
  once := by intro k k'; exact Or.inr (Subsingleton.elim _ _)
  supplied := by
    intro k
    simp [policy, unitNeed, unitAvailable, DoubleSquare.needs, squares]
  enabled := by
    intro k
    have heq : actionsNow squares {false} {true} = {false} := by
      apply Finset.Subset.antisymm
      · exact actionsNow_subset squares {false} {true}
      · simpa using enabledFromTrue
    simpa [policy, unitAvailable, unitYield, squares] using heq

private theorem notGeneratedFromEmpty :
    ¬ GeneratesUnits squares ∅ {false} policy := by
  intro h
  let k : Fin 1 := 0
  have heq := h.enabled k
  have hm : false ∈ actionsNow squares (policy k)
      (unitAvailable squares ∅ policy k.val) := by
    rw [heq]
    simp [policy]
  apply disabledFromEmpty
  simpa [k, policy, unitAvailable] using hm

noncomputable def goodHabit : Habit (Policy (Finset Bool) 1) :=
  (situatedCascadeHabitLink squares (Habit.uniform _)).descend
    (fun o => if o = goodOutcome then 1 else 0)
    (fun o => by split_ifs <;> norm_num)

noncomputable def badHabit : Habit (Policy (Finset Bool) 1) :=
  (situatedCascadeHabitLink squares (Habit.uniform _)).descend
    (fun o => if o = badOutcome then 1 else 0)
    (fun o => by split_ifs <;> norm_num)

theorem goodHabit_policy_pos : 0 < goodHabit.weight policy := by
  unfold goodHabit
  rw [situatedCascadeHabitLink_positiveSupport]
  · exact ⟨goodOutcome, by simp [goodOutcome], generatedFromTrue⟩
  · intro π
    norm_num [Habit.uniform]

theorem badHabit_policy_zero : badHabit.weight policy = 0 := by
  unfold badHabit
  rw [situatedCascadeHabitLink_point]
  simp only [generatedUnitHabit]
  rw [if_neg (by simpa [badOutcome, fixturePartial] using notGeneratedFromEmpty)]

/-- The two point-descended habits differ solely because their situated
outcomes carry different starts. -/
theorem situatedHabit_differs_by_start : goodHabit ≠ badHabit := by
  intro h
  have hw : goodHabit.weight policy = badHabit.weight policy :=
    congrFun (congrArg Habit.weight h) policy
  rw [badHabit_policy_zero] at hw
  exact (ne_of_gt goodHabit_policy_pos) hw

#print axioms goodHabit_policy_pos
#print axioms badHabit_policy_zero
#print axioms situatedHabit_differs_by_start

end DarkTower.WarMachine.SituatedHabitWitness
