import DarkTower.WarMachine.ActiveInferenceProfileDeepReturn
import DarkTower.WarMachine.ActiveInferenceProfileDeepExample

/-! # Concrete operator-return semantics -/

namespace DarkTower.WarMachine.ActiveInferenceProfileDeepReturnInstance

open DarkTower.AIF
open DarkTower.AIF.Cascade
open DarkTower.AIF.PolicyPrecision
open ActiveInferenceProfileDeepExample

local instance : Nonempty (HandedOver Bool (Fin 2)) := ⟨⟨∅, ∅⟩⟩

def actionA : DirichletLearning.DirichletParams (Fin 3) (Finset Bool) where
  conc := fun o s =>
    if true ∈ s then (if o = 2 then 3 else 1)
    else if false ∈ s then (if o = 1 then 3 else 1)
    else if o = 0 then 3 else 1
  pos := by intros o s; split_ifs <;> norm_num

noncomputable def actionCounts :
    Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1 where
  a := actionA
  b := fun u s s' => cascadeStep squares u s s' + 1
  b_pos := by
    intro u s s'
    have h := Cascade.CoApplicationKernel.coApplyKernel_nonneg
      (memberPattern squares u) (cascadeOrder squares u) s s'
    change 0 ≤ cascadeStep squares u s s' at h
    linarith
  c := fun _ => 1
  c_pos := by intros; norm_num
  d := fun _ => 1
  d_pos := by intros; norm_num
  e := Habit.uniform _

noncomputable def profile :
    ActiveInferenceProfileDeep (PUnit : Type) (PUnit : Type) (PUnit : Type)
      (PUnit : Type) (PUnit : Type) (Fin 3) Bool (Fin 2) 1 1 1 where
  squares := squares
  baseHabit := Habit.uniform _
  baseHabit_positive := by intros; norm_num [Habit.uniform]
  taskTrial := taskCounts.trial ⟨1, by norm_num⟩ (by norm_num)
  constructionCounts := constructionCounts
  constructionBeta := ⟨1, by norm_num⟩
  constructionLengthPositive := by norm_num
  taskConstructionLink := unitLink
  actionCounts := actionCounts
  actionBeta := ⟨1, by norm_num⟩
  actionLengthPositive := by norm_num
  actionLeak := 1
  actionLeak_pos := by norm_num
  actionCounts_b := by intros; rfl

def handed : HandedOver Bool (Fin 2) := ⟨∅, {0, 1}⟩
def Ou (h : HandedOver Bool (Fin 2)) : ℝ := if h = handed then 1 else 0
theorem Ou_nonneg (h) : 0 ≤ Ou h := by simp [Ou]; split_ifs <;> norm_num
theorem Ou_sum : ∑ h, Ou h = 1 := by simp [Ou]

noncomputable def q : Finset Bool → ℝ := profile.constructionActionLink.descend Ou
theorem q_eq : q = fun s => if s = ∅ then 1 else 0 := by
  funext s
  change situationLink.descend (fun h => if h = handed then 1 else 0) s = _
  rw [Link.descend_point]
  rfl

def returnUnit : Finset (Fin 2) := {1}
def attemptUnit : Finset (Fin 2) := {0}

private theorem emptyCascadeOrder (u : Finset (Fin 2)) (hu : u = {0} ∨ u = {1}) :
    ∀ x y, ¬ cascadeOrder squares u x y := by
  rcases hu with rfl | rfl
  all_goals
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [cascadeOrder, Cascade.ContainmentOrder.containmentOrder, memberPattern,
        squares, inert, DoubleSquare.applied]

theorem actionNow_return : actionsNow squares returnUnit ∅ = returnUnit := by
  classical
  have hr := emptyCascadeOrder returnUnit (Or.inr rfl)
  have hnr : ∀ x y, ¬ Reach (cascadeOrder squares returnUnit) x y :=
    fun _ _ => Cascade.CoApplicationKernel.not_reach_of_empty hr
  ext i
  fin_cases i <;>
    simp [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, memberPattern,
      squares, returnUnit, inert, Cascade.CascadeTransition.guard,
      DoubleSquare.applied, DoubleSquare.needs]
  exact hnr 1 1

theorem actionNow_attempt : actionsNow squares attemptUnit ∅ = attemptUnit := by
  classical
  have hr := emptyCascadeOrder attemptUnit (Or.inl rfl)
  have hnr : ∀ x y, ¬ Reach (cascadeOrder squares attemptUnit) x y :=
    fun _ _ => Cascade.CoApplicationKernel.not_reach_of_empty hr
  ext i
  fin_cases i <;>
    simp [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, memberPattern,
      squares, attemptUnit, inert, Cascade.CascadeTransition.guard,
      DoubleSquare.applied, DoubleSquare.needs]
  exact hnr 0 0

theorem sum_finset_bool (f : Finset Bool → ℝ) :
    ∑ s, f s = f ∅ + f {false} + f {true} + f {false, true} := by
  classical
  rw [show (Finset.univ : Finset (Finset Bool)) =
    {∅, {false}, {true}, {false, true}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_fin3 (i : Fin 3) :
    (∑ x : Fin 3, if x = i then (3 : ℝ) else 1) = 5 := by
  rw [show (∑ x : Fin 3, if x = i then (3 : ℝ) else 1) =
      ∑ x : Fin 3, (1 + if x = i then (2 : ℝ) else 0) by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x = i
    · rw [if_pos h, if_pos h]
      norm_num
    · rw [if_neg h, if_neg h]
      norm_num]
  norm_num [Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem fin_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem fin_two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private theorem cascade_return (s' : Finset Bool) :
    cascadeStep squares returnUnit ∅ s' =
      Cascade.CascadeTransition.patternKernel (squares 1).applied ∅ s' :=
  cascadeStep_of_single squares returnUnit actionNow_return s'

private theorem cascade_attempt (s' : Finset Bool) :
    cascadeStep squares attemptUnit ∅ s' =
      Cascade.CascadeTransition.patternKernel (squares 0).applied ∅ s' :=
  cascadeStep_of_single squares attemptUnit actionNow_attempt s'

private theorem noActions : actionsNow squares (∅ : Finset (Fin 2)) ∅ = ∅ := by
  apply Finset.Subset.antisymm
  · exact actionsNow_subset squares ∅ ∅
  · exact Finset.empty_subset _

private theorem cascade_noop (s' : Finset Bool) :
    cascadeStep squares ∅ ∅ s' = if s' = ∅ then 1 else 0 :=
  cascadeStep_of_none squares ∅ noActions s'

theorem predicted_return_two :
    ActiveInferenceProfileDeep.predictedObservationOf
      (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q returnUnit 2 = 11 / 25 := by
  unfold ActiveInferenceProfileDeep.predictedObservationOf
  change ∑ s, q s * ∑ s', profile.actionCounts.model.B returnUnit s s' *
    profile.actionCounts.model.A s' 2 = _
  have houter : (∑ s, q s * ∑ s', profile.actionCounts.model.B returnUnit s s' *
      profile.actionCounts.model.A s' 2) =
      q ∅ * ∑ s', profile.actionCounts.model.B returnUnit ∅ s' *
        profile.actionCounts.model.A s' 2 := by
    apply Fintype.sum_eq_single
    intro s hs
    rw [q_eq]
    simp [hs]
  rw [houter, q_eq]
  simp only [if_pos, one_mul]
  have hc : ∀ s', cascadeStep squares {1} ∅ s' =
      Cascade.CascadeTransition.patternKernel (squares 1).applied ∅ s' := by
    intro s'
    simpa [returnUnit] using cascade_return s'
  have hcfun : cascadeStep squares {1} ∅ =
      Cascade.CascadeTransition.patternKernel (squares 1).applied ∅ := funext hc
  simp_rw [Concentrations.model_B, profile.actionCounts_b]
  simp only [profile]
  simp only [returnUnit]
  rw [hcfun]
  simp_rw [sum_finset_bool]
  norm_num [profile, actionCounts, actionA, Concentrations.model, returnUnit, squares,
    Cascade.CascadeTransition.patternKernel, DoubleSquare.applied, sum_fin3,
    fin_two_ne_zero, fin_two_ne_one,
    show ({false, true} : Finset Bool) ≠ {true} by decide]

theorem predicted_attempt_two :
    ActiveInferenceProfileDeep.predictedObservationOf
      (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q attemptUnit 2 = 9 / 25 := by
  unfold ActiveInferenceProfileDeep.predictedObservationOf
  change ∑ s, q s * ∑ s', profile.actionCounts.model.B attemptUnit s s' *
    profile.actionCounts.model.A s' 2 = _
  have houter : (∑ s, q s * ∑ s', profile.actionCounts.model.B attemptUnit s s' *
      profile.actionCounts.model.A s' 2) =
      q ∅ * ∑ s', profile.actionCounts.model.B attemptUnit ∅ s' *
        profile.actionCounts.model.A s' 2 := by
    apply Fintype.sum_eq_single
    intro s hs
    rw [q_eq]
    simp [hs]
  rw [houter, q_eq]
  simp only [if_pos, one_mul]
  have hc : ∀ s', cascadeStep squares {0} ∅ s' =
      Cascade.CascadeTransition.patternKernel (squares 0).applied ∅ s' := by
    intro s'
    simpa [attemptUnit] using cascade_attempt s'
  have hcfun : cascadeStep squares {0} ∅ =
      Cascade.CascadeTransition.patternKernel (squares 0).applied ∅ := funext hc
  simp_rw [Concentrations.model_B, profile.actionCounts_b]
  simp only [profile]
  simp only [attemptUnit]
  rw [hcfun]
  simp_rw [sum_finset_bool]
  norm_num [profile, actionCounts, actionA, Concentrations.model, attemptUnit, squares,
    Cascade.CascadeTransition.patternKernel, DoubleSquare.applied, sum_fin3,
    fin_two_ne_zero, fin_two_ne_one,
    show ({false, true} : Finset Bool) ≠ {false} by decide]

theorem predicted_noop_two :
    ActiveInferenceProfileDeep.predictedObservationOf
      (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q ∅ 2 = 9 / 25 := by
  unfold ActiveInferenceProfileDeep.predictedObservationOf
  change ∑ s, q s * ∑ s', profile.actionCounts.model.B ∅ s s' *
    profile.actionCounts.model.A s' 2 = _
  have houter : (∑ s, q s * ∑ s', profile.actionCounts.model.B ∅ s s' *
      profile.actionCounts.model.A s' 2) =
      q ∅ * ∑ s', profile.actionCounts.model.B ∅ ∅ s' *
        profile.actionCounts.model.A s' 2 := by
    apply Fintype.sum_eq_single
    intro s hs
    rw [q_eq]
    simp [hs]
  rw [houter, q_eq]
  simp only [if_pos, one_mul]
  have hcfun : cascadeStep squares ∅ ∅ = fun s' => if s' = ∅ then 1 else 0 :=
    funext cascade_noop
  simp_rw [Concentrations.model_B, profile.actionCounts_b]
  simp only [profile]
  rw [hcfun]
  simp_rw [sum_finset_bool]
  norm_num [profile, actionCounts, actionA, Concentrations.model, squares, sum_fin3,
    fin_two_ne_zero, fin_two_ne_one]

def returnPolicy : Policy (Finset (Fin 2)) 1 := fun _ => returnUnit
def noopPolicy : Policy (Finset (Fin 2)) 1 := fun _ => ∅

theorem returnPolicy_generated :
    GeneratesUnits squares handed.situation handed.cascade returnPolicy where
  member := by
    intro k i hi
    fin_cases i <;> simp [returnPolicy, returnUnit, handed] at hi ⊢
  once := by
    intro k k'
    right
    exact Subsingleton.elim _ _
  supplied := by
    intro k
    simp [unitNeed, returnPolicy, returnUnit, squares, DoubleSquare.needs]
  enabled := by
    intro k
    simpa [returnPolicy, returnUnit, handed, unitAvailable] using actionNow_return

theorem returnPolicy_habit_positive :
    0 < (profile.constructionActionHabit.descend Ou Ou_nonneg).weight returnPolicy := by
  change 0 < ((cascadeHabitLink squares (Habit.uniform _)).descend Ou Ou_nonneg).weight
    returnPolicy
  rw [cascadeHabitLink_positiveSupport squares (Habit.uniform _) Ou Ou_nonneg]
  · exact ⟨handed, by simp [Ou], returnPolicy_generated⟩
  · intro π
    norm_num [Habit.uniform]

theorem noopPolicy_habit_positive :
    0 < (profile.constructionActionHabit.descend Ou Ou_nonneg).weight noopPolicy := by
  change 0 < ((cascadeHabitLink squares (Habit.uniform _)).descend Ou Ou_nonneg).weight
    noopPolicy
  rw [cascadeHabitLink_positiveSupport squares (Habit.uniform _) Ou Ou_nonneg]
  · exact ⟨handed, by simp [Ou], by
      change GeneratesUnits squares handed.situation handed.cascade
        (fun _ : Fin 1 => (∅ : Finset (Fin 2)))
      exact generatesUnits_empty squares handed.situation handed.cascade⟩
  · intro π
    norm_num [Habit.uniform]

def observationCost (o : Fin 3) : ℝ := if o = 2 then 1 else 0

noncomputable def returnSemantics :
    profile.ReturnOccurrenceSemantics Ou Ou_nonneg Ou_sum where
  occurrence := 1
  isOperatorAsk := fun i => i = 1
  occurrence_is_ask := rfl
  attemptUnit := attemptUnit
  attempt_ne_return := by decide
  return_ne_noop := by decide
  cost := observationCost
  return_observation_differs_attempt := by
    intro h
    have h2 := congrFun h 2
    change ActiveInferenceProfileDeep.predictedObservationOf
      (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q returnUnit 2 =
      ActiveInferenceProfileDeep.predictedObservationOf
        (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q attemptUnit 2 at h2
    rw [predicted_return_two, predicted_attempt_two] at h2
    norm_num at h2
  return_observation_differs_noop := by
    intro h
    have h2 := congrFun h 2
    change ActiveInferenceProfileDeep.predictedObservationOf
      (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q returnUnit 2 =
      ActiveInferenceProfileDeep.predictedObservationOf
        (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q ∅ 2 at h2
    rw [predicted_return_two, predicted_noop_two] at h2
    norm_num at h2
  return_has_cost := by
    unfold ActiveInferenceProfileDeep.expectedObservationCost observationCost
    rw [Fintype.sum_eq_single 2]
    · change ActiveInferenceProfileDeep.predictedObservationOf
        (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q returnUnit 2 * 1 ≠ 0
      rw [predicted_return_two]
      norm_num
    · intro o ho
      simp [ho]
  preference_can_value_return := by
    refine ⟨0, 2, ?_, ?_⟩
    · change 0 < (profile.actionCounts.trial profile.actionBeta
        profile.actionLengthPositive).gen.C.mass 0 2
      norm_num [profile, actionCounts, Concentrations.trial, Concentrations.preference,
        Preference.constant]
    · change 0 < ActiveInferenceProfileDeep.predictedObservationOf
        (profile.actionTrialAt Ou Ou_nonneg Ou_sum) q returnUnit 2
      rw [predicted_return_two]
      norm_num
  return_supported := ⟨returnPolicy, 0, returnPolicy_habit_positive, rfl⟩
  return_not_forced := ⟨noopPolicy, noopPolicy_habit_positive, by
    intro k
    simp [noopPolicy]⟩

theorem returnSemantics_nonempty :
    Nonempty (profile.ReturnOccurrenceSemantics Ou Ou_nonneg Ou_sum) :=
  ⟨returnSemantics⟩

end DarkTower.WarMachine.ActiveInferenceProfileDeepReturnInstance
