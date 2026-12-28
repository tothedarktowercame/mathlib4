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

end DarkTower.WarMachine.ActiveInferenceProfileDeepReturnInstance
