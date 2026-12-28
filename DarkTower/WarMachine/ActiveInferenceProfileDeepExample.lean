import DarkTower.WarMachine.ActiveInferenceProfileDeepOver

/-!
# An inhabited leaky deep profile

This fixture keeps the action state `Finset Bool` (four states). Its starting
transition counts are the cascade kernel plus leak one, so all concentrations
are positive without pretending that the normalized transition is exact.
-/

namespace DarkTower.WarMachine.ActiveInferenceProfileDeepExample

open DarkTower.AIF
open DarkTower.AIF.Cascade
open DarkTower.AIF.PolicyPrecision

local instance : Nonempty (HandedOver Bool (Fin 2)) := ⟨⟨∅, ∅⟩⟩

def squares (i : Fin 2) : DoubleSquare Bool where
  ifHolds := ∅
  howeverHolds := ∅
  becauseHolds := ∅
  thenYields := if i = 0 then {false} else {true}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := by norm_num
  inEffect_le_one := by norm_num

def constantA (O S : Type*) : DirichletLearning.DirichletParams O S where
  conc := fun _ _ => 1
  pos := by intros; norm_num

noncomputable def taskCounts : Concentrations (PUnit : Type) (PUnit : Type) (PUnit : Type) 1 where
  a := constantA PUnit PUnit
  b := fun _ _ _ => 1
  b_pos := by intros; norm_num
  c := fun _ => 1
  c_pos := by intros; norm_num
  d := fun _ => 1
  d_pos := by intros; norm_num
  e := Habit.uniform _

noncomputable def constructionCounts :
    Concentrations (PUnit : Type) (HandedOver Bool (Fin 2)) (PUnit : Type) 1 where
  a := constantA (HandedOver Bool (Fin 2)) PUnit
  b := fun _ _ _ => 1
  b_pos := by intros; norm_num
  c := fun _ => 1
  c_pos := by intros; norm_num
  d := fun _ => 1
  d_pos := by intros; norm_num
  e := Habit.uniform _

noncomputable def actionCounts :
    Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1 where
  a := constantA (Fin 3) (Finset Bool)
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

def unitLink : Link (PUnit : Type) (PUnit : Type) where
  toState := fun _ _ => 1
  nonneg := by intros; norm_num
  sum_one := by intro; simp

noncomputable def profile :
    ActiveInferenceProfileDeep (PUnit : Type) (PUnit : Type) (PUnit : Type)
      (PUnit : Type) (PUnit : Type) (Fin 3)
      Bool (Fin 2) 1 1 1 where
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

theorem profile_nonempty :
    Nonempty (ActiveInferenceProfileDeep (PUnit : Type) (PUnit : Type) (PUnit : Type)
      (PUnit : Type) (PUnit : Type) (Fin 3)
      Bool (Fin 2) 1 1 1) := ⟨profile⟩

theorem profileOver_nonempty :
    Nonempty (ActiveInferenceProfileDeepOver (PUnit : Type) (PUnit : Type) (PUnit : Type)
      (PUnit : Type) (HandedOver Bool (Fin 2)) (PUnit : Type) (Fin 3)
      Bool (Fin 2) 1 1 1) :=
  ⟨ActiveInferenceProfileDeepOver.ofDeep profile⟩

private theorem noActions (s : Finset Bool) :
    actionsNow squares (∅ : Finset (Fin 2)) s = ∅ := by
  apply Finset.Subset.antisymm
  · exact actionsNow_subset squares ∅ s
  · exact Finset.empty_subset _

theorem transition_stays_put :
    (profile.actionCounts.trial profile.actionBeta profile.actionLengthPositive).gen.model.B
      (∅ : Finset (Fin 2)) ∅ ∅ = 2 / 5 := by
  calc
    _ = (cascadeStep squares ∅ ∅ ∅ + 1) /
        (1 + Fintype.card (Finset Bool) * 1) :=
      profile.actionTransition_formula ∅ ∅ ∅
    _ = 2 / 5 := by
      rw [cascadeStep_of_none squares ∅ (noActions ∅) ∅]
      norm_num

theorem transition_leaks_elsewhere :
    (profile.actionCounts.trial profile.actionBeta profile.actionLengthPositive).gen.model.B
      (∅ : Finset (Fin 2)) ∅ {false} = 1 / 5 := by
  calc
    _ = (cascadeStep squares ∅ ∅ {false} + 1) /
        (1 + Fintype.card (Finset Bool) * 1) :=
      profile.actionTransition_formula ∅ ∅ {false}
    _ = 1 / 5 := by
      rw [cascadeStep_of_none squares ∅ (noActions ∅) {false}]
      norm_num

/-- The profile support theorem is applicable without any extra profile
hypothesis; its remaining premises are precisely a selected unit with positive
action mass and membership of the named occurrence. -/
theorem selectedOccurrenceSupported_worked
    (Ou : HandedOver Bool (Fin 2) → ℝ) (hOu : ∀ h, 0 ≤ Ou h)
    (hsum : ∑ h, Ou h = 1) (obs : ℕ → Fin 3) (β : PolicyTemperature)
    (unit : Finset (Fin 2)) (i : Fin 2)
    (hselect : (profile.actionTrialAt Ou hOu hsum).Selects obs β 0 (by norm_num) unit)
    (hmass : 0 < (profile.actionTrialAt Ou hOu hsum).actionMass obs β 0 (by norm_num) unit)
    (hi : i ∈ unit) :
    ∃ h : HandedOver Bool (Fin 2), 0 < Ou h ∧ i ∈ h.cascade :=
  profile.selectedOccurrenceSupported Ou hOu hsum obs β 0 (by norm_num) unit i
    hselect hmass hi

end DarkTower.WarMachine.ActiveInferenceProfileDeepExample
