import DarkTower.WarMachine.ActiveInferenceProfileDeep

/-!
# Deep construction over a richer outcome

Deep nesting permits several outcome kinds (`futon2/holes/labs/wm-contract/refs/dacosta2020.txt:1273-1282`) and passes an upper estimate into the lower process (`dacosta2020.txt:1289-1301`). This module lets a rich construction outcome expose the `HandedOver` value used by the existing state and habit links. The choice of that projection, and its use for partial War Machine cascades, are War Machine structure.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF

variable {O₂ V I : Type*} [Fintype O₂] [DecidableEq O₂]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {T₁ : ℕ}

/-- State link obtained by reading a hand-over value from a richer outcome. -/
def situationLinkOver (handed : O₂ → HandedOver V I) : Link O₂ (Finset V) where
  toState := fun o => situationLink.toState (handed o)
  nonneg := fun o => situationLink.nonneg (handed o)
  sum_one := fun o => situationLink.sum_one (handed o)

/-- Habit link obtained by reading a hand-over value from a richer outcome. -/
noncomputable def cascadeHabitLinkOver (squares : I → DoubleSquare V)
    (E : Habit (Policy (Finset I) T₁)) (handed : O₂ → HandedOver V I) :
    HabitLink O₂ (Policy (Finset I) T₁) where
  toPolicy := fun o => (cascadeHabitLink squares E).toPolicy (handed o)
  nonneg := fun o => (cascadeHabitLink squares E).nonneg (handed o)

theorem cascadeHabitLinkOver_positiveSupport
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (handed : O₂ → HandedOver V I) (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o)
    (hE : ∀ π, 0 < E.weight π) (π : Policy (Finset I) T₁) :
    0 < ((cascadeHabitLinkOver squares E handed).descend Ou hOu).weight π ↔
      ∃ o, 0 < Ou o ∧ GeneratesUnits squares (handed o).situation (handed o).cascade π := by
  classical
  unfold HabitLink.descend
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ho⟩
      simp only [cascadeHabitLinkOver, cascadeHabitLink] at ho
      split_ifs at ho with hg
      · rcases mul_pos_iff.mp ho with hp | hn
        · exact ⟨o, hp.2, hg⟩
        · exact (not_lt_of_ge (E.nonneg π) hn.1).elim
      · simp at ho
    · rintro ⟨o, ho, hg⟩
      exact ⟨o, by simp [cascadeHabitLinkOver, cascadeHabitLink, hg, mul_pos (hE π) ho]⟩
  · intro o _
    exact mul_nonneg ((cascadeHabitLinkOver squares E handed).nonneg o π) (hOu o)

theorem cascadeHabitLinkOver_unsupported_zero
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (handed : O₂ → HandedOver V I) (Ou : O₂ → ℝ) (hOu : ∀ o, 0 ≤ Ou o)
    (π : Policy (Finset I) T₁)
    (h : ∀ o, 0 < Ou o → ¬ GeneratesUnits squares (handed o).situation (handed o).cascade π) :
    ((cascadeHabitLinkOver squares E handed).descend Ou hOu).weight π = 0 := by
  classical
  unfold HabitLink.descend
  apply Finset.sum_eq_zero
  intro o _
  simp only [cascadeHabitLinkOver, cascadeHabitLink]
  split_ifs with hg
  · have hz : Ou o = 0 := le_antisymm (le_of_not_gt (fun hp => h o hp hg)) (hOu o)
    simp [hz]
  · simp

theorem situationLinkOver_id :
    situationLinkOver (fun h : HandedOver V I => h) = situationLink := rfl

theorem cascadeHabitLinkOver_id (squares : I → DoubleSquare V)
    (E : Habit (Policy (Finset I) T₁)) :
    cascadeHabitLinkOver squares E (fun h : HandedOver V I => h) =
      cascadeHabitLink squares E := rfl

end DarkTower.WarMachine
