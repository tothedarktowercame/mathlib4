import DarkTower.AIF.CascadeBuildSituatedOutcome
import DarkTower.WarMachine.ActiveInferenceProfileDeepExample

/-!
# Habit descended from a situated build outcome

At a deep temporal boundary, "the policies at each level depend upon the
hidden states of the level above"
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:178-183`).
Conditioning the lower *habit* on the complete upper outcome is the War
Machine's specialization of that arrangement.  Here the action start comes
from each predicted situated outcome, rather than from one fixed external
situation, while the partial cascade fixes the generated-policy support.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild

variable {V I J : Type}

/-- Read the action start and selected squares from a situated build
outcome. -/
def situatedHanded (o : SituatedOpenOutcome V I J) : HandedOver V I :=
  ⟨o.1.1, o.1.2.squares⟩

/-- The action-policy habit obtained from a situated build outcome. -/
noncomputable def situatedCascadeHabitLink
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {T₁ : ℕ}
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁)) :
    HabitLink (SituatedOpenOutcome V I J) (Policy (Finset I) T₁) :=
  cascadeHabitLinkOver squares E situatedHanded

/-- Exact positive support of the situated descended habit when the base
habit is strictly positive. -/
theorem situatedCascadeHabitLink_positiveSupport
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {T₁ : ℕ}
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (Ou : SituatedOpenOutcome V I J → ℝ) (hOu : ∀ o, 0 ≤ Ou o)
    (hE : ∀ π, 0 < E.weight π) (π : Policy (Finset I) T₁) :
    0 < ((situatedCascadeHabitLink squares E).descend Ou hOu).weight π ↔
      ∃ o, 0 < Ou o ∧
        GeneratesUnits squares o.1.1 o.1.2.squares π := by
  exact cascadeHabitLinkOver_positiveSupport
    squares E situatedHanded Ou hOu hE π

private theorem habit_ext {P : Type*} (a b : Habit P)
    (h : a.weight = b.weight) : a = b := by
  cases a
  cases b
  simp only at h ⊢
  subst h
  rfl

/-- A point prediction descends to exactly the generated-unit habit at that
outcome's own start and partial cascade. -/
theorem situatedCascadeHabitLink_point
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {T₁ : ℕ}
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (o : SituatedOpenOutcome V I J) :
    (situatedCascadeHabitLink squares E).descend
      (fun o' => if o' = o then 1 else 0)
      (fun o' => by split_ifs <;> norm_num) =
      generatedUnitHabit squares E o.1.1 o.1.2.squares := by
  apply habit_ext
  funext π
  rw [HabitLink.descend_point]
  simp [situatedCascadeHabitLink, cascadeHabitLinkOver, cascadeHabitLink,
    situatedHanded, generatedUnitHabit]

/-- With the same partial cascade but two different starts, each point
outcome descends to the generated-unit habit at its own start. -/
theorem situatedCascadeHabitLink_start_matters
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {T₁ : ℕ}
    (squares : I → DoubleSquare V) (E : Habit (Policy (Finset I) T₁))
    (p : Partial I J) (start₁ start₂ : Finset V)
    (fit review : Option Verdict) :
    let o₁ : SituatedOpenOutcome V I J := ((start₁, p), fit, review)
    let o₂ : SituatedOpenOutcome V I J := ((start₂, p), fit, review)
    (situatedCascadeHabitLink squares E).descend
        (fun o => if o = o₁ then 1 else 0)
        (fun o => by split_ifs <;> norm_num) =
        generatedUnitHabit squares E start₁ p.squares ∧
      (situatedCascadeHabitLink squares E).descend
        (fun o => if o = o₂ then 1 else 0)
        (fun o => by split_ifs <;> norm_num) =
        generatedUnitHabit squares E start₂ p.squares := by
  dsimp
  exact ⟨situatedCascadeHabitLink_point squares E _,
    situatedCascadeHabitLink_point squares E _⟩

/-! ## Finite support checks -/

namespace SituatedHabitFixture

open ActiveInferenceProfileDeepExample

private def fixturePartial : Partial (Fin 2) (Fin 2) :=
  ⟨{0}, ∅, .building, some 0⟩

private def outcome : SituatedOpenOutcome Bool (Fin 2) (Fin 2) :=
  ((∅, fixturePartial), none, none)

private def emptyPolicy : Policy (Finset (Fin 2)) 1 := fun _ => ∅
private def outsidePolicy : Policy (Finset (Fin 2)) 1 := fun _ => {1}

example : 0 < ((situatedCascadeHabitLink squares (Habit.uniform _)).descend
    (fun o => if o = outcome then 1 else 0)
    (fun o => by split_ifs <;> norm_num)).weight emptyPolicy := by
  rw [situatedCascadeHabitLink_positiveSupport]
  · refine ⟨outcome, by simp, ?_⟩
    exact generatesUnits_empty squares ∅ {0}
  · intro π
    norm_num [Habit.uniform]

example : ((situatedCascadeHabitLink squares (Habit.uniform _)).descend
    (fun o => if o = outcome then 1 else 0)
    (fun o => by split_ifs <;> norm_num)).weight outsidePolicy = 0 := by
  rw [situatedCascadeHabitLink_point]
  simp only [generatedUnitHabit]
  split_ifs with hgen
  · exact (not_generatesUnits_of_outside squares ∅ {0} outsidePolicy 0 1
      (by simp [outsidePolicy]) (by simp) hgen).elim
  · rfl

end SituatedHabitFixture

#print axioms situatedCascadeHabitLink_positiveSupport
#print axioms situatedCascadeHabitLink_point
#print axioms situatedCascadeHabitLink_start_matters

end DarkTower.WarMachine
