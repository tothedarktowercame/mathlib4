import DarkTower.WarMachine.LifecycleHoleRows
import DarkTower.WarMachine.LifecycleHole

/-! # Local work on lifecycle hole rows

The stricter typing rule applies to new work. Existing hole histories keep their
original relation. Availability comes from the row's scope.
-/

namespace DarkTower.WarMachine.LifecycleHoleWork

open LifecycleHole (Hole HoleStep HoleStatement TypingBreadcrumb)
open LifecycleTurn LifecycleHoleRows

def StrictStep (a : LifecycleAction) (h k : Hole) (e : Option TypingBreadcrumb) : Prop :=
  HoleStep a h k e ∧ (∀ i q, a = .typeHole i q → h.typing = .untyped)

def CanWork (rs : List Row) (r : Row) (a : LifecycleAction) : Prop :=
  Available rs r ∧ r.hole.resolver ≠ .operator ∧ match a with
  | .typeHole i _ => i = r.hole.id ∧ r.hole.typing = .untyped
  | .attemptFill i => i = r.hole.id ∧ (∃ q, r.hole.typing = .typed q) ∧ r.belief.isSome
  | .returnToOperator .. => False

def WorkClick (rs : List Row) (c : LifecycleClickFacts) : Prop :=
  TableOK c.before rs ∧ BoundaryValid c ∧ StepCostValid c ∧ OutcomeObligations c ∧
  c.before.phase = c.after.phase ∧ ∃ r, CanWork rs r c.selectedAction

theorem duplicate_ids_refused (rs : List Row) (c : LifecycleClickFacts)
    (dup : ¬ (rs.map fun r => r.hole.id).Nodup) : ¬ WorkClick rs c := by
  intro work
  apply dup
  have unique := work.1.2.1
  rw [← work.1.1, List.map_map] at unique
  exact unique

namespace Examples

open LifecycleHole.Examples

theorem first_typing_accepted :
    StrictStep (.typeHole firstTyping.before.id firstTyping.observation.proposal)
      firstTyping.before firstTyping.after (some firstTyping) :=
  ⟨HoleStep.typing firstTyping exampleTypingAccepted_proved.1, by intros; rfl⟩

theorem second_typing_refused :
    ¬ StrictStep (.typeHole secondTyping.before.id secondTyping.observation.proposal)
      secondTyping.before secondTyping.after (some secondTyping) := by
  intro step
  have bad := step.2 _ _ rfl
  change LifecycleHole.HoleTyping.typed _ = .untyped at bad
  cases bad

open LifecycleHoleRows.Apparatus

theorem a1_fill (receipt : String) : CanWork (rows receipt) (a1 receipt) (.attemptFill "A1") :=
  ⟨a1_available receipt, by simp [a1], rfl, ⟨_, rfl⟩, rfl⟩

theorem a9_fill (receipt : String) : CanWork (rows receipt) (a9 receipt) (.attemptFill "A9") :=
  ⟨a9_available receipt, by simp [a9], rfl, ⟨_, rfl⟩, rfl⟩

theorem a5_refused (receipt : String) (a : LifecycleAction) :
    ¬ CanWork (rows receipt) (a5 receipt) a :=
  fun work => a5_unavailable receipt work.1

theorem a1_retyping_refused (receipt : String) (q : HoleStatement) :
    ¬ CanWork (rows receipt) (a1 receipt) (.typeHole "A1" q) := by
  intro work
  have bad := work.2.2.2
  change LifecycleHole.HoleTyping.typed _ = .untyped at bad
  cases bad

theorem missing_belief_refused (receipt : String) :
    let r := { a1 receipt with belief := none }
    Available [r] r ∧ ¬ CanWork [r] r (.attemptFill "A1") := by
  exact ⟨⟨by simp, rfl⟩, fun work => Bool.false_ne_true work.2.2.2.2⟩

theorem observed_duplicate_a1_refused (receipt : String) (c : LifecycleClickFacts)
    (o : HoleObservation) (_observed : c.received = .observed o) (_id : o.holeId = "A1") :
    ¬ WorkClick ({ a1 receipt with belief := none } :: rows receipt) c := by
  apply duplicate_ids_refused
  simp [rows, a1]

end Examples
end DarkTower.WarMachine.LifecycleHoleWork
