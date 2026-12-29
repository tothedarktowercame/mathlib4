import DarkTower.WarMachine.LifecyclePlanBoundary
import DarkTower.WarMachine.LifecycleExitOrder

namespace DarkTower.WarMachine.TopReturn
open SelectionMissionNeeds LifecycleExitOrder
open LifecyclePlanBoundary (Report)
inductive Reason
  | unresolved (question : String)
  | qa (mission : String)

structure Roster (B E : Type) where
  rows : List (MissionRow B)
  stated : B → Prop
  scores : String → Option (Except E ℝ)
  reports : String → Report
  exits : String → Exits
  consistent : ∀ r ∈ rows, reports r.id = .delivered → r.delivered = true

structure OperatorReturn (B E : Type) where
  reason : Reason
  roster : Roster B E

section
variable {B E : Type}

def Procedural (rs : List (MissionRow B)) (stated : B → Prop) : Prop :=
  (Selectable stated rs).Nonempty

def Work (s : Roster B E) : Prop :=
  ∃ r ∈ s.rows, r.inScope = true ∧ r.delivered = false

def Ordinary (s : Roster B E) : Prop :=
  ∃ r ∈ Selectable s.stated s.rows, ∃ g, s.scores r.id = some (.ok g)

def Unresolved (s : Roster B E) : Prop := Work s ∧ ¬ Ordinary s

def Resolved (s : Roster B E) (m : String) : Prop :=
  (∃ r ∈ s.rows, r.id = m) ∧
  s.reports m = .delivered ∧ firstOpen (s.exits m) = none

def OperatorReturnOK (o : OperatorReturn B E) : Prop :=
  match o.reason with
  | .unresolved q => q ≠ "" ∧ Unresolved o.roster
  | .qa m => Resolved o.roster m

variable {s : Roster B E} {m q : String}

theorem usable_selectable (usable : Ordinary s) : Procedural s.rows s.stated :=
  let ⟨r, hr, _⟩ := usable; ⟨r, hr⟩

theorem ordinary_refuses (usable : Ordinary s) : ¬ OperatorReturnOK ⟨.unresolved q, s⟩ :=
  fun ok => ok.2.2 usable

theorem qa_refused (bad : firstOpen (s.exits m) ≠ none ∨ s.reports m ≠ .delivered) :
    ¬ OperatorReturnOK ⟨.qa m, s⟩ :=
  fun ok => bad.elim (fun h => h ok.2.2) (fun h => h ok.2.1)

/-- Sending a return leaves the roster in place. -/
def after (o : OperatorReturn B E) : Roster B E := o.roster

theorem qa_nonblocking (ok : OperatorReturnOK ⟨.qa m, s⟩) :
    let next := after ⟨.qa m, s⟩
    Selectable next.stated next.rows = Selectable s.stated s.rows ∧
    ∀ r ∈ Selectable next.stated next.rows, r.id ≠ m := by
  refine ⟨rfl, fun r hr eq => ?_⟩
  exact Bool.false_ne_true (hr.2.2.1.symm.trans (s.consistent r hr.1 (eq.symm ▸ ok.2.1)))

theorem kinds (o : OperatorReturn B E) (ok : OperatorReturnOK o) :
    (∃ q, o.reason = .unresolved q ∧ q ≠ "" ∧ Unresolved o.roster) ∨
    (∃ m, o.reason = .qa m ∧ Resolved o.roster m) := by
  cases h : o.reason with
  | unresolved q => exact .inl ⟨q, rfl, by simpa [OperatorReturnOK, h] using ok⟩
  | qa m => exact .inr ⟨m, rfl, by simpa [OperatorReturnOK, h] using ok⟩

theorem exhaustive (s : Roster B E) :
    (Ordinary s ∧ ¬ Unresolved s ∧ Work s) ∨
    (Unresolved s ∧ ¬ Ordinary s ∧ Work s) ∨
    (¬ Work s ∧ ¬ Ordinary s ∧ ¬ Unresolved s) := by
  have work : Ordinary s → Work s := fun ⟨r, hr, _⟩ => ⟨r, hr.1, hr.2.1, hr.2.2.1⟩
  unfold Unresolved
  tauto

theorem question_iff : (∃ q, OperatorReturnOK ⟨.unresolved q, s⟩) ↔ Unresolved s :=
  ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨"What is blocked?", by decide, h⟩⟩

theorem finished (none : ¬ Work s) (reason : Reason) :
    OperatorReturnOK ⟨reason, s⟩ ↔ ∃ m, reason = .qa m ∧ Resolved s m := by
  cases reason <;> simp [OperatorReturnOK, Unresolved, none]

end

namespace Example
open SelectionMissionNeeds.Example

abbrev R := Roster String Unit
def pending (rs : List (MissionRow String)) (scores : String → Option (Except Unit ℝ)) : R :=
  ⟨rs, noneStated, scores, fun _ => .«partial» {"A1"}, fun _ => Examples.start false, by simp⟩

def scored := pending rows (fun _ => some (.ok 0))
def blocked := pending [loop, B] (fun _ => some (.ok 0))
def missing := pending [B] (fun _ => some (.ok 0))

theorem cycleOK : OperatorReturnOK ⟨.unresolved "Which dependency can change?", blocked⟩ :=
  ⟨by decide, ⟨loop, by simp [blocked, pending], rfl, rfl⟩,
    fun ⟨r, hr, _⟩ => cycleBlocked.2.2 ⟨r, hr⟩⟩

theorem uncoveredOK : OperatorReturnOK ⟨.unresolved "Who supplies x?", missing⟩ :=
  ⟨by decide, ⟨B, by simp [missing, pending], rfl, rfl⟩, fun ⟨r, hr, _⟩ => uncovered.2.2.2 ⟨r, hr⟩⟩

theorem ordinaryNo : ¬ OperatorReturnOK ⟨.unresolved "What next?", scored⟩ :=
  ordinary_refuses ⟨A, start.1, 0, rfl⟩

theorem noScores (q : String) (hq : q ≠ "") (f : String → Option (Except Unit ℝ)) (bad : ∀ i g, f i ≠ some (.ok g)) :
    OperatorReturnOK ⟨.unresolved q, pending rows f⟩ :=
  ⟨hq, ⟨A, by simp [pending, rows], rfl, rfl⟩, fun ⟨r, _, g, eq⟩ => bad r.id g eq⟩

theorem scoreCases : Procedural rows noneStated ∧
    OperatorReturnOK ⟨.unresolved "Missing?", pending rows (fun _ => none)⟩ ∧
    OperatorReturnOK ⟨.unresolved "Refused?", pending rows (fun _ => some (.error ()))⟩ :=
  ⟨⟨A, start.1⟩, noScores _ (by decide) _ (by simp), noScores _ (by decide) _ (by simp)⟩

theorem emptyNo : ¬ OperatorReturnOK ⟨.unresolved "", blocked⟩ := fun ok => ok.1 rfl

def review (report : Report) (xs : Exits) : R :=
  ⟨[deliver A], noneStated, fun _ => none, fun _ => report, fun _ => xs,
    by intro r hr _; simp at hr; subst r; rfl⟩

def closed := (Update Examples.beforeDocument (.phase .document) .met).1
def derivingNow : Exits := (order false).map fun p => (p, if p = .phase .derive then .notStarted else .met)

theorem qaOK : OperatorReturnOK ⟨.qa "A", review .delivered closed⟩ :=
  ⟨⟨deliver A, by simp [review], rfl⟩, rfl, Examples.complete.2⟩

def concurrent : R :=
  ⟨[deliver A, C], noneStated, fun _ => some (.ok 0),
    fun i => if i = "A" then .delivered else .«partial» {"A1"}, fun _ => closed,
    by simp [deliver, A, C]⟩

theorem concurrentQA : OperatorReturnOK ⟨.qa "A", concurrent⟩ ∧ Ordinary concurrent := by
  refine ⟨⟨⟨deliver A, by simp [concurrent], rfl⟩, rfl, Examples.complete.2⟩, C, ?_, 0, rfl⟩
  simp [Selectable, concurrent, MissionWaiting, WaitingOn, C]

theorem deriveNo : ¬ OperatorReturnOK ⟨.qa "A", review .delivered derivingNow⟩ :=
  qa_refused (.inl (by change firstOpen derivingNow ≠ none; decide))

theorem partialNo : ¬ OperatorReturnOK ⟨.qa "A", review (.«partial» {"A1"}) closed⟩ :=
  qa_refused (.inr (by simp [review]))

end Example
end DarkTower.WarMachine.TopReturn
