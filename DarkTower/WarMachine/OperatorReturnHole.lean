import DarkTower.WarMachine.OperatorReturn
import DarkTower.WarMachine.LifecycleHoleDispatch

namespace DarkTower.WarMachine.HoleReturn
open TopReturn LifecycleHoleRows LifecycleHoleContext LifecycleHoleCandidates
open LifecycleTurn (Identity)
open LifecyclePlanBoundary (Mission)
open LifecycleHoleDispatch (Outside)

inductive Code
  | operatorError
  | qa
  deriving DecidableEq

def codeOf : Reason → Code
  | .unresolved _ => .operatorError
  | .qa _ => .qa

theorem qa_iff {B E : Type} (o : OperatorReturn B E) (ok : OperatorReturnOK o) :
    codeOf o.reason = .qa ↔ ∃ m, o.reason = .qa m ∧ Resolved o.roster m := by
  cases h : o.reason <;> simp [codeOf, h, OperatorReturnOK] at ok ⊢
  exact ok

theorem unresolved_code (q : String) : codeOf (.unresolved q) = .operatorError := rfl

inductive Cause
  | reserved
  | noJudge (worker : Identity)

def BlockedBy (seats : Finset Identity) (r : Row) : Cause → Prop
  | .reserved => r.hole.resolver = .operator
  | .noJudge w => r.hole.resolver = .agent w ∧ ¬ ∃ j ∈ seats, Outside w j

def HoleUnresolvable (rows : List Row) (seats : Finset Identity) (r : Row) : Prop :=
  r ∈ rows ∧ r.scope = .inScope ∧ ¬ Filled r ∧ ∃ c, BlockedBy seats r c

structure HoleRaise where
  mission : String
  hole : String
  cause : Cause
  question : String

def HoleRaise.reason (h : HoleRaise) : Reason := .unresolved h.question

variable {V B : Type} {m : Mission V B} {seats : Finset Identity} {r : Row} {h : HoleRaise}

def HoleRaiseOK (m : Mission V B) (seats : Finset Identity) (r : Row) (h : HoleRaise) : Prop :=
  h.mission = m.entry.id ∧ h.hole = r.hole.id ∧ h.question ≠ "" ∧
  HoleUnresolvable m.rows seats r ∧ BlockedBy seats r h.cause

theorem raise_code (h : HoleRaise) : codeOf h.reason = .operatorError := rfl

theorem agent_refused {w : Identity} (agent : r.hole.resolver = .agent w)
    (judge : ∃ j ∈ seats, Outside w j) : ¬ HoleRaiseOK m seats r h := by
  intro ok
  have why := ok.2.2.2.2
  cases hc : h.cause <;> rw [hc] at why
  case reserved => cases agent.symm.trans why
  case noJudge worker =>
    have eq : w = worker := by simpa using agent.symm.trans why.1
    exact why.2 (eq ▸ judge)

theorem no_assignment {I : Type} [DecidableEq I] {pin : Pinned I} {d : LifecycleHoleDispatch.Dispatch I}
    (ok : HoleRaiseOK m seats r h) (assigned : LifecycleHoleDispatch.Assigned m.rows pin d r) :
    ¬ ∃ j ∈ seats, d.judge = some j := by
  obtain ⟨_, w, j, _, _, agent, _, _, _, hj, outside⟩ := assigned
  rintro ⟨u, hu, eq⟩
  have same := Option.some.inj (eq.symm.trans hj)
  exact agent_refused agent ⟨u, hu, same ▸ outside⟩ ok

theorem workable_refused (work : Workable m.rows r)
    (judges : ∀ w, r.hole.resolver = .agent w → ∃ j ∈ seats, Outside w j) :
    ¬ HoleRaiseOK m seats r h := by
  obtain ⟨w, agent, _⟩ := work.2.2.2
  exact agent_refused agent (judges w agent)

theorem aside_refused {why : String} (aside : r.scope = .setAside why) : ¬ HoleRaiseOK m seats r h :=
  fun ok => by cases aside.symm.trans ok.2.2.2.1.2.1

theorem empty_refused (empty : h.question = "") : ¬ HoleRaiseOK m seats r h :=
  fun ok => ok.2.2.1 empty

theorem only_waiting {i : String} {w : Identity} (wait : WaitingOn m.rows r i)
    (agent : r.hole.resolver = .agent w) (judge : ∃ j ∈ seats, Outside w j) :
    Waiting m.rows r ∧ ¬ HoleRaiseOK m seats r h :=
  ⟨⟨i, wait⟩, agent_refused agent judge⟩

/-- A raise is a message. The waiting dependency and both candidate sets persist. -/
def afterRaise {E : Type} (_ : HoleRaise) (m : Mission V B) (s : Roster B E) := (m, s)

theorem nonblocking {E I : Type} [DecidableEq I] (s : Roster B E) (pin : Pinned I) (habit : Handed I) :
    let next := afterRaise h m s
    Candidates next.1.rows pin habit = Candidates m.rows pin habit ∧
    SelectionMissionNeeds.Selectable next.2.stated next.2.rows =
      SelectionMissionNeeds.Selectable s.stated s.rows := ⟨rfl, rfl⟩

theorem still_waiting {E : Type} {t : Row} (_ok : HoleRaiseOK m seats t h)
    (wait : WaitingOn m.rows r t.hole.id) (s : Roster B E) :
    Waiting (afterRaise h m s).1.rows r := ⟨_, wait⟩

namespace Example
open LifecycleHoleDispatch.Examples (reserved)
open LifecycleHoleCandidates.Examples (post workable)
open LifecycleHoleRows.Apparatus (a5 a9)
open LifecycleHoleContextTable (a2 a3 after_waits)

def mission (rows : List Row) : Mission Unit Unit :=
  ⟨⟨"example", none, [], false, true⟩, rows, ⟨∅, fun _ _ => "example"⟩, fun _ => ∅⟩

def request (r : Row) (cause : Cause) : HoleRaise :=
  ⟨"example", r.hole.id, cause, "How can this hole be resolved?"⟩

theorem reserved_raise :
    HoleRaiseOK (mission [reserved]) ∅ reserved (request reserved .reserved) ∧
    codeOf (request reserved .reserved).reason = .operatorError := by
  refine ⟨⟨rfl, rfl, by decide, ⟨by simp [mission], rfl, ?_, .reserved, rfl⟩, rfl⟩, rfl⟩
  simp [Filled, reserved, LifecycleTurn.Examples.operatorHole]

theorem single_seat (k : String) :
    Workable (post k) (a9 k) ∧
    HoleRaiseOK (mission (post k)) {"claude-67"} (a9 k) (request (a9 k) (.noJudge "claude-67")) := by
  have blocked : BlockedBy {"claude-67"} (a9 k) (.noJudge "claude-67") := by
    simp [BlockedBy, a9, Outside]
  refine ⟨(workable k).2, rfl, rfl, by simp [request], ⟨(LifecycleHoleCandidates.Examples.targets k).2.1,
    rfl, by simp [Filled, a9], _, blocked⟩, blocked⟩

def panel : Finset Identity := {"claude-67", "reader"}

theorem nine_refused (k : String) (x : HoleRaise) : ¬ HoleRaiseOK (mission (post k)) panel (a9 k) x := by
  apply workable_refused (workable k).2
  intro w agent
  simp [a9] at agent
  subst w
  exact ⟨"reader", by simp [panel], by decide, by decide⟩

theorem three_refused (k : String) (x : HoleRaise) :
    WaitingOn (post k) (a3 k) "A2" ∧ (a2 k).hole.resolver = .agent "claude-67" ∧
    ¬ HoleRaiseOK (mission (post k)) panel (a3 k) x :=
  ⟨(after_waits k).1, rfl, agent_refused (w := "claude-67") rfl ⟨"reader", by simp [panel], by decide, by decide⟩⟩

theorem five_refused (k : String) (x : HoleRaise) :
    ¬ HoleRaiseOK (mission (post k)) panel (a5 k) x := aside_refused rfl

theorem blank : ¬ HoleRaiseOK (mission [reserved]) ∅ reserved { request reserved .reserved with question := "" } :=
  empty_refused rfl

end Example
end DarkTower.WarMachine.HoleReturn
