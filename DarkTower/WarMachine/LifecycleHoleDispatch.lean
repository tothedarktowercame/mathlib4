import DarkTower.WarMachine.LifecycleHoleCandidates
import DarkTower.WarMachine.LifecycleWriteBack

/-! # Dispatch of one selected unit

An empty above identity means the plan seat is absent. A return goes to the
plan layer itself. The preferred reviewer is the available plan seat when
independent. The assignment and the later observation are separate inputs.
-/
namespace DarkTower.WarMachine.LifecycleHoleDispatch
open DarkTower.AIF (Habit)
open LifecycleHoleCandidates LifecycleHoleRows
open LifecycleWriteBack (WriteFill)
open LifecycleTurn (Identity HoleObservation JudgeIndependent)

inductive Destination where
  | plan | worker (seat : Identity)

structure Dispatch (I : Type*) where
  selected : Finset I
  unit : Finset I
  above : Identity
  worker : Option Identity
  judge : Option Identity
  recipient : Destination

variable {I : Type*} [DecidableEq I] {rs next : List Row} {pin : Pinned I}
  {handed : Handed I} {d : Dispatch I} {r : Row}

def FromAbove (d : Dispatch I) : Prop := d.judge = some d.above
def Outside (worker judge : Identity) : Prop := judge ≠ "" ∧ judge ≠ worker
def Assigned (rs : List Row) (pin : Pinned I) (d : Dispatch I) (r : Row) : Prop :=
  ∃ i w j, d.unit = {i} ∧ Target rs pin i r ∧ r.hole.resolver = .agent w ∧
    w ≠ "" ∧ d.worker = some w ∧ d.recipient = .worker w ∧ d.judge = some j ∧ Outside w j
def DispatchOK (rs : List Row) (pin : Pinned I) (handed : Handed I) (d : Dispatch I) : Prop :=
  d.unit = d.selected ∧ d.unit ∈ Candidates rs pin handed ∧
    (d.unit = ∅ ∧ d.worker = none ∧ d.judge = none ∧ d.recipient = .plan ∨
      ∃ r, Assigned rs pin d r)
def ReceiptOK (d : Dispatch I) (seen : Option HoleObservation) : Prop :=
  ∀ o, seen = some o → d.unit ≠ ∅ ∧ d.worker = some o.author ∧
    d.judge = some o.judge ∧ JudgeIndependent o
def FillByDispatch (rs : List Row) (pin : Pinned I) (handed : Handed I) (d : Dispatch I)
    (seen : Option HoleObservation) (r : Row) (next : List Row) : Prop :=
  DispatchOK rs pin handed d ∧ Assigned rs pin d r ∧ WriteFill rs r next ∧
  ReceiptOK d seen ∧ ∃ o, seen = some o ∧ o.holeId = r.hole.id ∧ o.value = .passingWitness

theorem preferred {i : I} {w above : Identity} (candidate : {i} ∈ Candidates rs pin handed)
    (target : Target rs pin i r) (resolver : r.hole.resolver = .agent w) (worker : w ≠ "")
    (outside : Outside w above) :
    let a : Dispatch I := ⟨{i}, {i}, above, some w, some above, .worker w⟩
    DispatchOK rs pin handed a ∧ FromAbove a :=
  ⟨⟨rfl, candidate, .inr ⟨r, i, w, above, rfl, target, resolver, worker, rfl, rfl, rfl, outside⟩⟩, rfl⟩

theorem dispatchable {u : Finset I} (candidate : u ∈ Candidates rs pin handed)
    (nonempty : u ≠ ∅) (above : Identity)
    (available : ∀ i r w, u = {i} → Target rs pin i r → r.hole.resolver = .agent w → ∃ j, Outside w j) :
    ∃ a : Dispatch I, a.selected = u ∧ a.above = above ∧ DispatchOK rs pin handed a := by
  obtain ⟨i, eq, r, target, _⟩ := unique_target candidate nonempty
  obtain ⟨w, agent, named⟩ := target.2.2.2.2.2.2.2
  obtain ⟨j, outside⟩ := available i r w eq target agent
  exact ⟨⟨u, u, above, some w, some j, .worker w⟩, rfl, rfl, rfl, candidate,
    .inr ⟨r, i, w, j, eq, target, agent, named, rfl, rfl, rfl, outside⟩⟩
theorem independent (ok : DispatchOK rs pin handed d) (attempt : d.worker ≠ none) :
    d.judge ≠ d.worker := by
  rcases ok.2.2 with ret | ⟨_, _, _, _, _, _, _, _, worker, _, judge, outside⟩
  · exact (attempt ret.2.1).elim
  · simp [worker, judge, outside.2]
theorem same_seat (ok : DispatchOK rs pin handed d) (same : d.worker = some d.above) :
    ¬ FromAbove d :=
  fun h => independent ok (by simp [same]) (h.trans same.symm)
theorem fill_requires {seen} (h : FillByDispatch rs pin handed d seen r next) :
    WriteFill rs r next ∧ d.judge ≠ d.worker := by
  obtain ⟨_, _, _, _, _, _, _, eq, _⟩ := h.2.1
  exact ⟨h.2.2.1, independent h.1 (by simp [eq])⟩
theorem no_fill {seen : Option HoleObservation} (bad : ∀ o, seen = some o → o.value ≠ .passingWitness) :
    ¬ FillByDispatch rs pin handed d seen r next := by
  intro h
  obtain ⟨o, receipt, _, pass⟩ := h.2.2.2.2
  exact bad o receipt pass

namespace Examples
open LifecycleHoleCandidates.Examples Index
open LifecycleHoleRows.Apparatus (a1 a5 a9)
open LifecycleHoleContextTable (table a2 a3 a4 a6 a7 a8)
def nineDispatch (above judge : Identity) : Dispatch Index :=
  ⟨{nine}, {nine}, above, some "claude-67", some judge, .worker "claude-67"⟩

theorem from_plan (k : String) :
    DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}}) (nineDispatch "plan" "plan") ∧
    FromAbove (nineDispatch "plan" "plan") :=
  preferred (by rw [concentrated]; simp) (targets k).2 rfl (by decide) ⟨by decide, by decide⟩

theorem third_seat (k : String) :
    DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}}) (nineDispatch "claude-67" "reader") :=
  ⟨rfl, by rw [concentrated]; simp [nineDispatch], .inr ⟨a9 k, nine, "claude-67", "reader",
    rfl, (targets k).2, rfl, by decide, rfl, rfl, rfl, ⟨by decide, by decide⟩⟩⟩

theorem self_refused (k : String) :
    ¬ DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}}) (nineDispatch "plan" "claude-67") :=
  fun ok => independent ok (by simp [nineDispatch]) rfl

theorem wrong_worker (k : String) :
    ¬ DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}})
      { nineDispatch "plan" "plan" with worker := some "other", recipient := .worker "other" } := by
  rintro ⟨_, _, ret | ⟨r, i, w, _, eq, target, resolver, _, worker, _⟩⟩
  · simp [nineDispatch] at ret
  · have hi : nine = i := by simpa [nineDispatch] using eq
    subst i
    have same := target.2.2.2.1 (a9 k) (targets k).2.1 rfl
    subst r
    simp [a9] at resolver worker
    exact (by decide : "other" ≠ "claude-67") (worker.trans resolver.symm)

theorem changed_unit (k : String) :
    ¬ DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{four}, {nine}})
      { nineDispatch "plan" "plan" with unit := {four} } :=
  fun h => by have eq := h.1; simp [nineDispatch] at eq

def reserved : Row := ⟨LifecycleTurn.Examples.operatorHole, .inScope, some [], none⟩
def reservation : Pinned Index := ⟨LifecycleTurn.Examples.reading, fun _ => "r"⟩

theorem reserved_refused :
    {nine} ∉ Candidates [reserved] reservation (Habit.uniform _) ∧
    ∀ a : Dispatch Index, a.unit = {nine} →
      ¬ DispatchOK [reserved] reservation (Habit.uniform _) a := by
  have bad : HandedMismatch [reserved] reservation (Habit.uniform _) {nine} :=
    reserved_mismatch (r := reserved) (by simp) rfl rfl one_pos
  exact ⟨bad.2, fun _ eq ok => bad.2 (eq ▸ ok.2.1)⟩

def returning : Dispatch Index := ⟨∅, ∅, "plan", none, none, .plan⟩

theorem return_only (k : String) (o : HoleObservation) :
    DispatchOK (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}}) returning ∧
    ReceiptOK returning none ∧ ¬ ReceiptOK returning (some o) :=
  ⟨⟨rfl, return_candidate, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, by simp [ReceiptOK],
    fun h => (h o rfl).1 rfl⟩

theorem passing (k : String) :
    let o := { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with
                holeId := "A9", author := "claude-67", judge := "plan" }
    FillByDispatch (post k) (LifecycleHoleCandidates.Examples.pin k) (habit {{nine}})
      (nineDispatch "plan" "plan") (some o) (a9 k)
      ((post k).dropLast ++ [LifecycleHoleContext.fill (a9 k)]) := by
  refine ⟨(from_plan k).1, ⟨nine, "claude-67", "plan", rfl, (targets k).2, rfl,
    by decide, rfl, rfl, rfl, ⟨by decide, by decide⟩⟩, ?_, ?_, _, rfl, rfl, rfl⟩
  · refine ⟨rfl, ⟨_, rfl⟩, (workable k).2.2.2.1, (post k).dropLast, [], rfl, rfl, ?_⟩
    simp [post, table, a9, a2, a3, a4, a6, a7, a8, a1, a5, LifecycleHoleContext.fill, LifecycleHoleContextTable.raw]
  · simp [ReceiptOK, nineDispatch, LifecycleTurn.Examples.obs, JudgeIndependent]
end Examples
end DarkTower.WarMachine.LifecycleHoleDispatch
