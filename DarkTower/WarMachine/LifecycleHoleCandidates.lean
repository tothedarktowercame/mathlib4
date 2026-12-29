import DarkTower.WarMachine.LifecycleHoleContextTable

/-! # Candidates for a single action

The handed habit weights one-step policies on units of squares. A singleton
can work one hole on the pinned reading. The empty unit returns to the plan
without an owner. Grouped units are refused until their ownership is specified.
-/
namespace DarkTower.WarMachine.LifecycleHoleCandidates
open DarkTower.AIF (Habit Policy)
open LifecycleHole (HoleId)
open LifecycleHoleRows LifecycleHoleContext
open LifecycleTurn (MissionReading)

structure Pinned (I : Type*) where
  reading : MissionReading
  owner : I → HoleId

def Workable (rs : List Row) (r : Row) : Prop :=
  r.scope = .inScope ∧ (∃ q, r.hole.typing = .typed q) ∧ ¬ Waiting rs r ∧
  ∃ w, r.hole.resolver = .agent w ∧ w ≠ ""
variable {I : Type*}
abbrev Handed (I : Type*) := Habit (Policy (Finset I) 1)

def Target (rs : List Row) (owner : Pinned I) (i : I) (r : Row) : Prop :=
  r ∈ rs ∧ r.hole.id = owner.owner i ∧ r.hole.place.reading = owner.reading ∧
  (∀ t ∈ rs, t.hole.id = owner.owner i → t = r) ∧ Workable rs r
def Candidates [DecidableEq I] (rs : List Row) (owner : Pinned I) (handed : Handed I) : Set (Finset I) :=
  {u | u = ∅ ∨ 0 < handed.weight (fun _ => u) ∧
    ∃ i, u = {i} ∧ ∃ r, Target rs owner i r}
def HandedMismatch [DecidableEq I] (rs : List Row) (owner : Pinned I) (handed : Handed I) (u : Finset I) : Prop :=
  0 < handed.weight (fun _ => u) ∧ u ∉ Candidates rs owner handed

variable [DecidableEq I] {rs : List Row} {owner : Pinned I} {handed : Handed I} {u : Finset I}

theorem unique_target (h : u ∈ Candidates rs owner handed) (nonempty : u ≠ ∅) :
    ∃ i, u = {i} ∧ ∃! r, Target rs owner i r := by
  obtain ⟨_, i, eq, r, hr⟩ := h.resolve_left nonempty
  exact ⟨i, eq, r, hr, fun t ht => hr.2.2.2.1 t ht.1 ht.2.1⟩

theorem excluded {i : I} {r : Row} (hr : r ∈ rs) (id : r.hole.id = owner.owner i)
    (bad : ¬ Workable rs r) (pos : 0 < handed.weight (fun _ => {i})) :
    HandedMismatch rs owner handed {i} := by
  refine ⟨pos, ?_⟩
  intro candidate
  obtain ⟨j, eq, t, ht, _⟩ := unique_target candidate (by simp)
  have ij : i = j := by simpa using eq
  subst j
  exact bad (ht.2.2.2.1 r hr id ▸ ht.2.2.2.2)

theorem reserved_unworkable {r : Row} (reserved : r.hole.resolver = .operator) :
    ¬ Workable rs r := by
  rintro ⟨_, _, _, _, agent, _⟩
  cases reserved.symm.trans agent
theorem reserved_mismatch {i : I} {r : Row} (hr : r ∈ rs) (id : r.hole.id = owner.owner i)
    (reserved : r.hole.resolver = .operator) (pos : 0 < handed.weight (fun _ => {i})) :
    HandedMismatch rs owner handed {i} :=
  excluded hr id (reserved_unworkable reserved) pos

theorem zero_excluded (nonempty : u ≠ ∅) (zero : handed.weight (fun _ => u) = 0) :
    u ∉ Candidates rs owner handed :=
  fun h => (h.resolve_left nonempty).1.ne' zero

theorem return_candidate : ∅ ∈ Candidates rs owner handed := Or.inl rfl

theorem grouped_refused (grouped : 1 < u.card) : u ∉ Candidates rs owner handed := by
  intro h
  obtain ⟨i, rfl, _⟩ := unique_target h (by rintro rfl; simp at grouped)
  simp at grouped

namespace Examples
open LifecycleHoleRows.Apparatus LifecycleHoleContextTable

inductive Index where
  | one | two | three | four | five | nine
  deriving DecidableEq
open Index

def pin (k : String) : Pinned Index :=
  ⟨reading k, fun i => match i with
    | one => "A1" | two => "A2" | three => "A3"
    | four => "A4" | five => "A5" | nine => "A9"⟩
def post (k : String) := table k (fill (a1 k))
noncomputable def habit (support : Finset (Finset Index)) : Handed Index :=
  ⟨fun π => if π 0 ∈ support then 1 else 0, by intro π; split_ifs <;> norm_num⟩

theorem workable (k : String) :
    Workable (post k) (a4 k) ∧ Workable (post k) (a9 k) :=
  ⟨⟨rfl, ⟨_, rfl⟩, (ready k).2.2.1, _, rfl, by decide⟩,
   ⟨rfl, ⟨_, rfl⟩, (ready k).2.2.2, _, rfl, by decide⟩⟩

theorem targets (k : String) : Target (post k) (pin k) four (a4 k) ∧
    Target (post k) (pin k) nine (a9 k) := by
  constructor
  · refine ⟨by simp [post, table], rfl, rfl, ?_, (workable k).1⟩
    simp [post, table, pin, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]
  · refine ⟨by simp [post, table], rfl, rfl, ?_, (workable k).2⟩
    simp [post, table, pin, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem both (k : String) :
    Candidates (post k) (pin k) (habit {{four}, {nine}}) = {∅, {four}, {nine}} := by
  ext u
  simp [Candidates, habit, apply_ite (fun x : ℝ => 0 < x)]
  exact or_congr_right ⟨And.left, fun h => ⟨h, by
    rcases h with rfl | rfl
    · exact ⟨four, rfl, a4 k, (targets k).1⟩
    · exact ⟨nine, rfl, a9 k, (targets k).2⟩⟩⟩

theorem concentrated (k : String) :
    Candidates (post k) (pin k) (habit {{nine}}) = {∅, {nine}} := by
  ext u
  simp [Candidates, habit, apply_ite (fun x : ℝ => 0 < x)]
  exact or_congr_right ⟨And.left, fun h => ⟨h, nine, h, a9 k, (targets k).2⟩⟩

theorem waiting_refused (k : String) :
    HandedMismatch (table k (a1 k)) (pin k) (Habit.uniform _) {nine} := by
  apply excluded (r := a9 k) (by simp [table]) rfl _ one_pos
  exact fun w => w.2.2.1 ⟨"A1", (waits k).2.2.2.2.2.2⟩

theorem wrong_pin (k l : String) (different : k ≠ l) :
    HandedMismatch (post k) (pin l) (Habit.uniform _) {four} := by
  refine ⟨one_pos, ?_⟩
  intro candidate
  obtain ⟨i, eq, r, hr, _⟩ := unique_target candidate (by simp)
  have hi : four = i := by simpa using eq
  subst i
  have same := hr.2.2.2.1 (a4 k) (by simp [post, table]) rfl
  have readingEq := congrArg MissionReading.receiptHash (same ▸ hr.2.2.1 :
    (a4 k).hole.place.reading = (pin l).reading)
  exact different readingEq

theorem grouped_mismatch (k : String) :
    HandedMismatch (post k) (pin k) (Habit.uniform _) {four, nine} :=
  ⟨one_pos, grouped_refused (by decide)⟩

theorem controls (k : String) :
    let h := Habit.uniform (Policy (Finset Index) 1)
    ¬ Waiting (post k) (a2 k) ∧ Waiting (post k) (a3 k) ∧
    HandedMismatch (post k) (pin k) h {two} ∧ HandedMismatch (post k) (pin k) h {five} ∧
    HandedMismatch (post k) (pin k) h {three} ∧ HandedMismatch (post k) (pin k) h {one} := by
  refine ⟨(ready k).2.1, ⟨"A2", (after_waits k).1⟩, ?_, ?_, ?_, ?_⟩
  · exact excluded (r := a2 k) (by simp [post, table]) rfl (by simp [Workable, a2, raw]) one_pos
  · exact excluded (r := a5 k) (by simp [post, table]) rfl (by simp [Workable, a5]) one_pos
  · exact excluded (r := a3 k) (by simp [post, table]) rfl
      (fun w => w.2.2.1 ⟨"A2", (after_waits k).1⟩) one_pos
  · exact excluded (r := fill (a1 k)) (by simp [post, table]) rfl
      (by simp [Workable, fill, a1]) one_pos

end Examples
end DarkTower.WarMachine.LifecycleHoleCandidates
