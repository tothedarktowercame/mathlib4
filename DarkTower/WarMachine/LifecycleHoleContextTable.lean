import DarkTower.WarMachine.LifecycleHoleContext

namespace DarkTower.WarMachine.LifecycleHoleContextTable
open LifecycleHole LifecycleHoleRows LifecycleHoleContext
open LifecycleTurn (LifecycleState ResolutionThreshold)
open scoped Classical

def Ranks (rs : List Row) (rank : HoleId → Nat) : Prop :=
  ∀ r ∈ rs, ∀ i, Names r i → rank i < rank r.hole.id

def Ranked (rs : List Row) : Prop := ∃ rank, Ranks rs rank

def NoAsideNeed (rs : List Row) : Prop :=
  ∀ r ∈ rs, r.scope = .inScope → ∀ t ∈ rs, Names r t.hole.id → t.scope = .inScope

/-- A nonwaiting untyped row is ready to be typed, not filled.
This gives no order for typing and no guarantee of eventual completion. -/
theorem progress {rs : List Row} {s : LifecycleState} (_ok : TableOK s rs)
    (ranked : Ranked rs) (scope : NoAsideNeed rs)
    (openRow : ∃ r ∈ rs, r.scope = .inScope ∧ ¬ Filled r) :
    ∃ r ∈ rs, r.scope = .inScope ∧ ¬ Filled r ∧ ¬ Waiting rs r := by
  obtain ⟨rank, smaller⟩ := ranked
  let P (n : Nat) := ∃ r ∈ rs, r.scope = .inScope ∧ ¬ Filled r ∧ rank r.hole.id = n
  have ex : ∃ n, P n := by
    obtain ⟨r, hr, hs, hf⟩ := openRow
    exact ⟨_, r, hr, hs, hf, rfl⟩
  obtain ⟨r, hr, hs, hf, eq⟩ := Nat.find_spec ex
  refine ⟨r, hr, hs, hf, ?_⟩
  rintro ⟨i, dep, t, ht, he, missing⟩
  subst i
  have low := Nat.find_min' ex (show P (rank t.hole.id) from ⟨t, ht, scope r hr hs t ht dep, missing, rfl⟩)
  exact (smaller r hr _ dep).not_ge (eq.trans_le low)

open Apparatus

def loop (k : String) : Row := { a1 k with needs := some ["A9"] }
def cycle (k : String) := [loop k, a9 k]

theorem cycle_refused (k : String) :
    Waiting (cycle k) (loop k) ∧ Waiting (cycle k) (a9 k) ∧
    ¬ Filled (loop k) ∧ ¬ Filled (a9 k) ∧ ¬ Ranked (cycle k) := by
  have a : Names (loop k) "A9" := ⟨_, rfl, by simp⟩
  have b : Names (a9 k) "A1" := ⟨_, rfl, by simp⟩
  have x : ¬ Filled (loop k) := by simp [Filled, loop, a1]
  have y : ¬ Filled (a9 k) := by simp [Filled, a9]
  refine ⟨⟨_, a, a9 k, by simp [cycle], rfl, y⟩, ⟨_, b, loop k, by simp [cycle], rfl, x⟩, x, y, ?_⟩
  rintro ⟨_, rank⟩
  exact lt_asymm (rank (loop k) (by simp [cycle]) _ a) (rank (a9 k) (by simp [cycle]) _ b)

def raw (k id : String) (lo hi : Nat) (deps : List HoleId) : Row :=
  ⟨⟨id, ⟨reading k, ⟨lo, hi⟩⟩, .agent "claude-67", .untyped⟩, .inScope, some deps, none⟩

def a2 (k : String) := raw k "A2" 44810 45116 ["A1"]
def a3 (k : String) := raw k "A3" 45116 45398 ["A2"]
def a4 (k : String) : Row :=
  ⟨⟨"A4", ⟨reading k, ⟨45398, 46726⟩⟩, .agent "claude-67",
    .typed "a plan-level move writes one record to the mission file and is one of three: add a fitted pattern to the cascade; propose a statement for an untyped hole; hand a typed hole down for a fill attempt. A proposed statement says what would be observed when the hole is filled, where, and by whom, and cites the lines of the hole's record and any fitted patterns it is drawn from. A seat other than the proposer gives a verdict, adequate or inadequate, with its reason; the verdict updates the belief that the statement is adequate; at or above the threshold the hole's heading becomes typed and the statement is written under it; below it the hole stays untyped and the proposal, verdict and both seats are kept in the record. A filled hole is not retyped."⟩,
    .inScope, some ["A1"], some (1/2)⟩
def a6 (k : String) := raw k "A6" 47168 47570 ["A2", "A3"]
def a7 (k : String) := raw k "A7" 47570 48019 ["A9"]
def a8 (k : String) : Row :=
  ⟨⟨"A8", ⟨reading k, ⟨48019, 48640⟩⟩, .operator, .untyped⟩,
    .setAside "for a separate mission, M-benefit-probing (Joe 2026-12-28 16:38Z)", some ["A7"], none⟩

def table (k : String) (first : Row) :=
  [first, a2 k, a3 k, a4 k, a5 k, a6 k, a7 k, a8 k, a9 k]

def model (k : String) (rs : List Row) (other typing : HoleId → ℚ)
    (threshold : ResolutionThreshold) (trail : List String) : LifecycleState :=
  ⟨reading k, .derive, rs.map Row.hole,
    fun i => if i = "A1" ∨ i = "A4" ∨ i = "A9" then 1/2 else other i, typing, threshold, trail⟩

theorem table_ok (k : String) (other typing : HoleId → ℚ) (threshold : ResolutionThreshold)
    (trail : List String) : TableOK (model k (table k (a1 k)) other typing threshold trail) (table k (a1 k)) := by
  simp [TableOK, model, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]
  norm_num

def rank (i : HoleId) : Nat :=
  if i = "A1" ∨ i = "A5" then 0 else if i = "A2" ∨ i = "A4" ∨ i = "A9" then 1
  else if i = "A3" ∨ i = "A7" then 2 else 3

theorem ranked (k : String) : Ranked (table k (a1 k)) := by
  refine ⟨rank, ?_⟩
  simp [Ranks, Names, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw, rank]

theorem noAside (k : String) : NoAsideNeed (table k (a1 k)) := by
  simp [NoAsideNeed, Names, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem cycle_ok (k : String) (other typing : HoleId → ℚ) (threshold : ResolutionThreshold)
    (trail : List String) : TableOK (model k (cycle k) other typing threshold trail) (cycle k) ∧
    NoAsideNeed (cycle k) := by
  simp [TableOK, NoAsideNeed, model, cycle, loop, a1, a9]
  norm_num

theorem named (k : String) : ∀ r ∈ table k (a1 k), ∀ i,
    WaitingOn (table k (a1 k)) r i ↔ Names r i := by
  simp [WaitingOn, Names, Filled, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem named_after (k : String) : ∀ r ∈ table k (fill (a1 k)), ∀ i,
    WaitingOn (table k (fill (a1 k))) r i ↔ Names r i ∧ i ≠ "A1" := by
  simp [WaitingOn, Names, Filled, table, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem waits (k : String) :
    let rs := table k (a1 k)
    WaitingOn rs (a2 k) "A1" ∧ WaitingOn rs (a3 k) "A2" ∧ WaitingOn rs (a4 k) "A1" ∧
    WaitingOn rs (a6 k) "A2" ∧ WaitingOn rs (a6 k) "A3" ∧ WaitingOn rs (a7 k) "A9" ∧
    WaitingOn rs (a9 k) "A1" := by
  simp [WaitingOn, Names, Filled, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem start (k : String) : ∀ r ∈ table k (a1 k), r.scope = .inScope →
    (¬ Waiting (table k (a1 k)) r ↔ r.hole.id = "A1") := by
  simp [Waiting, WaitingOn, Names, Filled, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem after (k : String) : ∀ r ∈ table k (fill (a1 k)), r.scope = .inScope →
    (¬ Waiting (table k (fill (a1 k))) r ↔ r.hole.id = "A1" ∨ r.hole.id = "A2" ∨
      r.hole.id = "A4" ∨ r.hole.id = "A9") := by
  simp [Waiting, WaitingOn, Names, Filled, table, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem after_waits (k : String) :
    let rs := table k (fill (a1 k))
    WaitingOn rs (a3 k) "A2" ∧ WaitingOn rs (a6 k) "A2" ∧
    WaitingOn rs (a6 k) "A3" ∧ WaitingOn rs (a7 k) "A9" := by
  simp [WaitingOn, Names, Filled, table, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem ready (k : String) :
    ¬ Waiting (table k (a1 k)) (a1 k) ∧
    ¬ Waiting (table k (fill (a1 k))) (a2 k) ∧ ¬ Waiting (table k (fill (a1 k))) (a4 k) ∧
    ¬ Waiting (table k (fill (a1 k))) (a9 k) := by
  refine ⟨(start k _ (by simp [table]) rfl).mpr rfl, ?_, ?_, ?_⟩
  all_goals apply (after k _ (by simp [table]) rfl).mpr
  all_goals simp [a2, raw, a4, a9]

end DarkTower.WarMachine.LifecycleHoleContextTable
