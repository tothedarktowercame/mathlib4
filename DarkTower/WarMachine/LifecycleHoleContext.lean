import DarkTower.WarMachine.LifecycleHoleRows
import DarkTower.AIF.HoleSquareFit

namespace DarkTower.WarMachine.LifecycleHoleContext
open DarkTower.AIF LifecycleHole LifecycleHoleRows
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def Filled (t : Row) : Prop := t.scope = .inScope ∧ ∃ s, t.hole.typing = .filled s
def Names (r : Row) (i : HoleId) : Prop := ∃ ids, r.needs = some ids ∧ i ∈ ids
def WaitingOn (rs : List Row) (r : Row) (i : HoleId) : Prop :=
  Names r i ∧ ∃ t ∈ rs, t.hole.id = i ∧ ¬ Filled t
def Waiting (rs : List Row) (r : Row) : Prop := ∃ i, WaitingOn rs r i

def contextOf (stated : Context V) (wantOf : HoleId → Finset V) (rs : List Row) : Context V where
  holds := Finset.univ.filter fun v => v ∈ stated.holds ∨ ∃ t ∈ rs, Filled t ∧ v ∈ wantOf t.hole.id
  cite v hv := if hs : v ∈ stated.holds then stated.cite v hs else
    (Classical.choose ((Finset.mem_filter.mp hv).2.resolve_left hs)).hole.id

theorem held {stated : Context V} {wantOf : HoleId → Finset V} {rs : List Row} {v : V} :
    v ∈ (contextOf stated wantOf rs).holds ↔
      v ∈ stated.holds ∨ ∃ t ∈ rs, Filled t ∧ v ∈ wantOf t.hole.id :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- The caller decides eligibility for set-aside debt. -/
def Eligible (aside : String → Prop) (t : Row) : Prop :=
  t.scope = .inScope ∨ ∃ reason, t.scope = .setAside reason ∧ aside reason

/-- Only missing facts are owed, even when a row is waiting. -/
def Owed (aside : String → Prop) (stated : Context V) (wantOf : HoleId → Finset V) (rs : List Row) (i : HoleId) (v : V) : Prop :=
  (∃ r ∈ rs, r.hole.id ≠ i ∧ WaitingOn rs r i) ∧
  (∃ t ∈ rs, t.hole.id = i ∧ Eligible aside t ∧ ∃ s, t.hole.typing = .typed s) ∧
  v ∈ wantOf i ∧ v ∉ (contextOf stated wantOf rs).holds

variable {aside : String → Prop} {stated : Context V} {wantOf : HoleId → Finset V} {rs : List Row}
    {r t : Row} {i : HoleId} {v : V}

theorem available {s} (ok : TableOK s rs) (hr : r ∈ rs) (ready : ¬ Waiting rs r)
    (dep : Names r i) : wantOf i ⊆ (contextOf stated wantOf rs).holds := by
  obtain ⟨ids, hn, hi⟩ := dep
  obtain ⟨t, ht, eq⟩ := (ok.2.2 r hr).2.1 ids hn i hi
  have hf : Filled t := by_contra fun bad => ready ⟨i, ⟨ids, hn, hi⟩, t, ht, eq, bad⟩
  exact fun _ hv => held.mpr (.inr ⟨t, ht, hf, eq.symm ▸ hv⟩)

theorem owed_of_waiting (hr : r ∈ rs) (other : r.hole.id ≠ i) (wait : WaitingOn rs r i)
    (typed : ∃ t ∈ rs, t.hole.id = i ∧ Eligible aside t ∧ ∃ s, t.hole.typing = .typed s)
    (wanted : v ∈ wantOf i) (absent : v ∉ (contextOf stated wantOf rs).holds) :
    Owed aside stated wantOf rs i v :=
  ⟨⟨r, hr, other, wait⟩, typed, wanted, absent⟩

theorem refusal {q : DoubleSquare V} {tension ground result}
    (wait : WaitingOn rs r i) (debt : Owed aside stated wantOf rs i v)
    (input : v ∈ q.ifHolds ∨ v ∈ q.howeverHolds ∨ v ∈ q.becauseHolds) :
    WaitingOn rs r i ∧ Owed aside stated wantOf rs i v ∧
      ¬ HoleFit (contextOf stated wantOf rs) (wantOf r.hole.id) q tension ground result r.hole := by
  refine ⟨wait, debt, fun fit => debt.2.2.2 ?_⟩
  rcases input with hi | hw | hg
  · exact fit.1 hi
  · exact fit.2.1 hw
  · exact fit.2.2.1 hg

/-- Replace a typed head by its filled form, retaining the same statement. -/
def fill (t : Row) : Row :=
  match t.hole.typing with
  | .typed s => { t with hole := { t.hole with typing := .filled s } }
  | _ => t

theorem moved (scope : t.scope = .inScope) (typed : ∃ s, t.hole.typing = .typed s)
    (unique : ∀ u ∈ rs, u.hole.id ≠ t.hole.id) :
    wantOf t.hole.id ⊆ (contextOf stated wantOf (fill t :: rs)).holds ∧
    ¬ WaitingOn (fill t :: rs) r t.hole.id := by
  obtain ⟨s, hs⟩ := typed
  have hf : Filled (fill t) := by simp [Filled, fill, hs, scope]
  have eq : (fill t).hole.id = t.hole.id := by simp [fill, hs]
  refine ⟨fun _ hv => held.mpr (.inr ⟨fill t, by simp, hf, eq.symm ▸ hv⟩), ?_⟩
  rintro ⟨_, u, hu, he, hn⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hn hf
  · exact unique _ hu he

/-- Ruled by Joe, 2026-12-29 14:32Z ("a hole that needs a set-aside hole waits
seems sensible to me so let's make that decision and record it"): while the
target remains set aside it cannot supply a fill, so the dependent waits.
Whether a set-aside row's want counts as owed stays the `aside` parameter of
`Owed`; the ruling fixes the waiting, not the debt. -/
theorem waits_while_aside (dep : Names r t.hole.id) (ht : t ∈ rs)
    (aside : ∃ reason, t.scope = .setAside reason) : Waiting rs r := by
  obtain ⟨reason, hs⟩ := aside
  exact ⟨_, dep, t, ht, rfl, fun hf => by cases hs.symm.trans hf.1⟩

theorem unneeded (none : ∀ u ∈ rs, ¬ Names u i) : ¬ Owed aside stated wantOf rs i v :=
  fun hd => let ⟨u, hu, _, wait⟩ := hd.1; none u hu wait.1

namespace Example
open Apparatus

/-- Distinct example facts, even for the untyped control. -/
def wants (i : HoleId) : Finset (Fin 3) :=
  if i = "A1" then {0} else if i = "A9" then {1} else {2}
def statedFacts : Context (Fin 3) := ⟨∅, fun _ _ => "MAP"⟩

theorem before (k : String) : WaitingOn (rows k) (a9 k) "A1" ∧
    Owed aside statedFacts wants (rows k) "A1" 0 ∧
    0 ∉ (contextOf statedFacts wants (rows k)).holds := by
  have wait : WaitingOn (rows k) (a9 k) "A1" :=
    ⟨⟨["A1"], rfl, by simp⟩, a1 k, by simp [rows], rfl, by simp [Filled, a1]⟩
  have absent : 0 ∉ (contextOf statedFacts wants (rows k)).holds := by
    simp [held, statedFacts, rows, Filled, a1, a5, a9]
  refine ⟨wait, owed_of_waiting (by simp [rows]) (by simp [a9]) wait ?_ (by decide) absent, absent⟩
  exact ⟨a1 k, by simp [rows], rfl, .inl rfl, _, rfl⟩

theorem a9_refusal (k : String) {q : DoubleSquare (Fin 3)} {tension ground result}
    (input : 0 ∈ q.ifHolds ∨ 0 ∈ q.howeverHolds ∨ 0 ∈ q.becauseHolds) :
    WaitingOn (rows k) (a9 k) "A1" ∧ Owed aside statedFacts wants (rows k) "A1" 0 ∧
    ¬ HoleFit (contextOf statedFacts wants (rows k)) (wants "A9") q tension ground result (a9 k).hole :=
  refusal (before (aside := aside) k).1 (before k).2.1 input

theorem a9_waiting (k : String) : Waiting (rows k) (a9 k) :=
  ⟨"A1", (before (aside := fun _ => False) k).1⟩

def updated (k : String) := [fill (a1 k), a5 k, a9 k]

theorem after (k : String) : ¬ Waiting (updated k) (a9 k) ∧
    wants "A1" ⊆ (contextOf statedFacts wants (updated k)).holds := by
  have m := moved (stated := statedFacts) (wantOf := wants) (r := a9 k)
    (t := a1 k) (rs := [a5 k, a9 k]) rfl ⟨_, rfl⟩ (by simp [a1, a5, a9])
  refine ⟨?_, m.1⟩
  rintro ⟨i, dep, hw⟩
  have hi : i = "A1" := by simpa [Names, a9] using dep
  subst i
  exact m.2 ⟨dep, hw⟩

/-- Waiting alone cannot establish absence from the cited passages. -/
theorem overlap (k : String) (s : Context (Fin 3)) (hs : 0 ∈ s.holds) :
    Waiting (rows k) (a9 k) ∧ ¬ Owed aside s wants (rows k) "A1" 0 :=
  ⟨a9_waiting k, fun hd => hd.2.2.2 (held.mpr (.inl hs))⟩

theorem controls (k : String) (v : Fin 3) :
    ¬ Owed aside statedFacts wants (rows k) "A9" v ∧
    ¬ Owed aside statedFacts wants (rows k) "A5" v ∧
    2 ∉ (contextOf statedFacts wants (rows k)).holds := by
  refine ⟨unneeded ?_, fun hd => ?_, ?_⟩
  · simp [rows, Names, a1, a5, a9]
  · obtain ⟨t, ht, eq, _, s, hs⟩ := hd.2.1
    simp [rows] at ht
    rcases ht with rfl | rfl | rfl <;> simp [a1, a5, a9] at eq hs
  · simp [held, statedFacts, rows, Filled, a1, a5, a9]

end Example
end
end DarkTower.WarMachine.LifecycleHoleContext
