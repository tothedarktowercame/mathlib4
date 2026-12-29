import DarkTower.WarMachine.LifecycleHoleContextTable

namespace DarkTower.WarMachine.SelectionMissionNeeds
open scoped Classical

/-- The lifecycle dependency at mission grain. A need names a benefit rather
than a hole ID, so any delivery of that benefit can discharge the wait. -/
structure MissionRow (B : Type*) where
  id : String
  link : Option B
  needs : List B
  delivered : Bool
  inScope : Bool

section
variable {B : Type*} {stated : B → Prop} {rs : List (MissionRow B)} {r m : MissionRow B} {b : B}

def Available (stated : B → Prop) (rs : List (MissionRow B)) (b : B) : Prop :=
  stated b ∨ ∃ m ∈ rs, m.link = some b ∧ m.delivered = true

def WaitingOn (stated : B → Prop) (rs : List (MissionRow B)) (r : MissionRow B) (b : B) : Prop :=
  b ∈ r.needs ∧ ¬ Available stated rs b

def MissionWaiting (stated : B → Prop) (rs : List (MissionRow B)) (r : MissionRow B) : Prop :=
  ∃ b, WaitingOn stated rs r b

def MissionOwed (stated : B → Prop) (rs : List (MissionRow B)) (m : MissionRow B) (b : B) : Prop :=
  m ∈ rs ∧ m.link = some b ∧ m.delivered = false ∧
  ∃ r ∈ rs, r.id ≠ m.id ∧ WaitingOn stated rs r b

def Selectable (stated : B → Prop) (rs : List (MissionRow B)) : Set (MissionRow B) :=
  {r | r ∈ rs ∧ r.inScope = true ∧ r.delivered = false ∧ ¬ MissionWaiting stated rs r}

theorem available (ready : ¬ MissionWaiting stated rs r) (need : b ∈ r.needs) :
    Available stated rs b :=
  by_contra fun absent => ready ⟨b, need, absent⟩

def deliver (m : MissionRow B) : MissionRow B := {m with delivered := true}

theorem delivered (pre : List (MissionRow B)) (link : m.link = some b) :
    let updated := pre ++ deliver m :: rs
    Available stated updated b ∧ (∀ r, ¬ WaitingOn stated updated r b) ∧
      ∀ t, ¬ MissionOwed stated updated t b := by
  have present : Available stated (pre ++ deliver m :: rs) b :=
    .inr ⟨deliver m, by simp, link, rfl⟩
  refine ⟨present, fun _ wait => wait.2 present, ?_⟩
  rintro t ⟨_, _, _, r, _, _, wait⟩
  exact wait.2 present

def Ranked (rs : List (MissionRow B)) : Prop :=
  ∃ rank : String → Nat, ∀ r ∈ rs, ∀ b ∈ r.needs, ∀ m ∈ rs,
    m.link = some b → rank m.id < rank r.id

/-- Every unstated need of an in-scope row has a supplier. -/
def Covered (stated : B → Prop) (rs : List (MissionRow B)) : Prop :=
  ∀ r ∈ rs, r.inScope = true → ∀ b ∈ r.needs, ¬ stated b → ∃ m ∈ rs, m.link = some b

/-- A missing benefit with a supplier must have at least one in scope. -/
def NoAsideNeed (stated : B → Prop) (rs : List (MissionRow B)) : Prop :=
  ∀ r ∈ rs, r.inScope = true → ∀ b, WaitingOn stated rs r b →
    (∃ m ∈ rs, m.link = some b) → ∃ m ∈ rs, m.link = some b ∧ m.inScope = true

theorem progress (ranked : Ranked rs) (covered : Covered stated rs) (scope : NoAsideNeed stated rs)
    (work : ∃ r ∈ rs, r.inScope = true ∧ r.delivered = false) :
    (Selectable stated rs).Nonempty := by
  obtain ⟨rank, lower⟩ := ranked
  let P (n : Nat) := ∃ r ∈ rs, r.inScope = true ∧ r.delivered = false ∧ rank r.id = n
  have ex : ∃ n, P n := by
    obtain ⟨r, hr, hs, hd⟩ := work
    exact ⟨_, r, hr, hs, hd, rfl⟩
  obtain ⟨r, hr, hs, hd, eq⟩ := Nat.find_spec ex
  refine ⟨r, hr, hs, hd, ?_⟩
  rintro ⟨b, wait⟩
  have source := covered r hr hs b wait.1 (fun h => wait.2 (.inl h))
  obtain ⟨m, hm, link, inside⟩ := scope r hr hs b wait source
  have openRow : m.delivered = false := Bool.eq_false_iff.mpr fun h => wait.2 (.inr ⟨m, hm, link, h⟩)
  have low := Nat.find_min' ex (show P (rank m.id) from ⟨m, hm, inside, openRow, rfl⟩)
  exact (lower r hr b wait.1 m hm link).not_ge (eq.trans_le low)

end

namespace Example

/-- Synthetic mission and benefit IDs. -/
def A : MissionRow String := ⟨"A", some "x", [], false, true⟩
def B : MissionRow String := ⟨"B", some "y", ["x"], false, true⟩
def C : MissionRow String := ⟨"C", some "z", [], false, true⟩
def rows := [A, B, C]
def noneStated (_ : String) : Prop := False

theorem start :
    A ∈ Selectable noneStated rows ∧ C ∈ Selectable noneStated rows ∧
    B ∉ Selectable noneStated rows ∧ WaitingOn noneStated rows B "x" ∧
    MissionOwed noneStated rows A "x" := by
  simp [Selectable, MissionWaiting, MissionOwed, WaitingOn, Available, noneStated, rows, A, B, C]

theorem after :
    B ∈ Selectable noneStated [deliver A, B, C] ∧
    ¬ MissionOwed noneStated [deliver A, B, C] (deliver A) "x" := by
  simp [Selectable, MissionWaiting, MissionOwed, WaitingOn, Available, noneStated, deliver, A, B, C]

theorem ranked : Ranked rows ∧ Covered noneStated rows ∧ NoAsideNeed noneStated rows := by
  refine ⟨⟨fun i => if i = "B" then 1 else 0, ?_⟩, ?_, ?_⟩
  all_goals simp [Covered, NoAsideNeed, WaitingOn, noneStated, rows, A, B, C]

theorem candidates : (Selectable noneStated rows).Nonempty :=
  progress ranked.1 ranked.2.1 ranked.2.2 ⟨A, by simp [rows], rfl, rfl⟩

theorem alreadyAvailable : B ∈ Selectable (fun b => b = "x") rows := by
  simp [Selectable, MissionWaiting, WaitingOn, Available, rows, A, B, C]

def loop : MissionRow String := {A with needs := ["y"]}

theorem cycle :
    MissionWaiting noneStated [loop, B] loop ∧ MissionWaiting noneStated [loop, B] B ∧
    ¬ Ranked [loop, B] := by
  refine ⟨⟨"y", by simp [WaitingOn, Available, noneStated, loop, A, B]⟩,
    ⟨"x", by simp [WaitingOn, Available, noneStated, loop, A, B]⟩, ?_⟩
  rintro ⟨_, rank⟩
  exact lt_asymm (rank loop (by simp) "y" (by simp [loop]) B (by simp) rfl)
    (rank B (by simp) "x" (by simp [B]) loop (by simp) rfl)

theorem cycleBlocked :
    Covered noneStated [loop, B] ∧ NoAsideNeed noneStated [loop, B] ∧
    ¬ (Selectable noneStated [loop, B]).Nonempty := by
  simp [Covered, NoAsideNeed, Selectable, Set.Nonempty, MissionWaiting, WaitingOn, Available,
    noneStated, loop, A, B]

/-- With no supplier at all, the rank and scope conditions hold vacuously. -/
theorem uncovered :
    Ranked [B] ∧ NoAsideNeed noneStated [B] ∧ ¬ Covered noneStated [B] ∧
    ¬ (Selectable noneStated [B]).Nonempty := by
  refine ⟨⟨fun _ => 0, ?_⟩, ?_, ?_, ?_⟩
  all_goals simp [NoAsideNeed, Covered, Selectable, Set.Nonempty, MissionWaiting, WaitingOn, Available, noneStated, B]

end Example
end DarkTower.WarMachine.SelectionMissionNeeds
