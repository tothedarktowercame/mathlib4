import DarkTower.WarMachine.LifecycleTurn

/-! # Ordered lifecycle exits
The list follows the mission's phase order, including HEAD only when present.
An absent verdict is represented by `notStarted`. The update computes the
new list and its first open stage together. A caller must check which stage
may be updated. In particular, reopening an earlier stage can change the result.
-/

namespace DarkTower.WarMachine.LifecycleExitOrder
open LifecycleTurn (LifecyclePhase)

inductive Stage where
  | head | phase (p : LifecyclePhase)
  deriving DecidableEq
inductive Verdict where
  | notStarted | notMet | met
  deriving DecidableEq

def order (withHead : Bool) : List Stage :=
  (if withHead then [.head] else []) ++
    [.phase .identify, .phase .map, .phase .derive, .phase .argue,
     .phase .verify, .phase .instantiate, .phase .document]

abbrev Exits := List (Stage × Verdict)

def firstOpen (xs : Exits) : Option Stage :=
  (xs.find? (fun x => x.2 != .met)).map Prod.fst

def Update (xs : Exits) (p : Stage) (v : Verdict) : Exits × Option Stage :=
  let ys := xs.map fun x => if x.1 = p then (p, v) else x
  (ys, firstOpen ys)

theorem order_nodup (withHead : Bool) : (order withHead).Nodup := by
  cases withHead <;> decide

theorem firstOpen_cons (q : Stage) (v : Verdict) (xs : Exits) :
    firstOpen ((q, v) :: xs) = if v = .met then firstOpen xs else some q := by
  cases v <;> rfl

theorem update_cons (q : Stage) (u : Verdict) (xs : Exits) (p : Stage) (v : Verdict) :
    (Update ((q, u) :: xs) p v).2 =
      if q = p then (if v = .met then (Update xs p v).2 else some q)
      else if u = .met then (Update xs p v).2 else some q := by
  by_cases h : q = p <;> simp [Update, h, firstOpen_cons]

/-- A non-met verdict on the first open stage keeps it open. -/
theorem firstOpen_notMet (xs : Exits) (p : Stage) (unique : (xs.map Prod.fst).Nodup)
    (openAt : firstOpen xs = some p) : (Update xs p .notMet).2 = some p := by
  induction xs with
  | nil => cases openAt
  | cons x xs ih =>
    obtain ⟨q, u⟩ := x
    simp only [List.map_cons, List.nodup_cons] at unique
    rw [firstOpen_cons] at openAt
    rw [update_cons]
    by_cases h : u = .met
    · simp [h] at openAt
      have ne : q ≠ p := by
        intro eq
        apply unique.1
        subst q
        unfold firstOpen at openAt
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp openAt
        exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, rfl⟩
      simp [ne, h, ih unique.2 openAt]
    · simp [h] at openAt
      simp [openAt]

/-- Skip the met prefix and the stage just closed, then look for the next open one. -/
theorem firstOpen_met (xs : Exits) (p : Stage) (unique : (xs.map Prod.fst).Nodup)
    (openAt : firstOpen xs = some p) :
    (Update xs p .met).2 = firstOpen (xs.dropWhile (fun x => x.2 == .met)).tail := by
  induction xs with
  | nil => cases openAt
  | cons x xs ih =>
    obtain ⟨q, u⟩ := x
    simp only [List.map_cons, List.nodup_cons] at unique
    rw [firstOpen_cons] at openAt
    rw [update_cons]
    by_cases h : u = .met
    · simp [h] at openAt
      simp [h, ih unique.2 openAt]
    · simp [h] at openAt
      subst q
      have unchanged : (Update xs p .met).1 = xs := by
        change xs.map _ = xs
        conv => rhs; rw [← List.map_id xs]
        apply List.map_congr_left
        intro x hx
        have ne : x.1 ≠ p := fun eq => unique.1 (List.mem_map.mpr ⟨x, hx, eq⟩)
        simp [ne]
      simp [h]
      change firstOpen (Update xs p .met).1 = _
      rw [unchanged]

/-- Updating a different stage preserves the first opening unless it reopens
a stage in the met prefix. A met update is safe anywhere else. -/
theorem firstOpen_other (xs : Exits) (p : Stage) (v : Verdict)
    (other : firstOpen xs ≠ some p)
    (keep : v = .met ∨ p ∉ (xs.takeWhile (fun x => x.2 == .met)).map Prod.fst) :
    (Update xs p v).2 = firstOpen xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q, u⟩ := x
    rw [firstOpen_cons] at other ⊢
    rw [update_cons]
    by_cases h : u = .met
    · simp [h] at other keep
      have tail : v = .met ∨ p ∉ (xs.takeWhile (fun x => x.2 == .met)).map Prod.fst :=
        by simpa using keep.imp id And.right
      by_cases eq : q = p
      · have met : v = .met := keep.resolve_right (fun k => k.1 eq.symm)
        subst v
        simp [eq, h, ih other tail]
      · simp [eq, h, ih other tail]
    · simp [h] at other
      simp [h, other]

namespace Examples
def start (withHead : Bool) : Exits := (order withHead).map fun p => (p, .notStarted)

theorem start_first (withHead : Bool) : firstOpen (start withHead) = (order withHead).head? := by
  cases withHead <;> rfl

theorem with_head : firstOpen (start true) = some .head := rfl
theorem without_head : firstOpen (start false) = some (.phase .identify) := rfl

theorem stays_open : (Update (start true) .head .notMet).2 = some .head := rfl
theorem identify_to_map :
    (Update (start false) (.phase .identify) .met).2 = some (.phase .map) := rfl

def beforeDocument : Exits := (order false).map fun p =>
  (p, if p = .phase .document then .notStarted else .met)

theorem complete : firstOpen beforeDocument = some (.phase .document) ∧
    (Update beforeDocument (.phase .document) .met).2 = none := ⟨rfl, rfl⟩

theorem later_unchanged : (Update (start false) (.phase .map) .met).2 =
    firstOpen (start false) := rfl

theorem later_notMet : (Update (start false) (.phase .map) .notMet).2 =
    firstOpen (start false) := rfl

theorem earlier_reopened : (Update beforeDocument (.phase .identify) .notMet).2 =
    some (.phase .identify) := rfl
end Examples
end DarkTower.WarMachine.LifecycleExitOrder
