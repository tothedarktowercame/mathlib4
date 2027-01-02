import DarkTower.WarMachine.LifecycleGuardedPreference
import DarkTower.WarMachine.LifecycleCostTable

/-!
The click has one pair of preference tables for the machine. Only the
working comparison reads the lower counts. Both tables use the guarded
update. A guarded observation uses its receipt and records its drift.
An omitted observation uses an available receipt too, but has no cell.
The ratio bound is about the preference term alone.
-/
namespace DarkTower.WarMachine.LifecyclePreferenceTable
open LifecycleGuardedPreference Provisional CTauClassPreference
open LifecycleTurnModel (SliceObservation)
open LifecycleCostLearning (Receipt)
open scoped Classical
noncomputable section

local instance : Nonempty EndingClass := ⟨.focused⟩
local instance : Nonempty SliceObservation := ⟨(none,.low)⟩

abbrev Upper := Table String selection
abbrev Lower := Table String B

structure Book where
  upper : Upper := ready selection
  lower : Lower := ready B
  unclassified : ℕ := 0
  unmeasuredAttempts : ℕ := 0
  unmeasuredWaits : ℕ := 0

def initial : Book := {}

/-- No class means no update. Keep the receipt even for a missing reading
so that a later claim cannot replace it. A legacy click has no receipt. -/
def closeClick (b : Book) (id : Option String) (outcome : Option EndingClass) : Book :=
  match id with
  | none => {b with unclassified := b.unclassified + 1}
  | some key =>
    if key ∈ b.upper.seen then b else
    match outcome with
    | none =>
      let used := {b.upper with seen := insert key b.upper.seen}
      {b with upper := used, unclassified := b.unclassified + 1}
    | some x => {b with upper := update selection b.upper (some (key,x))}

/-- Only an accepted final fill or a wait has a cell. Absence of a
measurement is counted by kind. A refused answer and a worker report
have no trial outcome, even if they have a measured cost. -/
def observe (b : Book) (r : Option Receipt) (attempt wait : Bool)
    (outcome : Option SliceObservation) : Book :=
  let missed := {b with
    unmeasuredAttempts := b.unmeasuredAttempts + if attempt then 1 else 0
    unmeasuredWaits := b.unmeasuredWaits + if wait then 1 else 0}
  match r with
  | none => missed
  | some key =>
    if key.id ∈ b.lower.seen then b else
    let used := {b.lower with seen := insert key.id b.lower.seen}
    match key.level, outcome with
    | none, _ => {missed with lower := used}
    | some _, none => {b with lower := used}
    | some _, some x => {b with lower := update B b.lower (some (key.id,x))}

def upperC (b : Book) :=
  LifecyclePreferenceLearning.preference (weights selection b.upper.counts)

/-- No observed ending on an old input. Use the original expression in
that case, so callers of the legacy path keep the same record. -/
def selectionC (b : Book) :=
  if b.upper.history.isEmpty then SelectionFeasibility.preference else upperC b

def lowerC (b : Book) :=
  LifecyclePreferenceLearning.hole (weights B b.lower.counts)

theorem start : upperC initial = SelectionFeasibility.preference ∧
    lowerC initial = LifecycleFirstStep.Defaults.provisional.preference :=
  ⟨upperStart,lowerStart B.guarded⟩

theorem selectionPositive (b : Book) (x : EndingClass) : 0 < (selectionC b 0).mass () x := by
  unfold selectionC
  split
  · exact SelectionFeasibility.massPos x
  · exact (normalized selection b.upper.counts).1 x

theorem positive (b : Book) (x : EndingClass) : 0 < (upperC b 0).mass () x :=
  (normalized selection b.upper.counts).1 x

/-- The rates read for the next move. The reviewer is fixed for this
unit, so its projected probability is the current instrument's value. -/
structure ChanceReadout where
  start : ℚ
  cover : {p : ℚ // 0 ≤ p ∧ p ≤ 1}
  reviewer : {p : ℚ // p = LifecycleFirstStep.Defaults.provisional.instrument.reliability.probability}
  attempt : String → ℚ
  typing : String → {p : ℝ // 0 ≤ p ∧ p ≤ 1}
  question : String → {p : ℝ // 0 ≤ p ∧ p ≤ 1}

/-- The working copy carries a projection only. Neither the two
machine tables nor their histories belong to a saved mission. -/
structure Readout where
  costs : LifecycleCostLearning.Counts
  learned : Option (LifecyclePreferenceLearning.Counts (Learned B)) := none
  chances : Option ChanceReadout := none

def project (costs : LifecycleCostLearning.Counts) (b : Book) : Readout :=
  ⟨costs,if b.lower.history.all (fun e => e.2.1.1 != some .passingWitness) then none else some b.lower.counts,none⟩

def Readout.preference (t : Readout) :=
  match t.learned with
  | none => LifecycleFirstStep.Defaults.provisional.preference
  | some c => LifecyclePreferenceLearning.hole (weights B c)

def startReadout : Readout := ⟨LifecycleCostLearning.seed,none,none⟩

theorem startingReadout (c : LifecycleCostLearning.Counts) :
    (project c initial).preference = lowerC initial :=
  start.2.symm

theorem presentReadout (c : LifecycleCostLearning.Counts) (b : Book)
    (h : b.lower.history.all (fun e => e.2.1.1 != some .passingWitness) = false) :
    (project c b).preference = lowerC b := by
  simp [project,h,Readout.preference,lowerC]

theorem initialReadout (c : LifecycleCostLearning.Counts) :
    project c initial = ⟨c,none,none⟩ := rfl

theorem moveKeepsUpper (b : Book) (r : Option Receipt) (a w : Bool) (x : Option SliceObservation) :
    (observe b r a w x).upper = b.upper := by
  cases r with
  | none => rfl
  | some r =>
    by_cases h : r.id ∈ b.lower.seen
    · simp [observe,h]
    cases e : r.level <;> cases x <;> simp [observe,h,e]

theorem closeKeepsLower (b : Book) (id : Option String) (x : Option EndingClass) :
    (closeClick b id x).lower = b.lower := by
  cases id with
  | none => rfl
  | some id =>
    by_cases h : id ∈ b.upper.seen
    · simp [closeClick,h]
    cases x <;> simp [closeClick,h]

theorem observed (b : Book) (r : Receipt) (k : LifecycleTurn.CostBucket)
    (x : Option LifecycleTurn.ObservationValue) (a w : Bool)
    (new : r.id ∉ b.lower.seen) (whole : r.level = some k) :
    let t := observe b (some r) a w (some (x,k))
    r.id ∈ t.lower.seen ∧
    t.lower.history = b.lower.history ++ [(r.id,(x,k),decide ((x,k) ∈ B.guarded),
      drift B t.lower.counts)] ∧
    ((x,k) ∈ B.guarded → t.lower.counts = b.lower.counts) := by
  simp only [observe,new,if_false,whole]
  by_cases hx : (x,k) ∈ B.guarded <;> simp [update,new,learn,hx]

theorem omitted (b : Book) (id : String) (h : id ∉ b.upper.seen) :
    let t := closeClick b (some id) none
    t.upper.counts = b.upper.counts ∧ id ∈ t.upper.seen ∧
    t.unclassified = b.unclassified + 1 := by
  simp [closeClick,h]

theorem moveOnce (b : Book) (r : Receipt) (attempt wait a w : Bool) (x y : Option SliceObservation) :
    observe (observe b (some r) attempt wait x) (some r) a w y =
      observe b (some r) attempt wait x := by
  by_cases h : r.id ∈ b.lower.seen
  · simp [observe,h]
  cases e : r.level <;> cases x <;> simp [observe,h,e,update]

theorem clickOnce (b : Book) (id : String) (x y : Option EndingClass) :
    closeClick (closeClick b (some id) x) (some id) y = closeClick b (some id) x := by
  by_cases h : id ∈ b.upper.seen
  · simp [closeClick,h]
  cases x <;> simp [closeClick,h,update]

theorem moveBound (b : Book) (r : Option Receipt) (a w : Bool) (x : Option SliceObservation)
    (guard : ↥B.guarded) (s : Learned B) :
    let next := (observe b r a w x).lower.counts
    pref B next guard.val / pref B next s.val ≤
      pref B b.lower.counts guard.val / pref B b.lower.counts s.val := by
  cases r with
  | none => exact le_rfl
  | some key =>
    by_cases h : key.id ∈ b.lower.seen
    · simp [observe,h]
    cases e : key.level <;> cases x <;> simp [observe,h,e]
    exact single B b.lower _ _ _

theorem closeBound (b : Book) (id : Option String) (x : Option EndingClass)
    (guard : ↥selection.guarded) (s : Learned selection) :
    let next := (closeClick b id x).upper.counts
    pref selection next guard.val / pref selection next s.val ≤
      pref selection b.upper.counts guard.val / pref selection b.upper.counts s.val := by
  cases id with
  | none => exact le_rfl
  | some key =>
    by_cases h : key ∈ b.upper.seen
    · simp [closeClick,h]
    cases x <;> simp [closeClick,h]
    exact single selection b.upper _ _ _

theorem missed (b : Book) (r : Receipt) (a w : Bool) (x : Option SliceObservation)
    (new : r.id ∉ b.lower.seen) (missing : r.level = none) :
    let t := observe b (some r) a w x
    t.lower.counts = b.lower.counts ∧ t.lower.history = b.lower.history ∧
    t.unmeasuredAttempts = b.unmeasuredAttempts + (if a then 1 else 0) ∧
    t.unmeasuredWaits = b.unmeasuredWaits + (if w then 1 else 0) := by
  simp [observe,new,missing]

def seenCount {O : Type} (g : Settings O) (t : Table String g) (f : O → Bool) :=
  t.history.countP (fun e => f e.2.1)

def passes (b : Book) := seenCount B b.lower (fun x => x.1 == some .passingWitness)
def failures (b : Book) := seenCount B b.lower (fun x => x.1 == some .recordedMismatch)
def waits (b : Book) := seenCount B b.lower (fun x => x.1.isNone)
def endings (b : Book) (d : EndingClass) := seenCount selection b.upper (· == d)

/-- The measured wait is a record entry, with a receipt and drift,
even though its fixed weight leaves the learned counts alone. -/
theorem waitEntry (b : Book) (r : Receipt) (k : LifecycleTurn.CostBucket)
    (new : r.id ∉ b.lower.seen) (whole : r.level = some k) :
    let t := observe b (some r) false true (some (none,k))
    r.id ∈ t.lower.seen ∧
    t.lower.history = b.lower.history ++ [(r.id,(none,k),true,drift B b.lower.counts)] ∧
    t.lower.counts = b.lower.counts ∧ waits t = waits b + 1 := by
  have guard : (none,k) ∈ B.guarded := by simp [B,moves,settings]
  have step := observed b r k none false true new whole
  dsimp only at step
  have same := step.2.2 guard
  simp only [same,guard,decide_true] at step
  refine ⟨step.1,step.2.1,same,?_⟩
  simp [waits,seenCount,step.2.1]

/-- Waits alone from the initial book leave both the actual lower table
and its working projection at the starting preference. -/
theorem waitsOnly (rs : List (Option Receipt)) (costs : LifecycleCostLearning.Counts) :
    let b := rs.foldl (fun t r => observe t r false true
      ((r.bind Receipt.level).map fun k => (none,k))) initial
    b.lower.counts = initial.lower.counts ∧
    b.lower.history.all (fun e => e.2.1.1 != some .passingWitness) = true ∧
    lowerC b = LifecycleFirstStep.Defaults.provisional.preference ∧
    project costs b = ⟨costs,none,none⟩ := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,start.2,rfl⟩
  | append_singleton rs r ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    dsimp only at ih ⊢
    generalize rs.foldl (fun t r => observe t r false true
      ((r.bind Receipt.level).map fun k => (none,k))) initial = b at ih ⊢
    have same : (observe b r false true ((r.bind Receipt.level).map fun k => (none,k))).lower.counts =
        initial.lower.counts ∧
        (observe b r false true ((r.bind Receipt.level).map fun k => (none,k))).lower.history.all
          (fun e => e.2.1.1 != some .passingWitness) = true := by
      cases r with
      | none => exact ⟨ih.1,ih.2.1⟩
      | some r =>
        by_cases seen : r.id ∈ b.lower.seen
        · simp [observe,seen,ih.1,ih.2.1]
        cases h : r.level with
        | none => simp [observe,seen,h,ih.1,ih.2.1]
        | some k =>
          have w := waitEntry b r k seen h
          simp [h,w.2.1,w.2.2.1,ih.1,ih.2.1]
    exact ⟨same.1,same.2,by rw [lowerC,same.1]; exact start.2,by rw [project,same.2]; rfl⟩

end
end DarkTower.WarMachine.LifecyclePreferenceTable
