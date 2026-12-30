import DarkTower.WarMachine.SelectionStepLists
import DarkTower.WarMachine.SelectionDecision

/-!
Reserve work for the whole construction before scoring. Each step reserves one
slot per field position and each pattern one novelty slot at horizon one.
This counts logical slots, not sort comparisons, construction work or all
engine operations. An excess refuses by name. Mapped patterns must contribute
steps and compilation removes repeats. The budget value is provisional.
The explanation, canonical field order, missing ranks, reading, production
of a field-wide construction reading and Q11 wording remain open.
-/
namespace DarkTower.WarMachine.SelectionBudget
open CascadeSpec SelectionGOverCascades SelectionCascadeTrial SelectionStepLists
open DarkTower.AIF PolicyPrecision SelectionDraw
noncomputable section

variable {L : Library} (d : StepCode L)
def Sound := ∀ id x, d.pattern id = some x → d.steps x ≠ []
def longest : ℕ := Finset.univ.sup fun x => (d.steps x).length

variable (r : Reading L) (g : PatternGraph L) (p : Params) (ret : RetractionSpec L)
abbrev rows := (construct r g p ret).members.length
abbrev Index := Fin (rows r g p ret)
def work (fieldLength : ℕ) :=
  rows r g p ret * (longest d * L.card * fieldLength + L.card)

theorem workBound (fieldLength : ℕ) :
    work d r g p ret fieldLength ≤
      ((readingCascades .alternatives r).length + (readingCascades .overlap r).length + p.k) *
        (longest d * L.card * fieldLength + L.card) :=
  Nat.mul_le_mul_right _ (policy_count_le_reading_plus_k r g p ret)

theorem rowBound (c : Cascade L) {pol : SelectionPolicy} (h : compile d c = .ok pol)
    (fieldLength : ℕ) :
    pol.steps.length * fieldLength + pol.patterns.length ≤
      longest d * L.card * fieldLength + L.card := by
  have bound (xs : List SelectionPattern) :
      (xs.map (fun x => (d.steps x).length)).sum ≤ longest d * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx : (d.steps x).length ≤ longest d := Finset.le_sup (f := fun y => (d.steps y).length)
        (Finset.mem_univ x)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add hx ih).trans (Nat.add_comm _ _).le
  have sz := size d c h
  rw [stepCount d c h]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ((bound _).trans (Nat.mul_le_mul_left _ sz))) sz

theorem noPadding (hd : Sound d) (c : Cascade L) {pol : SelectionPolicy}
    (h : compile d c = .ok pol) (x : SelectionPattern) (hx : x ∈ pol.patterns) :
    d.steps x ≠ [] := by
  rw [(ordered d c h).1, SelectionPolicyConstruction.patterns, List.mem_dedup] at hx
  obtain ⟨id, _, eq⟩ := List.mem_filterMap.mp hx
  exact hd id x eq

structure Full (B : Type) where
  sound : Sound d
  menu : Menu (rows r g p ret) B
  compiled : ∀ i, compile d ((construct r g p ret).members.get i) = .ok (menu.policies i)
  keys : SelectionDecision.Keying menu

variable {B : Type} (m : Full d r g p ret B)
theorem whole (c : Cascade L) (hc : c ∈ (construct r g p ret).members) :
    ∃! i : Index r g p ret, (construct r g p ret).members.get i = c ∧
      compile d c = .ok (m.menu.policies i) := by
  obtain ⟨i, hi, uniq⟩ := SelectionPolicyConstruction.coverage (base d) r g p ret c hc
  refine ⟨i, ⟨hi.1, ?_⟩, fun j hj => uniq j ⟨hj.1, ?_⟩⟩
  · rw [← hi.1]; exact m.compiled i
  · rw [SelectionPolicyConstruction.table, hj.1]

theorem totalBound :
    ∑ i, ((m.menu.policies i).steps.length * m.menu.field.length +
      (m.menu.policies i).patterns.length) ≤ work d r g p ret m.menu.field.length := by
  calc
    _ ≤ ∑ _i : Index r g p ret, (longest d * L.card * m.menu.field.length + L.card) :=
      Finset.sum_le_sum fun i _ => rowBound d _ (m.compiled i) _
    _ = _ := by simp [work, Index]

inductive Refusal (n : ℕ) where
  | overBudget (needed budget : ℕ)
  | decision (cause : SelectionDecision.Refusal n)

structure Outcome (n : ℕ) where
  work : ℕ
  budget : ℕ
  choice : SelectionDecision.Outcome n

namespace Bounded
variable (E : Habit (Policy (Index r g p ret) 1)) (β : PolicyTemperature)
  (stopG : ℝ) (draw : Option Draw) (budget : ℕ)

def run : Except (Refusal (rows r g p ret)) (Outcome (rows r g p ret)) :=
  let needed := work d r g p ret m.menu.field.length
  if budget < needed then .error (.overBudget needed budget)
  else match SelectionDecision.run m.menu m.keys E β stopG draw with
    | .error e => .error (.decision e)
    | .ok o => .ok ⟨needed, budget, o⟩

theorem refusesOver (h : budget < work d r g p ret m.menu.field.length) :
    run d r g p ret m E β stopG draw budget =
      .error (.overBudget (work d r g p ret m.menu.field.length) budget) := by
  simp only [run, if_pos h]

theorem sameWithin (h : work d r g p ret m.menu.field.length ≤ budget) :
    run d r g p ret m E β stopG draw budget =
      match SelectionDecision.run m.menu m.keys E β stopG draw with
      | .error e => .error (.decision e)
      | .ok o => .ok ⟨work d r g p ret m.menu.field.length, budget, o⟩ := by
  simp only [run, if_neg (not_lt.mpr h)]

theorem monotone {budget' : ℕ} (le : budget ≤ budget') {o}
    (h : run d r g p ret m E β stopG draw budget = .ok o) :
    run d r g p ret m E β stopG draw budget' = .ok {o with budget := budget'} := by
  have hw : work d r g p ret m.menu.field.length ≤ budget := by
    by_contra hn
    rw [refusesOver _ _ _ _ _ _ _ _ _ _ _ (not_le.mp hn)] at h
    cases h
  rw [sameWithin _ _ _ _ _ _ _ _ _ _ _ hw] at h
  rw [sameWithin _ _ _ _ _ _ _ _ _ _ _ (hw.trans le)]
  split at h
  · cases h
  · cases h; rfl
end Bounded

namespace Example
open SelectionPolicyConstruction.Example
open SelectionDecision.Example (k2 upper twinsWin)
abbrev code := lift coding
def full : Full code fixtureReading graph params ret0 Bool :=
  ⟨fun _ _ _ => List.cons_ne_nil _ _, built, fun i => by
    rw [agrees]; exact (ok i).choose_spec, k2⟩

theorem countWork : work code fixtureReading graph params ret0 built.field.length = 27 := by
  have hl : longest code = 1 := by
    exact Finset.sup_const ⟨.servesAWay, Finset.mem_univ _⟩ 1
  rw [work, hl, show rows fixtureReading graph params ret0 = 3 from count]
  rfl

theorem attained :
    work code fixtureReading graph params ret0 built.field.length =
    ((readingCascades .alternatives fixtureReading).length +
      (readingCascades .overlap fixtureReading).length + params.k) *
        (longest code * lib.card * built.field.length + lib.card) := by
  have hc := fixture_reported_reading_count
  rw [allReadingCascades, List.length_append] at hc
  rw [work, hc, show rows fixtureReading graph params ret0 = 3 from count]
  rfl

local instance : NeZero cs.length := ⟨by rw [count]; decide⟩
variable (β : PolicyTemperature) (draw : Option Draw)
theorem atLimit :
    Bounded.run code fixtureReading graph params ret0 full (Habit.uniform _) β upper draw 27 =
      .ok ⟨27, 27, .chosen (SelectionDecision.key built k2 (idx 1)) {idx 1, idx 2}
        {SelectionDecision.key built k2 (idx 1)} none⟩ := by
  have hw : work code fixtureReading graph params ret0 full.menu.field.length = 27 := countWork
  rw [Bounded.sameWithin _ _ _ _ _ _ _ _ _ _ _ hw.le]
  have result : SelectionDecision.run full.menu full.keys (Habit.uniform _) β upper draw =
      SelectionDecision.decide built k2 accepted (Habit.uniform _) β upper draw := by
    change SelectionDecision.run built k2 (Habit.uniform _) β upper draw = _
    rw [SelectionDecision.run, dif_neg (by rw [count]; decide), dif_pos accepted]
  rw [hw, result, twinsWin]

theorem below :
    Bounded.run code fixtureReading graph params ret0 full (Habit.uniform _) β upper draw 26 =
      .error (.overBudget 27 26) := by
  have e : work code fixtureReading graph params ret0 full.menu.field.length = 27 := countWork
  rw [Bounded.refusesOver _ _ _ _ _ _ _ _ _ _ _ (by rw [e]; decide), e]

theorem padding : ¬ Sound { SelectionStepLists.Example.coding false with steps := fun _ => [] } :=
  fun h => h 0 .findOutBeforeBuilding rfl rfl
end Example
end
end DarkTower.WarMachine.SelectionBudget
