import DarkTower.WarMachine.SelectionMissionNeeds
import DarkTower.AIF.CascadeBuildSituatedState

namespace DarkTower.WarMachine.LifecyclePlanBoundary
open DarkTower.AIF DarkTower.AIF.CascadeBuild LifecycleHole LifecycleHoleRows LifecycleHoleContext
open scoped Classical
noncomputable section

structure Mission (V B : Type) where
  entry : SelectionMissionNeeds.MissionRow B
  rows : List Row
  stated : Context V
  wantOf : HoleId → Finset V

inductive Report
  | delivered
  | «partial» (missing : Finset HoleId)
  deriving DecidableEq

section
variable {V B : Type} (m : Mission V B)

def supports (p : Row → Prop) (r : Row) :=
  ∀ i ∈ r.needs.getD [], ∃ t ∈ m.rows, t.hole.id = i ∧
    (p t ∨ (m.wantOf i).Nonempty ∧ ∀ v ∈ m.wantOf i,
      v ∈ m.stated.holds ∨ ∃ u ∈ m.rows, p u ∧ v ∈ m.wantOf u.hole.id)

/-- The least set closed under crediting a fill. A cycle cannot be its own
evidence. The other way to settle a need is to have its whole nonempty
goal already held, from stated facts or earlier credits. -/
def credited (r : Row) :=
  ∀ p : Row → Prop, (∀ t, Filled t → supports m p t → p t) → p r

theorem creditRule (r : Row) (f : Filled r) (h : supports m (credited m) r) :
    credited m r := by
  intro p step
  apply step r f
  intro i hi
  obtain ⟨t,ht,id,d⟩ := h i hi
  refine ⟨t,ht,id,?_⟩
  rcases d with d|⟨ne,all⟩
  · exact .inl (d p step)
  · refine .inr ⟨ne,fun v hv => ?_⟩
    rcases all v hv with a|⟨u,hu,c,w⟩
    · exact .inl a
    · exact .inr ⟨u,hu,c p step,w⟩

theorem creditFilled (r : Row) (h : credited m r) : Filled r :=
  h Filled (fun _ f _ => f)

@[simp] theorem freeCredit (r : Row) (h : r.needs.getD [] = []) :
    credited m r ↔ Filled r :=
  ⟨creditFilled m r,fun f => creditRule m r f (by simp [supports,h])⟩

def creditedRows := m.rows.filter fun r => decide (credited m r)

theorem creditedMem (r : Row) : r ∈ creditedRows m ↔ r ∈ m.rows ∧ credited m r := by
  simp [creditedRows]

theorem creditPerm (n : Mission V B) (perm : m.rows.Perm n.rows)
    (same : m.wantOf = n.wantOf) (held : m.stated.holds = n.stated.holds)
    (r : Row) : credited m r ↔ credited n r := by
  unfold credited supports
  simp only [perm.mem_iff,same,held]

variable [Fintype V] [DecidableEq V]

theorem freeFacts (h : ∀ r ∈ m.rows, r.needs.getD [] = []) :
    (contextOf m.stated m.wantOf (creditedRows m)).holds =
      (contextOf m.stated m.wantOf m.rows).holds := by
  ext v
  rw [held,held]
  simp only [creditedMem]
  exact or_congr Iff.rfl ⟨fun ⟨t,⟨ht,_⟩,f,w⟩ => ⟨t,ht,f,w⟩,
    fun ⟨t,ht,f,w⟩ => ⟨t,⟨ht,(freeCredit m t (h t ht)).mpr f⟩,f,w⟩⟩
end

section
variable {M V B I J X : Type} [Fintype V] [DecidableEq V] (roster : M → Mission V B) (chosen : M)

def startOf : Finset V :=
  let m := roster chosen
  (contextOf m.stated m.wantOf (creditedRows m)).holds

def missing (finish : Finset V) : Finset HoleId :=
  let m := roster chosen
  (m.rows.filter fun r => r.scope = .inScope ∧ ¬ m.wantOf r.hole.id ⊆ finish).map Row.hole |>.map Hole.id |>.toFinset

def report (finish : Finset V) : Report :=
  if missing roster chosen finish = ∅ then .delivered else .«partial» (missing roster chosen finish)

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype X]

def StartsFrom (initial : Belief (SituatedBuildState V I J X)) : Prop :=
  ∀ s, 0 < initial.p s → s.start = startOf roster chosen

/-- Forecast reports from the last plan state's finish. The status sent up
uses the start of the first state estimated by Stopped.estimate instead. -/
def ForecastsReport (last : Belief (SituatedBuildState V I J X)) (forecast : Report → ℝ) : Prop :=
  ∀ o, forecast o = ∑ s, if report roster chosen s.finish = o then last.p s else 0

theorem wrongStart {other : M} (different : startOf roster chosen ≠ startOf roster other)
    {initial : Belief (SituatedBuildState V I J X)} (h : StartsFrom roster other initial) :
    ¬ StartsFrom roster chosen initial := by
  intro bad
  have someMass : ∃ s, 0 < initial.p s := by
    by_contra! none
    have le := Finset.sum_nonpos (s := Finset.univ) (fun s _ => none s)
    rw [initial.sum_one] at le
    exact one_pos.not_ge le
  obtain ⟨s, hs⟩ := someMass
  exact different ((bad s hs).symm.trans (h s hs))

omit [Fintype V] in
theorem delivered {finish : Finset V} (all : ∀ r ∈ (roster chosen).rows, r.scope = .inScope →
    (roster chosen).wantOf r.hole.id ⊆ finish) {b : B} (link : (roster chosen).entry.link = some b)
    (stated : B → Prop) (pre post : List (SelectionMissionNeeds.MissionRow B)) :
    report roster chosen finish = .delivered ∧
    SelectionMissionNeeds.Available stated (pre ++ SelectionMissionNeeds.deliver (roster chosen).entry :: post) b := by
  refine ⟨?_, (SelectionMissionNeeds.delivered (stated := stated) (rs := post) pre link).1⟩
  have empty : missing roster chosen finish = ∅ := by
    ext i
    simp [missing]
    grind
  simp [report, empty]

def update [DecidableEq M] (t : Row) (tail : List Row) :=
  Function.update roster chosen { roster chosen with rows := fill t :: tail }

theorem nextStart [DecidableEq M] (t : Row) (tail : List Row)
    (_head : (roster chosen).rows = t :: tail) (scope : t.scope = .inScope)
    (typed : ∃ s, t.hole.typing = .typed s) (v : V) (want : v ∈ (roster chosen).wantOf t.hole.id)
    (ready : supports ((update roster chosen t tail) chosen)
      (credited ((update roster chosen t tail) chosen)) (fill t))
    (absent : v ∉ startOf roster chosen) :
    startOf (update roster chosen t tail) chosen ≠ startOf roster chosen ∧
    ∀ other, other ≠ chosen → startOf (update roster chosen t tail) other = startOf roster other := by
  have added : v ∈ startOf (update roster chosen t tail) chosen := by
    obtain ⟨s, hs⟩ := typed
    have done : Filled (fill t) := by simp [Filled, fill, hs, scope]
    refine held.mpr (.inr ⟨fill t, (creditedMem _ _).mpr ⟨?_,creditRule _ _ done ready⟩,done,?_⟩)
    · simp [update]
    · simpa [update,fill,hs] using want
  exact ⟨fun eq => absent (eq ▸ added), fun other h => by simp [startOf, update, h]⟩
end

namespace Example

abbrev V := Fin 5
abbrev S := SituatedBuildState V Unit Empty Unit

/-- Two synthetic readings share local IDs, with a different want for A1. -/
def row (m : String) (i : HoleId) (typing : HoleTyping) : Row :=
  ⟨⟨i, ⟨⟨⟨m, m⟩, m, m⟩, ⟨0, 1⟩⟩, .agent "example", typing⟩, .inScope, none, none⟩

def roster (m : Bool) : Mission V Bool :=
  let id := if m then "right" else "left"
  ⟨⟨id, some m, [], false, true⟩, [row id "A1" (.typed id), row id "A2" (.filled id)],
    ⟨{if m then 1 else 0}, fun _ _ => id⟩,
    fun i => if i = "A1" then {if m then 4 else 3} else {2}⟩

theorem starts : startOf roster false = {0, 2} ∧ startOf roster true = {1, 2} := by
  constructor <;> ext v <;> fin_cases v <;> simp [startOf, held, creditedRows, roster, row, Filled]

theorem reports : report roster false {0, 2, 3} = .delivered ∧
    report roster true {0, 2, 3} = .«partial» {"A1"} := by
  simp [report, missing, roster, row]

local instance : DecidableEq S := Classical.decEq _

def state (finish : Finset V) : S := ({0, 2}, finish, start, fun _ => true, ())

def initial : Belief S where
  p s := if s = state {0, 2} then 1 else 0
  nonneg _ := by split_ifs <;> norm_num
  sum_one := by simp

theorem down : StartsFrom roster false initial ∧ ¬ StartsFrom roster true initial := by
  have h : StartsFrom roster false initial := by
    intro s hs
    have eq : s = state {0, 2} := by by_contra hn; simp [initial, hn] at hs
    rw [eq, starts.1]
    rfl
  exact ⟨h, wrongStart roster true (by rw [starts.2, starts.1]; decide) h⟩

def last : Belief S where
  p s := (if s = state {0, 2, 3} then 1/2 else 0) + (if s = state {0, 2} then 1/2 else 0)
  nonneg _ := by split_ifs <;> norm_num
  sum_one := by rw [Finset.sum_add_distrib]; norm_num

def up (o : Report) : ℝ :=
  (if o = .delivered then 1/2 else 0) + (if o = .«partial» {"A1"} then 1/2 else 0)

theorem forecasts : ForecastsReport roster false last up := by
  intro o
  have one (x : S) : (∑ s : S, if report roster false s.finish = o then
      (if s = x then (1:ℝ)/2 else 0) else 0) = if report roster false x.finish = o then 1/2 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro s _ h; simp [h]
    · simp
  simp only [last, ite_add_zero, Finset.sum_add_distrib, one]
  simp [state, SituatedBuildState.finish, report, missing, roster, row, up, eq_comm (a := o)]

theorem changed :
    let next := update roster false (row "left" "A1" (.typed "left")) [row "left" "A2" (.filled "left")]
    startOf next false = {0, 2, 3} ∧ startOf next true = {1, 2} := by
  constructor <;> ext v <;> fin_cases v <;> simp [startOf, held, creditedRows, update, roster, row, fill, Filled]

end Example
end
end DarkTower.WarMachine.LifecyclePlanBoundary
