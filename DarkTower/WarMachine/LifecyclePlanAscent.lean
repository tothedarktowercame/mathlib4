import DarkTower.WarMachine.LifecyclePlanBoundary
import DarkTower.WarMachine.ThreeLevelSituatedHandoff

namespace DarkTower.WarMachine.LifecyclePlanAscent
open DarkTower.AIF DarkTower.AIF.CascadeBuild LifecyclePlanBoundary LifecycleHoleContext
open scoped Classical
noncomputable section

section
variable {M V B I J X O U Ω : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype X] [DecidableEq (SituatedBuildState V I J X)]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}
  {x : Trial (SituatedBuildState V I J X) O U T}
  {K : SituatedBuildState V I J X → Ω → ℝ} {hk : ∀ s w, 0 ≤ K s w} {ξ : ℕ → Ω → ℝ}
  {test : (SituatedBuildState V I J X → ℝ) → Prop}

/-- The posterior on the initial state, evaluated at the stop. -/
def Ascends (h : x.Stopped K hk ξ test) (est : SituatedBuildState V I J X → ℝ) : Prop :=
  est = h.estimate

variable (roster : M → Mission V B) (chosen : M)

def StatusFromStart (est : SituatedBuildState V I J X → ℝ) (up : Report → ℝ) : Prop :=
  ∀ o, up o = ∑ s, if report roster chosen s.start = o then est s else 0

omit [DecidableEq (SituatedBuildState V I J X)] in
theorem status {initial : Belief (SituatedBuildState V I J X)} (starts : StartsFrom roster chosen initial)
    {est : SituatedBuildState V I J X → ℝ} (support : ∀ s, initial.p s = 0 → est s = 0)
    (mass : ∑ s, est s = 1) {up : Report → ℝ} (read : StatusFromStart roster chosen est up) (o : Report) :
    up o = if report roster chosen (startOf roster chosen) = o then 1 else 0 := by
  rw [read, ← mass]
  have same (s : SituatedBuildState V I J X) :
      (if report roster chosen s.start = o then est s else 0) =
      if report roster chosen (startOf roster chosen) = o then est s else 0 := by
    rcases (initial.nonneg s).eq_or_lt with h | h
    · simp [support s h.symm]
    · rw [starts s h]
  simp_rw [same]
  split_ifs <;> simp

theorem certain (h : x.Stopped K hk ξ test) {initial : Belief (SituatedBuildState V I J X)}
    (prior : initial.p = x.gen.model.q₀) (starts : StartsFrom roster chosen initial)
    {est : SituatedBuildState V I J X → ℝ} (asc : Ascends h est) (mass : ∑ s, est s = 1)
    {up : Report → ℝ} (read : StatusFromStart roster chosen est up) (o : Report) :
    up o = if report roster chosen (startOf roster chosen) = o then 1 else 0 := by
  apply status roster chosen starts _ mass read
  intro s zero
  rw [prior] at zero
  rw [show est = h.estimate from asc]
  unfold Trial.Stopped.estimate Trial.softStateEstimateUpTo
  apply Finset.sum_eq_zero
  intro π _
  unfold Trial.softSmoothedMassUpTo
  split_ifs
  · simp
  · simp [Smoothing.smoothed, Smoothing.fwd, zero]

end

namespace Handoff
open ThreeLevelSituatedHandoff SituatedBuildRunExists

local instance : DecidableEq PlanState := Classical.decEq _

theorem actual (b : Bool) :
    Ascends (build b).halt ((zeroRun b).passedState 0) ∧
    ∑ s, (zeroRun b).passedState 0 s = 1 := by
  refine ⟨received b, ?_⟩
  rw [received]
  have e (s : PlanState) : (build b).halt.estimate s = point (state b) s :=
    estimate (p b) _ (fun s w => softEndKernel_pos (by norm_num) s w) _ (fun _ _ => one_pos)
      SituatedFixtureSettlesUpper.policy SituatedFixtureSettlesUpper.policy_habit_pos (state b) (first b) s
  simp [e, point]

def book : Unit → Mission Bool Bool := fun _ =>
  ⟨⟨"example", some true, [], false, true⟩, [Example.row "example" "A1" (.typed "want")],
    ⟨∅, fun _ _ => "example"⟩, fun _ => {true}⟩

def written := update book () (Example.row "example" "A1" (.typed "want")) []

theorem startChanges : startOf written () ≠ startOf book () :=
  (nextStart book () (Example.row "example" "A1" (.typed "want")) [] rfl rfl ⟨_, rfl⟩ true
    (by simp [book]) (by simp [supports,fill,Example.row]) (by simp [startOf, held, creditedRows, book, Example.row, Filled])).1

def initial (b : Bool) : Belief PlanState :=
  ⟨(p b).gen.model.q₀, (p b).gen.model.q₀_nonneg, (p b).gen.model.q₀_sum⟩

theorem read (b : Bool) (rs : Unit → Mission Bool Bool) (hs : (state b).start = startOf rs ())
    (up : Report → ℝ) (hu : StatusFromStart rs () ((zeroRun b).passedState 0) up) (o : Report) :
    up o = if report rs () (startOf rs ()) = o then 1 else 0 := by
  have starts : StartsFrom rs () (initial b) := by
    intro s pos
    change 0 < (p b).gen.model.q₀ s at pos
    rw [first] at pos
    by_cases eq : s = state b
    · exact eq ▸ hs
    · simp [point, eq] at pos
  exact certain rs () (build b).halt (initial := initial b) rfl starts (actual b).1 (actual b).2 hu o

theorem before (up : Report → ℝ) (hu : StatusFromStart book () ((zeroRun false).passedState 0) up) :
    up .delivered = 0 := by
  rw [read false book (by ext v; cases v <;> simp [state, SituatedBuildState.start, startOf, held, creditedRows,
    book, Example.row, LifecycleHoleContext.Filled]) up hu]
  simp [report, missing, book, Example.row, startOf, held, creditedRows, LifecycleHoleContext.Filled]

/-- The next reading supplies the report field used by OperatorReturn.Resolved. -/
theorem after (up : Report → ℝ) (hu : StatusFromStart written () ((zeroRun true).passedState 0) up) :
    up .delivered = 1 := by
  rw [read true written (by ext v; cases v <;> simp [state, SituatedBuildState.start, startOf, held, creditedRows,
    written, update, book, Example.row, LifecycleHoleContext.fill, LifecycleHoleContext.Filled]) up hu]
  simp [report, missing, written, update, book, Example.row, startOf, held, creditedRows, LifecycleHoleContext.fill,
    LifecycleHoleContext.Filled]



/-- The forecast can reach the wanted fact with no change to the rows. -/
def predicted : PlanState := (∅, {true}, (state false).build)
def last : Belief PlanState :=
  ⟨point predicted, nn predicted, by simp [point]⟩

def forecast (o : Report) : ℝ := if o = .delivered then 1 else 0

theorem forecasts : ForecastsReport book () last forecast := by
  intro o
  rw [Finset.sum_eq_single predicted]
  · simp [last, point, predicted, SituatedBuildState.finish, report, missing, book, Example.row,
      forecast, eq_comm (a := o)]
  · intro s _ h; simp [last, point, h]
  · simp

def message (rs : Unit → Mission Bool Bool) (b : Bool) (o : Report) : ℝ :=
  ∑ s, if report rs () s.start = o then (zeroRun b).passedState 0 s else 0

theorem disagreement :
    ForecastsReport book () last forecast ∧
    StatusFromStart book () ((zeroRun false).passedState 0) (message book false) ∧
    0 < forecast .delivered ∧ message book false .delivered = 0 :=
  ⟨forecasts, fun _ => rfl, by simp [forecast], before _ (fun _ => rfl)⟩

theorem next :
    StatusFromStart written () ((zeroRun true).passedState 0) (message written true) ∧
    message written true .delivered = 1 :=
  ⟨fun _ => rfl, after _ (fun _ => rfl)⟩

end Handoff
end
end DarkTower.WarMachine.LifecyclePlanAscent
