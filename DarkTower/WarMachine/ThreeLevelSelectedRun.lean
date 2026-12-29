import DarkTower.WarMachine.SelectionMissionChoice
import DarkTower.WarMachine.ThreeLevelSituatedHandoff

namespace DarkTower.WarMachine.ThreeLevelSelectedRun
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open ThreeLevelSituatedRun ThreeLevelSituatedHandoff SituatedBuildRunExists
open SelectionMissionScore
set_option autoImplicit false
noncomputable section
local instance : DecidableEq PlanState := Classical.decEq _

abbrev Choice (β : PolicyTemperature) (l : Bool → Option Bool) (m : Bool) :=
  (SelectionMissionChoice.trial l).SelectsFrom (SelectionMissionChoice.bel l) (SelectionMissionChoice.free l) β 0 Nat.one_pos m

abbrev Path (b : Bool) := TaskRun level link (trial b) seed (fun _ => True)

def prior {b : Bool} (r : Path b) :=
  link.hand (r.predicted 0) (r.predicted_nonneg 0) (r.predicted_sum 0)
    (level.prior (r.lowerState 0))

def plan {b : Bool} (r : Path b) := r.run 0 (Nat.zero_le _)

/-- The choice action names the outcome of the separate handoff trial.
The tags accompany the actual prior, plan and reached action records. -/
structure SelectedRun (β : PolicyTemperature) (l : Bool → Option Bool) where
  mission : Bool
  choice : Choice β l mission
  priorId : Bool
  planId : Bool
  run : Path planId
  taskStop : run.halt.stop = 0
  handed : (prior run).first.p = point (state priorId)
  prior_eq : priorId = mission
  plan_eq : planId = priorId
  actionId : ∀ t, t ≤ (plan run).halt.stop → Bool
  action_eq : ∀ t h, actionId t h = planId

variable {β : PolicyTemperature} {l : Bool → Option Bool}

def SelectedRun.handoff (r : SelectedRun β l) := (r.priorId, prior r.run)
def SelectedRun.reached (r : SelectedRun β l) := (r.planId, plan r.run)
def SelectedRun.record (r : SelectedRun β l) (t : ℕ) (h : t ≤ (plan r.run).halt.stop) :=
  (r.actionId t h, (plan r.run).run t h)

theorem identity (r : SelectedRun β l) (t : ℕ) (h : t ≤ (plan r.run).halt.stop) :
    r.handoff.1 = r.mission ∧ r.reached.1 = r.mission ∧ (r.record t h).1 = r.mission :=
  ⟨r.prior_eq, r.plan_eq.trans r.prior_eq, (r.action_eq t h).trans (r.plan_eq.trans r.prior_eq)⟩

def bind (b : Bool) (h : Choice β l b) : SelectedRun β l where
  mission := b
  choice := h
  priorId := b
  planId := b
  run := zeroRun b
  taskStop := rfl
  handed := first b
  prior_eq := rfl
  plan_eq := rfl
  actionId := fun _ _ => b
  action_eq := fun _ _ => rfl

theorem start (r : SelectedRun β l) (o : Bool) :
    (∑ s, if s.start = (state o).start then r.handoff.2.first.p s else 0) = point r.mission o := by
  change (∑ s, if s.start = (state o).start then (prior r.run).first.p s else 0) = _
  rw [r.handed, r.prior_eq]
  have h := startMass r.mission o
  rw [first] at h
  exact h

theorem refused (r : SelectedRun β l) (h : r.mission = true) :
    r.handoff.2.first.p ≠ point (state false) := by
  intro bad
  have eq := r.handed
  rw [r.prior_eq, h] at eq
  exact by simpa [point, state] using congrFun (eq.symm.trans bad) (state true)

theorem noMismatch : ¬ ∃ r : SelectedRun β l, r.mission = true ∧
    r.handoff.2.first.p = point (state false) := by
  rintro ⟨r, h, bad⟩
  exact refused r h bad

theorem reachedPlan (b : Bool) (h : Choice β l b) :
    (bind b h).reached.2 = build b := rfl

theorem ascent (b : Bool) (h : Choice β l b) (o : Bool) :
    link.up ((bind b h).run.passedState 0) o = point b o := evidence b o

def steps (r : SelectedRun β l) : ℕ :=
  ∑ t : Fin (r.run.halt.stop + 1), level.totalSteps (r.run.run t.val (Nat.le_of_lt_succ t.isLt))

theorem count (b : Bool) (h : Choice β l b) : steps (bind b h) = 0 := by
  change ∑ _ : Fin 1, (build b).actionStepCount = 0
  rw [Fin.sum_univ_one]
  change ∑ _ : Fin 1, (action b).halt.stop = 0
  rw [Fin.sum_univ_one]
  rfl

variable (β : PolicyTemperature)

def chosen := bind true (SelectionMissionChoice.selected β)
theorem selected : (chosen β).mission = true := rfl
theorem chosenStart (o : Bool) :
    (∑ s, if s.start = (state o).start then (chosen β).handoff.2.first.p s else 0) =
      point true o := start (chosen β) o

theorem chosenEvidence :
    (link.up ((chosen β).run.passedState 0) false, link.up ((chosen β).run.passedState 0) true) =
      (0, 1) := by
  exact Prod.ext (ascent true (SelectionMissionChoice.selected β) false)
    (ascent true (SelectionMissionChoice.selected β) true)

theorem chosenSteps : steps (chosen β) = 0 := count true (SelectionMissionChoice.selected β)

theorem switched : Choice β swapped false := by
  intro u
  rw [SelectionMissionChoice.taskMass, SelectionMissionChoice.taskMass,
    SelectionMissionChoice.swapMass, SelectionMissionChoice.swapMass]
  cases u
  · exact le_rfl
  · exact (SelectionMissionChoice.ranking β 0).le

theorem unique (b : Bool) (h : Choice β links b) : b = true := by
  cases b
  · have bad := h true
    rw [SelectionMissionChoice.taskMass, SelectionMissionChoice.taskMass] at bad
    exact False.elim ((SelectionMissionChoice.ranking β 0).not_ge bad)
  · rfl

theorem uniqueSwapped (b : Bool) (h : Choice β swapped b) : b = false := by
  cases b
  · rfl
  · have bad := h false
    rw [SelectionMissionChoice.taskMass, SelectionMissionChoice.taskMass,
      SelectionMissionChoice.swapMass, SelectionMissionChoice.swapMass] at bad
    exact False.elim ((SelectionMissionChoice.ranking β 0).not_ge bad)

def changed := bind false (switched β)
theorem changedMission : (changed β).mission = false := rfl
theorem changedStart (o : Bool) :
    (∑ s, if s.start = (state o).start then (changed β).handoff.2.first.p s else 0) =
      point false o := start (changed β) o
theorem changedEvidence :
    (link.up ((changed β).run.passedState 0) false, link.up ((changed β).run.passedState 0) true) =
      (1, 0) := by
  exact Prod.ext (ascent false (switched β) false) (ascent false (switched β) true)

theorem changedSteps : steps (changed β) = 0 := count false (switched β)
end
end DarkTower.WarMachine.ThreeLevelSelectedRun
