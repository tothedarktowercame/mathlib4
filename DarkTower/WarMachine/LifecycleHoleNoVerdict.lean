import DarkTower.WarMachine.LifecycleHoleEnaction
import DarkTower.WarMachine.LifecycleHoleStartRisk

namespace DarkTower.WarMachine.LifecycleHoleNoVerdict
open DarkTower.AIF
open LifecycleHoleEnaction LifecycleHoleChoice LifecycleHoleCandidates LifecycleHoleCandidates.Examples
open LifecycleHoleDispatch LifecycleHoleContext LifecycleWriteBack LifecycleHoleRows
open LifecycleHoleAttemptModel (Claim)
open LifecycleTurn (CostBucket HoleObservation)
open LifecyclePlanBoundary (Mission)
open PolicyPrecision (PolicyTemperature)
noncomputable section

inductive Up
  | noVerdict (hole : String) (cost : CostBucket)

structure Record where
  choice : U
  dispatch : Dispatch Index
  seen : Option HoleObservation
  before : Snapshot
  after : Snapshot
  up : Up

/-- Compare the same dispatch, receipt and snapshots under any legacy message. -/
def legacy (e : Record) (msg : Message) : Enaction :=
  ⟨e.choice, e.dispatch, e.seen, e.before, e.after, msg⟩

def NoVerdictOK (p : Pinned Index) (a b : Claim) (E : Handed Index) (β : PolicyTemperature)
    (e : Record) (k : CostBucket) : Prop :=
  picks a b E β e.choice ∧ e.dispatch.selected = unit e.choice ∧
  DispatchOK e.before.1 p E e.dispatch ∧ e.dispatch.unit ≠ ∅ ∧ e.seen = none ∧
  e.after = e.before ∧ ∃ r, Assigned e.before.1 p e.dispatch r ∧
    (forecast a b e.choice).hole = some r.hole.id ∧ e.up = .noVerdict r.hole.id k

variable {p : Pinned Index} {a b : Claim} {E : Handed Index} {β : PolicyTemperature}
  {e : Record} {k : CostBucket}

theorem exclusive (ok : NoVerdictOK p a b E β e k) (msg : Message) :
    ¬ EnactionOK p a b E β (legacy e msg) := by
  intro valid
  have result := valid.2.2.2.2.2
  rw [show (legacy e msg).seen = none from ok.2.2.2.2.1] at result
  exact ok.2.2.2.1 result.1

theorem unchanged {V B : Type} [Fintype V] [DecidableEq V] (m : Mission V B)
    (ok : NoVerdictOK p a b E β e k) :
    e.after = e.before ∧ start m e.after = start m e.before ∧
    LifecycleExitOrder.firstOpen e.after.2 = LifecycleExitOrder.firstOpen e.before.2 := by
  have eq := ok.2.2.2.2.2.1
  exact ⟨eq, congrArg (start m) eq, by rw [eq]⟩

theorem rowBeliefs (ok : NoVerdictOK p a b E β e k) :
    e.after.1.map Row.belief = e.before.1.map Row.belief := by
  rw [ok.2.2.2.2.2.1]

theorem persists (ok : NoVerdictOK p a b E β e k) {r : Row}
    (assigned : Assigned e.before.1 p e.dispatch r) :
    r ∈ e.after.1 ∧ ¬ Filled r ∧
    ∀ t, WaitingOn e.before.1 t r.hole.id → WaitingOn e.after.1 t r.hole.id := by
  obtain ⟨_, _, _, _, target, _⟩ := assigned
  obtain ⟨q, typed⟩ := target.2.2.2.2.2.1
  rw [ok.2.2.2.2.2.1]
  exact ⟨target.1, by simp [Filled, typed], fun _ h => h⟩

open LifecycleHoleStartRisk (counts source)
open LifecycleHoleStartCounts (floored floorTotal startColumn)
open LifecycleHoleNovelty (A B)
local instance : Nonempty O := ⟨(none, .low)⟩

def learned (a b : Claim) (u : U) (k : CostBucket) : Concentrations U O U 1 :=
  { counts a b with
    a := DirichletLearning.step (counts a b).a
      (fun o => if o = (none, k) then 1 else 0, fun s => if s = u then 1 else 0)
      (fun _ => ite_nonneg zero_le_one le_rfl) (fun _ => ite_nonneg zero_le_one le_rfl) }

theorem increment (a b : Claim) (u : U) (k : CostBucket) (s : U) (o : O) :
    (learned a b u k).a.conc o s = (counts a b).a.conc o s +
      (if o = (none, k) ∧ s = u then 1 else 0) := by
  simp [learned, DirichletLearning.step, ite_and]
  split_ifs <;> rfl

theorem updated (a b : Claim) (u : U) (attempt : u ≠ none) (k : CostBucket) :
    (learned a b u k).a.conc (none, k) u = 9/8 ∧
    (∑ o, (learned a b u k).a.conc o u) = 25/2 ∧
    (learned a b u k).model.A u (none, k) = 9/100 := by
  have count : (learned a b u k).a.conc (none, k) u = 9/8 := by
    rw [increment]
    rcases u with _|(_|_) <;> simp [counts, source, floored, startColumn,
      LifecycleHoleAttemptCost.attemptWith] at attempt ⊢ <;> norm_num
  have total : (∑ o, (learned a b u k).a.conc o u) = 25/2 := by
    simp [increment, Finset.sum_add_distrib, counts, floorTotal]
    norm_num
  exact ⟨count, total, by rw [Concentrations.model_A, count, total]; norm_num⟩

theorem attributed (ok : NoVerdictOK p a b E β e k) :
    (learned a b e.choice k).model.A e.choice (none, k) = 9/100 := by
  have attempt : e.choice ≠ none := by
    intro back
    apply ok.2.2.2.1
    rw [ok.2.2.1.1, ok.2.1, back]
    rfl
  exact (updated a b e.choice attempt k).2.2

/-- The lifecycle slice has no positive likelihood for this attempt receipt. -/
theorem zeroLikelihood (i : LifecycleTurn.Instrument) (ac rc : CostBucket → ℚ)
    (truth : LifecycleTurn.ClaimTruth) (k : CostBucket) :
    LifecycleTurn.adapterLikelihood i ac rc truth .probed none k = 0 := rfl

theorem noAttemptOutcome (c : LifecycleTurn.LifecycleClickFacts) (id : String) (k : CostBucket)
    (selected : c.selectedAction = .attemptFill id) (seen : c.received = .nothing k) :
    ¬ LifecycleTurn.OutcomeObligations c := by
  intro valid
  cases h : c.outcome <;> simp [LifecycleTurn.OutcomeObligations, h, LifecycleTurn.TypingObligations,
    LifecycleTurn.ObservedObligations, seen, selected] at valid

namespace Example
open LifecycleHoleDispatch.Examples (nineDispatch from_plan passing)
open LifecycleHoleRows.Apparatus (a9)
open LifecycleHoleContextTable (a7 after_waits)
open Index

def step (receipt : String) (cost : CostBucket) : Record :=
  let prior := (post receipt, LifecycleExitOrder.Examples.start false)
  ⟨B, nineDispatch "plan" "plan", none, prior, prior, .noVerdict "A9" cost⟩

theorem accepted (receipt : String) (cost : CostBucket) :
    NoVerdictOK (pin receipt) high low (habit {{nine}}) ⟨1, one_pos⟩ (step receipt cost) cost :=
  ⟨LifecycleHoleEnaction.Examples.selected, rfl, (from_plan receipt).1, by simp [step, nineDispatch],
    rfl, rfl, a9 receipt, (passing receipt).2.1, rfl, rfl⟩

theorem retained (receipt : String) (cost : CostBucket) :
    (step receipt cost).after = (step receipt cost).before ∧
    ¬ Filled (a9 receipt) ∧ WaitingOn (step receipt cost).after.1 (a7 receipt) "A9" := by
  have keep := persists (accepted receipt cost) (r := a9 receipt) (passing receipt).2.1
  exact ⟨rfl, keep.2.1, keep.2.2 (a7 receipt) (after_waits receipt).2.2.2⟩

theorem nineForecast (receipt : String) (cost : CostBucket) :
    (learned high low (step receipt cost).choice cost).model.A B (none, cost) = 9/100 :=
  attributed (accepted receipt cost)

theorem refused (receipt : String) (cost : CostBucket) (msg : Message) :
    ¬ EnactionOK (pin receipt) high low (habit {{nine}}) ⟨1, one_pos⟩ (legacy (step receipt cost) msg) :=
  exclusive (accepted receipt cost) msg

end Example
end
end DarkTower.WarMachine.LifecycleHoleNoVerdict
