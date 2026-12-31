import DarkTower.WarMachine.LifecycleHoleChoice
import DarkTower.WarMachine.LifecycleHoleDispatch
import DarkTower.WarMachine.LifecyclePlanBoundary

namespace DarkTower.WarMachine.LifecycleHoleEnaction
open DarkTower.AIF.PolicyPrecision (PolicyTemperature)
open LifecycleHoleCandidates LifecycleHoleCandidates.Examples Index
open LifecycleHoleChoice
open LifecycleHoleAttemptModel (Claim)
open LifecycleHoleDispatch LifecycleWriteBack LifecycleHoleContext
open LifecycleHoleRows (Row)
open LifecycleHoleRows.Apparatus (a9)
open LifecycleTurn (HoleObservation ObservationValue)
open LifecyclePlanBoundary (Mission startOf credited creditedRows creditedMem creditFilled)
inductive Message where
  | verdict (id : String) (value : ObservationValue)
  | returned
structure Enaction where
  choice : U
  dispatch : Dispatch Index
  seen : Option HoleObservation
  before : Snapshot
  after : Snapshot
  up : Message
def EnactionOK (p : Pinned Index) (a b : Claim) (E : Handed Index) (β : PolicyTemperature)
    (e : Enaction) : Prop :=
  picks a b E β e.choice ∧ e.dispatch.selected = unit e.choice ∧
  DispatchOK e.before.1 p E e.dispatch ∧ ReceiptOK e.dispatch e.seen ∧
  e.after.2 = e.before.2 ∧
  match e.seen with
  | none => e.dispatch.unit = ∅ ∧ e.after = e.before ∧ e.up = .returned
  | some o => ∃ r, Assigned e.before.1 p e.dispatch r ∧
      (forecast a b e.choice).hole = some r.hole.id ∧ o.holeId = r.hole.id ∧
      e.up = .verdict r.hole.id o.value ∧
      (if o.value = .passingWitness then FillByDispatch e.before.1 p E e.dispatch e.seen r e.after.1
       else e.after = e.before)
variable {p : Pinned Index} {a b : Claim} {E : Handed Index} {β : PolicyTemperature}
  {e : Enaction} {o : HoleObservation}
theorem identity (h : EnactionOK p a b E β e) (seen : e.seen = some o) :
    ∃ i r, unit e.choice = {i} ∧ e.dispatch.unit = {i} ∧ r.hole.id = p.owner i ∧
      (forecast a b e.choice).hole = some r.hole.id ∧ o.holeId = r.hole.id ∧
      e.up = .verdict r.hole.id o.value ∧ (o.value = .passingWitness → FillWrite e.before r e.after) := by
  have result := h.2.2.2.2.2
  rw [seen] at result
  obtain ⟨r, assigned, forecasted, id, up, effect⟩ := result
  obtain ⟨i, _, _, eq, target, _⟩ := assigned
  refine ⟨i, r, h.2.1.symm.trans (h.2.2.1.1.symm.trans eq), eq, target.2.1, forecasted, id, up, ?_⟩
  intro pass
  rw [if_pos pass] at effect
  exact ⟨effect.2.2.1, h.2.2.2.2.1⟩
variable {V B : Type} [Fintype V] [DecidableEq V]
noncomputable def start (m : Mission V B) (s : Snapshot) :=
  startOf (fun _ : Unit => {m with rows := s.1}) ()
theorem moves (m : Mission V B) {x y : Snapshot} {r : Row} (w : FillWrite x r y) (t : Row)
    (ready : credited {m with rows := y.1} (fill r))
    (old : ∀ u ∈ x.1, Filled u → credited {m with rows := x.1} u ∧ credited {m with rows := y.1} u) :
    start m y = start m x ∪ m.wantOf r.hole.id ∧ ¬ WaitingOn y.1 t r.hole.id := by
  have effect := w.1.moves m.stated m.wantOf t
  refine ⟨?_, effect.2⟩
  obtain ⟨scope, ⟨q, typed⟩, _, pre, post, before, after, _⟩ := w.1
  ext v
  simp only [start,startOf,Finset.mem_union,held,creditedMem]
  have done : Filled (fill r) := by simp [Filled, fill, typed, scope]
  have fresh : ¬ Filled r := by simp [Filled,typed]
  constructor
  · rintro (a|⟨u,⟨hu,_⟩,f,hv⟩)
    · exact .inl (.inl a)
    · simp only [after,List.mem_append,List.mem_cons] at hu
      rcases hu with hu|rfl|hu
      · have mem : u ∈ x.1 := by simp [before,hu]
        exact .inl (.inr ⟨u,⟨mem,(old u mem f).1⟩,f,hv⟩)
      · exact .inr (by simpa [fill,typed] using hv)
      · have mem : u ∈ x.1 := by simp [before,hu]
        exact .inl (.inr ⟨u,⟨mem,(old u mem f).1⟩,f,hv⟩)
  · rintro ((a|⟨u,⟨hu,_⟩,f,hv⟩)|hv)
    · exact .inl a
    · have stay : u ∈ y.1 := by
        simp only [before,List.mem_append,List.mem_cons] at hu
        simp only [after,List.mem_append,List.mem_cons]
        exact hu.imp id (fun h => .inr (h.resolve_left fun e => fresh (e ▸ f)))
      exact .inr ⟨u,⟨stay,(old u hu f).2⟩,f,hv⟩
    · exact .inr ⟨fill r,⟨by simp [after],ready⟩,done,by simpa [fill,typed] using hv⟩
theorem unchanged (h : EnactionOK p a b E β e)
    (bad : ∀ o, e.seen = some o → o.value ≠ .passingWitness) :
    e.after = e.before := by
  have result := h.2.2.2.2.2
  cases seen : e.seen with
  | none => rw [seen] at result; exact result.2.1
  | some o =>
    rw [seen] at result
    obtain ⟨_, _, _, _, _, effect⟩ := result
    rw [if_neg (bad o seen)] at effect
    exact effect
theorem no_start (m : Mission V B) (h : EnactionOK p a b E β e)
    (bad : ∀ o, e.seen = some o → o.value ≠ .passingWitness) :
    start m e.after = start m e.before := congrArg (start m) (unchanged h bad)
theorem phases (h : EnactionOK p a b E β e) :
    e.after.2 = e.before.2 ∧ LifecycleExitOrder.firstOpen e.after.2 = LifecycleExitOrder.firstOpen e.before.2 :=
  by
    by_cases pass : ∃ o, e.seen = some o ∧ o.value = .passingWitness
    · obtain ⟨o, seen, value⟩ := pass
      obtain ⟨_, _, _, _, _, _, _, _, write⟩ := identity h seen
      exact (write value).unchanged
    · have eq := unchanged h (fun o seen value => pass ⟨o, seen, value⟩)
      simp [eq]
namespace Examples
open LifecycleHoleDispatch.Examples (nineDispatch returning passing)
open LifecycleHoleContextTable (a4 a7)
noncomputable section
def ok (k : String) (E : Handed Index) := EnactionOK (pin k) high low E ⟨1, one_pos⟩
def obs : HoleObservation :=
  { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with
    holeId := "A9", author := "claude-67", judge := "plan" }
def nineStep (k : String) (o : HoleObservation) (after : List Row) : Enaction :=
  ⟨some false, nineDispatch "plan" "plan", some o, (post k, []), (after, []), .verdict "A9" o.value⟩
def filled (k : String) := (post k).dropLast ++ [fill (a9 k)]
theorem selected : picks high low (habit {{nine}}) ⟨1, one_pos⟩ (some false) := by
  apply pick
  rintro (_|(_|_)) <;> simp [W, habit, unit] <;> positivity
theorem accepted (k : String) : ok k (habit {{nine}}) (nineStep k obs (filled k)) := by
  have f := passing k
  exact ⟨selected, rfl, f.1, f.2.2.2.1, rfl, a9 k, f.2.1, rfl, rfl, rfl, f⟩
theorem mismatch (k : String) :
    ok k (habit {{nine}}) (nineStep k {obs with value := .recordedMismatch} (post k)) := by
  have f := passing k
  refine ⟨selected, rfl, f.1, ?_, rfl, a9 k, f.2.1, rfl, rfl, rfl, ?_⟩
  · simp [ReceiptOK, nineStep, obs, nineDispatch, LifecycleTurn.Examples.obs, LifecycleTurn.JudgeIndependent]
  · simp [nineStep]
def back (k : String) : Enaction := ⟨none, returning, none, (post k, []), (post k, []), .returned⟩
theorem returned (k : String) : ok k (habit {∅}) (back k) := by
  refine ⟨pick _ _ _ _ _ ?_, rfl, ⟨rfl, return_candidate, .inl ⟨rfl, rfl, rfl, rfl⟩⟩,
    by simp [ReceiptOK, back], rfl, rfl, rfl, rfl⟩
  rintro (_|(_|_)) <;> simp [W, habit, unit, back] <;> positivity
theorem effects (k : String) :
    ¬ WaitingOn (filled k) (a7 k) "A9" ∧ a4 k ∈ filled k := by
  have w := (passing k).2.2.1
  exact ⟨(w.moves Example.statedFacts Example.wants (a7 k)).2, by simp [filled, post, LifecycleHoleContextTable.table]⟩
theorem second_change (k : String) (rs : List Row) (t : Row) (old : t ∈ post k)
    (other : t.hole.id ≠ "A9") (lost : t ∉ rs) :
    ¬ ok k (habit {{nine}}) (nineStep k obs rs) := by
  intro h
  obtain ⟨_, r, _, _, _, _, id, _, write⟩ := identity h rfl
  obtain ⟨_, _, _, pre, tail, before, after, _⟩ := (write rfl).1
  have present : t ∈ pre ++ r :: tail := before ▸ old
  rw [List.mem_append, List.mem_cons] at present
  apply lost
  rw [show rs = pre ++ fill r :: tail from after, List.mem_append, List.mem_cons]
  rcases present with h | h | h
  · exact .inl h
  · exact (other (h ▸ id.symm)).elim
  · exact .inr (.inr h)
theorem wrong_hole (k : String) :
    ¬ ok k (habit {{nine}}) (nineStep k {obs with holeId := "A4"} (filled k)) := by
  intro h
  obtain ⟨_, _, _, _, _, name, id, _⟩ := identity h rfl
  exact (by decide : "A4" ≠ "A9") (id.trans (Option.some.inj name.symm))
theorem wrong_author (k : String) :
    ¬ ok k (habit {{nine}}) (nineStep k {obs with author := "other"} (filled k)) :=
  fun h => (by decide : "claude-67" ≠ "other") (Option.some.inj (h.2.2.2.1 _ rfl).2.1)
theorem mismatch_fill_refused (k : String) :
    ¬ ok k (habit {{nine}}) (nineStep k {obs with value := .recordedMismatch} (filled k)) := by
  intro h
  have eq := unchanged h (by simp [nineStep])
  simp [nineStep, filled, post, LifecycleHoleContextTable.table, fill, a9] at eq
theorem return_changed (k : String) (rs : List Row) (bad : rs ≠ post k) :
    ¬ ok k (habit {∅}) {back k with after := (rs, [])} :=
  fun h => bad (congrArg Prod.fst (unchanged h (by simp [back])))

end
end Examples
end DarkTower.WarMachine.LifecycleHoleEnaction
