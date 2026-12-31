import DarkTower.WarMachine.WholeClick

/-!
The starting fact belongs to the selected mission's fresh state. Facts held
there are local to that mission. No condition of distinct facts is needed.
-/
namespace DarkTower.WarMachine.WholeClick.StartingFact

open SelectionRunRecord (run selected)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i j : ClickInputOn V}

/-- Only a selected row without a saved entry can use the supplied fact. -/
theorem sameDecision (raw : i.raw = j.raw) (text : i.text = j.text)
    (saved : i.saved = j.saved) (view : i.view = j.view)
    (fact : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id = none → i.fact row.id = j.fact row.id) :
    decide i = decide j := by
  unfold decide
  dsimp only
  rw [← raw]
  cases chosen : selected (run i.raw) with
  | none => rfl
  | some t =>
    dsimp only
    rw [show lookup j t = lookup i t by rw [lookup, lookup, raw]]
    cases found : lookup i t with
    | none => rfl
    | some row =>
      dsimp only
      have start (x : LifecycleStart.StartInput) :
          LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) =
          LifecycleClick.resumeOn x (j.fact row.id) (j.saved row.id) := by
        rw [← saved]
        cases h : i.saved row.id with
        | none => rw [fact t row chosen found h]
        | some _ => rfl
      simp only [start, text, view]

theorem sameClick (saved : i.saved = j.saved) (decision : decide i = decide j) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply :=
  ⟨decision, fun _ => by simp only [store', click, decision, saved, and_self]⟩

theorem selectedFact (raw : i.raw = j.raw) (text : i.text = j.text)
    (saved : i.saved = j.saved) (view : i.view = j.view)
    (fact : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.fact row.id = j.fact row.id) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply :=
  sameClick saved (sameDecision raw text saved view fun t row h k _ => fact t row h k)

/-- Even a saved entry with the wrong id gives the same error for every fact. -/
theorem resumed (i : ClickInputOn V) (f : MissionId → V)
    (present : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id ≠ none) :
    let j := {i with fact := f}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply :=
  sameClick rfl (sameDecision rfl rfl rfl rfl fun t row h k absent => (present t row h k absent).elim)

/-- Give every mission the chosen mission's fact. -/
theorem shared (i : ClickInputOn V) {t row} (chosen : selected (run i.raw) = some t)
    (found : lookup i t = some row) :
    let j := {i with fact := fun _ => i.fact row.id}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  refine selectedFact (i := i) (j := {i with fact := fun _ => i.fact row.id}) rfl rfl rfl rfl ?_
  intro u r h k
  cases chosen.symm.trans h
  cases found.symm.trans k
  rfl

namespace Example

open WholeClick.Example (raw i₁ x result3 found3)
open SelectionMissionField.Example (a b pin)

def other := LifecycleClick.fresh (LifecycleStart.fromRow b (i₁.text "b") (by decide)) (1 : Fin 3)

def distinct : ClickInputOn (Fin 3) :=
  ⟨raw, i₁.text, fun id => if id = "b" then some other else none,
    fun _ => ⟨"", x.text.contentHash, []⟩, fun id => if id = "a" then 0 else if id = "b" then 1 else 2⟩

def common := {distinct with fact := fun _ => 0}

theorem freshDecision :
    decide distinct = .work (run raw) 1 a x (LifecycleClick.fresh x 0) (distinct.view "a")
      (.fitRow "initial") := by
  have choice := (LifecycleClick.two (distinct.view "a") (LifecycleClick.fresh x 0) (.fitRow "initial")
    (LifecycleClick.freshOpen x 0) ((LifecycleClick.freshMenu _ _ _).trans (Finset.pair_comm _ _)) rfl rfl).1
  have found : lookup distinct 1 = some a := found3 (fun _ => none)
  unfold decide
  dsimp only
  simp only [show distinct.raw = raw from rfl, result3.1.1, found]
  dsimp only [distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  rw [← choice]
  rfl

/-- The selected mission starts fresh. The other mission has a saved entry. -/
theorem runExample (reply : ReplyOn (Fin 3)) :
    click distinct reply = click common reply ∧ store' distinct reply = store' common reply ∧
    store' common reply "b" = distinct.saved "b" ∧ distinct.saved "b" = some other := by
  have eq : click distinct reply = click common reply ∧ store' distinct reply = store' common reply :=
    (shared distinct result3.1.1 (show lookup distinct 1 = some a from found3 (fun _ => none))).2 reply
  refine ⟨eq.1, eq.2, ?_, rfl⟩
  rw [← eq.2]
  apply others_untouched
  intro act
  rw [click, freshDecision]
  intro h
  exact (by decide : "a" ≠ "b") (Case.work.inj h).1

end Example
end
end DarkTower.WarMachine.WholeClick.StartingFact
