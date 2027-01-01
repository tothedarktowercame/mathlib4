import DarkTower.WarMachine.Proof2.EnactmentHabit
import DarkTower.WarMachine.WholeClick

/-!
A briefing answer reviews a click's work. It is not
`LifecycleClick.EntryOn.operatorAnswer`, which answers a returned mission.
`EnactmentHabit.Record.operatorAnswer` already holds the verdict for a
click and candidate. Keep the operator's words alongside that verdict.
The last answer replaces both fields. The old answer has no second slot.
Layer 1 does not yet read the answer. A reader of the briefing can show
it even for open work. No habit count or other learning is performed here.
-/

namespace DarkTower.WarMachine.BriefingAnswer
open Proof2.EnactmentHabit (Record OperatorAnswer)
noncomputable section

variable {V M P : Type} [Fintype V] [DecidableEq V]

structure Answer where
  verdict : OperatorAnswer
  words : String

/-- An enactment already names its occurrence by click and candidate.
The briefing indexes the one chosen enactment of each recorded click. -/
structure Review (M P : Type) where
  record : Record M P
  words : String := ""

def Review.read (r : Review M P) : Option Answer :=
  r.record.operatorAnswer.map fun v => ⟨v,r.words⟩

def Review.replace (r : Review M P) (a : Answer) : Review M P :=
  ⟨{r.record with operatorAnswer := some a.verdict},a.words⟩

theorem sameOccurrence (r : Review M P) (a : Answer) :
    (r.replace a).record.occurrence = r.record.occurrence := rfl

theorem lastReview (r : Review M P) (a b : Answer) :
    (r.replace a).replace b = r.replace b := rfl

/-- The input is the whole click's own input, including its mission store.
The review is indexed by the click, not by the candidate or the mission. -/
structure Briefing (V M P : Type) [Fintype V] [DecidableEq V] where
  input : WholeClick.ClickInputOn V
  clicks : String → Option (Review M P)

inductive Refusal where
  | unknownClick (click : String)

def read (b : Briefing V M P) (click : String) : Option Answer :=
  (b.clicks click).bind Review.read

def write (b : Briefing V M P) (click : String) (a : Option Answer) :
    Except Refusal (Briefing V M P) :=
  match a with
  | none => .ok b
  | some value =>
    match b.clicks click with
    | none => .error (.unknownClick click)
    | some r =>
      if r.record.click = click then
        .ok {b with clicks := Function.update b.clicks click (some (r.replace value))}
      else .error (.unknownClick click)

theorem absent (b : Briefing V M P) (click : String) :
    write b click none = .ok b := rfl

theorem unknown (b : Briefing V M P) (click : String) (a : Answer)
    (h : b.clicks click = none) :
    write b click (some a) = .error (.unknownClick click) := by
  simp [write,h]

theorem recorded (b : Briefing V M P) (click : String) (a : Answer)
    (r : Review M P) (h : b.clicks click = some r) (id : r.record.click = click) :
    write b click (some a) =
      .ok {b with clicks := Function.update b.clicks click (some (r.replace a))} := by
  simp [write,h,id]

theorem written (b next : Briefing V M P) (click : String) (a : Answer)
    (h : write b click (some a) = .ok next) :
    ∃ r, b.clicks click = some r ∧ r.record.click = click ∧
      next = {b with clicks := Function.update b.clicks click (some (r.replace a))} := by
  cases hc : b.clicks click with
  | none => simp [write,hc] at h
  | some r =>
    by_cases id : r.record.click = click
    · exact ⟨r,rfl,id,(Except.ok.inj ((recorded b click a r hc id).symm.trans h)).symm⟩
    · simp [write,hc,id] at h

theorem readBack (b next : Briefing V M P) (click : String) (a : Answer)
    (h : write b click (some a) = .ok next) :
    read next click = some a := by
  obtain ⟨r,_,_,rfl⟩ := written b next click a h
  simp [read,Review.read,Review.replace]

theorem otherClick (b next : Briefing V M P) (click other : String) (a : Option Answer)
    (h : write b click a = .ok next) (ne : other ≠ click) :
    next.clicks other = b.clicks other := by
  cases a with
  | none => cases h; rfl
  | some a =>
    obtain ⟨r,_,_,rfl⟩ := written b next click a h
    simp [ne]

theorem replaced (b mid next : Briefing V M P) (click : String) (a c : Answer)
    (h : write b click (some a) = .ok mid) (k : write mid click (some c) = .ok next) :
    write b click (some c) = .ok next ∧ read next click = some c := by
  refine ⟨?_,readBack _ _ _ _ k⟩
  obtain ⟨r,hc,id,rfl⟩ := written b mid click a h
  simpa [write,hc,id,Review.replace] using k

theorem inputUnchanged (b next : Briefing V M P) (click : String) (a : Option Answer)
    (h : write b click a = .ok next) : next.input = b.input := by
  cases a with
  | none => cases h; rfl
  | some a =>
    obtain ⟨_,_,_,rfl⟩ := written b next click a h
    rfl

/-- Equality of the entire fed Raw includes the store, the readings,
the preferences and all the other inputs to SelectionRunRecord.run. -/
theorem unchanged (b next : Briefing V M P) (click : String) (a : Option Answer)
    (h : write b click a = .ok next) :
    next.input.saved = b.input.saved ∧ next.input.fed = b.input.fed ∧
    SelectionRunRecord.run next.input.fed = SelectionRunRecord.run b.input.fed ∧
    WholeClick.decide next.input = WholeClick.decide b.input := by
  rw [inputUnchanged b next click a h]
  exact ⟨rfl,rfl,rfl,rfl⟩

namespace Example
open WholeClick.Example (x q i₃)
open Proof2.EnactmentHabit (mkRecord k0)

def openStart := {x with id := "b"}
def input : WholeClick.ClickInput :=
  {i₃ with saved := Function.update i₃.saved "b" (some (LifecycleClick.fresh openStart ()))}

def item (click candidate : String) : Review String String :=
  ⟨mkRecord click candidate (.ok k0) .absent none false,""⟩

def start : Briefing Unit String String :=
  ⟨input,fun c => if c = "one" then some (item c "a") else
                    if c = "two" then some (item c "b") else none⟩

def yes : Answer := ⟨.accepted,"Use this."⟩
def no : Answer := ⟨.rejected,"The check is incomplete."⟩
def changed : Answer := ⟨.accepted,"The missing check is now here."⟩

def run := do
  let a ← write start "one" (some yes)
  let b ← write a "two" (some no)
  write b "two" (some changed)

theorem twoMissions :
    (input.saved "a").any LifecycleClick.delivered = true ∧
    (input.saved "b").any LifecycleClick.delivered = false := by
  simp [input,i₃,WholeClick.Example.input3,(LifecycleClick.run_two x q).2.2.2.2.2.2,
    LifecycleClick.freshOpen]

theorem twoClicks :
    ∃ b, run = .ok b ∧ read b "one" = some yes ∧ read b "two" = some changed ∧
      b.input.saved = start.input.saved :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem sameMission :
    let b := {start with clicks := fun c => some (item c "a")}
    ∃ mid next, write b "one" (some yes) = .ok mid ∧
      write mid "two" (some no) = .ok next ∧
      read next "one" = some yes ∧ read next "two" = some no :=
  ⟨_,_,rfl,rfl,rfl,rfl⟩

end Example
end
end DarkTower.WarMachine.BriefingAnswer
