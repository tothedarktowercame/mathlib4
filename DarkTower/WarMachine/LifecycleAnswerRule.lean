import DarkTower.WarMachine.LifecycleUpperOutside

/-! O4-1: retain the typed click at each active step, and derive pending requests
from the ordered clicks and receipts. The receipt's model input and the
same-residual replay exclusion belong to O4-2. -/

namespace DarkTower.WarMachine.LifecycleAnswerRule

set_option autoImplicit false

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleUpper LifecycleUpperOperator LifecycleUpperOutside
open LifecycleClickLevel LifecycleClickModel LifecycleClickTransitions
open LifecycleCountSlice LifecycleCountSliceGeneral LifecycleTurn
open OutsideKindEnactedB OutsideKindRecord

variable {ι : Type}

section TypedSteps

variable {M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable (P : LifecycleUpperTransitions.Setup ι M Bn)

/-- A typed click on the actual stock lower run, using its retained numeric
record and its actual trial's A and B. `record.step` is the *lower* trial's
receipt step, even at upper step zero. -/
structure TypedClick {c : SliceTables} {h : HandedDown (Fin StateN)}
    (r : ClickRun c P.lowerβ h) where
  record : ClickRecord
  stored : record.trialRecord = r.record P.lowerρ P.lowerη P.lowerη_nonneg
  step : record.step = 1
  index : record.actionIndex = id
  model : ClickModel
  adapter : ModelAdapterConsistent ⟨record.facts, model⟩
  correspondence : ModelCorrespondence (c.trialOf P.lowerβ Nat.one_pos (some h))
    (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv model
  represents : ModelRecordRepresentsTrial (c.trialOf P.lowerβ Nat.one_pos (some h))
    (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv record

variable {P}

/-- O3 uses precisely this typed record at upper step one, with its additional
premise identifying the chosen upper candidate. -/
def TypedClick.toExecution {c : SliceTables} {h : HandedDown (Fin StateN)}
    {r : ClickRun c P.lowerβ h} (T : TypedClick P r) (u : Fin (UpperActionN ι))
    (worked : ClickWorksOnChosen P.field ((Fintype.equivFin ι).symm u) T.record.facts) :
    Execution P r (r.record P.lowerρ P.lowerη P.lowerη_nonneg) u :=
  ⟨T.record, T.stored, T.step, T.index, T.adapter.2.2.2.2.2.1, T.represents, worked⟩

variable {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h : HandedDown (Fin (UpperStateN ι))}

/-- The Fintype index is the upper step. In particular, upper step zero is
active even on a stop-zero run. -/
structure TypedSteps (R : Run (setup P d d_pos habit replyPrior) c h) where
  click : ∀ (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop), TypedClick P (R.stock.run t.val ht).1
  chosen : ∀ ht : 0 < R.stock.halt.stop,
    ClickWorksOnChosen P.field ((Fintype.equivFin ι).symm (R.stock.halt.turn 0 ht).action)
      (click 1 ht).record.facts

/-- Construct the stock O3 run and its O4 typed witnesses from the same
clicks. The step-one witness is fed straight to `runOfExecution`. -/
noncomputable def typedRunOfClicks (stock : StockRun (setup P d d_pos habit replyPrior) c h)
    (click : ∀ (t : Fin 2) (ht : t.val ≤ stock.halt.stop), TypedClick P (stock.run t.val ht).1)
    (identifies : Function.Injective P.field.residual)
    (chosen : ∀ ht : 0 < stock.halt.stop,
      ClickWorksOnChosen P.field ((Fintype.equivFin ι).symm (stock.halt.turn 0 ht).action)
        (click 1 ht).record.facts) :
    Σ R : Run (setup P d d_pos habit replyPrior) c h, TypedSteps R :=
  ⟨runOfExecution stock identifies (fun ht => (click 1 ht).toExecution _ (chosen ht)),
    ⟨click, chosen⟩⟩

/-- There is no independent choice of a lower record at step zero or one:
`P.lowerRecorded.Records` has exactly the producer's numeric record. -/
theorem TypedSteps.stored_lower {R : Run (setup P d d_pos habit replyPrior) c h}
    (T : TypedSteps R) {rec : LifecycleRecord ι} (hr : rec.Records R)
    (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) :
    rec.lower t = some (T.click t ht).record.trialRecord := by
  obtain ⟨L, hL, hRecords⟩ := (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).2.2.2.2
  change L = (R.stock.run t.val ht).1.record P.lowerρ P.lowerη P.lowerη_nonneg at hRecords
  rw [hL]
  exact congrArg some (hRecords.trans (T.click t ht).stored.symm)

end TypedSteps

/-- The issuing run's position in the stack and the issuing upper step
identify a request; its residual is retained explicitly. -/
structure RequestKey where
  run : Nat
  step : Fin 2
  residual : ResidualId
  deriving DecidableEq

structure PendingRequest where
  key : RequestKey
  request : OperatorReturnRequest

abbrev Ledger := List PendingRequest

/-- Receipt payload plus the identity of the issuance it answers. Equal
payloads on different issuances are not the same receipt. -/
structure AnswerReceipt (ι : Type) where
  forRequest : RequestKey
  answer : OperatorOutcome ι

/-- Remove exactly the named issuance, not every request for the residual. -/
def consume (key : RequestKey) : Ledger → Option Ledger
  | [] => none
  | p :: ps => if p.key = key then some ps else (consume key ps).map (p :: ·)

/-- Ledger-only projection of one typed click and its independent receipt.
In particular a return must satisfy the existing issuance obligations. -/
structure Event (ι : Type) where
  facts : LifecycleClickFacts
  returnValid : (∀ id req ending, facts.outcome = .operatorReturn id req ending →
    OutcomeObligations facts)
  receipt : Option (AnswerReceipt ι)

/-- Issue only from the typed return outcome in a checked ledger event. -/
def issue (run : Nat) (step : Fin 2) (event : Event ι) (pending : Ledger) : Ledger :=
  match event.facts.outcome with
  | .operatorReturn id req _ => ⟨⟨run, step, id⟩, req⟩ :: pending
  | _ => pending

/-- Credit is against the requests pending on entry to the step. Its own
new request is issued afterwards and becomes eligible at a later step. -/
def advance (run : Nat) (step : Fin 2) (event : Event ι) (pending : Ledger) : Option Ledger :=
  (match event.receipt with
    | none => some pending
    | some receipt => consume receipt.forRequest pending).map (issue run step event)

/-- An O3 upper run always has step zero and, if it did not stop there,
also step one. -/
structure RunEvents (ι : Type) where
  first : Event ι
  second : Option (Event ι)

def RunEvents.fold (events : RunEvents ι) (run : Nat) (pending : Ledger) : Option Ledger := do
  let afterFirst ← advance run 0 events.first pending
  match events.second with
  | none => some afterFirst
  | some second => advance run 1 second afterFirst

/-- Ledger claims are the incoming and final states of a retained upper run. -/
structure RunLedger (ι : Type) where
  events : RunEvents ι
  incoming : Ledger
  final : Ledger

/-- The only entry point for ledger claims is `ValidStack`. A next run must
use its actual predecessor's final ledger, and cannot survive a failed fold. -/
private def validFrom : Nat → Ledger → List (RunLedger ι) → Prop
  | _, _, [] => True
  | n, prior, run :: rest =>
      run.incoming = prior ∧ run.events.fold n prior = some run.final ∧
        validFrom (n + 1) run.final rest

def ValidStack (runs : List (RunLedger ι)) : Prop := validFrom 0 [] runs

theorem stack_pair {first second : RunLedger ι} : ValidStack [first, second] ↔
    first.incoming = [] ∧ first.events.fold 0 [] = some first.final ∧
    second.incoming = first.final ∧ second.events.fold 1 first.final = some second.final := by
  simp [ValidStack, validFrom]

section RetainedEvents

variable {M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable {P : LifecycleUpperTransitions.Setup ι M Bn}
  {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h : HandedDown (Fin (UpperStateN ι))}
  {R : Run (setup P d d_pos habit replyPrior) c h}

/-- Receipts are retained on the same active step indices as the typed facts;
there is no slot in which an inactive lower run can contribute an event. -/
def TypedSteps.events (T : TypedSteps R)
    (receipt : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → Option (AnswerReceipt ι)) : RunEvents ι :=
  let event : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → Event ι := fun t ht =>
    let click := T.click t ht
    ⟨click.record.facts, fun id req ending hout => by
      have hm := click.adapter.2.2.2.2.2.2.1
      unfold ModelOutcomeObligations at hm
      rw [hout] at hm
      exact hm.1, receipt t ht⟩
  ⟨event 0 (Nat.zero_le _), if ht : 0 < R.stock.halt.stop then some (event 1 ht) else none⟩

/-- O4's retained evidence for an actual O3 run. The claims are not an
input to issuance or consumption; the stack validates them against the fold. -/
structure RetainedRun (R : Run (setup P d d_pos habit replyPrior) c h) where
  steps : TypedSteps R
  receipt : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → Option (AnswerReceipt ι)
  incoming : Ledger
  final : Ledger

def RetainedRun.ledger (r : RetainedRun R) : RunLedger ι :=
  ⟨r.steps.events r.receipt, r.incoming, r.final⟩

/-- Retained evidence on two actual consecutive upper runs, with the same
`next` seam as `u8_stack`. Begin the stack empty and carry first to second.
O4-2 separately relates the receipts to the outside inputs used in these runs. -/
def ValidConsecutive {c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h' : HandedDown (Fin (UpperStateN ι))}
    {R' : Run (setup P d d_pos habit replyPrior) c' h'}
    (first : RetainedRun R) (second : RetainedRun R') : Prop :=
  c' = (setup P d d_pos habit replyPrior).level.next R ∧
    ValidStack [first.ledger, second.ledger]

theorem ValidConsecutive.carry {c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h' : HandedDown (Fin (UpperStateN ι))}
    {R' : Run (setup P d d_pos habit replyPrior) c' h'}
    {first : RetainedRun R} {second : RetainedRun R'}
    (ok : ValidConsecutive first second) : first.incoming = [] ∧ second.incoming = first.final :=
  let hs := stack_pair.mp ok.2
  ⟨hs.1, hs.2.2.1⟩

end RetainedEvents

/-- After a successful return step, the new issuance is present whether or
not an older request was consumed. The premise exposes the checked outcome. -/
theorem issued_after_return (run : Nat) (step : Fin 2) (event : Event ι)
    {pending after : Ledger} {id : ResidualId} {req : OperatorReturnRequest}
    {ending : LifecycleState} (hout : event.facts.outcome = .operatorReturn id req ending)
    (hnext : advance run step event pending = some after) :
    OutcomeObligations event.facts ∧ ⟨⟨run, step, id⟩, req⟩ ∈ after := by
  refine ⟨event.returnValid id req ending hout, ?_⟩
  unfold advance at hnext
  generalize (match event.receipt with
    | none => some pending
    | some receipt => consume receipt.forRequest pending) = updated at hnext
  cases updated with
  | none => simp at hnext
  | some remaining =>
    simp only [Option.map_some, Option.some.injEq, issue, hout] at hnext
    rw [← hnext]
    exact List.mem_cons_self

theorem consume_absent (key : RequestKey) (pending : Ledger)
    (absent : ∀ p ∈ pending, p.key ≠ key) : consume key pending = none := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    rw [consume, if_neg (absent p List.mem_cons_self), ih (fun q hq => absent q (List.mem_cons_of_mem _ hq))]
    rfl

theorem advance_absent (run : Nat) (step : Fin 2) (event : Event ι) (pending : Ledger)
    (receipt : AnswerReceipt ι) (hr : event.receipt = some receipt)
    (absent : ∀ p ∈ pending, p.key ≠ receipt.forRequest) :
    advance run step event pending = none := by
  simp [advance, hr, consume_absent _ _ absent]

theorem advance_idle (run : Nat) (step : Fin 2) (event : Event ι) (pending : Ledger)
    (noneReceived : event.receipt = none)
    (noReturn : ∀ id req ending, event.facts.outcome ≠ .operatorReturn id req ending) :
    advance run step event pending = some pending := by
  have hi : issue run step event pending = pending := by
    unfold issue
    split
    · rename_i id req ending he
      exact (noReturn id req ending he).elim
    all_goals rfl
  simp [advance, noneReceived, hi]

section Plants

open LifecycleTurn.Examples (operatorClick exhaustedClick reservedRequest example_operator)

private def quiet : Event Unit :=
  ⟨exhaustedClick, (by intro id req ending he; cases he), none⟩
private def returning : Event Unit := ⟨operatorClick, fun _ _ _ _ => example_operator, none⟩
private def issued : PendingRequest := ⟨⟨0, 0, "r"⟩, reservedRequest⟩
private def quietRun : RunEvents Unit := ⟨quiet, none⟩
private def returningRun : RunEvents Unit := ⟨returning, none⟩

/-- The same two-run ledger used by the skipped-carry plant, with correct carry. -/
theorem carry_accepted : ValidStack
    ([⟨returningRun, [], [issued]⟩, ⟨quietRun, [issued], [issued]⟩] : List (RunLedger Unit)) :=
  stack_pair.mpr ⟨rfl, rfl, rfl, rfl⟩

/-- The quiet click issued nothing: a fabricated final ledger is rejected. -/
theorem manufactured_refused : ¬ ValidStack ([⟨quietRun, [], [issued]⟩] : List (RunLedger Unit)) := by
  intro h
  have bad := h.2.1
  change some ([] : Ledger) = some [issued] at bad
  cases bad

/-- Both runs would pass in isolation if the second were allowed to restart.
As a stack the second's `[]` conflicts with the first's retained issuance. -/
theorem skipped_carry_refused : ¬ ValidStack
    ([⟨returningRun, [], [issued]⟩, ⟨quietRun, [], []⟩] : List (RunLedger Unit)) := by
  intro h
  have bad := (stack_pair.mp h).2.2.1
  change ([] : Ledger) = [issued] at bad
  cases bad

end Plants

#print axioms TypedClick.toExecution
#print axioms typedRunOfClicks
#print axioms TypedSteps.stored_lower
#print axioms TypedSteps.events
#print axioms ValidConsecutive.carry
#print axioms issued_after_return
#print axioms consume_absent
#print axioms advance_absent
#print axioms advance_idle
#print axioms carry_accepted
#print axioms manufactured_refused
#print axioms skipped_carry_refused

end DarkTower.WarMachine.LifecycleAnswerRule
