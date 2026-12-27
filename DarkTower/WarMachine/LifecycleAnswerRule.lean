import DarkTower.WarMachine.LifecycleUpperOutside

/-! O4: retain typed clicks and independent answer receipts, derive pending
requests from the ordered evidence, and check the outside inputs actually used.
Declared limit (U8): no stacked run is constructed. A supplied run has a valid
record; this does not prove a run exists. Concrete O4-2 tests are projections,
not acceptance of `AnswerRuleOk` on an actual lifecycle run. -/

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

/-- A next run must use its actual predecessor's final ledger and cannot
survive a failed fold. A whole stack starts at zero with an empty ledger. -/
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

/-- Check a seam at its actual run index. At the head this is exactly the
old `ValidStack [first, second]`; otherwise the predecessor's incoming ledger
is anchored by the history witnessing that position. -/
def ValidPairAt (run : Nat) (first second : RunLedger ι) : Prop :=
  validFrom run (if run = 0 then [] else first.incoming) [first, second]

theorem ValidPairAt.fold_carry {run : Nat} {first second : RunLedger ι}
    (h : ValidPairAt run first second) :
    first.events.fold run first.incoming = some first.final ∧ second.incoming = first.final ∧
    second.events.fold (run + 1) second.incoming = some second.final := by
  obtain ⟨hi, hf, hc, hf', _⟩ := h
  exact ⟨hi.symm ▸ hf, hc, hc.symm ▸ hf'⟩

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
`next` seam as `u8_stack`. At zero begin empty; at later indices the
predecessor history supplies the incoming anchor.
O4-2 separately relates the receipts to the outside inputs used in these runs. -/
def ValidConsecutive {c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h' : HandedDown (Fin (UpperStateN ι))}
    {R' : Run (setup P d d_pos habit replyPrior) c' h'}
    (first : RetainedRun R) (second : RetainedRun R') (run : Nat := 0) : Prop :=
  c' = (setup P d d_pos habit replyPrior).level.next R ∧
    ValidPairAt run first.ledger second.ledger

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

open LifecycleTurn.Examples (operatorClick resolvedClick reservedRequest example_operator
  agentResidual base obs crumb)

-- Quiet for the request ledger: it issues nothing and reads another residual.
private def quietState (s : LifecycleState) : LifecycleState :=
  { s with
    residuals := [{ agentResidual with id := "other" }]
    claimBelief := fun id => if id = "other" then s.claimBelief "r" else 0 }
private def quietObservation : ResidualObservation :=
  { obs (9/10) (by norm_num) (by norm_num) with residual := "other" }
private def quietFacts : LifecycleClickFacts :=
  let before := quietState resolvedClick.before
  let after := quietState resolvedClick.after
  base before after (.observed quietObservation)
    (.residualResolved "other" (crumb before after quietObservation)) (.attemptFill "other") 3
private def quiet : Event Unit :=
  ⟨quietFacts, (by intro id req ending he; cases he), none⟩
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
#print axioms ValidPairAt.fold_carry
#print axioms issued_after_return
#print axioms consume_absent
#print axioms advance_absent
#print axioms advance_idle
#print axioms carry_accepted
#print axioms manufactured_refused
#print axioms skipped_carry_refused

section LedgerTrace

/-- The history below is reverse chronological, containing only earlier
steps, and the ledger initially contains no entries. -/
structure LedgerStep (ι : Type) where
  run : Nat
  step : Fin 2
  event : Event ι

def afterReceipt (event : Event ι) (pending : Ledger) : Option Ledger :=
  match event.receipt with
  | none => some pending
  | some receipt => consume receipt.forRequest pending

inductive LedgerTrace : List (LedgerStep ι) → Ledger → Prop where
  | empty : LedgerTrace [] []
  | step {priorSteps : List (LedgerStep ι)} {prior final : Ledger} (s : LedgerStep ι) :
      LedgerTrace priorSteps prior → advance s.run s.step s.event prior = some final →
      LedgerTrace (s :: priorSteps) final

/-- A request originated at an earlier checked issuance and survived every
later consumption on the way to the current step. -/
inductive IssuedAndUnconsumed (p : PendingRequest) : List (LedgerStep ι) → Prop where
  | issued {s : LedgerStep ι} {priorSteps : List (LedgerStep ι)} :
      p ∈ issue s.run s.step s.event [] → IssuedAndUnconsumed p (s :: priorSteps)
  | kept {s : LedgerStep ι} {priorSteps : List (LedgerStep ι)} {prior remaining : Ledger} :
      LedgerTrace priorSteps prior → afterReceipt s.event prior = some remaining → p ∈ remaining →
      IssuedAndUnconsumed p priorSteps → IssuedAndUnconsumed p (s :: priorSteps)

private theorem consume_mem {key : RequestKey} {before after : Ledger} {p : PendingRequest}
    (h : consume key before = some after) (hm : p ∈ after) : p ∈ before := by
  induction before generalizing after with
  | nil => cases h
  | cons q qs ih =>
    by_cases he : q.key = key
    · simp [consume, he] at h
      exact List.mem_cons_of_mem _ (h ▸ hm)
    · cases hc : consume key qs with
      | none => simp [consume, he, hc] at h
      | some rest =>
        simp [consume, he, hc] at h
        rw [← h, List.mem_cons] at hm
        rcases hm with hp | hp
        · simp [hp]
        · exact List.mem_cons_of_mem _ (ih hc hp)

private theorem afterReceipt_mem {event : Event ι} {before after : Ledger} {p : PendingRequest}
    (h : afterReceipt event before = some after) (hm : p ∈ after) : p ∈ before := by
  cases he : event.receipt with
  | none =>
    have eq : before = after := by simpa [afterReceipt, he] using h
    exact eq ▸ hm
  | some receipt => exact consume_mem (by simpa [afterReceipt, he] using h) hm

private theorem issue_mem {s : LedgerStep ι} {pending : Ledger} {p : PendingRequest}
    (hm : p ∈ issue s.run s.step s.event pending) :
    p ∈ issue s.run s.step s.event [] ∨ p ∈ pending := by
  cases h : s.event.facts.outcome <;> simp_all [issue]

theorem LedgerTrace.issued_and_unconsumed {priorSteps : List (LedgerStep ι)} {pending : Ledger}
    (trace : LedgerTrace priorSteps pending) {p : PendingRequest} (hm : p ∈ pending) :
    IssuedAndUnconsumed p priorSteps := by
  induction trace with
  | empty => cases hm
  | @step priorSteps prior final s past ha ih =>
    change (afterReceipt s.event prior).map (issue s.run s.step s.event) = some final at ha
    cases hr : afterReceipt s.event prior with
    | none => simp [hr] at ha
    | some remaining =>
      simp only [hr, Option.map_some, Option.some.injEq] at ha
      rcases issue_mem (s := s) (ha.symm ▸ hm) with hins | hkeep
      · exact .issued hins
      · exact .kept past hr hkeep (ih (afterReceipt_mem hr hkeep))

def RunEvents.history (events : RunEvents ι) (run : Nat) (priorSteps : List (LedgerStep ι)) :
    List (LedgerStep ι) :=
  let head : LedgerStep ι := ⟨run, 0, events.first⟩
  match events.second with
  | none => head :: priorSteps
  | some second => ⟨run, 1, second⟩ :: head :: priorSteps

theorem RunEvents.fold_trace (events : RunEvents ι) (run : Nat) {before after : Ledger}
    {priorSteps : List (LedgerStep ι)} (trace : LedgerTrace priorSteps before)
    (folded : events.fold run before = some after) :
    LedgerTrace (events.history run priorSteps) after := by
  cases ha : advance run 0 events.first before with
  | none => simp [RunEvents.fold, ha] at folded
  | some mid =>
    have first : LedgerTrace (⟨run, 0, events.first⟩ :: priorSteps) mid := .step _ trace ha
    cases hs : events.second with
    | none =>
      have he : mid = after := by simpa [RunEvents.fold, ha, hs] using folded
      simpa [RunEvents.history, hs, he] using first
    | some second =>
      have he : advance run 1 second mid = some after := by simpa [RunEvents.fold, ha, hs] using folded
      simpa [RunEvents.history, hs] using (LedgerTrace.step ⟨run, 1, second⟩ first he)

private theorem request_of_advance {run : Nat} {step : Fin 2} {event : Event ι}
    {pending after : Ledger} {x : AnswerReceipt ι} (hr : event.receipt = some x)
    (ha : advance run step event pending = some after) :
    ∃ p ∈ pending, p.key = x.forRequest := by
  by_contra h
  push Not at h
  rw [advance_absent run step event pending x hr h] at ha
  cases ha

end LedgerTrace

section AnswerProjection

variable {M Bn : Type} [Fintype ι] [DecidableEq ι]

/-- Reindex the answer as the outside kind of the O3 record. The receipt is
not reconstructed from the (possibly invalid) vector being checked. -/
noncomputable def numberedAnswer (answer : OperatorOutcome ι) : Supplied (Fin (ReplyN ι)) :=
  let e : Fin (ReplyN ι) ≃ OperatorOutcome ι := outcomeNumbering (ι := ι) false
  let a := answerSupplied answer
  ⟨a.vec ∘ e, fun i => a.nonneg (e i), (e.sum_comp a.vec).trans a.sum_one⟩

/-- The lower reading or resolution must not use the same residual. A reading
of another residual is allowed. -/
def NoSameResidualReading (facts : LifecycleClickFacts) (id : ResidualId) : Prop :=
  (∀ o, facts.received = .observed o → o.residual ≠ id) ∧
  (∀ other crumb, facts.outcome = .residualObserved other crumb ∨
      facts.outcome = .residualResolved other crumb → other ≠ id)

/-- O4a/b after numbering the answer vector, plus lower-reading exclusion. -/
def StepAnswerOk (F : UpperField ι M Bn) (event : Event ι) (pending : Ledger)
    (outside : Option (Supplied (Fin (ReplyN ι)))) : Prop :=
  outside = event.receipt.map (fun x => numberedAnswer x.answer) ∧
  ∀ x, event.receipt = some x →
    AnswerIsForARequest F (pending.map (·.key.residual)) x.answer ∧
    F.residual x.answer.1 = x.forRequest.residual ∧
    NoSameResidualReading event.facts x.forRequest.residual

/-- Projection used by the actual run rule as well as the concrete tests.
The second step checks the ledger *after running* the first step. -/
def RunAnswerOk (F : UpperField ι M Bn) (run : Nat) (r : RunLedger ι)
    (outside : Fin 2 → Option (Supplied (Fin (ReplyN ι)))) : Prop :=
  StepAnswerOk F r.events.first r.incoming (outside 0) ∧
  (∀ second, r.events.second = some second → ∃ pending,
    advance run 0 r.events.first r.incoming = some pending ∧
    StepAnswerOk F second pending (outside 1)) ∧
  r.events.fold run r.incoming = some r.final

def RunEvents.slot (events : RunEvents ι) (t : Fin 2) : Option (Event ι) :=
  if t = 0 then some events.first else events.second

def RunLedger.onEntry (r : RunLedger ι) (run : Nat) (t : Fin 2) : Option Ledger :=
  if t = 0 then some r.incoming else advance run 0 r.events.first r.incoming

def RunEvents.earlier (events : RunEvents ι) (run : Nat) (t : Fin 2)
    (priorSteps : List (LedgerStep ι)) : List (LedgerStep ι) :=
  if t = 0 then priorSteps else ⟨run, 0, events.first⟩ :: priorSteps

omit [Fintype ι] [DecidableEq ι] in
theorem RunLedger.entry_trace (r : RunLedger ι) (run : Nat) (t : Fin 2)
    {priorSteps : List (LedgerStep ι)} {pending : Ledger}
    (hh : LedgerTrace priorSteps r.incoming) (entry : r.onEntry run t = some pending) :
    LedgerTrace (r.events.earlier run t priorSteps) pending := by
  by_cases ht : t = 0
  · have he : r.incoming = pending := by simpa [RunLedger.onEntry, ht] using entry
    simpa [RunEvents.earlier, ht, he] using hh
  · simpa [RunEvents.earlier, ht] using (LedgerTrace.step ⟨run, 0, r.events.first⟩ hh
      (by simpa [RunLedger.onEntry, ht] using entry))

private theorem RunAnswerOk.at {F : UpperField ι M Bn} {run : Nat} {r : RunLedger ι}
    {outside : Fin 2 → Option (Supplied (Fin (ReplyN ι)))} (ok : RunAnswerOk F run r outside)
    (t : Fin 2) {event : Event ι} (slot : r.events.slot t = some event) :
    ∃ pending after, r.onEntry run t = some pending ∧ StepAnswerOk F event pending (outside t) ∧
      advance run t event pending = some after := by
  fin_cases t
  · have he : r.events.first = event := by simpa [RunEvents.slot] using slot
    subst event
    cases ha : advance run 0 r.events.first r.incoming with
    | none => have bad := ok.2.2; simp [RunEvents.fold, ha] at bad
    | some after => exact ⟨r.incoming, after, rfl, ok.1, ha⟩
  · have hs : r.events.second = some event := by simpa [RunEvents.slot] using slot
    obtain ⟨pending, ha, ho⟩ := ok.2.1 event hs
    refine ⟨pending, r.final, ?_, ho, ?_⟩
    · simpa [RunLedger.onEntry] using ha
    · simpa [RunEvents.fold, ha, hs] using ok.2.2

end AnswerProjection

section ActualRun

variable {M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]
local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable {P : LifecycleUpperTransitions.Setup ι M Bn}
  {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {h h' : HandedDown (Fin (UpperStateN ι))}
  {R : Run (setup P d d_pos habit replyPrior) c h}
  {R' : Run (setup P d d_pos habit replyPrior) c' h'}

/-- A position is justified by a checked start, or by extending the earlier
history at its actual run index across the O3 state and O4 ledger seam.
`events.history` prepends this run's steps to the reverse-chronological trace. -/
inductive LedgerHistory :
    {state : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
      (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} → {hand : HandedDown (Fin (UpperStateN ι))} →
    {current : Run (setup P d d_pos habit replyPrior) state hand} →
    RetainedRun current → Nat → List (LedgerStep ι) → Prop where
  | first {state : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
      (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {hand : HandedDown (Fin (UpperStateN ι))}
      {current : Run (setup P d d_pos habit replyPrior) state hand} {r : RetainedRun current} :
      ValidStack [r.ledger] → LedgerHistory r 0 []
  | next {state : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
      (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {hand : HandedDown (Fin (UpperStateN ι))}
      {current : Run (setup P d d_pos habit replyPrior) state hand} {r : RetainedRun current} {prevState : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
      (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {prevHand : HandedDown (Fin (UpperStateN ι))}
      {prev : Run (setup P d d_pos habit replyPrior) prevState prevHand}
      (before : RetainedRun prev) {run : Nat} {past : List (LedgerStep ι)} :
      LedgerHistory before run past → ValidConsecutive before r run →
      LedgerHistory r (run + 1) (before.ledger.events.history run past)

theorem LedgerHistory.second {r : RetainedRun R} (before : RetainedRun R')
    (h : ValidConsecutive before r) : LedgerHistory r 1 (before.ledger.events.history 0 []) := by
  have hs := stack_pair.mp h.2
  exact .next before (.first ⟨hs.1, hs.2.1, trivial⟩) h

def LedgerOrigin (r : RetainedRun R) (run : Nat) : Prop := ∃ priorSteps, LedgerHistory r run priorSteps

/-- A third supplied actual run has a history at run two. Both seams check
their own state carry and ledger folds; the second seam folds at runs 1/2. -/
theorem run_two_history {lastState : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} {lastHand : HandedDown (Fin (UpperStateN ι))}
    {last : Run (setup P d d_pos habit replyPrior) lastState lastHand}
    (before₀ : RetainedRun R) (before₁ : RetainedRun R') (r : RetainedRun last)
    (h₀ : ValidConsecutive before₀ before₁) (h₁ : ValidConsecutive before₁ r 1) :
    LedgerHistory r 2 (before₁.ledger.events.history 1 (before₀.ledger.events.history 0 [])) :=
  .next before₁ (.second before₀ h₀) h₁

private theorem LedgerHistory.trace {r : RetainedRun R} {run : Nat}
    {priorSteps : List (LedgerStep ι)} (hh : LedgerHistory r run priorSteps) :
    LedgerTrace priorSteps r.incoming := by
  induction hh with
  | @first _ _ _ currentRun h =>
    change LedgerTrace [] currentRun.ledger.incoming
    rw [h.1]
    exact .empty
  | @next _ _ _ currentRun _ _ _ before run past history seam ih =>
    obtain ⟨hf, hc, _⟩ := seam.2.fold_carry
    change LedgerTrace (before.ledger.events.history run past) currentRun.ledger.incoming
    rw [hc]
    exact before.ledger.events.fold_trace run ih hf

#print axioms LedgerHistory.second
#print axioms run_two_history
#print axioms LedgerHistory.trace

/-- The precise outside input used by the actual run (never an input chosen
by the record producer). Inactive slots do not contribute to `RunAnswerOk`. -/
noncomputable def stockOutside (R : Run (setup P d d_pos habit replyPrior) c h)
    (t : Fin 2) : Option (Supplied (Fin (ReplyN ι))) :=
  if ht : t.val ≤ R.stock.halt.stop then (R.stock.run t.val ht).2 else none

/-- O4 is the O3 record rule plus adapter validity of each retained typed
click, independent outside receipt agreement and the checked ledger. -/
def AnswerRuleOk (r : RetainedRun R) (run : Nat) (rec : LifecycleRecord ι) : Prop :=
  rec.Valid ∧ rec.Records R ∧ rec.DeclaredRates declaredRates ∧ LedgerOrigin r run ∧
  (∀ (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop),
    let click := r.steps.click t ht
    ModelAdapterConsistent ⟨click.record.facts, click.model⟩) ∧
  RunAnswerOk P.field run r.ledger rec.outside

/-- Transfer the projected check using agreement on the active slots only. -/
private theorem transfer_projection (r : RetainedRun R) (run : Nat)
    (before after : Fin 2 → Option (Supplied (Fin (ReplyN ι))))
    (eqOn : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → after t = before t)
    (ok : RunAnswerOk P.field run r.ledger before) : RunAnswerOk P.field run r.ledger after := by
  refine ⟨?_, ?_, ok.2.2⟩
  · rw [eqOn 0 (Nat.zero_le _)]
    exact ok.1
  · intro second hs
    have ht : 0 < R.stock.halt.stop := by
      by_contra neg
      have hn : r.ledger.events.second = none := by
        simp [RetainedRun.ledger, TypedSteps.events, neg]
      rw [hn] at hs
      cases hs
    rw [eqOn 1 ht]
    exact ok.2.1 second hs

private theorem of_records (r : RetainedRun R) (run : Nat) {rec : LifecycleRecord ι}
    (hv : rec.Valid) (hr : rec.Records R) (hd : rec.DeclaredRates declaredRates)
    (history : LedgerOrigin r run) (ok : RunAnswerOk P.field run r.ledger (stockOutside R)) :
    AnswerRuleOk r run rec := by
  refine ⟨hv, hr, hd, history, fun t ht => (r.steps.click t ht).adapter, ?_⟩
  apply transfer_projection r run (stockOutside R) rec.outside _ ok
  intro t ht
  rw [stockOutside, dif_pos ht]
  exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).2.2.1

/-- A supplied head run with coherent receipts admits an O4 record. -/
theorem answer_producer (r : RetainedRun R) (hE : ∃ π, 0 < habit.weight π)
    (hLower : ∃ π, 0 < c.2.e.weight π) (history : ValidStack [r.ledger])
    (ok : RunAnswerOk P.field 0 r.ledger (stockOutside R)) :
    ∃ rec : LifecycleRecord ι, AnswerRuleOk r 0 rec := by
  obtain ⟨rec, hv, hr, hd⟩ := u8 R hE hLower
  exact ⟨rec, of_records r 0 hv hr hd ⟨[], .first history⟩ ok⟩

/-- Two supplied consecutive actual runs admit checked records for the same
stack, with the raw O3 carry and the independently checked request carry. -/
theorem answer_producer_stack (r : RetainedRun R) (next : RetainedRun R')
    (hE : ∃ π, 0 < habit.weight π) (hLower : ∃ π, 0 < c.2.e.weight π)
    (history : ValidConsecutive r next)
    (ok : RunAnswerOk P.field 0 r.ledger (stockOutside R))
    (ok' : RunAnswerOk P.field 1 next.ledger (stockOutside R')) :
    ∃ rec rec' : LifecycleRecord ι, OutsideKindRecord.ValidStack [rec, rec'] ∧
      AnswerRuleOk r 0 rec ∧ AnswerRuleOk next 1 rec' := by
  obtain ⟨rec, rec', hs, hr, hr', hd, hd'⟩ := u8_stack R hE hLower R' history.1
  have hfirst : ValidStack [r.ledger] :=
    let hh := stack_pair.mp history.2
    ⟨hh.1, hh.2.1, trivial⟩
  exact ⟨rec, rec', hs, of_records r 0 (hs.1 rec (by simp)) hr hd ⟨[], .first hfirst⟩ ok,
    of_records next 1 (hs.1 rec' (by simp)) hr' hd' ⟨_, .second r history⟩ ok'⟩

private theorem RetainedRun.active_event (r : RetainedRun R) (t : Fin 2)
    (ht : t.val ≤ R.stock.halt.stop) : ∃ e : Event ι,
    r.ledger.events.slot t = some e ∧ e.receipt = r.receipt t ht ∧
    e.facts = (r.steps.click t ht).record.facts := by
  fin_cases t
  · exact ⟨r.ledger.events.first, rfl, rfl, rfl⟩
  · have hOne : 0 < R.stock.halt.stop := ht
    simp [RunEvents.slot, RetainedRun.ledger, TypedSteps.events, hOne]

/-- A nonempty outside input has a retained answer for a particular earlier
issuance. The witness survives consumption along the checked history of this
stack, up to but not including the current step. -/
theorem outside_has_pending_request {r : RetainedRun R} {run : Nat} {rec : LifecycleRecord ι}
    (ok : AnswerRuleOk r run rec) (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop)
    (supplied : (rec.outside t).isSome) :
    ∃ (priorSteps : List (LedgerStep ι)) (pending : Ledger) (x : AnswerReceipt ι)
        (p : PendingRequest),
      LedgerHistory r run priorSteps ∧ r.ledger.onEntry run t = some pending ∧
      r.receipt t ht = some x ∧ rec.outside t = some (numberedAnswer x.answer) ∧
      p ∈ pending ∧ p.key = x.forRequest ∧ P.field.residual x.answer.1 = p.key.residual ∧
      IssuedAndUnconsumed p (r.ledger.events.earlier run t priorSteps) := by
  obtain ⟨priorSteps, history⟩ := ok.2.2.2.1
  obtain ⟨event, hslot, hr, _⟩ := r.active_event t ht
  obtain ⟨pending, after, hentry, hcheck, hnext⟩ := ok.2.2.2.2.2.at t hslot
  cases h : event.receipt with
  | none => simp [hcheck.1, h] at supplied
  | some x =>
    obtain ⟨p, hp, hk⟩ := request_of_advance h hnext
    refine ⟨priorSteps, pending, x, p, history, hentry, hr.symm.trans h, ?_, hp, hk,
      (hcheck.2 x h).2.1.trans (congrArg RequestKey.residual hk.symm), ?_⟩
    · simp [hcheck.1, h]
    · exact (r.ledger.entry_trace run t history.trace hentry).issued_and_unconsumed hp

/-- With no independent answer receipt the rule forbids an outside input,
and the existing O3 lemma rules out A/C credit at that step. -/
theorem no_receipt_no_outside_credit {r : RetainedRun R} {run : Nat} {rec : LifecycleRecord ι}
    (ok : AnswerRuleOk r run rec) (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop)
    (noneReceived : r.receipt t ht = none) (s : Fin (UpperStateN ι)) (o : Fin (ReplyN ι)) :
    rec.outside t = none ∧ rec.aTerm t false s o = 0 ∧ rec.vec t false o = 0 := by
  obtain ⟨event, hslot, hr, _⟩ := r.active_event t ht
  obtain ⟨_, _, _, hcheck, _⟩ := ok.2.2.2.2.2.at t hslot
  have hn : rec.outside t = none := by simp [hcheck.1, hr, noneReceived]
  have hrRecord := ok.2.1
  have he := (hrRecord.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).2.2.1
  exact ⟨hn, plant_none_no_count R ok.2.1 t ht (he.symm.trans hn) s o⟩

end ActualRun

section ProjectionTests

open LifecycleTurn.Examples (observedClick obs)

private def fieldR : UpperField Unit Unit Unit :=
  ⟨fun _ => (), fun _ => "r", fun _ => (), fun _ => "benefit", fun _ => "revision"⟩
private def reply : AnswerReceipt Unit := ⟨issued.key, ((), .holds)⟩
private noncomputable def outsideReply : Fin 2 → Option (Supplied (Fin (ReplyN Unit))) :=
  fun _ => some (numberedAnswer ((), .holds))
private def readingR : Event Unit :=
  ⟨observedClick, (by intro id req ending h; cases h), some reply⟩
private def answering : Event Unit := { quiet with receipt := some reply }
private def projectionFirst : RunLedger Unit := ⟨returningRun, [], [issued]⟩
private def projectionSecond : RunLedger Unit := ⟨⟨answering, none⟩, [issued], []⟩

/-- Projection (i): even the correctly numbered vector cannot authorize a
receipt when there is no outstanding request. -/
theorem projection_no_request_refused : ¬ StepAnswerOk fieldR answering [] (outsideReply 0) := by
  intro h
  have bad := (h.2 reply rfl).1
  change "r" ∈ ([] : List ResidualId) at bad
  exact List.not_mem_nil bad

/-- Projection (ii): the validly numbered, pending answer collides with the
lower click's actual typed instrument reading for `r`. -/
theorem projection_same_reading_refused : ¬ StepAnswerOk fieldR readingR [issued] (outsideReply 0) := by
  intro h
  have hex := ((h.2 reply rfl).2.2).1
    (obs (3/5) (by norm_num) (by norm_num)) rfl
  exact hex rfl

/-- Projection (iii): absence of a retained receipt forbids a supplied vector. -/
theorem projection_none_outside_refused : ¬ StepAnswerOk fieldR quiet [] (outsideReply 0) := by
  intro h
  have bad := h.1
  change some (numberedAnswer ((), .holds)) = none at bad
  cases bad

/-- Projection (iv): a first step consumes the only request. Reusing that
receipt at step one cannot be credited, even using the same vector. -/
theorem projection_double_credit_refused : ¬ RunAnswerOk fieldR 1
    (⟨⟨answering, some answering⟩, [issued], []⟩ : RunLedger Unit) outsideReply := by
  intro h
  have bad := h.2.2
  change (none : Option Ledger) = some [] at bad
  cases bad

/-- Positive projection: the typed return at run zero issues the request; run
one credits the independent answer once. This is not an O3 lifecycle run. -/
theorem projection_answer_accepted :
    ValidStack [projectionFirst, projectionSecond] ∧
      RunAnswerOk fieldR 0 projectionFirst (fun _ => none) ∧
      RunAnswerOk fieldR 1 projectionSecond outsideReply := by
  refine ⟨stack_pair.mpr ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_⟩, ?_, rfl⟩
    · intro x hx; cases hx
    · intro second hs; cases hs
  · refine ⟨⟨rfl, ?_⟩, ?_, rfl⟩
    · intro x hx
      have he : some reply = some x := hx
      cases he
      refine ⟨?_, rfl, ?_⟩
      · change "r" ∈ ["r"]
        exact List.mem_cons_self
      · constructor
        · intro o ho
          cases ho
          decide
        · rintro other crumb (ho | ho)
          · cases ho
          · cases ho
            decide
    · intro second hs; cases hs

end ProjectionTests

#print axioms numberedAnswer
#print axioms AnswerRuleOk
#print axioms answer_producer
#print axioms answer_producer_stack
#print axioms outside_has_pending_request
#print axioms no_receipt_no_outside_credit
#print axioms projection_no_request_refused
#print axioms projection_same_reading_refused
#print axioms projection_none_outside_refused
#print axioms projection_double_credit_refused
#print axioms projection_answer_accepted

end DarkTower.WarMachine.LifecycleAnswerRule
