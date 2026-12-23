import DarkTower.WarMachine.LifecycleClickRecordTol

/-! # O4 on a supplied outside-kind record

The active slots, lower attachments, and upper enacted index come from the
record. The answer ledger is checked against independently retained receipts,
never inferred from the numeric outside vector. None of these checks is an
existence theorem for a record or an enclosure of an ideal run. -/

namespace DarkTower.WarMachine.LifecycleAnswerRuleRec

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleUpper LifecycleUpperOperator LifecycleUpperOutside LifecycleAnswerRule
open LifecycleClickRecordTol LifecycleClickModelD LifecycleClickModel LifecycleClickLevel LifecycleTurn LifecycleTurnModel
open LifecycleCountSlice LifecycleCountSliceGeneral OutsideKindEnactedB OutsideKindRecord

set_option autoImplicit false

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

/-- The upper step is active exactly through `upper.core.stop`, including zero. -/
abbrev Active (upper : LifecycleRecord ι) (t : Fin 2) : Prop := t.val ≤ upper.core.stop.val

abbrev Trials (upper : LifecycleRecord ι) := ∀ t : Fin 2, Active upper t → ClickTrial

/-- The reference handed prior is the lower record's handed prior itself.
Thus there is just one ε comparison to the computed descent, not a sum of
independent trial/table and descent residuals. -/
structure TypedStepsRec (F : UpperField ι M Bn) (ε : ℝ) (upper : LifecycleRecord ι)
    (trial : Trials upper) where
  valid : upper.ValidWithin ε
  cap : DeclaredTol epsilonMax ε
  click : ∀ t ht, TypedClickRec (trial t ht) ε
  stored_lower : ∀ t ht, upper.lower t = some (click t ht).record.trialRecord
  handed : ∀ t ht, (click t ht).record.trialRecord.dHanded = some (trial t ht).gen.model.q₀
  chosen : ∀ ht : Active upper 1, ∃ (u : Fin (UpperActionN ι)) (boxes : ActionBoxes (UpperActionN ι)),
    upper.enacted = some u ∧ boxes.Certified (some u) ∧ EnclosesUpperChoice upper.core boxes u ∧
      ClickWorksOnChosen F ((Fintype.equivFin ι).symm u) (click 1 ht).record.facts

variable {F : UpperField ι M Bn} {ε : ℝ} {upper upper' : LifecycleRecord ι}
  {trial : Trials upper} {trial' : Trials upper'}

theorem TypedStepsRec.capped (T : TypedStepsRec F ε upper trial) : upper.ValidCapped epsilonMax ε :=
  ⟨T.cap, T.valid⟩

/-- The existing generic descent fixture passes numeric validity at the gap,
but the same record fails the cap. This is not a typed lifecycle stack. -/
theorem existing_descent_gap_refused :
    ∃ (below : RecLevel 1) (R : Record below 1 1 1 1 1 1),
      R.ValidWithin (1/50) ∧ ¬ R.ValidCapped epsilonMax (1/50) :=
  ⟨_, _, ToleranceExamples.descent_at_gap, fun h => gap_over_cap h.1⟩

/-- The cap rejects this tolerance even when `ValidWithin` is supplied. -/
theorem typed_steps_gap_refused {tr : Trials upper} (h : upper.ValidWithin (1/50)) :
    upper.ValidWithin (1/50) ∧ ¬ Nonempty (TypedStepsRec F (1/50) upper tr) := by
  refine ⟨h, ?_⟩
  rintro ⟨T⟩
  exact gap_over_cap T.cap

theorem TypedStepsRec.handed_descent (T : TypedStepsRec F ε upper trial)
    (t : Fin 2) (ht : Active upper t) :
    ∃ d, upper.handedFor t = some d ∧ ∀ s,
      |(trial t ht).gen.model.q₀ s - ∑ o, upper.link.toState (upper.whole o true) s * d o| ≤ ε := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (T.valid.handed_some t (Fin.le_def.mpr ht))
  obtain ⟨d₁, h₁, he⟩ := T.valid.descend t _ d (T.stored_lower t ht) hd
  have hq : d₁ = (trial t ht).gen.model.q₀ := Option.some.inj (h₁.symm.trans (T.handed t ht))
  exact ⟨d, hd, hq ▸ he⟩

/-- The adapter's input is exactly the lower record's handed prior, which is
also the reference trial's q₀ under the recorded state encoding. -/
theorem TypedStepsRec.incoming_matches_trial (T : TypedStepsRec F ε upper trial)
    (t : Fin 2) (ht : Active upper t) (s : SliceState) :
    (T.click t ht).incoming.p s =
      (trial t ht).gen.model.q₀ ((T.click t ht).record.stateIndex (stateEquiv s)) := by
  obtain ⟨d, hd, he⟩ := (T.click t ht).handedModel
  rw [he, Option.some.inj (hd.symm.trans (T.handed t ht))]

/-- The exact link statement for a stack. `hRows` identifies the linked outcome
projection of the stored upper `handedFor` row with the one-kind lifecycle
link applied to `P`. `hExact` is exact descent, not the positive-ε bound
provided by `handed_descent`. -/
theorem TypedStepsRec.before_of_exact_descent (T : TypedStepsRec F ε upper trial)
    (t : Fin 2) (ht : Active upper t) (counts : UpperCounts) (P : UpperObservation ι → ℝ)
    (b : ℚ) (hP : ∀ o, 0 ≤ P o) (hSum : ∑ o, P o = 1) (hb : (b : ℝ) = predictedHolds P)
    {d : Fin (WholeN ι) → ℝ} (hd : upper.handedFor t = some d)
    (hExact : ∀ i, (trial t ht).gen.model.q₀ i = ∑ o, upper.link.toState (upper.whole o true) i * d o)
    (hRows : ∀ s : SliceState,
      (∑ o, upper.link.toState (upper.whole o true) ((T.click t ht).record.stateIndex (stateEquiv s)) * d o) =
        ∑ o, toLowerState counts o s * P o) :
    ((T.click t ht).record.facts.before.claimBelief (T.click t ht).record.facts.selectedAction.residual : ℝ) =
      (2 * counts.leak + (1 - counts.leak) * (b : ℝ)) / (1 + 3 * counts.leak) := by
  apply (T.click t ht).before_of_exact_descent counts P b hP hSum hb
  intro s
  rw [T.incoming_matches_trial t ht s, hExact, hRows]

/-- A record-side `ExecutionRec` is available exactly at the active step one.
No ideal stock run is constructed. -/
theorem TypedStepsRec.toExecutionRec (P : LifecycleUpperTransitions.Setup ι M Bn)
    (T : TypedStepsRec P.field ε upper trial) (ht : Active upper 1) :
    ∃ u, Nonempty (ExecutionRec P (trial 1 ht) ε upper (T.click 1 ht).record.trialRecord u) := by
  obtain ⟨u, boxes, hu, hc, he, hw⟩ := T.chosen ht
  exact ⟨u, ⟨⟨T.valid, T.stored_lower 1 ht, boxes, hc, he, hu, T.click 1 ht, rfl,
    (T.click 1 ht).adapter.2.2.2.2.2.1, hw⟩⟩⟩

/-- The issued request is obtained from this click's checked return, not from
its receipt or a ledger claim. -/
def TypedStepsRec.event (T : TypedStepsRec F ε upper trial)
    (receipt : ∀ t, Active upper t → Option (AnswerReceipt ι)) (t : Fin 2) (ht : Active upper t) : Event ι :=
  let click := T.click t ht
  ⟨click.record.facts, fun _ _ _ hout => by
    have hm := click.adapter.2.2.2.2.2.2.1
    unfold LifecycleClickModelD.ModelOutcomeObligationsD at hm
    rw [hout] at hm
    exact hm.1, receipt t ht⟩

def TypedStepsRec.events (T : TypedStepsRec F ε upper trial)
    (receipt : ∀ t, Active upper t → Option (AnswerReceipt ι)) : RunEvents ι :=
  ⟨T.event receipt 0 (Nat.zero_le _),
    if ht : Active upper 1 then some (T.event receipt 1 ht) else none⟩

structure RetainedRunRec (F : UpperField ι M Bn) (ε : ℝ) (upper : LifecycleRecord ι)
    (trial : Trials upper) where
  steps : TypedStepsRec F ε upper trial
  receipt : ∀ t, Active upper t → Option (AnswerReceipt ι)
  incoming : Ledger
  final : Ledger

def RetainedRunRec.ledgerRec (r : RetainedRunRec F ε upper trial) : RunLedger ι :=
  ⟨r.steps.events r.receipt, r.incoming, r.final⟩

/-- Consecutiveness is the exact numeric record carry and the checked request
carry at the actual pair index. Only the head pair starts empty. -/
def ValidConsecutiveRec (first : RetainedRunRec F ε upper trial)
    (second : RetainedRunRec F ε upper' trial') (run : Nat := 0) : Prop :=
  ValidStackWithin ε [upper, upper'] ∧ ValidPairAt run first.ledgerRec second.ledgerRec

theorem ValidConsecutiveRec.carry {first : RetainedRunRec F ε upper trial}
    {second : RetainedRunRec F ε upper' trial'} (h : ValidConsecutiveRec first second) :
    first.incoming = [] ∧ second.incoming = first.final :=
  let hp := stack_pair.mp h.2
  ⟨hp.1, hp.2.2.1⟩

/-- The head starts empty. A successor inherits its predecessor's checked
history and extends its reverse-chronological trace at the actual run index. -/
inductive LedgerHistoryRec :
    {record : LifecycleRecord ι} → {tr : Trials record} →
    RetainedRunRec F ε record tr → Nat → List (LedgerStep ι) → Prop where
  | first {record : LifecycleRecord ι} {tr : Trials record} {r : RetainedRunRec F ε record tr} :
      LifecycleAnswerRule.ValidStack [r.ledgerRec] → LedgerHistoryRec r 0 []
  | next {record : LifecycleRecord ι} {tr : Trials record} {r : RetainedRunRec F ε record tr}
      {prev : LifecycleRecord ι} {prevTrial : Trials prev}
      (before : RetainedRunRec F ε prev prevTrial) {run : Nat} {past : List (LedgerStep ι)} :
      LedgerHistoryRec before run past → ValidConsecutiveRec before r run →
      LedgerHistoryRec r (run + 1) (before.ledgerRec.events.history run past)

theorem LedgerHistoryRec.second {r : RetainedRunRec F ε upper trial}
    (before : RetainedRunRec F ε upper' trial') (h : ValidConsecutiveRec before r) :
    LedgerHistoryRec r 1 (before.ledgerRec.events.history 0 []) := by
  have hs := stack_pair.mp h.2
  exact .next before (.first ⟨hs.1, hs.2.1, trivial⟩) h

def LedgerOriginRec (r : RetainedRunRec F ε upper trial) (run : Nat) : Prop :=
  ∃ priorSteps, LedgerHistoryRec r run priorSteps

theorem LedgerHistoryRec.trace {r : RetainedRunRec F ε upper trial} {run : Nat}
    {priorSteps : List (LedgerStep ι)} (hh : LedgerHistoryRec r run priorSteps) :
    LedgerTrace priorSteps r.incoming := by
  induction hh with
  | @first _ _ currentRun h =>
    change LedgerTrace [] currentRun.ledgerRec.incoming
    rw [h.1]
    exact .empty
  | @next _ _ current _ _ before run past history seam ih =>
    obtain ⟨hf, hc, _⟩ := seam.2.fold_carry
    change LedgerTrace (before.ledgerRec.events.history run past) current.ledgerRec.incoming
    rw [hc]
    exact before.ledgerRec.events.fold_trace run ih hf

/-- Supplied triples can reach run two without renumbering either predecessor.
This establishes an origin only; answer validity still checks the current receipts. -/
theorem run_two_history_rec {last : LifecycleRecord ι} {lastTrial : Trials last}
    (before₀ : RetainedRunRec F ε upper trial) (before₁ : RetainedRunRec F ε upper' trial')
    (r : RetainedRunRec F ε last lastTrial) (h₀ : ValidConsecutiveRec before₀ before₁)
    (h₁ : ValidConsecutiveRec before₁ r 1) :
    LedgerHistoryRec r 2 (before₁.ledgerRec.events.history 1 (before₀.ledgerRec.events.history 0 [])) :=
  .next before₁ (.second before₀ h₀) h₁

/-- The old pair-only history, retained privately just as a regression witness. -/
private inductive PairOnlyHistoryRec (r : RetainedRunRec F ε upper trial) : Nat → List (LedgerStep ι) → Prop where
  | first : LifecycleAnswerRule.ValidStack [r.ledgerRec] → PairOnlyHistoryRec r 0 []
  | second {prev : LifecycleRecord ι} {prevTrial : Trials prev}
      (before : RetainedRunRec F ε prev prevTrial) : ValidConsecutiveRec before r →
      PairOnlyHistoryRec r 1 (before.ledgerRec.events.history 0 [])

private theorem pair_only_refuses_run_two (r : RetainedRunRec F ε upper trial) :
    ¬ ∃ past, PairOnlyHistoryRec r 2 past := by
  rintro ⟨_, h⟩
  cases h

theorem RetainedRunRec.active_event (r : RetainedRunRec F ε upper trial) (t : Fin 2)
    (ht : Active upper t) : ∃ e : Event ι,
    r.ledgerRec.events.slot t = some e ∧ e.receipt = r.receipt t ht ∧
      e.facts = (r.steps.click t ht).record.facts := by
  fin_cases t
  · exact ⟨r.ledgerRec.events.first, rfl, rfl, rfl⟩
  · exact ⟨r.steps.event r.receipt 1 ht, by simp [RunEvents.slot, ledgerRec, TypedStepsRec.events, ht], rfl, rfl⟩

/-- A kept numeric record, checked typed clicks (in the carrier), declared
rates, anchored ledger, and independent receipt comparison. The ℝ outside
vector is used only in exact equality to a numbered point (rational 0/1) or
absence; it never supplies the receipt identity. -/
def AnswerRuleOkRec (r : RetainedRunRec F ε upper trial) (run : Nat) : Prop :=
  upper.DeclaredRates declaredRates ∧ LedgerOriginRec r run ∧
    RunAnswerOk F run r.ledgerRec upper.outside

theorem transfer_projection_rec (r : RetainedRunRec F ε upper trial) (run : Nat)
    (before after : Fin 2 → Option (Supplied (Fin (ReplyN ι))))
    (eqOn : ∀ t, Active upper t → after t = before t)
    (ok : RunAnswerOk F run r.ledgerRec before) : RunAnswerOk F run r.ledgerRec after := by
  refine ⟨?_, ?_, ok.2.2⟩
  · rw [eqOn 0 (Nat.zero_le _)]; exact ok.1
  · intro second hs
    have ht : Active upper 1 := by
      by_contra hn
      change (if h : Active upper 1 then some (r.steps.event r.receipt 1 h) else none) = some second at hs
      rw [dif_neg hn] at hs
      cases hs
    rw [eqOn 1 ht]
    exact ok.2.1 second hs

theorem of_records_rec (r : RetainedRunRec F ε upper trial) (run : Nat)
    (hd : upper.DeclaredRates declaredRates) (history : LedgerOriginRec r run)
    (ok : RunAnswerOk F run r.ledgerRec upper.outside) : AnswerRuleOkRec r run := ⟨hd, history, ok⟩

/-- Package the O4 proof on its supplied record; do not produce a new numeric
record or claim that suitable typed evidence exists for some run. -/
theorem answer_producer_rec (r : RetainedRunRec F ε upper trial)
    (hd : upper.DeclaredRates declaredRates) (history : LifecycleAnswerRule.ValidStack [r.ledgerRec])
    (ok : RunAnswerOk F 0 r.ledgerRec upper.outside) : AnswerRuleOkRec r 0 :=
  of_records_rec r 0 hd ⟨[], .first history⟩ ok

theorem answer_producer_stack_rec (r : RetainedRunRec F ε upper trial)
    (next : RetainedRunRec F ε upper' trial') (hd : upper.DeclaredRates declaredRates)
    (hd' : upper'.DeclaredRates declaredRates) (history : ValidConsecutiveRec r next)
    (ok : RunAnswerOk F 0 r.ledgerRec upper.outside) (ok' : RunAnswerOk F 1 next.ledgerRec upper'.outside) :
    ValidStackWithin ε [upper, upper'] ∧ AnswerRuleOkRec r 0 ∧ AnswerRuleOkRec next 1 := by
  have hs := stack_pair.mp history.2
  exact ⟨history.1, answer_producer_rec r hd ⟨hs.1, hs.2.1, trivial⟩ ok,
    of_records_rec next 1 hd' ⟨_, .second r history⟩ ok'⟩

-- O4's analogous helper is private. This is a proof on the same projection,
-- not a separate implementation of the ledger fold.
omit [Nonempty ι] in
private theorem projected_at {run : Nat} {r : RunLedger ι}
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
    exact ⟨pending, r.final, by simpa [RunLedger.onEntry] using ha, ho,
      by simpa [RunEvents.fold, ha, hs] using ok.2.2⟩

theorem outside_has_pending_request_rec {r : RetainedRunRec F ε upper trial} {run : Nat}
    (ok : AnswerRuleOkRec r run) (t : Fin 2) (ht : Active upper t) (supplied : (upper.outside t).isSome) :
    ∃ (priorSteps : List (LedgerStep ι)) (pending : Ledger) (x : AnswerReceipt ι) (p : PendingRequest),
      LedgerHistoryRec r run priorSteps ∧ r.ledgerRec.onEntry run t = some pending ∧
      r.receipt t ht = some x ∧ upper.outside t = some (numberedAnswer x.answer) ∧
      p ∈ pending ∧ p.key = x.forRequest ∧ F.residual x.answer.1 = p.key.residual ∧
      IssuedAndUnconsumed p (r.ledgerRec.events.earlier run t priorSteps) := by
  obtain ⟨priorSteps, hhistory⟩ := ok.2.1
  obtain ⟨event, hslot, hr, _⟩ := r.active_event t ht
  obtain ⟨pending, after, hentry, hcheck, hnext⟩ := projected_at ok.2.2 t hslot
  cases h : event.receipt with
  | none => simp [hcheck.1, h] at supplied
  | some x =>
    have existsKey : ∃ p ∈ pending, p.key = x.forRequest := by
      by_contra hh
      push Not at hh
      rw [advance_absent run t event pending x h hh] at hnext
      cases hnext
    obtain ⟨p, hp, hk⟩ := existsKey
    exact ⟨priorSteps, pending, x, p, hhistory, hentry, hr.symm.trans h, by simp [hcheck.1, h],
      hp, hk, (hcheck.2 x h).2.1.trans (congrArg RequestKey.residual hk.symm),
      (r.ledgerRec.entry_trace run t hhistory.trace hentry).issued_and_unconsumed hp⟩

/-- No receipt means no outside input and zero outside A/C *terms*. This does
not turn the ε bound on stored learning residuals into exact count equality. -/
theorem no_receipt_no_outside_credit_rec {r : RetainedRunRec F ε upper trial} {run : Nat}
    (ok : AnswerRuleOkRec r run) (t : Fin 2) (ht : Active upper t) (hn : r.receipt t ht = none)
    (s : Fin (UpperStateN ι)) (o : Fin (ReplyN ι)) :
    upper.outside t = none ∧ upper.aTerm t false s o = 0 ∧ upper.vec t false o = 0 := by
  obtain ⟨event, hslot, hr, _⟩ := r.active_event t ht
  obtain ⟨_, _, _, hcheck, _⟩ := projected_at ok.2.2 t hslot
  have hnone : upper.outside t = none := by simp [hcheck.1, hr, hn]
  exact ⟨hnone, upper.absent_aTerm t hnone s o, upper.absent_vec t hnone o⟩

section StockBridge

variable [DecidableEq M]
  {P : LifecycleUpperTransitions.Setup ι M Bn}
  {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι))}
  {h h' : HandedDown (Fin (UpperStateN ι))}
  {R : Run (setup P d d_pos habit replyPrior) c h}
  {R' : Run (setup P d d_pos habit replyPrior) c' h'}

private noncomputable def referenceTrial {c₀ : SliceTables} {β : PolicyTemperature}
    {h₀ : HandedDown (Fin StateN)} (_ : ClickRun c₀ β h₀) : ClickTrial :=
  c₀.trialOf β Nat.one_pos (some h₀)

private def hasHabit {c₀ : SliceTables} {β : PolicyTemperature} {h₀ : HandedDown (Fin StateN)}
    (_ : ClickRun c₀ β h₀) : Prop := ∃ π, 0 < c₀.e.weight π

/-- Extra witnesses at the exact endpoint. `TypedSteps` supplies the old
adapter and trial correspondence, but supplies neither a rational table
representation nor interval boxes, and it is not itself an upper attachment. -/
structure StockAttachment (T : TypedSteps R) (upper : LifecycleRecord ι) where
  valid : upper.Valid
  records : upper.Records R
  habits : ∀ (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop), hasHabit (R.stock.run t.val ht).1
  rational : ∀ t ht, RationalDecisionTables (T.click t ht).record
  lowerBoxes : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → ActionBoxes ActionN
  lowerCertified : ∀ t ht, CertifiedClick (T.click t ht).record (lowerBoxes t ht)
  scalarPrior : ∀ t ht, ScalarPriorRecord (T.click t ht).record
  upperCertified : ∀ ht : 0 < R.stock.halt.stop, ∃ B : ActionBoxes (UpperActionN ι),
    B.Certified (some (R.stock.halt.turn 0 ht).action) ∧
      EnclosesUpperChoice upper.core B (R.stock.halt.turn 0 ht).action

def StockAttachment.active {T : TypedSteps R} (A : StockAttachment T upper)
    (t : Fin 2) (ht : Active upper t) : t.val ≤ R.stock.halt.stop := A.records.2.1 ▸ ht

noncomputable def StockAttachment.trials {T : TypedSteps R} (A : StockAttachment T upper) : Trials upper :=
  fun t ht => referenceTrial (R.stock.run t.val (A.active t ht)).1

noncomputable def typedSteps_to_rec (T : TypedSteps R) {upper : LifecycleRecord ι}
    (A : StockAttachment T upper) : TypedStepsRec P.field 0 upper A.trials where
  valid := upper.valid_iff_validWithin_zero.mp A.valid
  cap := declaredTol_zero
  click := fun t ht => typedClick_to_rec P (T.click t (A.active t ht))
    (A.habits t (A.active t ht)) (A.rational t (A.active t ht))
    (A.lowerBoxes t (A.active t ht)) (A.lowerCertified t (A.active t ht)) (A.scalarPrior t (A.active t ht))
  stored_lower := fun t ht => T.stored_lower A.records t (A.active t ht)
  handed := fun t ht => by
    change (T.click t (A.active t ht)).record.trialRecord.dHanded = _
    rw [(T.click t (A.active t ht)).stored]
    rfl
  chosen := fun ht => by
    have h₁ : 0 < R.stock.halt.stop := A.active 1 ht
    obtain ⟨boxes, hb, he⟩ := A.upperCertified h₁
    refine ⟨(R.stock.halt.turn 0 h₁).action, boxes, ?_, hb, he, T.chosen h₁⟩
    rw [A.records.1.2, OutsideKindEnactedB.action, dif_pos h₁]

noncomputable def retainedRun_to_rec (r : RetainedRun R) (A : StockAttachment r.steps upper) :
    RetainedRunRec P.field 0 upper A.trials :=
  ⟨typedSteps_to_rec r.steps A, fun t ht => r.receipt t (A.active t ht), r.incoming, r.final⟩

/-- Exactly the original event facts, receipt identities and ledger claims,
reindexed along the explicit stop identity from `Records`. -/
theorem ledgerRec_to_rec (r : RetainedRun R) (A : StockAttachment r.steps upper) :
    (retainedRun_to_rec r A).ledgerRec = r.ledger := by
  unfold retainedRun_to_rec RetainedRunRec.ledgerRec RetainedRun.ledger
  congr 1
  unfold TypedStepsRec.events TypedSteps.events
  congr 1
  by_cases ht : Active upper 1
  · have hs : 0 < R.stock.halt.stop := A.active 1 ht
    rw [dif_pos ht, dif_pos hs]
    rfl
  · have hs : ¬ 0 < R.stock.halt.stop := by simpa [Active, A.records.2.1] using ht
    rw [dif_neg ht, dif_neg hs]

theorem consecutive_to_rec {r : RetainedRun R} {next : RetainedRun R'}
    (ok : ValidConsecutive r next) (A : StockAttachment r.steps upper)
    (A' : StockAttachment next.steps upper') (carry : upper.Carries upper') :
    ValidConsecutiveRec (retainedRun_to_rec r A) (retainedRun_to_rec next A') := by
  refine ⟨⟨?_, by simpa using carry⟩, ?_⟩
  · intro rec hrec
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrec
    rcases hrec with he | he
    · rw [he]; exact upper.valid_iff_validWithin_zero.mp A.valid
    · rw [he]; exact upper'.valid_iff_validWithin_zero.mp A'.valid
  · simpa only [ledgerRec_to_rec] using ok.2

/-- Reuse the stock acceptance check once the historical records have been
attached. `consecutive_to_rec` transports the stock ledger check when a raw
record carry is supplied; the stock history does not provide rational/box
witnesses for previous steps. -/
theorem answerRule_to_rec {r : RetainedRun R} {run : Nat} (ok : AnswerRuleOk r run upper)
    (A : StockAttachment r.steps upper) (history : LedgerOriginRec (retainedRun_to_rec r A) run) :
    AnswerRuleOkRec (retainedRun_to_rec r A) run := by
  refine of_records_rec _ _ ok.2.2.1 history ?_
  simpa only [ledgerRec_to_rec] using ok.2.2.2.2.2

theorem answerRule_first_to_rec {r : RetainedRun R} (ok : AnswerRuleOk r 0 upper)
    (A : StockAttachment r.steps upper) : AnswerRuleOkRec (retainedRun_to_rec r A) 0 := by
  obtain ⟨_, hh⟩ := ok.2.2.2.1
  cases hh with
  | first hs =>
    exact answerRule_to_rec ok A ⟨[], .first (by simpa only [ledgerRec_to_rec] using hs)⟩

theorem answerRule_second_to_rec {r : RetainedRun R} {next : RetainedRun R'}
    (ok : AnswerRuleOk next 1 upper') (history : ValidConsecutive r next)
    (A : StockAttachment r.steps upper) (A' : StockAttachment next.steps upper')
    (carry : upper.Carries upper') : AnswerRuleOkRec (retainedRun_to_rec next A') 1 :=
  answerRule_to_rec ok A' ⟨_, .second (retainedRun_to_rec r A) (consecutive_to_rec history A A' carry)⟩

end StockBridge

section Plants

/-- The mutation changes the numeric outside slot but supplies no independent
receipt. This is rejected even if an ε check passes elsewhere. -/
theorem without_receipt_refused (r : RetainedRunRec F ε upper trial) (run : Nat) (t : Fin 2)
    (ht : Active upper t) (hr : r.receipt t ht = none) (ho : (upper.outside t).isSome)
    (s : Fin (UpperStateN ι)) (o : Fin (ReplyN ι)) :
    ¬ AnswerRuleOkRec r run := by
  intro ok
  have hnone := (no_receipt_no_outside_credit_rec ok t ht hr s o).1
  simp [hnone] at ho

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem earlier_issuance {p : PendingRequest} {past : List (LedgerStep ι)}
    (h : IssuedAndUnconsumed p past) : ∃ s ∈ past, p ∈ issue s.run s.step s.event [] := by
  induction h with
  | @issued s prior hs => exact ⟨s, List.mem_cons_self, hs⟩
  | @kept s priorSteps prior remaining ht hr hm hu ih =>
    obtain ⟨z, hz, hp⟩ := ih
    exact ⟨z, List.mem_cons_of_mem s hz, hp⟩

/-- A correctly supplied point for a receipt still cannot authorize credit if
no checked prior slot ever issued that key. -/
theorem never_issued_refused (r : RetainedRunRec F ε upper trial) (run : Nat) (t : Fin 2)
    (ht : Active upper t) (x : AnswerReceipt ι) (hr : r.receipt t ht = some x)
    (ho : upper.outside t = some (numberedAnswer x.answer))
    (noIssue : ∀ past, LedgerHistoryRec r run past →
      ∀ s ∈ r.ledgerRec.events.earlier run t past, ∀ p ∈ issue s.run s.step s.event [],
        p.key ≠ x.forRequest) : ¬ AnswerRuleOkRec r run := by
  intro ok
  obtain ⟨past, _, y, p, hhist, _, hy, _, _, hkey, _, hu⟩ :=
    outside_has_pending_request_rec ok t ht (by simp [ho])
  obtain rfl := Option.some.inj (hy.symm.trans hr)
  obtain ⟨s, hs, hp⟩ := earlier_issuance hu
  exact noIssue past hhist s hs p hp hkey

/-- One pending issuance is consumed at upper step zero. A second application
of that same receipt at step one is rejected, even with the same answer. -/
theorem replay_refused (r : RetainedRunRec F ε upper trial) (run : Nat) (ht : Active upper 1)
    (x : AnswerReceipt ι) (p : PendingRequest) (hk : p.key = x.forRequest)
    (incoming : r.incoming = [p])
    (first : r.receipt 0 (Nat.zero_le _) = some x) (second : r.receipt 1 ht = some x)
    (quiet : ∀ id req ending,
      (r.steps.click 0 (Nat.zero_le _)).record.facts.outcome ≠ .operatorReturn id req ending) :
    ¬ AnswerRuleOkRec r run := by
  intro ok
  obtain ⟨e₀, hslot₀, hr₀, hf₀⟩ := r.active_event 0 (Nat.zero_le _)
  obtain ⟨e₁, hslot₁, hr₁, _⟩ := r.active_event 1 ht
  have hs₀ : r.ledgerRec.events.first = e₀ := by simpa [RunEvents.slot] using hslot₀
  have hs₁ : r.ledgerRec.events.second = some e₁ := by simpa [RunEvents.slot] using hslot₁
  have hi : issue run 0 e₀ [] = [] := by
    unfold issue
    split
    · rename_i id req ending hret
      exact (quiet id req ending (hf₀ ▸ hret)).elim
    all_goals rfl
  have ha : advance run 0 e₀ r.incoming = some [] := by
    simp [advance, hr₀, first, incoming, consume, hk, hi]
  have hb := advance_absent run 1 e₁ [] x (hr₁.trans second) (by simp)
  have hfold := ok.2.2.2.2
  change r.ledgerRec.events.fold run r.incoming = some r.final at hfold
  simp [RunEvents.fold, hs₀, hs₁, ha, hb] at hfold

end Plants

namespace ProjectionExample

-- Infer the existing private fixtures from the public O4-2 witness; do not
-- reconstruct an issuance, choose different slots, or claim numeric records.
private def ledgerOf {first second : RunLedger Unit}
    (_ : LifecycleAnswerRule.ValidStack [first, second]) : RunLedger Unit × RunLedger Unit := ⟨first, second⟩

private def proj := ledgerOf LifecycleAnswerRule.projection_answer_accepted.1

/-- The concrete O4-2 two-run projection still accepts the first issuance and
credits it exactly once in the next run. The checks used here are literally
the projections consumed by `AnswerRuleOkRec`; this is not a full typed upper
stack fixture, nor a full cast. -/
theorem exact_positive_projection :
    ∃ (G : UpperField Unit Unit Unit) (v v' : Fin 2 → Option (Supplied (Fin (ReplyN Unit)))),
      LifecycleAnswerRule.ValidStack [proj.1, proj.2] ∧
        RunAnswerOk G 0 proj.1 v ∧ RunAnswerOk G 1 proj.2 v' :=
  ⟨_, _, _, LifecycleAnswerRule.projection_answer_accepted⟩


private def fieldOf {G : UpperField Unit Unit Unit} {run : Nat} {r : RunLedger Unit}
    {v : Fin 2 → Option (Supplied (Fin (ReplyN Unit)))} (_ : RunAnswerOk G run r v) := G

private def outsideOf {G : UpperField Unit Unit Unit} {run : Nat} {r : RunLedger Unit}
    {v : Fin 2 → Option (Supplied (Fin (ReplyN Unit)))} (_ : RunAnswerOk G run r v) := v

private def projectionField := fieldOf LifecycleAnswerRule.projection_answer_accepted.2.1

/-- At zero, lift the accepted two-run projection when its exact numeric
records and typed attachments are supplied. This proves the record-side
answer rule for those attachments; it does not construct the upper records. -/
theorem exact_positive_record_projection {first second : LifecycleRecord Unit}
    {tr : Trials first} {tr' : Trials second}
    (r : RetainedRunRec projectionField 0 first tr)
    (r' : RetainedRunRec projectionField 0 second tr')
    (lr : r.ledgerRec = proj.1) (lr' : r'.ledgerRec = proj.2)
    (ho : first.outside = outsideOf LifecycleAnswerRule.projection_answer_accepted.2.1)
    (ho' : second.outside = outsideOf LifecycleAnswerRule.projection_answer_accepted.2.2)
    (hd : first.DeclaredRates declaredRates) (hd' : second.DeclaredRates declaredRates)
    (carry : first.Carries second) : AnswerRuleOkRec r 0 ∧ AnswerRuleOkRec r' 1 := by
  have hstack : ValidStackWithin 0 [first, second] := by
    refine ⟨?_, by simpa using carry⟩
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · rw [he]; exact r.steps.valid
    · rw [he]; exact r'.steps.valid
  have hledger : LifecycleAnswerRule.ValidStack [r.ledgerRec, r'.ledgerRec] := by
    rw [lr, lr']; exact LifecycleAnswerRule.projection_answer_accepted.1
  have hanswer : RunAnswerOk projectionField 0 r.ledgerRec first.outside := by
    rw [lr, ho]; exact LifecycleAnswerRule.projection_answer_accepted.2.1
  have hanswer' : RunAnswerOk projectionField 1 r'.ledgerRec second.outside := by
    rw [lr', ho']; exact LifecycleAnswerRule.projection_answer_accepted.2.2
  exact (answer_producer_stack_rec r r' hd hd' ⟨hstack, hledger⟩ hanswer hanswer').2

end ProjectionExample

#print axioms LedgerHistoryRec.second
#print axioms LedgerHistoryRec.trace
#print axioms run_two_history_rec
#print axioms pair_only_refuses_run_two
#print axioms TypedStepsRec.capped
#print axioms existing_descent_gap_refused
#print axioms typed_steps_gap_refused
#print axioms TypedStepsRec.toExecutionRec
#print axioms typedSteps_to_rec
#print axioms retainedRun_to_rec

end DarkTower.WarMachine.LifecycleAnswerRuleRec
