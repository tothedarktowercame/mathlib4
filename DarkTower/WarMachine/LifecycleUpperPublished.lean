import DarkTower.WarMachine.LifecycleAnswerRuleRec

/-! # O5 / U5: published upper belief on supplied records

Under (b), an answer moves the published belief but does not by itself resolve
 the residual; resolution happens at a later click on it, whose prior then
 reflects the answer through the link. Publication is not copied into lower
 `before` and does not replace the legacy lower frame or resolver.

U7 is declared as is (claude-67): `CandidatesAreLive` still calls `NeedsWork`
 on the supplied lower intake state, including non-selected cells. That is not
 a new published-belief reader. No published-backed eligibility option is built.

A.1 reader census (paths and line numbers at the Part A revision; paths are
 under `DarkTower/WarMachine/` unless prefixed `AIF/`):

| Reader | File and lines | Non-selected dependence and published source |
|---|---|---|
| `NeedsWork` (threshold eligibility) | `LifecycleUpper.lean:312–315` | **Yes, directly.** Reads `st.claimBelief r.id` for any residual, with no selected-action guard. No published input. |
| `CandidatesAreLive` (U7, soundness and completeness of upper candidates) | `LifecycleUpper.lean:317–328` | **Yes, via `NeedsWork` twice.** The candidate direction checks each represented residual; the coverage direction checks each residual of each admitted mission. Both use `stateOf` from the intake statement. No published input. This is a statement-level reader; grep found no downstream invocation beyond its definition, not evidence that a runtime candidate builder calls it. |
| Upper selection after a field has been supplied, and lower enactment identity | `LifecycleUpperTransitions.lean:28–53,62–65`; `LifecycleUpperOutside.lean:92–108`; `LifecycleUpper.lean:299–309`; `AIF/StepRecord.lean:342–346` | The selected upper action comes from the stock turn's policy posterior and fixed supplied field. `Setup.test` uses an upper estimate; U6 compares residual identifiers. No direct lookup of lower non-selected scalars; claims about eligibility of that field are a different question, blocked by U7 above. The structural live-field checks in `LiveField.lean:115–118,135–…` check selection against supplied lists/source, not against belief values. |
| Lower bounds/adapter conformance, including actual O4 typed steps | `LifecycleTurn.lean:202–203,212–213`; `LifecycleClickModel.lean:90–91,103–105,125–130,146–154`; `LifecycleCountSliceClick.lean:413–428`; `LifecycleAnswerRule.lean:35–46,562–567` | **Yes, validation.** Before/after bounds quantify over every ID; varying a non-selected cell outside `[0,1]` can change conformance. This is a range check on the legacy scalar state, not a decision using the published posterior. |
| Lower belief transitions, frame and exhaustion | `LifecycleTurn.lean:205–213,267–269,325–329`; `LifecycleClickModel.lean:69–82,95–106`; `LifecycleCountSliceClick.lean:316–332,360–376,402`; `LifecycleTurnPerception.lean:201–245` | **Yes, frame validation.** `ClaimBeliefTransition` and `ModelClaimBeliefTransition` compare all other values before versus after; exhaustion compares all IDs. The Bayes arithmetic itself reads only the observed/selected cell. The count-slice proofs forward that frame; the perception lemmas use the observed cell and its bound. No published input. |
| Split preservation | `LifecycleTurn.lean:290–292`; `LifecycleProperties.lean:310–338` | **Yes, frame specification.** The proposition compares all ID values. `splitResidual` copies the beliefs without inspecting them for a choice; `badSplit` is a negative fixture. No published input. |
| Resolution and non-resolution at a click | `LifecycleTurn.lean:235–244,247–259`; `LifecycleClickModel.lean:86–102` | The clauses take the outcome's `id`; observed obligations bind it to the observation's residual, and boundary validity binds that residual to the selected attempt. In a conforming click this **is the selected value**, not a bystander. An answer alone supplies no lower observed outcome/breadcrumb. No published input. |
| Lower EFE, including local insufficiency | `LifecycleTurnEFE.lean:50–62,177–224`; `LifecycleTurn.lean:196–200`; `LifecycleTurnReturnGround.lean:34–51`; `LifecycleCountSliceStart.lean:251–256` | One scalar `b` for the lower focused slice and the named attempt/return policy scores; no access to a full map of non-selected values. Upper EFE may depend on its own non-focused upper beliefs through the upper model, which is not a read of stale lower `claimBelief`. No published input. |
| Retained representation and rational click checker | `LifecycleClickModel.lean:197–219`; `LifecycleCountSliceClick.lean:153–189,325–328`; `LifecycleClickRecordCheck.lean:88–96,122,170–180,196–208` | Compare the retained prior/posterior to the lower **selected** scalar. These are exact checks with respect to the retained record, not a published belief reader. |
| Reader verdicts | `LifecycleClickReader.lean:988,1140–1173,1180–1225,1250–1277,1290–1294` | Copies before/after belief functions into evidence when supplied; does not evaluate their cells for admission, source, action, boundary or structural ruled verdicts. `.beliefsBounded` and `.modelOutcome` are explicitly `unverifiable` without proof terms, not trust in the stored cells. No published input. |

Ruling R: publication equals the record's stored filtered estimate, not the
 ideal-run posterior or an earlier value from the terminal smoother. At the
 stop the existing run check compares the two numerical fields within ε;
 they agree exactly at ε = 0. No new tolerance is attached to publication.
-/

namespace DarkTower.WarMachine.LifecycleUpperPublished

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleUpper LifecycleUpperOperator LifecycleUpperOutside LifecycleAnswerRuleRec
open LifecycleTurn LifecycleTurnModel LifecycleClickModel OutsideKindEnactedB OutsideKindRecord

set_option autoImplicit false

section Stop

/-- This is the existing stop check, not a relaxation of the exact publication
relation. At positive ε it does not permit replacing the filtered field by
smoothing in a publication. -/
theorem filtered_at_stop_within {nP nS nO nU H : ℕ}
    {R : TrialRecord nP nS nO nU H} {ε : ℝ} (h : R.RunValid ε)
    {r : StepRecord nP nS nO nU H} {v : Fin nS → ℝ}
    (hr : R.step R.stop = some r) (hv : R.smoothed R.stop = some v) :
    ∀ s, |v s - r.stateEstimate s| ≤ ε := h.smoothed_stop r v hr hv

/-- At the exact endpoint the terminal smoothed and filtered records agree. -/
theorem filtered_at_stop_zero {nP nS nO nU H : ℕ}
    {R : TrialRecord nP nS nO nU H} (h : R.RunValid 0)
    {r : StepRecord nP nS nO nU H} {v : Fin nS → ℝ}
    (hr : R.step R.stop = some r) (hv : R.smoothed R.stop = some v) :
    v = r.stateEstimate := by
  funext s
  have e := filtered_at_stop_within h hr hv s
  rwa [abs_nonpos_iff, sub_eq_zero] at e

end Stop

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable {F : UpperField ι M Bn} {ε : ℝ} {upper upper' : LifecycleRecord ι}
  {trial : Trials upper} {trial' : Trials upper'}

omit [Nonempty ι] in
noncomputable def unnumberState (q : Fin (UpperStateN ι) → ℝ) : UpperState ι → ℝ :=
  fun s => q (Fintype.equivFin (UpperState ι) s)

omit [Nonempty ι] in
/-- The real causal estimate in the record: read `StepRecord.stateEstimate`,
not the cutoff-smoothed learning field. A missing step does not default to 0. -/
noncomputable def filtered (upper : LifecycleRecord ι) (t : Fin 2) : Option (UpperState ι → ℝ) :=
  (upper.core.step t).map fun r => unnumberState r.stateEstimate

theorem filtered_active (r : RetainedRunRec F ε upper trial) (t : Fin 2) (ht : Active upper t) :
    ∃ q, filtered upper t = some q := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((r.steps.valid.upper.run.step_iff t).mpr (Fin.le_def.mpr ht))
  exact ⟨unnumberState s.stateEstimate, by simp [filtered, hs]⟩

theorem filtered_terminal_record_zero (r : RetainedRunRec F 0 upper trial)
    {v : Fin (UpperStateN ι) → ℝ} (hv : upper.core.smoothed upper.core.stop = some v) :
    filtered upper upper.core.stop = some (unnumberState v) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((r.steps.valid.upper.run.step_iff _).mpr le_rfl)
  rw [filtered, hz, Option.map_some, filtered_at_stop_zero r.steps.valid.upper.run hz hv]

/-- Publication is retained separately from the lower facts. Values are real,
not separately rounded or identified with a lower lifecycle scalar. -/
structure PublishedRec (F : UpperField ι M Bn) (ε : ℝ) (upper : LifecycleRecord ι) (trial : Trials upper) where
  retained : RetainedRunRec F ε upper trial
  published : Fin 2 → ResidualId → ℝ

omit [Nonempty ι] in
def PublicationReads (F : UpperField ι M Bn) (upper : LifecycleRecord ι) (published : Fin 2 → ResidualId → ℝ) : Prop :=
  ∀ t, Active upper t → ∃ q, filtered upper t = some q ∧ ∀ c, published t (F.residual c) = holdsShare q c

def PublishedOkRec (p : PublishedRec F ε upper trial) (run : Nat) : Prop :=
  AnswerRuleOkRec p.retained run ∧ PublicationReads F upper p.published

/-- Package a supplied publication and the checked O4 ledger at run zero. -/
theorem published_producer_rec (p : PublishedRec F ε upper trial)
    (hd : upper.DeclaredRates declaredRates) (history : LifecycleAnswerRule.ValidStack [p.retained.ledgerRec])
    (ok : LifecycleAnswerRule.RunAnswerOk F 0 p.retained.ledgerRec upper.outside)
    (reads : PublicationReads F upper p.published) : PublishedOkRec p 0 :=
  ⟨answer_producer_rec p.retained hd history ok, reads⟩

/-- Check both supplied publications at their ledger positions. Neither
numeric records nor consecutive runs are produced here. -/
theorem published_producer_stack_rec (p : PublishedRec F ε upper trial)
    (next : PublishedRec F ε upper' trial') (hd : upper.DeclaredRates declaredRates)
    (hd' : upper'.DeclaredRates declaredRates) (history : ValidConsecutiveRec p.retained next.retained)
    (ok : LifecycleAnswerRule.RunAnswerOk F 0 p.retained.ledgerRec upper.outside)
    (ok' : LifecycleAnswerRule.RunAnswerOk F 1 next.retained.ledgerRec upper'.outside)
    (reads : PublicationReads F upper p.published) (reads' : PublicationReads F upper' next.published) :
    ValidStackWithin ε [upper, upper'] ∧ PublishedOkRec p 0 ∧ PublishedOkRec next 1 := by
  obtain ⟨hs, h₀, h₁⟩ := answer_producer_stack_rec p.retained next.retained hd hd' history ok ok'
  exact ⟨hs, ⟨h₀, reads⟩, ⟨h₁, reads'⟩⟩

theorem PublishedOkRec.read {p : PublishedRec F ε upper trial} {run : Nat} (h : PublishedOkRec p run)
    {t : Fin 2} (ht : Active upper t) {q : UpperState ι → ℝ} (hq : filtered upper t = some q) (c : ι) :
    p.published t (F.residual c) = holdsShare q c := by
  obtain ⟨q', hq', hp⟩ := h.2 t ht
  rw [Option.some.inj (hq.symm.trans hq')]
  exact hp c

section Stock

variable [DecidableEq M]
  {P : LifecycleUpperTransitions.Setup ι M Bn}
  {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι))}
  {h : HandedDown (Fin (UpperStateN ι))}
  {R : Run (setup P d d_pos habit replyPrior) c h}

local notation "K" => setup P d d_pos habit replyPrior

/-- The actual upper estimate after reading inputs through `t`, at the
temperature used at `t`. No terminal cutoff is used at an earlier slot. -/
noncomputable def postInput (R : Run K c h) (t : ℕ) : UpperState ι → ℝ :=
  let cfg := K
  let X := (cfg.upper c.1).trialFrom c.1.1 h
  unnumberState (outsideOptionalEstimate cfg.link X (R.stock.halt.temperatureAt t) t R.stock.passedTo t)

theorem postInput_terminal_stock (r : LifecycleAnswerRule.RetainedRun R) (A : StockAttachment r.steps upper) :
    (upper.core.smoothed upper.core.stop).map unnumberState = some (postInput R upper.core.stop.val) := by
  obtain ⟨_, hs, _, _, _, _, _, _, _, _, _, _, _, obs, _⟩ := A.records
  have ht : upper.core.stop.val ≤ R.stock.halt.stop := hs.le
  rw [(obs upper.core.stop ht).1]
  simp [postInput, hs, Trial.Stopped.temperatureAt]

theorem postInput_terminal_filtered_stock (r : LifecycleAnswerRule.RetainedRun R) (A : StockAttachment r.steps upper) :
    filtered upper upper.core.stop = some (postInput R upper.core.stop.val) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    ((A.valid.upper.run.smoothed_iff upper.core.stop).mpr le_rfl)
  have he := postInput_terminal_stock r A
  rw [hv, Option.map_some] at he
  exact (filtered_terminal_record_zero (retainedRun_to_rec r A) hv).trans he

/-- `Record.Records` ties the cutoff-smoothed entries to the stock run, but
it does not attach the filtered estimate at earlier steps to that run.
Supply `attachedFiltered` explicitly for the exact endpoint; the positive-ε
ideal-run relation remains owed. -/
theorem published_stock_to_rec {r : LifecycleAnswerRule.RetainedRun R} {run : ℕ}
    (ok : LifecycleAnswerRule.AnswerRuleOk r run upper) (A : StockAttachment r.steps upper)
    (history : LedgerOriginRec (retainedRun_to_rec r A) run) (publication : Fin 2 → ResidualId → ℝ)
    (attachedFiltered : ∀ t, Active upper t → filtered upper t = some (postInput R t.val))
    (reads : ∀ t : Fin 2, t.val ≤ R.stock.halt.stop → ∀ c,
      publication t (P.field.residual c) = holdsShare (postInput R t.val) c) :
    PublishedOkRec ⟨retainedRun_to_rec r A, publication⟩ run :=
  ⟨answerRule_to_rec ok A history, fun t ht => ⟨_, attachedFiltered t ht, reads t (A.active t ht)⟩⟩

end Stock

section Plants

open LifecycleAnswerRule (AnswerReceipt)

/-- Mutate just the published coordinate, never the lower record, ledger,
receipt, or its structural/frame checks. -/
def replacePublication (p : PublishedRec F ε upper trial) (t : Fin 2) (id : ResidualId) (v : ℝ) :
    PublishedRec F ε upper trial :=
  { p with published := fun u j => if u = t ∧ j = id then v else p.published u j }

private theorem replacement_refused (p : PublishedRec F ε upper trial) {run : ℕ}
    {t : Fin 2} (ht : Active upper t) {q : UpperState ι → ℝ} (hq : filtered upper t = some q)
    (c : ι) (v : ℝ) (gap : v ≠ holdsShare q c) :
    ¬ PublishedOkRec (replacePublication p t (F.residual c) v) run := by
  intro h
  exact gap (by simpa [replacePublication] using h.read ht hq c)

private theorem return_frame {X : LifecycleClickRecordTol.ClickTrial}
    (C : LifecycleClickRecordTol.TypedClickRec X ε) (id : ResidualId) (req : OperatorReturnRequest)
    (ending : LifecycleState) (hout : C.record.facts.outcome = .operatorReturn id req ending) :
    ∀ j, j ≠ C.record.facts.selectedAction.residual →
      C.record.facts.after.claimBelief j = C.record.facts.before.claimBelief j := by
  have hm := C.adapter.2.2.2.2.2.2.1
  change LifecycleClickModelD.ModelOutcomeObligationsD ⟨C.record.facts, C.model⟩ C.incoming at hm
  unfold LifecycleClickModelD.ModelOutcomeObligationsD at hm
  simp only [hout] at hm
  obtain ⟨_, _, _, _, frame⟩ := hm.2.2.2
  exact frame

/-- Even if the lower after deliberately contains the right moved value and
its non-selected cells obey the frame, publishing the pre-move value fails.
A correct scalar hidden only in lower `after` is not a retained publication. -/
theorem shift_hidden_in_lower_after_refused (p : PublishedRec F ε upper trial) {run : ℕ}
    (ok : PublishedOkRec p run) {t : Fin 2} (ht : Active upper t)
    (x : AnswerReceipt ι) (_hx : p.retained.receipt t ht = some x)
    (id : ResidualId) (req : OperatorReturnRequest) (ending : LifecycleState)
    (hout : (p.retained.steps.click t ht).record.facts.outcome = .operatorReturn id req ending)
    {q : UpperState ι → ℝ} (hq : filtered upper t = some q)
    (moved : (p.retained.steps.click t ht).record.facts.before.claimBelief (F.residual x.answer.1) ≠
      (p.retained.steps.click t ht).record.facts.after.claimBelief (F.residual x.answer.1))
    (hidden : ((p.retained.steps.click t ht).record.facts.after.claimBelief (F.residual x.answer.1) : ℝ) =
      holdsShare q x.answer.1) :
    let facts := (p.retained.steps.click t ht).record.facts
    let stale := ((facts.before.claimBelief (F.residual x.answer.1) : ℚ) : ℝ)
    (∀ j, j ≠ facts.selectedAction.residual → facts.after.claimBelief j = facts.before.claimBelief j) ∧
    AnswerRuleOkRec (replacePublication p t (F.residual x.answer.1) stale).retained run ∧
    ¬ PublishedOkRec (replacePublication p t (F.residual x.answer.1) stale) run := by
  refine ⟨return_frame (p.retained.steps.click t ht) id req ending hout, ok.1,
    replacement_refused p ht hq x.answer.1 _ ?_⟩
  rw [← hidden]
  exact_mod_cast moved

/-- A bystander answered residual can still have its old raw lower value,
precisely because the lower return preserves the frame. Copying that value
in place of its moved upper share is not a valid publication. The mutation
leaves the checked answer ledger and the lower return unchanged. -/
theorem raw_after_publication_refused (p : PublishedRec F ε upper trial) {run : ℕ}
    (ok : PublishedOkRec p run) {t : Fin 2} (ht : Active upper t)
    (x : AnswerReceipt ι) (_hx : p.retained.receipt t ht = some x)
    (id : ResidualId) (req : OperatorReturnRequest) (ending : LifecycleState)
    (hout : (p.retained.steps.click t ht).record.facts.outcome = .operatorReturn id req ending)
    (hsel : F.residual x.answer.1 ≠ (p.retained.steps.click t ht).record.facts.selectedAction.residual)
    {q : UpperState ι → ℝ} (hq : filtered upper t = some q)
    (moved : ((p.retained.steps.click t ht).record.facts.before.claimBelief (F.residual x.answer.1) : ℝ) ≠
      holdsShare q x.answer.1) :
    let v := ((p.retained.steps.click t ht).record.facts.after.claimBelief (F.residual x.answer.1) : ℝ)
    AnswerRuleOkRec (replacePublication p t (F.residual x.answer.1) v).retained run ∧
      ¬ PublishedOkRec (replacePublication p t (F.residual x.answer.1) v) run := by
  let C := p.retained.steps.click t ht
  have he := return_frame C id req ending hout (F.residual x.answer.1) hsel
  refine ⟨ok.1, replacement_refused p ht hq x.answer.1 _ ?_⟩
  change (C.record.facts.after.claimBelief (F.residual x.answer.1) : ℝ) ≠ _
  rw [he]
  exact moved

/-- Different receipt slots alone do not imply a share difference. When a
later changed input does give a different cutoff-smoothed share, publishing
that share at step zero is refused. -/
theorem later_smoothed_publication_refused (p : PublishedRec F ε upper trial) {run : ℕ}
    (_later : Active upper 1) (_changed : upper.outside 1 ≠ upper.outside 0)
    {q : UpperState ι → ℝ} (hq : filtered upper 0 = some q)
    {v : Fin (UpperStateN ι) → ℝ} (_hv : upper.core.smoothed 0 = some v)
    (c : ι) (gap : holdsShare (unnumberState v) c ≠ holdsShare q c) :
    ¬ PublishedOkRec (replacePublication p 0 (F.residual c) (holdsShare (unnumberState v) c)) run :=
  replacement_refused p (Nat.zero_le _) hq c _ gap

/-- Apply an unreceived answer's nonzero share shift. No receipt means no
outside input, not that linked evidence or B prediction must leave the
posterior unchanged. Only departure from the stored estimate is refused. -/
theorem no_receipt_shift_refused (p : PublishedRec F ε upper trial) {run : ℕ}
    (ok : PublishedOkRec p run) {t : Fin 2} (ht : Active upper t) (hn : p.retained.receipt t ht = none)
    {q : UpperState ι → ℝ} (hq : filtered upper t = some q) (c : ι) {shift : ℝ} (hshift : shift ≠ 0) :
    upper.outside t = none ∧
      ¬ PublishedOkRec (replacePublication p t (F.residual c) (p.published t (F.residual c) + shift)) run := by
  let s := Fintype.equivFin (UpperState ι) (Classical.choice ‹Nonempty ι›, fun _ => .holds)
  have hnone := (no_receipt_no_outside_credit_rec ok.1 t ht hn s 0).1
  refine ⟨hnone, replacement_refused p ht hq c _ ?_⟩
  rw [ok.read ht hq c]
  exact fun h => hshift (by linarith)

/-- For the fixture only: obtain the exact publication on residual IDs
when there is no alias in the supplied field. The public predicate and
producers do not presume injectivity or default a missing active estimate. -/
private noncomputable def fixturePublication (F : UpperField ι M Bn) (U : LifecycleRecord ι) : Fin 2 → ResidualId → ℝ :=
  fun t id => by
    classical
    exact if hc : ∃ c, F.residual c = id then
      ((filtered U t).map (fun q => holdsShare q (Classical.choose hc))).getD 0
    else 0

private theorem fixture_reads (r : RetainedRunRec F ε upper trial) (inj : Function.Injective F.residual) :
    PublicationReads F upper (fixturePublication F upper) := by
  intro t ht
  obtain ⟨q, hq⟩ := filtered_active r t ht
  refine ⟨q, hq, fun c => ?_⟩
  classical
  have hc : ∃ c', F.residual c' = F.residual c := ⟨c, rfl⟩
  have he : Classical.choose hc = c := inj (Classical.choose_spec hc)
  simp [fixturePublication, he, hq]

private def bothHold : UpperState (Fin 2) := (0, fun _ => .holds)
private def bothFail : UpperState (Fin 2) := (0, fun _ => .fails)
private theorem hold_fail : bothHold ≠ bothFail := by decide

private noncomputable def twoCells (a b : ℝ) (s : UpperState (Fin 2)) : ℝ :=
  if s = bothHold then a else if s = bothFail then b else 0

private noncomputable def answerFactor (s : UpperState (Fin 2)) : ℝ :=
  if s.2 0 = ClaimTruth.holds then 3 / 4 else 1 / 4

private theorem twoCells_eq_sum (a b : ℝ) (s : UpperState (Fin 2)) :
    twoCells a b s = (if s = bothHold then a else 0) + (if s = bothFail then b else 0) := by
  by_cases hh : s = bothHold
  · subst s
    simp [twoCells, hold_fail]
  · simp [twoCells, hh]

private theorem twoCells_share (a b : ℝ) (c : Fin 2) : holdsShare (twoCells a b) c = a := by
  classical
  unfold holdsShare
  rw [Finset.sum_eq_single bothHold]
  · simp [twoCells, bothHold]
  · intro s _ hs
    by_cases h : s = bothFail
    · subst s
      simp [bothFail]
    · simp [twoCells, hs, h]
  · simp

private theorem factor_product (s : UpperState (Fin 2)) :
    twoCells (1/2) (1/2) s * answerFactor s = twoCells (3/8) (1/8) s := by
  by_cases ha : s = bothHold
  · subst s
    norm_num [twoCells, answerFactor, bothHold]
  · by_cases hb : s = bothFail
    · subst s
      simp only [twoCells, hold_fail.symm, if_false, if_true]
      have hne : ClaimTruth.fails ≠ ClaimTruth.holds := by decide
      norm_num [answerFactor, bothFail, hne]
    · simp [twoCells, ha, hb]

private theorem answer_renormalises (s : UpperState (Fin 2)) :
    (twoCells (1/2) (1/2) s * answerFactor s) /
      (∑ z, twoCells (1/2) (1/2) z * answerFactor z) = twoCells (3/4) (1/4) s := by
  simp only [factor_product]
  have he : (∑ z, twoCells (3/8) (1/8) z) = 1/2 := by
    simp only [twoCells_eq_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  rw [he]
  by_cases ha : s = bothHold <;> by_cases hb : s = bothFail <;> norm_num [twoCells, ha, hb, hold_fail.symm]

/-- A two-candidate prepared renormalisation fixture. The answer likelihood
reads only candidate 0's truth: the two old masses 1/2, 1/2 become 3/4, 1/4.
Candidate 1 therefore changes from 1/2 to 3/4 without an answer for it.
This is only a prepared projection: its step-one state estimate has zeros,
so the premise is unattainable on an exact run with the positive raw B and
positive soft kernel of the outside record. -/
theorem unanswered_candidate_renormalisation_two_point_projection
    {G : UpperField (Fin 2) M Bn} {U : LifecycleRecord (Fin 2)} {tr : Trials U}
    (r : RetainedRunRec G ε U tr) {run : Nat} (ok : AnswerRuleOkRec r run)
    (inj : Function.Injective G.residual) (ht : Active U 1)
    (x : AnswerReceipt (Fin 2)) (hx : r.receipt 1 ht = some x) (answered : x.answer.1 = 0)
    (h₀ : filtered U 0 = some (twoCells (1/2) (1/2)))
    (h₁ : filtered U 1 = some (fun s => twoCells (1/2) (1/2) s * answerFactor s /
      ∑ z, twoCells (1/2) (1/2) z * answerFactor z)) :
    ∃ p : PublishedRec G ε U tr, p.retained = r ∧ PublishedOkRec p run ∧
      (p.retained.receipt 1 ht).map (fun y => y.answer.1) = some 0 ∧
      p.published 0 (G.residual 1) = 1/2 ∧ p.published 1 (G.residual 1) = 3/4 := by
  let p : PublishedRec G ε U tr := ⟨r, fixturePublication G U⟩
  have h : PublishedOkRec p run := ⟨ok, fixture_reads r inj⟩
  have he : filtered U 1 = some (twoCells (3/4) (1/4)) := by
    rw [h₁, show (fun s => twoCells (1/2) (1/2) s * answerFactor s /
      ∑ z, twoCells (1/2) (1/2) z * answerFactor z) = twoCells (3/4) (1/4) from funext answer_renormalises]
  refine ⟨p, rfl, h, ?_, ?_, ?_⟩
  · change (r.receipt 1 ht).map (fun y => y.answer.1) = some 0
    simp [hx, answered]
  · exact (h.read (Nat.zero_le _) h₀ 1).trans (twoCells_share _ _ _)
  · exact (h.read ht he 1).trans (twoCells_share _ _ _)

/-- A mixed-truth state has zero mass in the old two-point estimate,
regardless of the mass assigned to its two supported cells. -/
theorem two_point_not_full_support (a b : ℝ) : ∃ s, twoCells a b s = 0 := by
  let mixed : UpperState (Fin 2) := (0, fun i => if i = 0 then .holds else .fails)
  have hh : mixed ≠ bothHold := by decide +kernel
  have hf : mixed ≠ bothFail := by decide +kernel
  exact ⟨mixed, by simp [twoCells, hh, hf]⟩

-- Each focus gets the same weights. Agreeing truths get three times the
-- mass of disagreeing truths; correlation lets candidate 1 move when the
-- likelihood reads only candidate 0. All eight state cells are positive.
private def correlatedPriorQ (s : UpperState (Fin 2)) : ℚ :=
  if s.2 0 = s.2 1 then 3/16 else 1/16

noncomputable def correlatedPrior (s : UpperState (Fin 2)) : ℝ := correlatedPriorQ s

private def answerFactorQ (s : UpperState (Fin 2)) : ℚ :=
  if s.2 0 = ClaimTruth.holds then 3/4 else 1/4

private theorem answerFactor_cast (s : UpperState (Fin 2)) : (answerFactorQ s : ℝ) = answerFactor s := by
  unfold answerFactorQ answerFactor
  split_ifs <;> norm_num

/-- Use precisely the old fixture's likelihood, and divide by its evidence
against the correlated full-support prior. -/
noncomputable def correlatedPosterior (s : UpperState (Fin 2)) : ℝ :=
  correlatedPrior s * answerFactor s / (∑ z, correlatedPrior z * answerFactor z)

theorem correlatedPrior_positive (s : UpperState (Fin 2)) : 0 < correlatedPrior s := by
  unfold correlatedPrior correlatedPriorQ
  split_ifs <;> norm_num

theorem correlatedPrior_sum : ∑ s, correlatedPrior s = 1 := by
  have h : ∑ s, correlatedPriorQ s = 1 := by decide +kernel
  unfold correlatedPrior
  exact_mod_cast h

theorem correlatedEvidence : ∑ s, correlatedPrior s * answerFactor s = 1/2 := by
  have h : ∑ s, correlatedPriorQ s * answerFactorQ s = 1/2 := by decide +kernel
  simp only [correlatedPrior, ← answerFactor_cast, ← Rat.cast_mul, ← Rat.cast_sum, h]
  norm_num

theorem correlatedPosterior_positive (s : UpperState (Fin 2)) : 0 < correlatedPosterior s := by
  have ha : 0 < answerFactor s := by unfold answerFactor; split_ifs <;> norm_num
  unfold correlatedPosterior
  rw [correlatedEvidence]
  exact div_pos (mul_pos (correlatedPrior_positive s) ha) (by norm_num)

theorem correlatedPosterior_sum : ∑ s, correlatedPosterior s = 1 := by
  unfold correlatedPosterior
  rw [← Finset.sum_div, correlatedEvidence]
  norm_num

theorem correlatedPrior_share_one : holdsShare correlatedPrior (1 : Fin 2) = 1/2 := by
  have h : (∑ s : UpperState (Fin 2), if s.2 1 = ClaimTruth.holds then correlatedPriorQ s else 0) =
      (1/2 : ℚ) := by decide +kernel
  unfold holdsShare correlatedPrior
  have he (s : UpperState (Fin 2)) :
      (if s.2 1 = ClaimTruth.holds then (correlatedPriorQ s : ℝ) else 0) =
      ((if s.2 1 = ClaimTruth.holds then correlatedPriorQ s else 0 : ℚ) : ℝ) := by
    split_ifs <;> simp
  simp only [he, ← Rat.cast_sum, h]
  norm_num

theorem correlatedPosterior_share_one : holdsShare correlatedPosterior (1 : Fin 2) = 5/8 := by
  have h : (∑ s : UpperState (Fin 2), if s.2 1 = ClaimTruth.holds then
      correlatedPriorQ s * answerFactorQ s / (1/2 : ℚ) else 0) = (5/8 : ℚ) := by decide +kernel
  unfold holdsShare correlatedPosterior
  rw [correlatedEvidence]
  unfold correlatedPrior
  have he (s : UpperState (Fin 2)) :
      (if s.2 1 = ClaimTruth.holds then (correlatedPriorQ s : ℝ) * answerFactor s / (1/2 : ℝ) else 0) =
      ((if s.2 1 = ClaimTruth.holds then correlatedPriorQ s * answerFactorQ s / (1/2 : ℚ) else 0 : ℚ) : ℝ) := by
    split_ifs <;> simp [answerFactor_cast]
  simp only [he, ← Rat.cast_sum, h]
  norm_num

/-- Full-support prepared renormalisation. The likelihood reads only the
truth of candidate 0. Correlation in the prior changes the unanswered
candidate 1's share from 1/2 to 5/8. Acceptance is conditional on a supplied
matching typed record and checked ledger, not a constructed run. -/
theorem unanswered_candidate_renormalisation_accepted
    {G : UpperField (Fin 2) M Bn} {U : LifecycleRecord (Fin 2)} {tr : Trials U}
    (r : RetainedRunRec G ε U tr) {run : Nat} (ok : AnswerRuleOkRec r run)
    (inj : Function.Injective G.residual) (ht : Active U 1)
    (x : AnswerReceipt (Fin 2)) (hx : r.receipt 1 ht = some x) (answered : x.answer.1 = 0)
    (h₀ : filtered U 0 = some correlatedPrior)
    (h₁ : filtered U 1 = some correlatedPosterior) :
    ∃ p : PublishedRec G ε U tr, p.retained = r ∧ PublishedOkRec p run ∧
      (p.retained.receipt 1 ht).map (fun y => y.answer.1) = some 0 ∧
      p.published 0 (G.residual 1) = 1/2 ∧ p.published 1 (G.residual 1) = 5/8 := by
  let p : PublishedRec G ε U tr := ⟨r, fixturePublication G U⟩
  have h : PublishedOkRec p run := ⟨ok, fixture_reads r inj⟩
  refine ⟨p, rfl, h, ?_, ?_, ?_⟩
  · change (r.receipt 1 ht).map (fun y => y.answer.1) = some 0
    simp [hx, answered]
  · exact (h.read (Nat.zero_le _) h₀ 1).trans correlatedPrior_share_one
  · exact (h.read ht h₁ 1).trans correlatedPosterior_share_one

#print axioms unanswered_candidate_renormalisation_two_point_projection
#print axioms two_point_not_full_support
#print axioms correlatedPrior_positive
#print axioms correlatedPrior_sum
#print axioms correlatedEvidence
#print axioms correlatedPosterior_positive
#print axioms correlatedPosterior_sum
#print axioms correlatedPrior_share_one
#print axioms correlatedPosterior_share_one

end Plants

#print axioms filtered_at_stop_within
#print axioms filtered_at_stop_zero
#print axioms filtered_active
#print axioms filtered_terminal_record_zero
#print axioms published_producer_rec
#print axioms published_producer_stack_rec
#print axioms PublishedOkRec.read
#print axioms postInput_terminal_stock
#print axioms postInput_terminal_filtered_stock
#print axioms published_stock_to_rec
#print axioms shift_hidden_in_lower_after_refused
#print axioms raw_after_publication_refused
#print axioms later_smoothed_publication_refused
#print axioms no_receipt_shift_refused
#print axioms unanswered_candidate_renormalisation_accepted

end DarkTower.WarMachine.LifecycleUpperPublished
