import DarkTower.WarMachine.LifecycleClickTransitionRec
import DarkTower.WarMachine.LifecycleAnswerRuleRec

/-! # Upper B learning and U8 on supplied records

The outside record retains its own soft likelihoods, raw counts, and enacted
index. R3a binds that index to certified boxes and the following typed click.
These checks do not construct records, execute a run, or enclose one. -/

namespace DarkTower.WarMachine.LifecycleUpperTransitionRec

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open OutsideKindRecord OutsideKindEnactedB
open LifecycleUpper LifecycleUpperOperator LifecycleUpperOutside LifecycleAnswerRuleRec
open LifecycleClickRecordTol LifecycleClickTransitionRec LifecycleTransitionCheck
open LifecycleTurn LifecycleClickModel LifecycleClickLevel LifecycleCountSlice LifecycleCountSliceGeneral

set_option autoImplicit false

section Numeric

variable {n₁ nL nE nP nS nO nU : ℕ} {below : RecLevel n₁}
  {U : Record below nL nE nP nS nO nU}

/-- The exact bindings of the outside B payload, independently of checking
its numbers or the enacted pair. Raw B is stored in source/successor order. -/
structure BAnchors (U : Record below nL nE nP nS nO nU) : Prop where
  before : ∀ a s s', U.B.before a s' s = U.bBefore.b a s s'
  after : ∀ a s s', U.B.after a s' s = U.bAfter.b a s s'
  rates : U.B.eta = U.etaB ∧ U.B.omega = U.omegaB.val
  action : ∀ r, U.core.step 0 = some r → r.action = U.enacted
  active : U.enacted.isSome ↔ 0 < U.core.stop.val
  model : ∃ x : Trial (Fin nS) (Joint nL nE) (Fin nU) 1,
    x.gen.model.q₀ = U.initial ∧ x.gen.model.B = U.bBefore.norm

/-- Only the active pair reads likelihoods. D and B always come from the
outside step zero, and the likelihoods, when needed, are the effective
likelihoods of the actual outside record receipts. -/
structure ExactInputs (U : Record below nL nE nP nS nO nU) (I : Inputs nS nU) : Prop where
  action : I.action = U.enacted
  model : ∀ r, U.core.step 0 = some r →
    r.D = (pairInputs I).toReal.prior ∧ r.B = (pairInputs I).toReal.B
  step0 : (U.core.step 0).isSome
  likelihoods : U.enacted.isSome →
    U.recordedLikelihood 0 = some (pairInputs I).toReal.lik₀ ∧
    U.recordedLikelihood 1 = some (pairInputs I).toReal.lik₁

/-- Certify the outside record's own B payload. The rational checker cannot
certify the fallback branch. At stop zero no likelihood casts or invented
enacted row are needed; the off-action test covers every row. -/
theorem checkB_upper_sound_rec (I : Inputs nS nU) (Q : BRecord nS nU) (ε : ℝ)
    (hA : BAnchors U) (hI : ExactInputs U I) (hQ : Q.toReal = U.B)
    (hc : checkB I Q = true) : U.BValidWithin ε := by
  refine ⟨hQ ▸ checkB_numeric_sound I Q hc, hA.before, hA.after, hA.rates, hA.action,
    hA.active, hA.model, ?_, ?_⟩
  · intro u hu s' s
    rw [← hQ]
    exact checkB_off_action I Q hc (hI.action ▸ hu) s' s
  · intro a ha
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hI.step0
    obtain ⟨hD, hB⟩ := hI.model r hr
    obtain ⟨h₀, h₁⟩ := hI.likelihoods (by simp [ha])
    refine ⟨r, _, _, hr, h₀, h₁, ?_⟩
    rw [hD, hB, ← hQ]
    exact checkB_pair_exact I Q (hI.action.trans ha) hc ε

/-- The exact checker ties step zero to the same normalized raw row, also
when the upper record has stopped without a transition. -/
theorem checkB_upper_norm_rec (I : Inputs nS nU) (Q : BRecord nS nU)
    (hA : BAnchors U) (hI : ExactInputs U I) (hQ : Q.toReal = U.B) (hc : checkB I Q = true)
    {r : StepRecord nP nS nO nU 1} (hr : U.core.step 0 = some r) : r.B = U.bBefore.norm := by
  funext u s s'
  rw [(hI.model r hr).2]
  change (I.stepB u s' s : ℝ) = U.bBefore.b u s s' / ∑ z, U.bBefore.b u s z
  simp_rw [← hA.before, ← hQ]
  exact (checkB_row_sound I Q hc u s' s).symm

/-- Zero stop certifies exactly forgetting; there are no enacted pair cells. -/
theorem stop_zero_forgets_rec {ε : ℝ} (hB : U.BValidWithin ε) (hs : U.core.stop.val = 0) :
    U.enacted = none ∧ ∀ u s s', U.B.pairMass u s' s = 0 ∧
      U.bAfter.b u s s' = U.omegaB.val * U.bBefore.b u s s' := by
  have ha : U.enacted = none := by
    cases he : U.enacted with
    | none => rfl
    | some u => have h := hB.active.mp (by simp [he]); omega
  refine ⟨ha, fun u s s' => ?_⟩
  have hzero := hB.off u (by simp [ha]) s' s
  refine ⟨hzero, ?_⟩
  rw [← hB.after_eq, hB.table.2.2.2.2, hB.before_eq, hB.rates.2, hzero, mul_zero, add_zero]

end Numeric

section Lifecycle

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable {ε : ℝ} {U V : LifecycleRecord ι} {tr : Trials U} {tr' : Trials V}
  {F : UpperField ι M Bn}

omit [Nonempty ι] in
private theorem stop_zero_of_inactive (ht : ¬ Active U 1) : U.core.stop.val = 0 := by
  change ¬ 1 ≤ U.core.stop.val at ht
  omega

/-- Independent upper box witness; absence is exact at inactive step one.
This does not require another copy of the B payload. -/
def CertifiedEnactment (U : LifecycleRecord ι) : Prop :=
  (∀ _ : Active U 1, ∃ (a : Fin (UpperActionN ι)) (boxes : ActionBoxes (UpperActionN ι)),
    U.enacted = some a ∧ boxes.Certified (some a) ∧ EnclosesUpperChoice U.core boxes a) ∧
  (¬ Active U 1 → U.enacted = none)

omit [Nonempty ι] in
theorem CertifiedEnactment.selects (h : CertifiedEnactment U) (ht : Active U 1) :
    ∃ a, U.enacted = some a ∧ SelectsRecordedZero U.core a := by
  obtain ⟨a, boxes, ha, hc, he⟩ := h.1 ht
  exact ⟨a, ha, he.selects hc⟩

/-- The sidecar already resides in `U.B`. Bind its validity to the certified
index rather than supplying a second statistic or deciding on a trial's output. -/
def UpperSidecarOkRec (U : LifecycleRecord ι) (ε : ℝ) : Prop :=
  U.BValidWithin ε ∧ CertifiedEnactment U

theorem upper_sidecar_rec (T : TypedStepsRec F ε U tr) : UpperSidecarOkRec U ε := by
  refine ⟨T.valid.upper.b, fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨a, boxes, ha, hb, he, _⟩ := T.chosen ht
    exact ⟨a, boxes, ha, hb, he⟩
  · exact (stop_zero_forgets_rec T.valid.upper.b (stop_zero_of_inactive ht)).1

/-- The rational checker preserves the enactment metadata from the same
following typed click. At stop zero the check requires literal `none`. -/
def CheckedEnactment (T : TypedStepsRec F ε U tr) (I : Inputs (UpperStateN ι) (UpperActionN ι)) : Prop :=
  (∀ ht : Active U 1, ∃ a, U.enacted = some a ∧
    I.enactment = some ⟨a, (T.click 1 ht).record.facts.enactmentEvidence⟩) ∧
  (¬ Active U 1 → I.enactment = none)

theorem checkB_certified_upper_rec (T : TypedStepsRec F ε U tr)
    (I : Inputs (UpperStateN ι) (UpperActionN ι)) (Q : BRecord (UpperStateN ι) (UpperActionN ι))
    (hA : BAnchors U) (hI : ExactInputs U I) (hE : CheckedEnactment T I) (hQ : Q.toReal = U.B)
    (hc : checkB I Q = true) : CheckedEnactment T { I with enactment := Q.enactment } ∧ UpperSidecarOkRec U ε := by
  have h := (of_decide_eq_true hc : Checks I Q).1
  exact ⟨by simpa only [h] using hE, checkB_upper_sound_rec I Q ε hA hI hQ hc, (upper_sidecar_rec T).2⟩

/-- O3 on the supplied step-one record. Residual injectivity is needed for
identifying *any* candidate with that residual, not for reading the index. -/
theorem enacted_candidate_rec (P : LifecycleUpperTransitions.Setup ι M Bn)
    (T : TypedStepsRec P.field ε U tr) (ht : Active U 1) (identifies : Function.Injective P.field.residual) :
    ∃ (u : Fin (UpperActionN ι)) (E : ExecutionRec P (tr 1 ht) ε U (T.click 1 ht).record.trialRecord u),
      ((T.click 1 ht).record.trialRecord.step 0).bind StepRecord.action =
        some (actionEquiv (selectedSliceAction E.click.record.facts.enactedAction)) ∧
      (T.click 1 ht).record.facts.enactedAction.residual = P.field.residual ((Fintype.equivFin ι).symm u) ∧
      (∀ i, P.field.residual i = (T.click 1 ht).record.facts.enactedAction.residual →
        U.enacted = some (Fintype.equivFin ι i)) := by
  obtain ⟨u, ⟨E⟩⟩ := T.toExecutionRec P ht
  obtain ⟨hl, hr, hi⟩ := execution_tie_rec P E identifies
  obtain ⟨u', _, haction, _, _, hwork⟩ := T.chosen ht
  have ee := Option.some.inj (haction.symm.trans E.upperEnacted)
  have hb := (T.click 1 ht).adapter.2.2.2.2.2.1
  have hactual := (congrArg LifecycleAction.residual hb.2.2.1.symm).trans hwork
  rw [ee] at hactual
  exact ⟨u, E, hl, hactual, fun i h => (hi i (h.trans (hactual.trans hr.symm))).symm ▸ E.upperEnacted⟩

/-- U8 packages the checks on a supplied typed node, including an execution
attachment exactly when the following lower click exists. It is not a producer. -/
structure U8Rec (P : LifecycleUpperTransitions.Setup ι M Bn) (U : LifecycleRecord ι)
    (ε : ℝ) {tr : Trials U} (T : TypedStepsRec P.field ε U tr) : Prop where
  valid : U.ValidWithin ε
  rates : U.DeclaredRates declaredRates
  sidecar : UpperSidecarOkRec U ε
  execution : ∀ ht : Active U 1,
    ∃ u, Nonempty (ExecutionRec P (tr 1 ht) ε U (T.click 1 ht).record.trialRecord u)

theorem u8_rec (P : LifecycleUpperTransitions.Setup ι M Bn) (T : TypedStepsRec P.field ε U tr)
    (hd : U.DeclaredRates declaredRates) : U8Rec P U ε T :=
  ⟨T.valid, hd, upper_sidecar_rec T, fun ht => T.toExecutionRec P ht⟩

/-- A typed stop-zero record needs only its step-zero lower attachment.
U8 accepts it without a fictional upper move or step-one execution. -/
theorem u8_stop_zero_rec (P : LifecycleUpperTransitions.Setup ι M Bn) (T : TypedStepsRec P.field ε U tr)
    (hd : U.DeclaredRates declaredRates) (hs : U.core.stop.val = 0) :
    U8Rec P U ε T ∧ U.enacted = none ∧ ¬ Active U 1 := by
  refine ⟨u8_rec P T hd, (stop_zero_forgets_rec T.valid.upper.b hs).1, fun ht => ?_⟩
  change 1 ≤ U.core.stop.val at ht
  omega

theorem raw_carry_rec (h : ValidStackWithin ε [U, V]) : RawB.CarriesB U.bAfter V.bBefore :=
  (List.isChain_pair.mp h.2).1

/-- Across supplied records the next normalized row uses the exact previous
raw after-counts, not a newly seeded row with a similar B. -/
theorem next_step_reads_after_rec (h : ValidStackWithin ε [U, V])
    {t : Fin 2} {r : StepRecord (UpperPolicyN ι) (UpperStateN ι) (WholeN ι) (UpperActionN ι) 1}
    (hr : V.core.step t = some r) : r.B = U.bAfter.norm := by
  have hv := h.1 V (by simp)
  rw [(hv.upper.model t r hr).2.2.1]
  funext a s s'
  change V.bBefore.b a s s' / ∑ z, V.bBefore.b a s z = _
  rw [show V.bBefore.b = U.bAfter.b from raw_carry_rec h]
  rfl

theorem u8_stack_rec (P : LifecycleUpperTransitions.Setup ι M Bn)
    (T : TypedStepsRec P.field ε U tr) (T' : TypedStepsRec P.field ε V tr')
    (h : ValidStackWithin ε [U, V]) (hd : U.DeclaredRates declaredRates) (hd' : V.DeclaredRates declaredRates) :
    U8Rec P U ε T ∧ U8Rec P V ε T' ∧ RawB.CarriesB U.bAfter V.bBefore :=
  ⟨u8_rec P T hd, u8_rec P T' hd', raw_carry_rec h⟩

/-- The lower raw seam does not follow from `ValidStackWithin`. This variant
reports it only when the terminal and initial raw attachments are supplied. -/
theorem u8_stack_with_lower_rec (P : LifecycleUpperTransitions.Setup ι M Bn)
    (T : TypedStepsRec P.field ε U tr) (T' : TypedStepsRec P.field ε V tr')
    (h : ValidStackWithin ε [U, V]) (hd : U.DeclaredRates declaredRates) (hd' : V.DeclaredRates declaredRates)
    {A A' : RawSettings} {S S' : TransitionSidecarRec}
    (hl : ValidConsecutiveB (T.click U.core.stop le_rfl) (T'.click 0 (Nat.zero_le _)) A A' S S') :
    U8Rec P U ε T ∧ U8Rec P V ε T' ∧ RawB.CarriesB U.bAfter V.bBefore ∧ S.CarriesB S' :=
  ⟨u8_rec P T hd, u8_rec P T' hd', raw_carry_rec h, hl.2.2⟩


/-- Reuse the BL-1E start-turn positive (the off-seed unanswered return at
one half). If the actual fixture record is supplied at the following lower
slot of a typed outside record, U8 and exact enacted-candidate readback hold
at zero. The theorem produces the existing start turn, not an outside stack. -/
theorem unanswered_u8_fixture_rec (P : LifecycleUpperTransitions.Setup ι M Bn) (base : SliceTables)
    (identifies : Function.Injective P.field.residual) :
    let b₀ : (0 : ℚ) ≤ 1/2 := by norm_num
    let b₁ : (1/2 : ℚ) ≤ 1 := by norm_num
    let counts := LifecycleCountSliceClick.TablesExample.numericTables base
    let facts := LifecycleCountSliceClick.TablesExample.numericUnansweredClick
    ∃ turn : LifecycleCountSliceClick.StartTurn counts P.lowerβ (1/2) b₀ b₁ (observationEquiv (none, .low)),
      turn.output.action = actionEquiv .returnToOperator ∧
      ∀ {U : LifecycleRecord ι} {tr : Trials U} (T : TypedStepsRec P.field 0 U tr)
        (ht : Active U 1),
        (T.click 1 ht).record = LifecycleCountSliceClick.startClickRecord turn P.lowerρ P.lowerη P.lowerη_nonneg facts →
        U.DeclaredRates declaredRates → U8Rec P U 0 T ∧
        ((T.click 1 ht).record.trialRecord.step 0).bind StepRecord.action = some (actionEquiv .returnToOperator) ∧
        ∀ i, P.field.residual i = facts.enactedAction.residual → U.enacted = some (Fintype.equivFin ι i) := by
  dsimp only
  obtain ⟨turn, haction, _, _, _⟩ := LifecycleCountSliceClick.TablesExample.numeric_unanswered_instance base P.lowerβ
  refine ⟨turn, haction, fun T ht hmatch hd => ⟨u8_rec P T hd, ?_, ?_⟩⟩
  · rw [hmatch]
    exact congrArg some haction
  · obtain ⟨_, _, _, _, hc⟩ := enacted_candidate_rec P T ht identifies
    rw [hmatch] at hc
    exact hc

section O3Stock

variable [DecidableEq M]

variable {P : LifecycleUpperTransitions.Setup ι M Bn}
  {d : Fin (UpperStateN ι) → ℝ} {d_pos : ∀ s, 0 < d s}
  {habit : Habit (Policy (Fin (UpperActionN ι)) 1)} {replyPrior : Belief (Fin (ReplyN ι))}
  {c c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι))}
  {h h' : HandedDown (Fin (UpperStateN ι))}
  {R : Run (setup P d d_pos habit replyPrior) c h} {R' : Run (setup P d d_pos habit replyPrior) c' h'}

/-- O3/U8's stock record can be checked at zero with a supplied typed
attachment. Stock `u8` itself does not supply rational decisions or boxes. -/
theorem u8_stock_to_rec (T : LifecycleAnswerRule.TypedSteps R) (A : StockAttachment T U) :
    U8Rec P U 0 (typedSteps_to_rec T A) :=
  u8_rec P (typedSteps_to_rec T A) A.records.2.2.2.2.2.2.2.2.1

/-- The stock U8 stack witness supplies exact `ValidStack`. Its attachments
still must name those particular records; this does not call the stock producer. -/
theorem u8_stack_stock_to_rec (T : LifecycleAnswerRule.TypedSteps R) (T' : LifecycleAnswerRule.TypedSteps R')
    (A : StockAttachment T U) (A' : StockAttachment T' V) (hs : ValidStack [U, V]) :
    U8Rec P U 0 (typedSteps_to_rec T A) ∧ U8Rec P V 0 (typedSteps_to_rec T' A') ∧
      RawB.CarriesB U.bAfter V.bBefore :=
  u8_stack_rec P (typedSteps_to_rec T A) (typedSteps_to_rec T' A')
    ((validStack_iff_validStackWithin_zero _).mp hs) A.records.2.2.2.2.2.2.2.2.1 A'.records.2.2.2.2.2.2.2.2.1

/-- `runOfExecution` supplies actual lower executions to the stock U8 path.
The record path can read the enacted index after attachment without producing
an execution runtime or using the runtime's output as a decision. -/
theorem enacted_candidate_stock_to_rec (T : LifecycleAnswerRule.TypedSteps R) (A : StockAttachment T U)
    (ht : 0 < R.stock.halt.stop) (identifies : Function.Injective P.field.residual) :
    ∃ (u : Fin (UpperActionN ι)) (a : LifecycleAction),
      U.enacted = some u ∧ a.residual = P.field.residual ((Fintype.equivFin ι).symm u) ∧
      ∀ i, P.field.residual i = a.residual → U.enacted = some (Fintype.equivFin ι i) := by
  have ht' : Active U 1 := by
    change 1 ≤ U.core.stop.val
    rw [A.records.2.1]
    exact ht
  obtain ⟨u, E, _, hres, hi⟩ := enacted_candidate_rec P (typedSteps_to_rec T A) ht' identifies
  exact ⟨u, ((typedSteps_to_rec T A).click 1 ht').record.facts.enactedAction, E.upperEnacted, hres, hi⟩

end O3Stock

section BLStock

open LifecycleUpperTransitions (Sidecar StockRecord stackRecords)

local instance : Nonempty (UpperState ι) := ⟨Classical.choice ‹Nonempty ι›, fun _ => .holds⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩

variable {K : LifecycleUpperTransitions.Setup ι M Bn} {c c' : LifecycleUpperTransitions.State ι}
  {h h' : HandedDown (Fin (UpperStateN ι))}
  {R : LifecycleUpperTransitions.Run K c h} {R' : LifecycleUpperTransitions.Run K c' h'}

/-- The legacy `StackRecord` is not an outside record. It names the lower
payloads and stop, but doesn't carry outside raw B or an upper box witness.
Both records and the sidecar are supplied, with their matching fields explicit. -/
structure LegacyAttachment (S : StockRecord ι) (B : Sidecar ι) (U : LifecycleRecord ι) : Prop where
  lower : U.lower = S.lower
  stop : U.core.stop = S.upper.stop
  enacted : U.enacted = B.enacted
  payload : U.B = B.table
  anchors : BAnchors U
  certified : CertifiedEnactment U

theorem legacy_enacted_to_rec {S : StockRecord ι} {B : Sidecar ι} (hS : stackRecords R S)
    (hB : B.ValidFor R) (A : LegacyAttachment S B U) (ht : 0 < R.stock.halt.stop) :
    (S.upper.step 0).bind StepRecord.action = U.enacted :=
  (LifecycleUpperTransitions.stock_action R hS ht).trans (A.enacted.trans hB.2.1).symm

local notation "X" => Concentrations.trialOf (Prod.fst c) K.β Nat.one_pos (some h)
local notation "J" => K.link.join (S₂ := Fin (UpperStateN ι))

/-- BL-2E at zero: the real statistic transfers only when the exact rational
inputs describe both the supplied outside record and that stock statistic.
No rational cast of the whole legacy or outside record is assumed. -/
theorem legacy_sidecar_to_rec {S : StockRecord ι} {B : Sidecar ι} (hB : B.ValidFor R)
    (A : LegacyAttachment S B U) (I : Inputs (UpperStateN ι) (UpperActionN ι))
    (hI : ExactInputs U I)
    (hstock : I.Represents X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t)))
    (he : I.PositiveEvidence) : UpperSidecarOkRec U 0 := by
  have ha : U.enacted = LifecycleUpperTransitions.enacted R := A.enacted.trans hB.2.1
  refine ⟨⟨A.payload.symm ▸ hB.1, A.anchors.before, A.anchors.after, A.anchors.rates, A.anchors.action,
    A.anchors.active, A.anchors.model, ?_, ?_⟩, A.certified⟩
  · intro u hu s' s
    rw [A.payload, hB.2.2.1]
    exact LifecycleUpperTransitions.mass_off_action R u (ha ▸ hu) s' s
  · intro a hact
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hI.step0
    obtain ⟨hd, hb⟩ := hI.model r hr
    obtain ⟨h₀, h₁⟩ := hI.likelihoods (by simp [hact])
    have hia := hI.action.trans hact
    refine ⟨r, _, _, hr, h₀, h₁, ?_⟩
    rw [hd, hb]
    refine Or.inl ⟨pairInputs I, rfl, fun s' s => ?_⟩
    rw [A.payload, hB.2.2.1, ← pair_eq I hia]
    have hp := pair_sound I X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t))
      hstock he a s' s
    unfold LifecycleUpperTransitions.mass
    rw [← ha, ← hI.action]
    exact hp.symm

/-- BL-3E's stock theorem still uses the one-kind ideal-run inputs; only an
explicit exact cast of the outside read and a raw/rate attachment permit its
record corollary. This comparison is used only at zero. -/
theorem checkB_upper_stock_to_rec {S : StockRecord ι} (I : Inputs (UpperStateN ι) (UpperActionN ι))
    (Q : BRecord (UpperStateN ι) (UpperActionN ι)) (A : LegacyAttachment S Q.toUpperSidecar U)
    (he : I.enactment = upperEnactment R) (hI : ExactInputs U I)
    (hstock : I.Represents X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t)))
    (hQ : Q.RepresentsSettings (fun u s' s => c.1.b u s s') K.ρ.b.val K.η)
    (hc : checkB I Q = true) : UpperSidecarOkRec U 0 :=
  legacy_sidecar_to_rec (checkB_upper_sound R I Q he hstock hQ hc) A I hI hstock (of_decide_eq_true hc : Checks I Q).2.1

omit [Nonempty ι] in
/-- Legacy sidecar carry lifts only the raw upper B seam. It is not the
full outside `Carries` relation (which also checks outside and lower data). -/
theorem legacy_raw_carry_to_rec {S S' : StockRecord ι} {B B' : Sidecar ι}
    (A : LegacyAttachment S B U) (A' : LegacyAttachment S' B' V)
    (h : LifecycleUpperTransitions.CarriesB B B') : RawB.CarriesB U.bAfter V.bBefore := by
  funext u s s'
  rw [← A'.anchors.before, ← A.anchors.after, A'.payload, A.payload]
  exact congrFun (congrFun (congrFun h u) s') s

end BLStock
end Lifecycle

section Plants

variable {n₁ nL nE nP nS nO nU : ℕ} {below : RecLevel n₁}
  {U V : Record below nL nE nP nS nO nU} {ε : ℝ}

private noncomputable def bump (a : Fin nU) (s'₀ s₀ : Fin nS) (d : ℝ)
    (u : Fin nU) (s' s : Fin nS) : ℝ := if (u, s', s) = (a, s'₀, s₀) then d else 0

private theorem bump_nonneg (a : Fin nU) (s'₀ s₀ : Fin nS) {d : ℝ} (hd : 0 ≤ d)
    (u : Fin nU) (s' s : Fin nS) : 0 ≤ bump a s'₀ s₀ d u s' s := by
  unfold bump
  split_ifs <;> positivity

/-- Add mass at one cell and update both after tables so the positive raw
counts and the update equation are not the reason for a refusal. -/
noncomputable def bumpPair (U : Record below nL nE nP nS nO nU) (a : Fin nU) (s' s : Fin nS) (d : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ U.B.eta) : Record below nL nE nP nS nO nU :=
  let f := bump a s' s d
  { U with
    B := { U.B with
      pairMass := fun u z' z => U.B.pairMass u z' z + f u z' z
      after := fun u z' z => U.B.after u z' z + U.B.eta * f u z' z }
    bAfter := ⟨fun u z z' => U.bAfter.b u z z' + U.B.eta * f u z' z,
      fun u z z' => add_pos_of_pos_of_nonneg (U.bAfter.pos u z z') (mul_nonneg he (bump_nonneg a s' s hd u z' z))⟩ }

theorem bumpPair_numeric (h : U.BValidWithin ε) (a : Fin nU) (s' s : Fin nS) (d : ℝ) (hd : 0 ≤ d) :
    let V := bumpPair U a s' s d hd h.table.2.2.1
    V.B.Valid ∧ ∀ u z z', V.B.after u z' z = V.bAfter.b u z z' := by
  dsimp only
  refine ⟨⟨h.table.1, h.table.2.1, h.table.2.2.1, h.table.2.2.2.1, fun u z' z => ?_⟩, fun u z z' => ?_⟩
  · change U.B.after u z' z + U.B.eta * bump a s' s d u z' z =
      U.B.omega * U.B.before u z' z + U.B.eta * (U.B.pairMass u z' z + bump a s' s d u z' z)
    rw [h.table.2.2.2.2]
    ring
  · change U.B.after u z' z + U.B.eta * bump a s' s d u z' z =
      U.bAfter.b u z z' + U.B.eta * bump a s' s d u z' z
    rw [h.after_eq]

theorem upper_unenacted_credit_refused (h : U.BValidWithin ε) (a : Fin nU) (ha : some a ≠ U.enacted)
    (s' s : Fin nS) : ∀ ε' : ℝ,
    ¬ (bumpPair U a s' s 1 zero_le_one h.table.2.2.1).BValidWithin ε' := by
  intro ε' bad
  have hzero := h.off a ha s' s
  have he := bad.off a ha s' s
  simp [bumpPair, bump, hzero] at he

/-- Name the three record cells used to build a pair input. Used here to
exercise both branches on mutated payloads, without ideal-run data. -/
def ReadsPair (U : Record below nL nE nP nS nO nU) (I : PairInputs nS nU ℝ) : Prop :=
  ∃ r, U.core.step 0 = some r ∧ U.recordedLikelihood 0 = some I.lik₀ ∧
    U.recordedLikelihood 1 = some I.lik₁ ∧ r.D = I.prior ∧ r.B = I.B

private theorem checks_of_reads (h : U.BValidWithin ε) {a : Fin nU} (ha : U.enacted = some a)
    {I : PairInputs nS nU ℝ} (hI : ReadsPair U I) : I.Checks ε a (U.B.pairMass a) := by
  obtain ⟨r, hr, h₀, h₁, hD, hB⟩ := hI
  obtain ⟨q, l₀, l₁, hq, h'₀, h'₁, hp⟩ := h.pair a ha
  have e := Option.some.inj (hr.symm.trans hq)
  have e₀ := Option.some.inj (h'₀.symm.trans h₀)
  have e₁ := Option.some.inj (h'₁.symm.trans h₁)
  subst q l₀ l₁
  rw [hD, hB] at hp
  exact hp

private theorem pair_of_cast {I : PairInputs nS nU ℝ} {a : Fin nU} {f : Fin nS → Fin nS → ℝ}
    (h : I.Checks ε a f) (hcast : ∃ Q : PairInputs nS nU ℚ, Q.toReal = I) (s' s : Fin nS) :
    f s' s = I.pair a s' s := by
  rcases h with ⟨Q, hQ, hp⟩ | ⟨hn, _⟩
  · rw [hp s' s, ← PairInputs.pair_toReal, hQ]
  · exact (hn hcast).elim

theorem upper_exact_pair_mismatch_refused (h : U.BValidWithin ε) {a : Fin nU} (ha : U.enacted = some a)
    {I : PairInputs nS nU ℝ} (hI : ReadsPair U I) (hcast : ∃ Q : PairInputs nS nU ℚ, Q.toReal = I)
    (s' s : Fin nS) : ∀ ε' : ℝ,
    ¬ (bumpPair U a s' s 1 zero_le_one h.table.2.2.1).BValidWithin ε' := by
  intro ε' bad
  have e := pair_of_cast (checks_of_reads h ha hI) hcast s' s
  have e' := pair_of_cast (checks_of_reads bad ha hI) hcast s' s
  simp [bumpPair, bump, e] at e'

theorem upper_fallback_pair_gap_refused (h : U.BValidWithin ε) {a : Fin nU} (ha : U.enacted = some a)
    {I : PairInputs nS nU ℝ} (hI : ReadsPair U I) (hcast : ¬ ∃ Q : PairInputs nS nU ℚ, Q.toReal = I)
    (s' s : Fin nS) :
    ¬ (bumpPair U a s' s (2 * max ε 0 + 1) (by have := le_max_right ε (0 : ℝ); linarith)
      h.table.2.2.1).BValidWithin ε := by
  intro bad
  have fallback {f : Fin nS → Fin nS → ℝ} (hc : I.Checks ε a f) : |f s' s - I.pair a s' s| ≤ ε :=
    hc.elim (fun ⟨Q, hQ, _⟩ => (hcast ⟨Q, hQ⟩).elim) (fun hf => hf.2 s' s)
  have old := (abs_le.mp (fallback (checks_of_reads h ha hI))).1
  have changed := (abs_le.mp (fallback (checks_of_reads bad ha hI))).2
  simp only [bumpPair, bump, if_true] at changed
  have hm := le_max_left ε (0 : ℝ)
  linarith

/-- Scale the next record's raw starting counts, its before payload and the
corresponding part of after. Inference still reads exactly the same rows. -/
noncomputable def reseedUpper (V : Record below nL nE nP nS nO nU)
    (h : V.BValidWithin ε) : Record below nL nE nP nS nO nU :=
  { V with
    bBefore := ⟨fun u s s' => 2 * V.bBefore.b u s s', fun u s s' => mul_pos (by norm_num) (V.bBefore.pos u s s')⟩
    B := { V.B with
      before := fun u s' s => 2 * V.B.before u s' s
      after := fun u s' s => V.B.after u s' s + V.B.omega * V.B.before u s' s }
    bAfter := ⟨fun u s s' => V.bAfter.b u s s' + V.B.omega * V.bBefore.b u s s',
      fun u s s' => add_pos (V.bAfter.pos u s s') (mul_pos h.table.1 (V.bBefore.pos u s s'))⟩ }

theorem reseed_upper_same_norm (h : V.BValidWithin ε) : (reseedUpper V h).bBefore.norm = V.bBefore.norm := by
  funext u s s'
  change (2 * V.bBefore.b u s s') / (∑ z, 2 * V.bBefore.b u s z) = _
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

theorem reseed_upper_b_valid (h : V.BValidWithin ε) : (reseedUpper V h).BValidWithin ε := by
  refine ⟨⟨h.table.1, h.table.2.1, h.table.2.2.1,
    fun u s' s => mul_pos (by norm_num) (h.table.2.2.2.1 u s' s), fun u s' s => ?_⟩,
    ?_, ?_, h.rates, h.action, h.active, ?_, h.off, h.pair⟩
  · change V.B.after u s' s + V.B.omega * V.B.before u s' s =
      V.B.omega * (2 * V.B.before u s' s) + V.B.eta * V.B.pairMass u s' s
    rw [h.table.2.2.2.2]
    ring
  · intro u s s'
    change 2 * V.B.before u s' s = 2 * V.bBefore.b u s s'
    rw [h.before_eq]
  · intro u s s'
    change V.B.after u s' s + V.B.omega * V.B.before u s' s =
      V.bAfter.b u s s' + V.B.omega * V.bBefore.b u s s'
    rw [h.after_eq, h.before_eq]
  · obtain ⟨x, hd, hb⟩ := h.model_exists
    exact ⟨x, hd, hb.trans (reseed_upper_same_norm h).symm⟩

/-- Re-seeding preserves validity of the second node taken alone. The stack
must still reject it at the exact raw B seam. -/
theorem reseed_upper_valid [NeZero nL] [NeZero nE] (h : V.ValidWithin ε) :
    (reseedUpper V h.upper.b).ValidWithin ε := by
  refine ⟨{ h.upper with b := reseed_upper_b_valid h.upper.b, model := ?_ },
    h.lower_iff, h.lower_valid, h.handed_some, h.descend, h.ascend, h.adjacent⟩
  intro t r hr
  obtain ⟨hA, hC, hB, hD, hE⟩ := h.upper.model t r hr
  exact ⟨hA, hC, hB.trans (reseed_upper_same_norm h.upper.b).symm, hD, hE⟩

theorem reseed_upper_carry_refused [NeZero nL] [NeZero nE] [NeZero nS] [NeZero nU]
    (h : ValidStackWithin ε [U, V]) (hb : V.BValidWithin ε) : ∀ ε' : ℝ,
    ¬ ValidStackWithin ε' [U, reseedUpper V hb] := by
  intro ε' hbad
  have hp := V.bBefore.pos 0 0 0
  have he := (List.isChain_pair.mp h.2).1
  have he' := (List.isChain_pair.mp hbad.2).1
  have eq := congrFun (congrFun (congrFun (he'.trans he.symm) 0) 0) 0
  change 2 * V.bBefore.b 0 0 0 = V.bBefore.b 0 0 0 at eq
  linarith

end Plants

section Fixtures

-- Infer the checked inputs and sidecar from the existing proofs; do not
-- reconstruct the fixture with a new action, pair or carry table.
def fixtureInputs {nS nU : ℕ} {I : Inputs nS nU} {Q : BRecord nS nU} (_ : checkB I Q = true) := I
def fixturePayload {nS nU : ℕ} {I : Inputs nS nU} {Q : BRecord nS nU} (_ : checkB I Q = true) := Q

/-- Exact positive using the existing BL-3E two-state/two-action fixture
(the checked cells with marginals `(5,21)/26` and `(3,10)/13`). This lifts
the real checked payload under the supplied matching outside record, not an
existence claim that those attachments are available for a live stack. -/
theorem upper_positive_fixture_rec {n₁ nL nE nP nO : ℕ} {below : RecLevel n₁}
    {U : Record below nL nE nP 2 nO 2}
    (hA : BAnchors U) (hI : ExactInputs U (fixtureInputs Examples.positive_fixture))
    (hQ : (fixturePayload Examples.positive_fixture).toReal = U.B) :
    U.BValidWithin 0 ∧ U.enacted = some 0 :=
  ⟨checkB_upper_sound_rec _ _ 0 hA hI hQ Examples.positive_fixture, hI.action.symm⟩

/-- The existing BL-3E stop-zero fixture lifts with no enacted pair input.
Its matching outside record passes the same checker theorem and forgets only. -/
theorem upper_stop_zero_fixture_rec {n₁ nL nE nP nO : ℕ} {below : RecLevel n₁}
    {U : Record below nL nE nP 2 nO 2}
    (hA : BAnchors U) (hI : ExactInputs U (fixtureInputs Examples.stop_zero_forgets_only))
    (hQ : (fixturePayload Examples.stop_zero_forgets_only).toReal = U.B) :
    U.BValidWithin 0 ∧ U.enacted = none ∧
      ∀ u s s', U.B.pairMass u s' s = 0 ∧ U.bAfter.b u s s' = U.omegaB.val * U.bBefore.b u s s' := by
  have hb := checkB_upper_sound_rec _ _ 0 hA hI hQ Examples.stop_zero_forgets_only
  have ha : U.enacted = none := hI.action.symm
  have hs : U.core.stop.val = 0 := by
    by_contra hn
    have he := hb.active.mpr (by omega)
    simp [ha] at he
  exact ⟨hb, stop_zero_forgets_rec hb hs⟩

end Fixtures

#print axioms checkB_upper_sound_rec
#print axioms checkB_upper_norm_rec
#print axioms stop_zero_forgets_rec
#print axioms upper_sidecar_rec
#print axioms checkB_certified_upper_rec
#print axioms enacted_candidate_rec
#print axioms u8_rec
#print axioms u8_stop_zero_rec
#print axioms raw_carry_rec
#print axioms next_step_reads_after_rec
#print axioms u8_stack_rec
#print axioms u8_stack_with_lower_rec
#print axioms unanswered_u8_fixture_rec
#print axioms u8_stock_to_rec
#print axioms u8_stack_stock_to_rec
#print axioms enacted_candidate_stock_to_rec
#print axioms legacy_enacted_to_rec
#print axioms legacy_sidecar_to_rec
#print axioms checkB_upper_stock_to_rec
#print axioms legacy_raw_carry_to_rec
#print axioms bumpPair_numeric
#print axioms upper_unenacted_credit_refused
#print axioms upper_exact_pair_mismatch_refused
#print axioms upper_fallback_pair_gap_refused
#print axioms reseed_upper_same_norm
#print axioms reseed_upper_b_valid
#print axioms reseed_upper_valid
#print axioms reseed_upper_carry_refused
#print axioms upper_positive_fixture_rec
#print axioms upper_stop_zero_fixture_rec

#print axioms CertifiedEnactment.selects
#print axioms upper_sidecar_rec
#print axioms enacted_candidate_rec

end DarkTower.WarMachine.LifecycleUpperTransitionRec
