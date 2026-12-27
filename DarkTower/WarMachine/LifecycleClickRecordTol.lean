import DarkTower.WarMachine.LifecycleClickModelD
import DarkTower.WarMachine.LifecycleAnswerRule
import DarkTower.AIF.OutsideKindRecordTol
import DarkTower.AIF.RationalCheckTrial
import DarkTower.WarMachine.LifecycleCountSliceClick

/-! # Record-side typed clicks

The adapter and all discrete decisions read the record, not nearby cells of an
ideal execution. The numerical trial seam does not establish an enclosure of
that execution, and an ε-most action does not certify selection.

No fully rational record with a receipt is valid at ε = 0; rational checkers certify at a stated positive ε.
Here the receipt is the click's `.said` receipt, with at least two outcomes and
positive generic counts; `no_full_cast_click_at_zero` records that scope. -/

namespace DarkTower.WarMachine.LifecycleClickRecordTol

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleTurn LifecycleTurnModel LifecycleClickModel LifecycleClickModelD LifecycleClickTransitions
open LifecycleCountSlice LifecycleCountSliceGeneral LifecycleClickLevel
open LifecycleCountSliceInstance (PolicyN)
open LifecycleUpper LifecycleUpperOutside OutsideKindRecord OutsideKindEnactedB

set_option autoImplicit false

/-- Only the record-to-trial numeric table comparisons have tolerance. Policy
indices, receipts, the stored rational belief facts and observation/action
identity are exact. -/
def ModelRecordRepresentsTrialWithin {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU : ℕ} (ε : ℝ) (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
    (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
    (c : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  ∃ (t₀ : Fin (H+1)) (r₀ r₁ : StepRecord nP nS nO nU H),
    t₀.val + 1 = c.step.val ∧
    Function.Bijective c.stateIndex ∧ Function.Bijective c.actionIndex ∧
    Function.Bijective c.observationIndex ∧ Function.Bijective c.policyOf ∧
    c.trialRecord.step t₀ = some r₀ ∧ c.trialRecord.step c.step = some r₁ ∧
    c.trialRecord.rcv t₀ = some .nothing ∧
    c.trialRecord.rcv c.step = some (.said r₁.obs) ∧
    r₀.action = some (c.actionIndex (actionOf (selectedSliceAction c.facts.selectedAction))) ∧
    (∀ r, (r = r₀ ∨ r = r₁) →
      (∀ s o, |r.A (c.stateIndex s) (c.observationIndex o) - trial.gen.model.A s o| ≤ ε) ∧
      (∀ u s s', |r.B (c.actionIndex u) (c.stateIndex s) (c.stateIndex s') -
        trial.gen.model.B u s s'| ≤ ε) ∧
      (∀ s, |r.D (c.stateIndex s) - trial.gen.model.q₀ s| ≤ ε) ∧
      (∀ n o, |r.C n (c.observationIndex o) - trial.gen.C.mass n.val o| ≤ ε) ∧
      (∀ p, |(r.E p).value - trial.gen.E.weight (c.policyOf p)| ≤ ε) ∧
      (∀ p n, r.policy p n = c.actionIndex ((c.policyOf p) n))) ∧
    (∃ prior, r₀.priorUnder c.policy = some prior ∧
      prior (c.stateIndex (truthState .holds .notProbed)) =
        c.facts.before.claimBelief c.facts.selectedAction.holeId) ∧
    match c.facts.received with
    | .observed o => r₁.obs = c.observationIndex (observedOf (some o.value) o.cost) ∧
        ∃ posterior, r₁.belief c.policy = some posterior ∧
          posterior (c.stateIndex (truthState .holds .probed)) +
            posterior (c.stateIndex (truthState .holds .notProbed)) =
          c.facts.after.claimBelief c.facts.selectedAction.holeId
    | .nothing cost => r₁.obs = c.observationIndex (observedOf none cost) ∧
        (selectedSliceAction c.facts.selectedAction = .returnToOperator →
          ∃ posterior, r₁.belief c.policy = some posterior ∧
            posterior (c.stateIndex (truthState .holds .probed)) +
              posterior (c.stateIndex (truthState .holds .notProbed)) =
              c.facts.after.claimBelief c.facts.selectedAction.holeId)

section Model

variable {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H nP nS nO nU : ℕ}
    (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
    (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
    (c : LifecycleClickRecord S U O nP nS nO nU H) (model : ClickModel)

private theorem abs_sub_zero_iff {x y : ℝ} : |x - y| ≤ 0 ↔ x = y := by
  rw [abs_nonpos_iff, sub_eq_zero]

theorem represents_iff_within_zero : ModelRecordRepresentsTrial trial truthState observedOf actionOf c ↔
    ModelRecordRepresentsTrialWithin 0 trial truthState observedOf actionOf c := by
  constructor <;> rintro ⟨t₀, r₀, r₁, ht, hS, hU, hO, hP, h₀, h₁, hc₀, hc₁, ha, htab, hp, hobs⟩
  all_goals
    refine ⟨t₀, r₀, r₁, ht, hS, hU, hO, hP, h₀, h₁, hc₀, hc₁, ha, ?_, hp, hobs⟩
    intro r hr
    simpa only [abs_sub_zero_iff] using htab r hr

/-- Exact adapter A/B on both click steps, via the record's own encodings. -/
def ModelCorrespondenceRec : Prop :=
  ∀ t r, (t = c.step ∨ t.val + 1 = c.step.val) → c.trialRecord.step t = some r →
    (∀ truth probe value cost,
      model.A (truth, probe) (value, cost) =
        r.A (c.stateIndex (truthState truth probe)) (c.observationIndex (observedOf value cost))) ∧
    ∀ action truth probe truth' probe',
      model.B action (truth, probe) (truth', probe') =
        r.B (c.actionIndex (actionOf action)) (c.stateIndex (truthState truth probe))
          (c.stateIndex (truthState truth' probe'))

/-- The A/B estimate against the trial is only a corollary. The adapter itself
uses the exact record tables even when these holes are nonzero. -/
def ModelCorrespondenceWithin (ε : ℝ) : Prop :=
  (∀ truth probe value cost, |model.A (truth, probe) (value, cost) -
    trial.gen.model.A (truthState truth probe) (observedOf value cost)| ≤ ε) ∧
  ∀ action truth probe truth' probe', |model.B action (truth, probe) (truth', probe') -
    trial.gen.model.B (actionOf action) (truthState truth probe) (truthState truth' probe')| ≤ ε

theorem correspondence_within {ε : ℝ}
    (hr : ModelRecordRepresentsTrialWithin ε trial truthState observedOf actionOf c)
    (hc : ModelCorrespondenceRec truthState observedOf actionOf c model) :
    ModelCorrespondenceWithin trial truthState observedOf actionOf model ε := by
  obtain ⟨_, _, r₁, _, _, _, _, _, _, h₁, _, _, _, htab, _⟩ := hr
  obtain ⟨hA, hB, _⟩ := htab r₁ (Or.inr rfl)
  obtain ⟨hcA, hcB⟩ := hc c.step r₁ (Or.inl rfl) h₁
  exact ⟨fun t p v k => by rw [hcA]; exact hA _ _,
    fun a t p t' p' => by rw [hcB]; exact hB _ _ _⟩

theorem correspondence_rec_iff_of_exact
    (hr : ModelRecordRepresentsTrial trial truthState observedOf actionOf c) :
    ModelCorrespondenceRec truthState observedOf actionOf c model ↔
      ModelCorrespondence trial truthState observedOf actionOf model := by
  constructor
  · intro h
    have hw := correspondence_within trial truthState observedOf actionOf c model
      ((represents_iff_within_zero trial truthState observedOf actionOf c).mp hr) h
    simpa only [ModelCorrespondenceWithin, ModelCorrespondence, abs_sub_zero_iff] using hw
  · intro h t r ht hstep
    obtain ⟨t₀, r₀, r₁, h₀t, _, _, _, _, h₀, h₁, _, _, _, htab, _⟩ := hr
    have hf : r = r₀ ∨ r = r₁ := by
      rcases ht with rfl | hlt
      · exact Or.inr (Option.some.inj (hstep.symm.trans h₁))
      · have he : t = t₀ := Fin.ext (Nat.add_right_cancel (hlt.trans h₀t.symm))
        subst t
        exact Or.inl (Option.some.inj (hstep.symm.trans h₀))
    obtain ⟨hA, hB, _⟩ := htab r hf
    exact ⟨fun t p v k => (h.1 t p v k).trans (hA _ _).symm,
      fun a t p t' p' => (h.2 a t p t' p').trans (hB _ _ _).symm⟩

end Model

abbrev ClickTrial := Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1

private noncomputable abbrev StateOf := fun (t : ClaimTruth) (p : Probe) => stateEquiv (t, p)
private noncomputable abbrev ObservationOf := fun (v : Option ObservationValue) (k : CostBucket) => observationEquiv (v, k)

/-- Rational projection of the two indexed tables the adapter reads. No log,
free energy, or whole posterior vector is required to be rational. -/
def RationalDecisionTables (record : ClickRecord) : Prop :=
  ∃ A : Fin StateN → Fin ObservationN → ℚ,
    ∃ B : Fin ActionN → Fin StateN → Fin StateN → ℚ,
      ∀ t r, record.trialRecord.step t = some r →
        (∀ s o, (A s o : ℝ) = r.A s o) ∧ (∀ u s s', (B u s s' : ℝ) = r.B u s s')

/-- The boxes bound the recorded policy mass of each action at the step
before the receipt. This is not an enclosure against an ideal run. -/
def EnclosesStepZero (R : ClickRecord) (B : ActionBoxes ActionN) : Prop :=
  ∀ r, R.trialRecord.step 0 = some r → ∀ (ht : r.step.val < 1) u,
    (B.lo u : ℝ) ≤ r.actionMass ht u ∧ r.actionMass ht u ≤ (B.hi u : ℝ)

/-- Indexed boxes for the recorded selection before the receipt. -/
def CertifiedClick (record : ClickRecord) (boxes : ActionBoxes ActionN) : Prop :=
  (∃ r a, record.trialRecord.step 0 = some r ∧ r.action = some a ∧
    r.step.val < 1 ∧ boxes.Certified (some a)) ∧ EnclosesStepZero record boxes

/-- Exact `Selects` on a stored step-zero mass vector, not a trial's masses. -/
def SelectsRecordedZero {nP nS nO nU : ℕ} (R : TrialRecord nP nS nO nU 1) (a : Fin nU) : Prop :=
  ∃ r, R.step 0 = some r ∧ r.action = some a ∧
    ∃ ht : r.step.val < 1, ∀ u, r.actionMass ht u ≤ r.actionMass ht a

/-- The upper action occurs at step zero, before the following lower click
at slot one. Require the stored action and the bounds on that same row. -/
def EnclosesUpperChoice {nP nS nO nU : ℕ} (R : TrialRecord nP nS nO nU 1)
    (B : ActionBoxes nU) (a : Fin nU) : Prop :=
  ∃ r, R.step 0 = some r ∧ r.action = some a ∧ ∃ ht : r.step.val < 1,
    ∀ u, (B.lo u : ℝ) ≤ r.actionMass ht u ∧ r.actionMass ht u ≤ (B.hi u : ℝ)

theorem EnclosesUpperChoice.selects {nP nS nO nU : ℕ} {R : TrialRecord nP nS nO nU 1}
    {B : ActionBoxes nU} {a : Fin nU} (h : EnclosesUpperChoice R B a) (hc : B.Certified (some a)) :
    SelectsRecordedZero R a := by
  obtain ⟨r, hr, ha, ht, hm⟩ := h
  exact ⟨r, hr, ha, ht, B.certified_max hc hm⟩

theorem declaredTol_zero : DeclaredTol epsilonMax 0 := by
  norm_num [DeclaredTol, epsilonMax, deltaMax]

theorem gap_over_cap : ¬ DeclaredTol epsilonMax (1/50) := by
  norm_num [DeclaredTol, epsilonMax, deltaMax]

private noncomputable def scalarIncoming (record : ClickRecord)
    (model : ClickModel) (ha : ModelAdapterConsistent ⟨record.facts, model⟩) : Belief SliceState :=
  let b := activeBelief record.facts
  let hb := activeBelief_bounded ⟨record.facts, model⟩ ha
  ⟨prior b, prior_nonneg b hb.1 hb.2, prior_sum b⟩

/-- At the first step the selected prior is exactly the handed vector, even
at positive ε. Only the record-to-trial model comparison is approximate. -/
theorem priorUnder_eq_handed {record : ClickRecord} {ε : ℝ}
    (hv : record.trialRecord.RunValid ε) {d : Fin StateN → ℝ}
    (hd : record.trialRecord.dHanded = some d)
    {t₀ : Fin 2} {r₀ r₁ : StepRecord PolicyN StateN ObservationN ActionN 1}
    (ht : t₀.val + 1 = record.step.val) (h₀ : record.trialRecord.step t₀ = some r₀)
    (h₁ : record.trialRecord.step record.step = some r₁)
    (hc : record.trialRecord.rcv t₀ = some .nothing) : r₀.priorUnder record.policy = some d := by
  have hlt₀ : t₀ < record.step := by change t₀.val < record.step.val; omega
  have hactive : (record.trialRecord.step record.step).isSome := h₁.symm ▸ rfl
  have hlt := lt_of_lt_of_le hlt₀ ((hv.step_iff _).mp hactive)
  have hz : t₀.val = 0 := by have := record.step.isLt; omega
  have hi : r₀.step.val = 0 := by rw [hv.index _ _ h₀, hz]
  have he := (hv.before _ _ _ hlt h₀ hc).belief
  change r₀.BeliefValidNothing ε at he
  rw [(he.first hi record.policy).1, (hv.handed_D _ hd).2 _ _ h₀]

theorem representsD_iff_of_prior {trial : ClickTrial} {ε : ℝ} {record : ClickRecord}
    (hv : record.trialRecord.RunValid ε) (hd : ScalarPriorRecord record) :
    ModelRecordRepresentsTrialWithinD ε trial StateOf ObservationOf actionEquiv record ↔
      ModelRecordRepresentsTrialWithin ε trial StateOf ObservationOf actionEquiv record := by
  obtain ⟨d, hd, hs⟩ := hd
  constructor <;>
    rintro ⟨t₀, r₀, r₁, ht, hS, hU, hO, hP, h₀, h₁, hc₀, hc₁, ha, htab, ⟨q, hq, hb⟩, hobs⟩ <;>
    refine ⟨t₀, r₀, r₁, ht, hS, hU, hO, hP, h₀, h₁, hc₀, hc₁, ha, htab, ⟨q, hq, ?_⟩, hobs⟩
  all_goals
    have hqd := Option.some.inj (hq.symm.trans (priorUnder_eq_handed hv hd ht h₀ h₁ hc₀))
    subst q
    have hz : d (record.stateIndex (StateOf .holds .probed)) = 0 := by
      exact (hs (.holds, .probed)).symm.trans (by simp [prior, LifecycleTurnModel.initial])
    simpa only [hz, zero_add] using hb

structure TypedClickRec (trial : ClickTrial) (ε : ℝ) where
  record : ClickRecord
  rational : RationalDecisionTables record
  step : record.step = 1
  index : record.actionIndex = id
  model : ClickModel
  incoming : Belief SliceState
  handedModel : HandedPriorFor record incoming
  adapter : ModelAdapterConsistentD ⟨record.facts, model⟩ incoming
  correspondence : ModelCorrespondenceRec StateOf ObservationOf actionEquiv record model
  represents : ModelRecordRepresentsTrialWithinD ε trial StateOf ObservationOf actionEquiv record
  valid : record.trialRecord.Valid ε
  cap : DeclaredTol epsilonMax ε
  boxes : ActionBoxes ActionN
  certified : CertifiedClick record boxes

/-- `ModelCorrespondenceRec` already identifies the in-use B on both steps.
Specialize it to the step from which the forward update runs. -/
theorem TypedClickRec.stepZero_modelB {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    {r : StepRecord PolicyN StateN ObservationN ActionN 1} (hr : T.record.trialRecord.step 0 = some r)
    (u : SliceAction) (s s' : SliceState) :
    T.model.B u s s' = r.B (actionEquiv u) (T.record.stateIndex (stateEquiv s))
      (T.record.stateIndex (stateEquiv s')) := by
  have h := (T.correspondence 0 r (Or.inr (by rw [T.step]; rfl)) hr).2 u s.1 s.2 s'.1 s'.2
  simpa only [T.index, id_eq, Prod.eta] using h

theorem HandedPriorFor.unique {R : ClickRecord} {d e : Belief SliceState}
    (hd : HandedPriorFor R d) (he : HandedPriorFor R e) : d.p = e.p := by
  obtain ⟨x, hx, hdx⟩ := hd
  obtain ⟨y, hy, hey⟩ := he
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact funext fun s => (hdx s).trans (hey s).symm

/-- This projection reads the retained prior, so it also covers an exhausted
click with no Bayes update in its adapter outcome. -/
theorem TypedClickRec.before_holdsMass {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε) :
    holdsMass T.incoming.p = T.record.facts.before.claimBelief T.record.facts.selectedAction.holeId := by
  obtain ⟨d, hd, hs⟩ := T.handedModel
  obtain ⟨t₀, r₀, r₁, ht, _, _, _, _, h₀, h₁, hc₀, _, _, _, ⟨q, hq, hb⟩, _⟩ := T.represents
  have he := Option.some.inj (hq.symm.trans (priorUnder_eq_handed T.valid.runValid hd ht h₀ h₁ hc₀))
  subst q
  simpa only [holdsMass, hs, StateOf] using hb

/-- Exact descent is an explicit premise here. A positive-ε stack bound alone
is not an equality between the handed cells and the upper prediction. -/
theorem TypedClickRec.before_of_exact_descent {ι : Type} [Fintype ι] {trial : ClickTrial} {ε : ℝ}
    (T : TypedClickRec trial ε) (counts : UpperCounts) (P : UpperObservation ι → ℝ) (b : ℚ)
    (hP : ∀ o, 0 ≤ P o) (hSum : ∑ o, P o = 1) (hb : (b : ℝ) = predictedHolds P)
    (hD : ∀ s, T.incoming.p s = ∑ o, toLowerState counts o s * P o) :
    (T.record.facts.before.claimBelief T.record.facts.selectedAction.holeId : ℝ) =
      (2 * counts.leak + (1 - counts.leak) * (b : ℝ)) / (1 + 3 * counts.leak) := by
  rw [← T.before_holdsMass, funext hD]
  exact holdsMass_of_descent counts P b hP hSum hb

/-- At any ε, the legacy representation rejects a supplied handed record if
its old selected cell is not the exact scalar kept in `before`. -/
theorem legacy_representation_refused {trial : ClickTrial} {ε : ℝ} {R : ClickRecord}
    (hv : R.trialRecord.RunValid ε) {D : Belief SliceState} (hD : HandedPriorFor R D)
    (hne : D.p (.holds, .notProbed) ≠ (R.facts.before.claimBelief R.facts.selectedAction.holeId : ℝ)) :
    ¬ ModelRecordRepresentsTrialWithin ε trial StateOf ObservationOf actionEquiv R := by
  obtain ⟨d, hd, hs⟩ := hD
  rintro ⟨t₀, r₀, r₁, ht, _, _, _, _, h₀, h₁, hc₀, _, _, _, ⟨q, hq, hb⟩, _⟩
  have he := Option.some.inj (hq.symm.trans (priorUnder_eq_handed hv hd ht h₀ h₁ hc₀))
  subst q
  exact hne ((hs (.holds, .notProbed)).trans hb)

open Witnesses in
/-- The symmetric lower return is accepted at the adapter; a retained record
with those facts and D cannot satisfy the old cell representation. The latter
claim is conditional on the supplied record, not a constructed stack. -/
theorem symmetric_return_and_legacy_refusal :
    ModelAdapterConsistentD ⟨LifecycleProperties.goodReturnClick, LifecycleProperties.loopModel⟩ leakyD ∧
    ∀ {R : ClickRecord} {X : ClickTrial} {ε : ℝ},
      R.facts = LifecycleProperties.goodReturnClick → R.trialRecord.RunValid ε →
      HandedPriorFor R leakyD →
      ¬ ModelRecordRepresentsTrialWithin ε X StateOf ObservationOf actionEquiv R := by
  refine ⟨symmetric_return_accepted, fun hf hvalid hD => legacy_representation_refused hvalid hD ?_⟩
  rw [hf]
  -- The selected scalar is 1/2; the actual holds/not-probed cell is 257/518.
  change (257/518 : ℝ) ≠ ((1/2 : ℚ) : ℝ)
  norm_num

open Witnesses in
/-- The asymmetric return is accepted by the probe-sensitive model. The old
representation refuses its selected prior cell (769/1036), not the marginal
(773/1036). -/
theorem asymmetric_return_and_legacy_refusal :
    ModelAdapterConsistentD ⟨asymmetricReturn, leakSensitiveModel⟩ asymmetricD ∧
    ∀ {R : ClickRecord} {X : ClickTrial} {ε : ℝ},
      R.facts = asymmetricReturn → R.trialRecord.RunValid ε → HandedPriorFor R asymmetricD →
      ¬ ModelRecordRepresentsTrialWithin ε X StateOf ObservationOf actionEquiv R := by
  refine ⟨asymmetric_return_accepted, fun hf hvalid hD => legacy_representation_refused hvalid hD ?_⟩
  rw [hf]
  change (769/1036 : ℝ) ≠ ((773/1036 : ℚ) : ℝ)
  norm_num

open Witnesses in
/-- Matching the lower scalar is not enough: the unprobed one-half prior is
refused for the symmetric leaky record despite its identical holds marginal. -/
theorem same_marginal_wrong_cells_refused {R : ClickRecord} (hD : HandedPriorFor R leakyD) :
    ∀ d : Belief SliceState, d.p = prior (1/2) →
      holdsMass d.p = holdsMass leakyD.p ∧ ¬ HandedPriorFor R d := by
  intro d hd
  refine ⟨by rw [hd, leaky_marginal]; norm_num [holdsMass, prior, LifecycleTurnModel.initial], ?_⟩
  intro h
  exact leaky_not_scalar_prior ((HandedPriorFor.unique hD h).trans hd)

theorem TypedClickRec.not_indeterminate {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε) :
    ¬ T.boxes.Certified none := by
  intro h
  obtain ⟨_, a, _, _, _, ha⟩ := T.certified.1
  exact T.boxes.indeterminate_no_index h a ha

/-- The recorded action is an exact maximizer, not merely ε-most. -/
theorem TypedClickRec.selects {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε) :
    ∃ a, SelectsRecordedZero T.record.trialRecord a := by
  obtain ⟨⟨r, a, hr, ha, ht, hc⟩, hm⟩ := T.certified
  exact ⟨a, r, hr, ha, ht, T.boxes.certified_max hc (hm r hr ht)⟩

theorem typed_click_gap_refused (trial : ClickTrial) : ¬ Nonempty (TypedClickRec trial (1/50)) := by
  rintro ⟨T⟩
  exact gap_over_cap T.cap

section Stack

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (LifecycleUpperOperator.OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

variable (P : LifecycleUpperTransitions.Setup ι M Bn)

/-- Upper step one is the click after the certified upper action. Neither the
lower record nor the upper action is read from an actual `StockRun`. -/
structure ExecutionRec (trial : ClickTrial) (ε : ℝ) (upper : LifecycleRecord ι)
    (q : ClickRecLevel.Rec) (u : Fin (UpperActionN ι)) where
  upperValid : upper.ValidWithin ε
  lower : upper.lower 1 = some q
  upperBoxes : ActionBoxes (UpperActionN ι)
  upperCertified : upperBoxes.Certified (some u)
  upperEncloses : EnclosesUpperChoice upper.core upperBoxes u
  upperEnacted : upper.enacted = some u
  click : TypedClickRec trial ε
  stored : click.record.trialRecord = q
  boundary : BoundaryValid click.record.facts
  worked : ClickWorksOnChosen P.field ((Fintype.equivFin ι).symm u) click.record.facts

omit [DecidableEq M] in
theorem execution_tie_rec {trial : ClickTrial} {ε : ℝ} {upper : LifecycleRecord ι}
    {q : ClickRecLevel.Rec} {u : Fin (UpperActionN ι)} (E : ExecutionRec P trial ε upper q u)
    (identifies : Function.Injective P.field.holeId) :
    (q.step 0).bind StepRecord.action = some (actionEquiv (selectedSliceAction E.click.record.facts.enactedAction)) ∧
    E.click.record.facts.enactedAction.holeId = P.field.holeId ((Fintype.equivFin ι).symm u) ∧
    ∀ i, P.field.holeId i = E.click.record.facts.enactedAction.holeId →
      Fintype.equivFin ι i = u := by
  obtain ⟨t₀, r₀, _, ht, _, _, _, _, h₀, _, _, _, ha, _⟩ := E.click.represents
  have hz : t₀ = 0 := by
    rw [E.click.step] at ht
    apply Fin.ext
    exact Nat.add_right_cancel ht
  rw [hz, E.stored] at h₀
  have he := (congrArg LifecycleAction.holeId E.boundary.2.2.1.symm).trans E.worked
  refine ⟨?_, he, fun i hi => ?_⟩
  · rw [h₀]
    simpa [E.click.index, E.boundary.2.2.1] using ha
  · rw [identifies (hi.trans he), Equiv.apply_symm_apply]

/-- The stock type guarantees equality with real A/B, not rational A/B, and
its selection proof gives no rational interval boxes. Supply both witnesses. -/
noncomputable def typedClick_to_rec {c : SliceTables} {h : HandedDown (Fin StateN)}
    {r : ClickRun c P.lowerβ h} (T : LifecycleAnswerRule.TypedClick P r)
    (hE : ∃ π, 0 < c.e.weight π) (hQ : RationalDecisionTables T.record)
    (boxes : ActionBoxes ActionN) (hb : CertifiedClick T.record boxes)
    (hd : ScalarPriorRecord T.record)
    (hcap : DeclaredTol epsilonMax 0 := declaredTol_zero) :
    TypedClickRec (c.trialOf P.lowerβ Nat.one_pos (some h)) 0 where
  record := T.record
  rational := hQ
  step := T.step
  index := T.index
  model := T.model
  incoming := scalarIncoming T.record T.model T.adapter
  handedModel := hd
  adapter := (modelAdapterD_iff_of_prior _ _ rfl).mpr T.adapter
  correspondence := (correspondence_rec_iff_of_exact _ _ _ _ _ _ T.represents).mpr T.correspondence
  represents := (representsD_iff_of_prior (by rw [T.stored]; exact (r.record_valid _ _ _ hE).runValid) hd).mpr
    ((represents_iff_within_zero _ _ _ _ _).mp T.represents)
  valid := by rw [T.stored]; exact r.record_valid _ _ _ hE
  cap := hcap
  boxes := boxes
  certified := hb

/-- O3 has no model adapter or rational/box witnesses. Add them explicitly,
along with the connection to the supplied upper record, not an ideal output. -/
noncomputable def execution_to_rec {c : SliceTables} {h : HandedDown (Fin StateN)}
    {r : ClickRun c P.lowerβ h} {q : ClickRecLevel.Rec} {u : Fin (UpperActionN ι)}
    (E : Execution P r q u) {upper : LifecycleRecord ι} (hu : upper.Valid)
    (hl : upper.lower 1 = some q) (he : upper.enacted = some u)
    (upperBoxes : ActionBoxes (UpperActionN ι)) (huc : upperBoxes.Certified (some u))
    (hue : EnclosesUpperChoice upper.core upperBoxes u)
    (model : ClickModel) (ha : ModelAdapterConsistent ⟨E.record.facts, model⟩)
    (hm : ModelCorrespondence (c.trialOf P.lowerβ Nat.one_pos (some h)) StateOf ObservationOf actionEquiv model)
    (hQ : RationalDecisionTables E.record) (boxes : ActionBoxes ActionN)
    (hb : CertifiedClick E.record boxes) (hd : ScalarPriorRecord E.record) : ExecutionRec P (c.trialOf P.lowerβ Nat.one_pos (some h)) 0 upper q u :=
  ⟨(upper.valid_iff_validWithin_zero).mp hu, hl, upperBoxes, huc, hue, he,
    ⟨E.record, hQ, E.step, E.index, model, scalarIncoming E.record model ha, hd,
      (modelAdapterD_iff_of_prior _ _ rfl).mpr ha,
      (correspondence_rec_iff_of_exact _ _ _ _ _ _ E.represents).mpr hm,
      (representsD_iff_of_prior (by rw [E.stored]; exact (hu.lower_valid 1 q hl).runValid) hd).mpr
        ((represents_iff_within_zero _ _ _ _ _).mp E.represents),
      (by rw [E.stored]; exact hu.lower_valid 1 q hl), declaredTol_zero, boxes, hb⟩, E.stored, E.boundary, E.worked⟩

end Stack

open scoped BigOperators

private theorem sum_one_of_dist {n : ℕ} {x : Fin n → ℝ} (h : IsDist 0 x) : ∑ i, x i = 1 := by
  have hh := h.2
  rwa [abs_nonpos_iff, sub_eq_zero] at hh

/-- Kernel-check the exact-record side of the obstruction. -/
theorem exact_said_log_interior {nP nS nO nU H : ℕ} {R : TrialRecord nP nS nO nU H}
    (h : R.Valid 0) {r : StepRecord nP nS nO nU H} {o o' : Fin nO} (ho : o' ≠ o)
    (hr : R.step R.stop = some r) (hc : R.rcv R.stop = some (.said o)) :
    ∃ p l, r.logEvidence p = some l ∧ 0 < Real.exp l ∧ Real.exp l < 1 := by
  have hs := h.atStop r (.said o) hr hc
  have hb : r.BeliefValidWith (fun s => r.A s o) 0 := hs.belief
  have hpost := sum_one_of_dist hs.posterior.posterior_dist
  have hp : ∃ p, r.posterior p ≠ 0 := by
    by_contra! hn
    simp [hn] at hpost
  obtain ⟨p, hp⟩ := hp
  have hlp : (r.logPosterior p).isSome := by
    cases hlog : r.logPosterior p with
    | none => exact False.elim (hp (hs.posterior.posterior_none p hlog))
    | some x => rfl
  have hf := ((hs.posterior.logPosterior_iff p).mp hlp).1
  have hbel := (hb.F_iff p).mp hf
  obtain ⟨pr, hpr, he⟩ := (hb.belief_iff p).mp hbel
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((hb.logEvidence_iff p).mpr hbel)
  have hlog := hb.logEvidence_eq p pr l hpr hl
  simp only [sub_zero, add_zero] at hlog
  have heq := le_antisymm hlog.1 hlog.2
  have hprior := hb.prior_dist p pr hpr
  have hpriorSum := sum_one_of_dist hprior
  obtain ⟨W, hW⟩ := h.whole_present
  have hApos (s : Fin nS) (i : Fin nO) : 0 < r.A s i := by
    have ha := h.model_A W hW R.stop r hr s i
    rw [abs_nonpos_iff, sub_eq_zero] at ha
    rw [ha]
    exact div_pos ((h.counts_pos W hW).1 s i)
      (Finset.sum_pos' (fun j _ => ((h.counts_pos W hW).1 s j).le) ⟨i, Finset.mem_univ _, (h.counts_pos W hW).1 s i⟩)
  have hAlt (s : Fin nS) : r.A s o < 1 := by
    have hrSum := sum_one_of_dist (hs.model.1 s)
    rw [← hrSum, ← Finset.sum_erase_add _ (fun i => r.A s i) (Finset.mem_univ o)]
    have hpos : 0 < ∑ i ∈ Finset.univ.erase o, r.A s i :=
      Finset.sum_pos' (fun i _ => (hs.model.1 s).1 i)
        ⟨o', Finset.mem_erase.mpr ⟨ho, Finset.mem_univ _⟩, hApos s o'⟩
    linarith
  have hsp : ∃ s, 0 < pr s := by
    by_contra! hn
    have hzero (s : Fin nS) : pr s = 0 := le_antisymm (hn s) (hprior.1 s)
    simp [hzero] at hpriorSum
  obtain ⟨s, hsp⟩ := hsp
  refine ⟨p, l, hl, Real.exp_pos _, ?_⟩
  rw [heq, ← hpriorSum]
  apply Finset.sum_lt_sum
  · intro i _
    simpa using mul_le_mul_of_nonneg_right (hAlt i).le (hprior.1 i)
  · exact ⟨s, Finset.mem_univ _, by simpa using mul_lt_mul_of_pos_right (hAlt s) hsp⟩

/-- A full cast record forces a rational exponent in that open interval. -/
theorem full_cast_forces_rational_exp {nP nS nO nU H : ℕ} (Q : QTrialRecord nP nS nO nU H)
    (h : Q.toReal.Valid 0) {o o' : Fin nO} (ho : o' ≠ o)
    (hc : Q.toReal.rcv Q.toReal.stop = some (.said o)) :
    ∃ l x : ℚ, (x : ℝ) = Real.exp (l : ℝ) ∧ 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  have hh : (Q.toReal.step Q.toReal.stop).isSome := (h.step_iff _).mpr le_rfl
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hh
  obtain ⟨p, l, hl, hpos, hlt⟩ := exact_said_log_interior h ho hr hc
  obtain ⟨qr, hqr, rfl⟩ := Q.step_eq_some hr
  have hl' : ∃ q : ℚ, qr.logEvidence p = some q ∧ (q : ℝ) = l := by
    cases hq : qr.logEvidence p with
    | none => simp [QStepRecord.toReal, hq] at hl
    | some q => exact ⟨q, rfl, Option.some.inj (by simpa [QStepRecord.toReal, hq, castQ] using hl)⟩
  obtain ⟨q, _, rfl⟩ := hl'
  have hs := h.atStop qr.toReal (.said o) hr hc
  have hb : qr.toReal.BeliefValidWith (fun s => qr.toReal.A s o) 0 := hs.belief
  have hbel := (hb.logEvidence_iff p).mp (by simp [hl])
  obtain ⟨pr, hpr, _⟩ := (hb.belief_iff p).mp hbel
  have hpr' : ∃ v : Fin nS → ℚ, qr.priorUnder p = some v ∧ (fun s => (v s : ℝ)) = pr := by
    cases hv : qr.priorUnder p with
    | none => simp [QStepRecord.toReal, hv] at hpr
    | some v =>
      refine ⟨v, rfl, ?_⟩
      change castV v = pr
      exact Option.some.inj (by simpa [QStepRecord.toReal, hv] using hpr)
  obtain ⟨pr, _, rfl⟩ := hpr'
  have he := (hb.logEvidence_eq p _ _ hpr hl).1
  have he' := (hb.logEvidence_eq p _ _ hpr hl).2
  have hEq := le_antisymm (by simpa only [add_zero] using he') (by simpa only [sub_zero] using he)
  let x : ℚ := ∑ s, qr.A s o * pr s
  have hx : (x : ℝ) = Real.exp (q : ℝ) := by
    simpa [x, StepRecord.evidenceWith, QStepRecord.toReal] using hEq
  exact ⟨q, x, hx, hx.symm ▸ hpos, hx.symm ▸ hlt⟩

/-- State the only mathematical input outside the imported kernel library as
an explicit premise (a consequence of Hermite–Lindemann), not an axiom. -/
theorem no_full_cast_click_at_zero {nP nS nO nU : ℕ} [Nontrivial (Fin nO)]
    (exp_rat_only_zero : ∀ l x : ℚ, (x : ℝ) = Real.exp (l : ℝ) → l = 0)
    (Q : QTrialRecord nP nS nO nU 1) (h : Q.toReal.Valid 0) {o : Fin nO}
    (hc : Q.toReal.rcv 1 = some (.said o)) : False := by
  have hs : (1 : Fin 2) ≤ Q.toReal.stop :=
    (h.rcv_iff 1).mp (by simp [hc])
  have he : Q.toReal.stop = 1 := by
    apply Fin.ext
    have hh := Q.toReal.stop.isLt
    have hs' : 1 ≤ Q.toReal.stop.val := Fin.le_def.mp hs
    change Q.toReal.stop.val = 1
    omega
  obtain ⟨o', ho⟩ := exists_ne o
  obtain ⟨l, x, hEq, _, hlt⟩ := full_cast_forces_rational_exp Q h ho (he.symm ▸ hc)
  have hl := exp_rat_only_zero _ _ hEq
  rw [hl] at hEq
  norm_num at hEq
  linarith

namespace Examples

open LifecycleCountSliceClick LifecycleCountSliceClick.TablesExample LifecycleCountSliceStart
open LifecycleCountSliceInstance

private noncomputable def base : SliceTables := concentrations
  { instrument := fun _ _ => 1
    instrument_pos := fun _ _ => one_pos
    attemptCost := fun _ => 1
    attemptCost_pos := fun _ => one_pos
    returnCost := fun _ => 1
    returnCost_pos := fun _ => one_pos
    leak := 1
    leak_pos := one_pos
    preference := fun _ => 1
    preference_pos := fun _ => one_pos }

private noncomputable def β : PolicyTemperature := ⟨1, one_pos⟩
local notation "half₀" => (show (0 : ℚ) ≤ 1/2 by norm_num)
local notation "half₁" => (show (1/2 : ℚ) ≤ 1 by norm_num)
private noncomputable abbrev X := generalTrial (numericTables base) β (1/2) half₀ half₁
private noncomputable abbrev a := actionEquiv .returnToOperator

private noncomputable def boxes : ActionBoxes ActionN := by
  classical
  let m := fun u : Fin ActionN => if u = a then (1 : ℚ) else 0
  exact ⟨m, m, fun _ => le_rfl, false, by simp⟩

private theorem boxes_certified : boxes.Certified (some a) := by
  classical
  refine .selected rfl ⟨?_, ?_⟩
  · intro u hu
    simp [boxes, hu]
  · intro u hu
    by_contra hn
    have hx := hu a (Ne.symm hn)
    norm_num [boxes, hn] at hx

private theorem rational_tables :
    ∃ A : Fin StateN → Fin ObservationN → ℚ, ∃ B : Fin ActionN → Fin StateN → Fin StateN → ℚ,
      (∀ s o, (A s o : ℝ) = X.gen.model.A s o) ∧
      (∀ u s s', (B u s s' : ℝ) = X.gen.model.B u s s') := by
  classical
  let q := fun (s : Fin StateN) (o : Fin ObservationN) =>
    (1 : ℚ) + if o = observationEquiv (none, .low) ∧ s = stateEquiv (.holds, .notProbed) then 1 else 0
  refine ⟨fun s o => q s o / ∑ i, q s i, fun _ _ _ => 1 / (Fintype.card (Fin StateN) : ℚ), ?_, ?_⟩
  · intro s o
    change _ = (numericTables base).model.A s o
    rw [Concentrations.model_A]
    push_cast
    simp [q, numericTables, plantTables, apply_ite]
  · intro u s s'
    change _ = (numericTables base).model.B u s s'
    rw [Concentrations.model_B]
    simp [numericTables]

private theorem exact_fixture : ∃ T : TypedClickRec X 0,
    T.record.facts = numericUnansweredClick ∧ EnclosesStepZero T.record T.boxes ∧ ScalarPriorRecord T.record := by
  obtain ⟨turn, _hturn, I, _⟩ := numeric_unanswered_instance base β
  let R := startClickRecord turn ForgetRates.one 1 zero_le_one numericUnansweredClick
  have hRep : ModelRecordRepresentsTrial X StateOf ObservationOf actionEquiv R := I.represents
  obtain ⟨A, B, hA, hB⟩ := rational_tables
  have hQ : RationalDecisionTables R := by
    refine ⟨A, B, ?_⟩
    intro t r hr
    obtain ⟨_, _, r₁, _, _, _, _, _, _, h₁, _, _, _, htab, _⟩ := hRep
    have hs := I.genericValid.same R.step t r₁ r h₁ hr
    obtain ⟨ha, hb, _⟩ := htab r₁ (Or.inr rfl)
    exact ⟨fun s o => by rw [← hs.1]; exact (hA s o).trans (ha s o).symm,
      fun u s s' => by rw [← hs.2.1]; exact (hB u s s').trans (hb u s s').symm⟩
  have hpoint : EnclosesStepZero R boxes := by
    classical
    intro r hr ht u
    obtain ⟨t₀, r₀, _, ht₀, _, _, _, _, hs, h₁, hrc, _, _, htab, _⟩ := hRep
    have hz : t₀ = 0 := Fin.ext (Nat.add_right_cancel ht₀)
    subst t₀
    obtain rfl := Option.some.inj (hs.symm.trans hr)
    have hstop : (0 : Fin 2) < R.trialRecord.stop := by
      have hle := (I.genericValid.step_iff R.step).mp (by rw [h₁]; rfl)
      change (1 : Fin 2) ≤ R.trialRecord.stop at hle
      exact lt_of_lt_of_le (by decide) hle
    have hvalid := I.genericValid.before 0 r₀ .nothing hstop hs hrc
    have hp0 (p : Fin PolicyN) (hp : r₀.policy p ⟨r₀.step.val, ht⟩ ≠ a) : r₀.posterior p = 0 := by
      have hpol := (htab r₀ (Or.inl rfl)).2.2.2.2.2 p ⟨r₀.step.val, ht⟩
      have e : (⟨r₀.step.val, ht⟩ : Fin 1) = 0 := Subsingleton.elim _ _
      rw [e] at hpol
      have hne : R.policyOf p 0 ≠ a := by
        intro h; apply hp; rw [e, hpol]; exact h
      have hE := (htab r₀ (Or.inl rfl)).2.2.2.2.1 p
      have hEz : (r₀.E p).value = 0 := by
        rw [hE]
        change (if R.policyOf p 0 = a then (1 : ℝ) else 0) = 0
        rw [if_neg hne]
      apply hvalid.posterior.posterior_none
      cases hlog : r₀.logPosterior p with
      | none => rfl
      | some l =>
        have hlive := (hvalid.posterior.logPosterior_iff p).mp (by simp [hlog])
        exact False.elim ((not_lt_of_ge hEz.le) hlive.2)
    have hsum := sum_one_of_dist hvalid.posterior.posterior_dist
    have hm : r₀.actionMass ht u = if u = a then (1 : ℝ) else 0 := by
      unfold StepRecord.actionMass
      by_cases hu : u = a
      · subst u
        rw [if_pos rfl, ← hsum]
        apply Finset.sum_congr rfl
        intro p _
        split
        · rfl
        · rename_i hp
          rw [hp0 p hp]
      · rw [if_neg hu]
        apply Finset.sum_eq_zero
        intro p _
        split
        · rename_i hp
          exact hp0 p (hp.trans_ne hu)
        · rfl
    rw [hm]
    by_cases hu : u = a <;> simp [boxes, hu]
  have hcert : CertifiedClick R boxes := by
    obtain ⟨t₀, r₀, _, ht, _, _, _, _, hs, _, _, _, ha, _⟩ := hRep
    have hz : t₀ = 0 := Fin.ext (Nat.add_right_cancel ht)
    have h₀ : R.trialRecord.step 0 = some r₀ := hz ▸ hs
    have hi := I.genericValid.index 0 r₀ h₀
    exact ⟨⟨r₀, a, h₀, ha, by rw [hi]; decide, boxes_certified⟩, hpoint⟩
  have hd : ScalarPriorRecord R := by
    refine ⟨_, rfl, ?_⟩
    intro s
    change _ = LifecycleTurnModel.initial (1/2) (stateEquiv.symm (stateEquiv s))
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨⟨R, hQ, rfl, rfl, _, scalarIncoming R _ I.adapter, hd,
    (modelAdapterD_iff_of_prior _ _ rfl).mpr I.adapter,
    (correspondence_rec_iff_of_exact _ _ _ _ _ _ hRep).mpr I.correspondence,
    (representsD_iff_of_prior I.genericValid.runValid hd).mpr
      ((represents_iff_within_zero _ _ _ _ _).mp hRep), I.genericValid, declaredTol_zero, boxes, hcert⟩, rfl, hpoint, hd⟩

/-- Existing exact real no-answer click: exact rational A/B and claim cells,
without casting its other inference fields. -/
theorem exact_click_accepted : ∃ T : TypedClickRec X 0, EnclosesStepZero T.record T.boxes := by
  obtain ⟨T, _, h, _⟩ := exact_fixture
  exact ⟨T, h⟩

private def clearBeforeBelief (R : ClickRecord) : ClickRecord :=
  { R with facts := { R.facts with before := { R.facts.before with claimBelief := fun _ => 0 } } }

private theorem cleared_prior_refused {R : ClickRecord} (hfacts : R.facts = numericUnansweredClick)
    (hRep : ModelRecordRepresentsTrialWithin 0 X StateOf ObservationOf actionEquiv R) (ε : ℝ) :
    ¬ ModelRecordRepresentsTrialWithin ε X StateOf ObservationOf actionEquiv (clearBeforeBelief R) := by
  intro h
  obtain ⟨t, r, _, ht, _, _, _, _, hr, _, _, _, _, _, ⟨p, hp, hv⟩, _⟩ := hRep
  obtain ⟨t', r', _, ht', _, _, _, _, hr', _, _, _, _, _, ⟨p', hp', hv'⟩, _⟩ := h
  have et : t' = t := Fin.ext (Nat.add_right_cancel (ht'.trans ht.symm))
  subst t'
  have er : r' = r := Option.some.inj (hr'.symm.trans hr)
  subst r'
  have ep : p' = p := Option.some.inj (hp'.symm.trans hp)
  subst p'
  have hh : p (R.stateIndex (StateOf .holds .notProbed)) = (1/2 : ℝ) := by
    rw [hv, hfacts]
    norm_num [numericUnansweredClick, LifecycleProperties.goodReturnClick,
      LifecycleProperties.goodReturnAction, LifecycleProperties.goodReturnState,
      LifecycleAction.holeId, LifecycleTurn.Examples.state]
  change p (R.stateIndex (StateOf .holds .notProbed)) = ((0 : ℚ) : ℝ) at hv'
  rw [hh] at hv'
  norm_num at hv'

/-- The exact existing fixture is accepted, but changing only its retained
prior belief fact makes representation fail for every ε. -/
theorem prior_mismatch_refused : ∃ T : TypedClickRec X 0, ∀ ε : ℝ,
    ¬ ModelRecordRepresentsTrialWithin ε X StateOf ObservationOf actionEquiv (clearBeforeBelief T.record) := by
  obtain ⟨T, hfacts, _, hd⟩ := exact_fixture
  exact ⟨T, cleared_prior_refused hfacts ((representsD_iff_of_prior T.valid.runValid hd).mp T.represents)⟩

private noncomputable def bumpA (r : StepRecord PolicyN StateN ObservationN ActionN 1) :
    StepRecord PolicyN StateN ObservationN ActionN 1 :=
  { r with A := fun s o => r.A s o + if s = 0 ∧ o = 0 then 1/50 else 0 }

private noncomputable def bumpRecord (R : ClickRecord) : ClickRecord :=
  { R with trialRecord := { R.trialRecord with step := fun t => (R.trialRecord.step t).map bumpA } }

private theorem bump_at_gap {R : ClickRecord}
    (h : ModelRecordRepresentsTrial X StateOf ObservationOf actionEquiv R) :
    ModelRecordRepresentsTrialWithin (1/50) X StateOf ObservationOf actionEquiv (bumpRecord R) := by
  obtain ⟨t, r₀, r₁, ht, hS, hU, hO, hP, h₀, h₁, hc₀, hc₁, ha, htab, hp, hobs⟩ := h
  refine ⟨t, bumpA r₀, bumpA r₁, ht, hS, hU, hO, hP, ?_, ?_, hc₀, hc₁, ha, ?_, hp, hobs⟩
  · change (R.trialRecord.step t).map bumpA = _
    rw [h₀]; rfl
  · change (R.trialRecord.step R.step).map bumpA = _
    rw [h₁]; rfl
  · suffices hh : ∀ r, (r = r₀ ∨ r = r₁) →
      (∀ s o, |(bumpA r).A (R.stateIndex s) (R.observationIndex o) - X.gen.model.A s o| ≤ 1/50) ∧
      (∀ u s s', |r.B (R.actionIndex u) (R.stateIndex s) (R.stateIndex s') - X.gen.model.B u s s'| ≤ 1/50) ∧
      (∀ s, |r.D (R.stateIndex s) - X.gen.model.q₀ s| ≤ 1/50) ∧
      (∀ n o, |r.C n (R.observationIndex o) - X.gen.C.mass n.val o| ≤ 1/50) ∧
      (∀ p, |(r.E p).value - X.gen.E.weight (R.policyOf p)| ≤ 1/50) ∧
      (∀ p n, r.policy p n = R.actionIndex (R.policyOf p n)) by
      rintro r (rfl | rfl)
      · exact hh r₀ (Or.inl rfl)
      · exact hh r₁ (Or.inr rfl)
    intro r hr
    obtain ⟨hA, hB, hD, hC, hE, hPol⟩ := htab r hr
    use ?_, ?_, ?_, ?_, ?_, hPol
    · intro s o
      change |r.A (R.stateIndex s) (R.observationIndex o) +
        (if R.stateIndex s = 0 ∧ R.observationIndex o = 0 then 1/50 else 0) - X.gen.model.A s o| ≤ 1/50
      rw [hA]
      split <;> norm_num
    · intro u s s'
      rw [hB]; norm_num
    · intro s
      rw [hD]; norm_num
    · intro n o
      rw [hC]; norm_num
    · intro p
      rw [hE]; norm_num

private theorem bump_below_gap_refused {R : ClickRecord}
    (h : ModelRecordRepresentsTrial X StateOf ObservationOf actionEquiv R) :
    ¬ ModelRecordRepresentsTrialWithin (19/1000) X StateOf ObservationOf actionEquiv (bumpRecord R) := by
  intro hw
  obtain ⟨_, _, r₁, _, hS, _, hO, _, _, h₁, _, _, _, htab, _⟩ := h
  obtain ⟨_, _, r', _, _, _, _, _, _, h₁', _, _, _, htab', _⟩ := hw
  have er : r' = bumpA r₁ := by
    change (R.trialRecord.step R.step).map bumpA = some r' at h₁'
    rw [h₁] at h₁'
    exact (Option.some.inj h₁').symm
  subst r'
  obtain ⟨s, hs⟩ := hS.2 0
  obtain ⟨o, ho⟩ := hO.2 0
  have hcell := (htab r₁ (Or.inr rfl)).1 s o
  have hbad := (htab' (bumpA r₁) (Or.inr rfl)).1 s o
  change |r₁.A (R.stateIndex s) (R.observationIndex o) +
    (if R.stateIndex s = 0 ∧ R.observationIndex o = 0 then 1/50 else 0) - X.gen.model.A s o| ≤ 19/1000 at hbad
  rw [hcell, hs, ho] at hbad
  norm_num at hbad

theorem table_gap_plant : ∃ T : TypedClickRec X 0,
    ModelRecordRepresentsTrialWithin (1/50) X StateOf ObservationOf actionEquiv (bumpRecord T.record) ∧
    ¬ ModelRecordRepresentsTrialWithin (19/1000) X StateOf ObservationOf actionEquiv (bumpRecord T.record) := by
  obtain ⟨T, _, _, hd⟩ := exact_fixture
  have h := (represents_iff_within_zero _ _ _ _ _).mpr
    ((representsD_iff_of_prior T.valid.runValid hd).mp T.represents)
  exact ⟨T, bump_at_gap h, bump_below_gap_refused h⟩

private def overlap : ActionBoxes ActionN := ⟨fun _ => 2/5, fun _ => 3/5, by norm_num, false, by simp⟩

private theorem overlap_indeterminate : overlap.Certified none := by
  have hD (u : Fin ActionN) : ¬ overlap.Dominates u := by
    intro h
    by_cases hu : a = u
    · have hn : actionEquiv .attempt ≠ u := by
        rw [← hu]
        exact fun he => SliceAction.noConfusion (actionEquiv.injective he)
      have hx := h _ hn
      norm_num [overlap] at hx
    · have hx := h a hu
      norm_num [overlap] at hx
  exact .indeterminate rfl (fun u h => hD u h.1) (fun u h => hD u h.1)

theorem overlap_click_refused (ε : ℝ) : ¬ ∃ T : TypedClickRec X ε, T.boxes = overlap := by
  rintro ⟨T, h⟩
  exact T.not_indeterminate (h.symm ▸ overlap_indeterminate)

/-- The adversarial point boxes used by the closing pass. -/
private def arbitraryBox (a : Fin ActionN) : ActionBoxes ActionN :=
  ⟨fun u => if u = a then -1 else -2, fun u => if u = a then -1 else -2,
    fun _ => le_rfl, false, by simp⟩

private theorem arbitraryBox_certified (a : Fin ActionN) : (arbitraryBox a).Certified (some a) := by
  refine .selected rfl ⟨?_, ?_⟩
  · intro u hu
    norm_num [arbitraryBox, hu]
  · intro u hu
    by_contra hne
    have bad := hu a (Ne.symm hne)
    norm_num [arbitraryBox, hne] at bad

/-- At the real step of the existing exact fixture, a box can certify the
correct index in isolation yet fail by bounding the actual mass below zero. -/
theorem arbitrary_box_click_refused : ∃ T : TypedClickRec X 0, ∃ a,
    (arbitraryBox a).Certified (some a) ∧
      ((T.record.trialRecord.step 0).bind StepRecord.action = some a) ∧
      ¬ CertifiedClick T.record (arbitraryBox a) := by
  obtain ⟨T, _, _⟩ := exact_fixture
  obtain ⟨r, a, hr, ha, ht, _⟩ := T.certified.1
  refine ⟨T, a, arbitraryBox_certified a, by simp [hr, ha], ?_⟩
  intro hbad
  have hlt : (0 : Fin 2) < T.record.trialRecord.stop := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h₁, _⟩ := T.represents
    have hle := (T.valid.step_iff T.record.step).mp (by rw [h₁]; rfl)
    rw [T.step] at hle
    exact lt_of_lt_of_le (by decide) hle
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp ((T.valid.rcv_iff 0).mpr hlt.le)
  have hp := (T.valid.before 0 r rc hlt hr hrc).posterior.posterior_dist
  have hm : 0 ≤ r.actionMass ht a := by
    unfold StepRecord.actionMass
    exact Finset.sum_nonneg fun p _ => by split; exacts [hp.1 p, le_rfl]
  have hneg := (hbad.2 r hr ht a).2
  norm_num [arbitraryBox] at hneg
  linarith

#print axioms exact_fixture
#print axioms arbitraryBox_certified

end Examples

#print axioms declaredTol_zero
#print axioms gap_over_cap
#print axioms EnclosesUpperChoice.selects
#print axioms TypedClickRec.selects
#print axioms TypedClickRec.not_indeterminate
#print axioms typedClick_to_rec
#print axioms execution_to_rec
#print axioms Examples.exact_click_accepted
#print axioms Examples.arbitrary_box_click_refused
#print axioms typed_click_gap_refused

end DarkTower.WarMachine.LifecycleClickRecordTol
