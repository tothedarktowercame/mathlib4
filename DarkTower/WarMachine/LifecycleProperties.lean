import DarkTower.WarMachine.LifecycleClickModel

/-! # Lifecycle adapter properties after the operator's rulings

The six build-plan properties are proved for the current model-bearing adapter
rule. Ruling 1 makes residual ids distinct. Ruling 3 makes a no-observation
click preserve phase and residuals. Ruling 4 refuses every attempted fill of an
operator-reserved residual. The no-fuel-cost ruling for returns implies that
only an attempted fill may exhaust fuel and that selecting a return ends with
an operator-return outcome.

Ruling 2 is a property of a run: `RespectsTerminalOutcome` requires every
click before the last to be an observed attempt and yields the `fuel + 1`
length bound. Raw `ClickRun` remains unbounded because it does not encode that
terminal condition. The old counterexamples are now explicit refusals, while
the observed and return witnesses remain conforming. This module is
theorem-only: no live click or runtime data is read.
-/

namespace DarkTower.WarMachine.LifecycleProperties

open DarkTower.WarMachine
open DarkTower.WarMachine.LiveField
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurn.Examples
open DarkTower.WarMachine.LifecycleClickModel

def ModelConforms (c : LifecycleClickFacts) : Prop :=
  ∃ model, ModelAdapterConsistent ⟨c, model⟩

/-! ## P6: live field -/

theorem modelConforms_runsAgainstLiveField :
    ConformingClickRunsAgainstLiveField ModelConforms := by
  intro c hc
  obtain ⟨model, h⟩ := hc
  exact h.2.1

/-! ## P1: independent judgment -/

theorem modelConforms_authorObservationCannotDecide :
    AuthorObservationCannotDecide ModelConforms := by
  intro c o hc hreceived
  obtain ⟨model, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  exact hb.2.2.2.2.2.2.2.2.1

/-! ## P4: pinned reading -/

theorem modelConforms_reading_fresh (c : LifecycleClickFacts) (live : SourcePin)
    (hc : ModelConforms c) (hsource : c.liveClick.selectedSource = some live) :
    c.reading.FreshFor live := by
  obtain ⟨model, h⟩ := hc
  obtain ⟨live', hs, hfresh⟩ := h.1
  rw [hsource] at hs
  cases hs
  exact hfresh

theorem modelConforms_has_selected_source (c : LifecycleClickFacts)
    (hc : ModelConforms c) : ∃ live, c.liveClick.selectedSource = some live := by
  obtain ⟨model, h⟩ := hc
  obtain ⟨live, hs, _⟩ := h.1
  exact ⟨live, hs⟩

def AcceptedReading (r : MissionReading) (live : SourcePin) : Prop :=
  ∃ c, ModelConforms c ∧ c.reading = r ∧ c.liveClick.selectedSource = some live

theorem modelConforms_refusesStaleReading : RefusesStaleReading AcceptedReading := by
  intro r live hstale
  rintro ⟨c, hc, rfl, hs⟩
  exact hstale (modelConforms_reading_fresh c live hc hs)

/-! ## P2: fuel -/

theorem modelConforms_fuel_nonincrease (c : LifecycleClickFacts)
    (hc : ModelConforms c) : c.after.fuel.tokens ≤ c.before.fuel.tokens := by
  obtain ⟨model, h⟩ := hc
  have ho := h.2.2.2.2.2.2.1
  cases hout : c.outcome with
  | residualResolved id crumb =>
      simp only [ModelOutcomeObligations, hout] at ho
      rcases ho.1 with ⟨o, _, _, _, _, _, _, _, _, hfuel⟩
      rw [hfuel]
      exact Nat.sub_le _ _
  | residualObserved id crumb =>
      simp only [ModelOutcomeObligations, hout] at ho
      rcases ho.1 with ⟨o, _, _, _, _, _, _, _, _, hfuel⟩
      rw [hfuel]
      exact Nat.sub_le _ _
  | operatorReturn id request state =>
      simp only [ModelOutcomeObligations, OutcomeObligations, hout] at ho
      exact le_of_eq ho.1.2.2.2.2.2
  | fuelExhausted state =>
      simp only [ModelOutcomeObligations, OutcomeObligations, hout] at ho
      exact le_of_eq ho.2.2.2.2

theorem modelConforms_observed_spends_fuel (c : LifecycleClickFacts)
    (hc : ModelConforms c) (hobs : IsObservedAttempt c) :
    c.after.fuel.tokens + 1 ≤ c.before.fuel.tokens := by
  obtain ⟨model, h⟩ := hc
  obtain ⟨⟨o, hr⟩, id, hattempt⟩ := hobs
  have ho := h.2.2.2.2.2.2.1
  cases hout : c.outcome with
  | residualResolved id crumb =>
      simp only [ModelOutcomeObligations, hout] at ho
      rcases ho.1 with ⟨o', _, _, _, _, _, _, hpos, hle, hfuel⟩
      dsimp only at hpos hle hfuel ⊢
      rw [hfuel]
      exact Nat.succ_le_iff.mpr (Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos)
  | residualObserved id crumb =>
      simp only [ModelOutcomeObligations, hout] at ho
      rcases ho.1 with ⟨o', _, _, _, _, _, _, hpos, hle, hfuel⟩
      dsimp only at hpos hle hfuel ⊢
      rw [hfuel]
      exact Nat.succ_le_iff.mpr (Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos)
  | operatorReturn id request state =>
      simp only [ModelOutcomeObligations, OutcomeObligations, hout] at ho
      have hreturn := ho.1.2.1
      rw [hattempt] at hreturn
      cases hreturn
  | fuelExhausted state =>
      simp only [ModelOutcomeObligations, OutcomeObligations, hout] at ho
      obtain ⟨k, hk⟩ := ho.1
      rw [hr] at hk
      cases hk

theorem clickRun_fuel_nonincrease {s : LifecycleState} {run : List LifecycleClickFacts}
    (h : ClickRun ModelConforms s run) :
    match run.getLast? with
    | none => True
    | some c => c.after.fuel.tokens ≤ s.fuel.tokens := by
  induction h with
  | nil => simp
  | @cons s c rest hc hbefore hrest ih =>
      cases rest with
      | nil => simpa [hbefore] using modelConforms_fuel_nonincrease c hc
      | cons d ds =>
          have htail : (d :: ds).getLast? = (d :: ds).getLast? := rfl
          simp only [List.getLast?_cons] at ih ⊢
          exact le_trans ih (by simpa [hbefore] using modelConforms_fuel_nonincrease c hc)

theorem clickRun_observed_sublist_bound {s : LifecycleState} {run : List LifecycleClickFacts}
    (h : ClickRun ModelConforms s run) :
    ∀ (observing : List LifecycleClickFacts), observing.Sublist run →
      (∀ c ∈ observing, IsObservedAttempt c) → observing.length ≤ s.fuel.tokens := by
  induction h with
  | nil =>
      intro observing hs _
      cases hs
      simp
  | @cons s c rest hc hbefore hrest ih =>
      intro observing hs hall
      cases hs with
      | cons _ hs' =>
          exact le_trans (ih observing hs' hall)
            (by simpa [hbefore] using modelConforms_fuel_nonincrease c hc)
      | cons_cons _ hs' =>
          have hcobs : IsObservedAttempt c := hall c (by simp)
          have hlen := ih _ hs' (by
            intro d hd
            exact hall d (by simp [hd]))
          have hspend := modelConforms_observed_spends_fuel c hc hcobs
          simp only [hbefore] at hspend
          simp only [List.length_cons]
          exact le_trans (Nat.add_le_add_right hlen 1) hspend

theorem modelConforms_fuelBoundsTheRun : FuelBoundsTheRun ModelConforms := by
  constructor
  · intro s run hrun observing hsub hall
    exact clickRun_observed_sublist_bound hrun observing hsub hall
  · intro c state hc hout
    obtain ⟨model, h⟩ := hc
    have ho := h.2.2.2.2.2.2.1
    unfold ModelOutcomeObligations OutcomeObligations at ho
    rw [hout] at ho
    exact ho.2.2.2.1

theorem exhausted_receives_nothing (c : LifecycleClickFacts) (state : LifecycleState)
    (hc : ModelConforms c) (hout : c.outcome = .fuelExhausted state) :
    ∃ cost, c.received = .nothing cost := by
  obtain ⟨model, h⟩ := hc
  have ho := h.2.2.2.2.2.2.1
  unfold ModelOutcomeObligations OutcomeObligations at ho
  rw [hout] at ho
  exact ho.1

theorem exhausted_ne_resolved (state : LifecycleState) (id : ResidualId)
    (crumb : Breadcrumb) :
    LifecycleOutcome.fuelExhausted state ≠ .residualResolved id crumb := by
  intro h; cases h

theorem exhausted_ne_observed (state : LifecycleState) (id : ResidualId)
    (crumb : Breadcrumb) :
    LifecycleOutcome.fuelExhausted state ≠ .residualObserved id crumb := by
  intro h; cases h

def loopReading : MissionReading :=
  ⟨LiveField.Examples.pinA, LiveField.Examples.pinA.sha256, "receipt"⟩

def loopState : LifecycleState :=
  { state (1/2) 2 with reading := loopReading }

def loopClick : LifecycleClickFacts :=
  { exhaustedClick with
      reading := loopReading
      before := loopState
      after := loopState
      outcome := .fuelExhausted loopState }

def quarterMass (_ : CostBucket) : ℚ := 1/4
theorem quarterMass_nonneg : ∀ k, 0 ≤ quarterMass k := by intro; norm_num [quarterMass]
theorem quarterMass_sum : ∑ k, quarterMass k = 1 := by
  have hu : (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} := by decide
  rw [hu]
  have hc : ({.low, .medium, .high, .overBudget} : Finset CostBucket).card = 4 := by decide
  simp [quarterMass, hc]

noncomputable def loopModel : ClickModel :=
  .exact (instrument (9/10) (by norm_num) (by norm_num)) quarterMass quarterMass
    quarterMass_nonneg quarterMass_sum quarterMass_nonneg quarterMass_sum

theorem loopClick_not_conform : ¬ ModelConforms loopClick := by
  rintro ⟨model, h⟩
  have hrules := h.2.2.2.2.2.2.2
  exact hrules.2.2.2.1 "r" rfl operatorResidual
    (by simp [loopClick, loopState, state, operatorResidual]) rfl rfl

/-! ## P5: operator-reserved residuals -/

def ModelStep (s : LifecycleState) (a : LifecycleAction) (out : LifecycleOutcome) : Prop :=
  ∃ c, ModelConforms c ∧ c.before = s ∧ c.selectedAction = a ∧ c.outcome = out

theorem modelStep_operatorResidualOnlyReturns :
    OperatorResidualOnlyReturns ModelStep := by
  constructor
  · intro s r out hmem hop
    rintro ⟨c, ⟨model, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    have hnonop := hrules.2.2.2.1 r.id haction r (by simpa [hbefore] using hmem) rfl
    exact hnonop hop
  · intro s r request out hmem hop
    rintro ⟨c, ⟨model, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    obtain ⟨ending, hending⟩ := hrules.2.2.2.2.2 r.id request haction
    exact ⟨ending, hout.symm.trans hending⟩

def returnLoopAction : LifecycleAction := .returnToOperator "r" reservedRequest

def returnLoopClick : LifecycleClickFacts :=
  { loopClick with
      selectedAction := returnLoopAction
      enactedAction := returnLoopAction
      enactmentEvidence :=
        { selected := returnLoopAction
          enacted := returnLoopAction
          groundedCommit := "commit"
          artifactRevision := none } }

theorem returnLoopClick_not_conform : ¬ ModelConforms returnLoopClick := by
  rintro ⟨model, h⟩
  have hrules := h.2.2.2.2.2.2.2
  obtain ⟨ending, heq⟩ := hrules.2.2.2.2.2 "r" reservedRequest rfl
  cases heq

def ResidualIdsUnique (s : LifecycleState) : Prop :=
  ∀ r₁, r₁ ∈ s.residuals → ∀ r₂, r₂ ∈ s.residuals →
    r₁.id = r₂.id → r₁ = r₂

/-- With unique residual ids, an observed attempt cannot observe an
operator-reserved residual. Use the witness in the attempt boundary. -/
theorem no_observation_of_operator_residual_of_unique_ids
    (c : LifecycleClickFacts) (o : ResidualObservation) (r : Residual)
    (hc : ModelConforms c) (hreceived : c.received = .observed o)
    (hattempt : c.selectedAction = .attemptFill o.residual)
    (hmem : r ∈ c.before.residuals) (hid : r.id = o.residual)
    (hresolver : r.resolver = .operator) (hunique : ResidualIdsUnique c.before) : False := by
  obtain ⟨model, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  have hobs := hb.2.2.2.2.2.2.2.2.2.2
  rw [hattempt] at hobs
  obtain ⟨r', hr'mem, hr'id, hr'nonop⟩ := hobs
  have heq : r = r' := hunique r hmem r' hr'mem (hid.trans hr'id.symm)
  subst r'
  exact hr'nonop hresolver

/-- Ruling 4 removes the former uniqueness premise: selecting the attempted
residual itself proves every matching residual is not operator-reserved. -/
theorem no_observation_of_operator_residual
    (c : LifecycleClickFacts) (o : ResidualObservation) (r : Residual)
    (hc : ModelConforms c) (_hreceived : c.received = .observed o)
    (hattempt : c.selectedAction = .attemptFill o.residual)
    (hmem : r ∈ c.before.residuals) (hid : r.id = o.residual)
    (hresolver : r.resolver = .operator) : False := by
  obtain ⟨model, h⟩ := hc
  have hrules := h.2.2.2.2.2.2.2
  exact hrules.2.2.2.1 o.residual hattempt r hmem hid hresolver

/-- Ruling 3: a click receiving nothing changes neither phase nor residuals. -/
theorem no_observation_click_preserves_phase_and_residuals
    (c : LifecycleClickFacts) (cost : CostBucket)
    (hc : ModelConforms c) (hreceived : c.received = .nothing cost) :
    c.after.phase = c.before.phase ∧ c.after.residuals = c.before.residuals := by
  obtain ⟨model, h⟩ := hc
  exact h.2.2.2.2.2.2.2.2.2.1 cost hreceived

/-! ## P3: splitting residuals -/

/-- Minimal split: replace the named residual by children carrying its
resolver. Beliefs and fuel are untouched; how child beliefs should be
initialized is intentionally not decided here. -/
def splitResidual (s : LifecycleState) (parent : ResidualId)
    (children : List Residual) : LifecycleState :=
  { s with
      residuals := s.residuals.flatMap (fun r =>
        if r.id = parent then children.map (fun child => { child with resolver := r.resolver })
        else [r]) }

theorem splitResidual_preserves_belief :
    SplitWithoutObservationPreservesBelief splitResidual := by
  intro s parent children id
  rfl

theorem splitResidual_preserves_fuel (s : LifecycleState) (parent : ResidualId)
    (children : List Residual) :
    (splitResidual s parent children).fuel = s.fuel := rfl

def badSplit (s : LifecycleState) (parent : ResidualId)
    (children : List Residual) : LifecycleState :=
  { splitResidual s parent children with
      claimBelief := fun id => if id = parent then 1 else s.claimBelief id }

theorem badSplit_fails_belief_property :
    ¬ SplitWithoutObservationPreservesBelief badSplit := by
  intro h
  have heq := h (state (1/2) 2) "r" [] "r"
  norm_num [badSplit, state] at heq

def changedResidualState : LifecycleState :=
  { loopState with residuals := [] }

def residualChangingClick : LifecycleClickFacts :=
  { loopClick with
      after := changedResidualState
      outcome := .fuelExhausted changedResidualState }

theorem residualChangingClick_not_conform : ¬ ModelConforms residualChangingClick := by
  rintro ⟨model, h⟩
  have hrules := h.2.2.2.2.2.2.2
  obtain ⟨_, hresiduals⟩ := hrules.2.2.1 .low (by
    simp [residualChangingClick, loopClick, exhaustedClick, base])
  simpa [residualChangingClick, changedResidualState, loopClick, loopState, state] using hresiduals

/-! ## L3b: non-vacuous observed and return witnesses -/

def goodBefore : LifecycleState :=
  { state (1/2) 10 with reading := loopReading, residuals := [agentResidual] }

def goodAfter : LifecycleState :=
  { state (9/10) 7 with reading := loopReading, residuals := [agentResidual] }

def goodObservation : ResidualObservation :=
  obs (9/10) (by norm_num) (by norm_num)

def goodBreadcrumb : Breadcrumb :=
  crumb goodBefore goodAfter goodObservation

def goodResolvedClick : LifecycleClickFacts :=
  { resolvedClick with
      reading := loopReading
      before := goodBefore
      received := .observed goodObservation
      after := goodAfter
      outcome := .residualResolved "r" goodBreadcrumb }

private theorem goodResolvedClick_adapter_components :
    (∃ live, goodResolvedClick.liveClick.selectedSource = some live ∧
      goodResolvedClick.reading.FreshFor live) ∧
    LiveField.RunsAgainstLiveField goodResolvedClick.publication goodResolvedClick.liveClick ∧
    ClaimBeliefsBounded goodResolvedClick.before ∧
    ClaimBeliefsBounded goodResolvedClick.after ∧ StepCostValid goodResolvedClick ∧
    BoundaryValid goodResolvedClick ∧ OutcomeObligations goodResolvedClick := by
  refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨LiveField.Examples.pinA, rfl, by
      simp [MissionReading.FreshFor, goodResolvedClick, loopReading, LiveField.Examples.pinA]⟩
  · intro id
    by_cases hid : id = "r" <;> simp [goodResolvedClick, goodBefore, state, hid] <;> norm_num
  · intro id
    by_cases hid : id = "r" <;> simp [goodResolvedClick, goodAfter, state, hid] <;> norm_num
  · norm_num [StepCostValid, goodResolvedClick, resolvedClick, base]
  · simp [BoundaryValid, goodResolvedClick, resolvedClick, base, goodBefore, goodAfter,
      agentResidual, goodObservation, obs, LifecycleAction.residual]
    exact ⟨LegalPhaseMove.stay _, by simp [JudgeIndependent]⟩
  · simp [OutcomeObligations, goodResolvedClick, goodBreadcrumb, goodBefore, goodAfter,
      goodObservation, resolvedClick, base, ObservedObligations, Breadcrumb.Valid,
      ClaimBeliefTransition, bayesClaim, instrumentLikelihood, state, obs, instrument, crumb,
      Resolved, threshold]
    constructor
    · constructor
      · intro id; by_cases hid : id = "r" <;> simp [hid] <;> norm_num
      · constructor
        · intro id; by_cases hid : id = "r" <;> simp [hid] <;> norm_num
        · constructor
          · norm_num
          · constructor
            · norm_num
            · intro id hid; simp [hid]
    · norm_num

theorem goodResolvedClick_conforms : ModelConforms goodResolvedClick := by
  refine ⟨loopModel, ?_⟩
  have h := goodResolvedClick_adapter_components
  exact exact_modelAdapter_of_components goodResolvedClick
    (instrument (9/10) (by norm_num) (by norm_num)) h
    (by simp [RuledClauses, goodResolvedClick, goodBefore, goodAfter, agentResidual,
      goodObservation, resolvedClick, base])
    (by intro id req st h; cases h)
    quarterMass quarterMass quarterMass_nonneg quarterMass_sum
    quarterMass_nonneg quarterMass_sum
    (by intro o h; rw [show o = goodObservation by simpa [goodResolvedClick] using h.symm]; rfl)
    (by intro o h; rw [show o = goodObservation by simpa [goodResolvedClick] using h.symm];
        norm_num [quarterMass, goodObservation])

def goodReturnState : LifecycleState :=
  { state (1/2) 10 with reading := loopReading }

def goodReturnRequest : OperatorReturnRequest :=
  ⟨"Which external judgment settles r?", loopReading.contentHash, [⟨0, 4⟩], .operatorReserved⟩

def goodReturnAction : LifecycleAction := .returnToOperator "r" goodReturnRequest

def goodReturnClick : LifecycleClickFacts :=
  { operatorClick with
      reading := loopReading
      before := goodReturnState
      selectedAction := goodReturnAction
      after := goodReturnState
      outcome := .operatorReturn "r" goodReturnRequest goodReturnState
      enactedAction := goodReturnAction
      enactmentEvidence :=
        { selected := goodReturnAction
          enacted := goodReturnAction
          groundedCommit := "commit"
          artifactRevision := none } }

theorem goodReturnClick_conforms : ModelConforms goodReturnClick := by
  have hbound : ClaimBeliefsBounded goodReturnState := by
    intro id
    by_cases hid : id = "r" <;> simp [goodReturnState, state, hid] <;> norm_num
  refine ⟨loopModel, ?_, LiveField.Examples.good_accepted, hbound, hbound, ?_, ?_, ?_, ?_⟩
  · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor,
      goodReturnClick, loopReading, LiveField.Examples.pinA]⟩
  · norm_num [StepCostValid, goodReturnClick, operatorClick, base]
  · simp [BoundaryValid, goodReturnClick, goodReturnAction, operatorClick, base, goodReturnState]
    exact LegalPhaseMove.stay _
  · show OutcomeObligations goodReturnClick ∧ ClaimBeliefsBounded goodReturnState ∧
      ClaimBeliefsBounded goodReturnState ∧ ModelClaimBeliefTransition ⟨goodReturnClick, loopModel⟩
    refine ⟨?_, hbound, hbound, ?_⟩
    · simp [OutcomeObligations, goodReturnClick, goodReturnAction, goodReturnRequest,
        goodReturnState, operatorClick, base, OperatorReturnValid, loopReading, state,
        operatorResidual]
    · have hb0 : (0 : ℚ) ≤ 1/2 := by norm_num
      have hb1 : (1/2 : ℚ) ≤ 1 := by norm_num
      obtain ⟨q, hq, hm⟩ := LifecycleTurnPerception.return_posterior_claim
        (instrument (9/10) (by norm_num) (by norm_num)) quarterMass quarterMass
        quarterMass_nonneg quarterMass_sum quarterMass_nonneg quarterMass_sum
        (1/2) hb0 hb1 .low (by norm_num [quarterMass])
      unfold ModelClaimBeliefTransition
      refine ⟨(hbound "r").1, (hbound "r").2, q, ?_, ?_, ?_⟩
      · simpa [goodReturnClick, goodReturnAction, goodReturnState, state, operatorClick, base,
          ClickReceived.payload, LifecycleAction.residual, selectedSliceAction, loopModel,
          ClickModel.forwardModel, ClickModel.exact, LifecycleTurnPerception.M,
          LifecycleTurnModel.forwardModel, prior] using hq
      · simpa [goodReturnClick, goodReturnAction, goodReturnState, state,
          LifecycleAction.residual, add_comm] using hm
      · intro id _
        rfl
  · simp [RuledClauses, goodReturnClick, goodReturnAction, goodReturnState, operatorClick,
      base, state, operatorResidual]

/-! Each refusal below changes exactly one top-level field of the conforming
`goodResolvedClick`. -/

def badLiveClick : LifecycleClickFacts :=
  { goodResolvedClick with liveClick := LiveField.Examples.selectedForeign }

theorem badLiveClick_not_conform : ¬ ModelConforms badLiveClick := by
  rintro ⟨model, h⟩
  exact LiveField.Examples.selected_foreign_refused h.2.1

def sameJudgeObservation : ResidualObservation :=
  { goodObservation with judge := goodObservation.author }

def sameJudgeClick : LifecycleClickFacts :=
  { goodResolvedClick with received := .observed sameJudgeObservation }

theorem sameJudgeClick_not_conform : ¬ ModelConforms sameJudgeClick := by
  intro hc
  have h := modelConforms_authorObservationCannotDecide sameJudgeClick sameJudgeObservation hc rfl
  exact h.1 rfl

def assertedObservation : ResidualObservation :=
  { goodObservation with evidence := .authorAssertion }

def assertedClick : LifecycleClickFacts :=
  { goodResolvedClick with received := .observed assertedObservation }

theorem assertedClick_not_conform : ¬ ModelConforms assertedClick := by
  intro hc
  have h := modelConforms_authorObservationCannotDecide assertedClick assertedObservation hc rfl
  exact h.2 rfl

def staleReading : MissionReading :=
  { goodResolvedClick.reading with contentHash := "not-the-live-hash" }

def staleReadingClick : LifecycleClickFacts :=
  { goodResolvedClick with reading := staleReading }

theorem staleReadingClick_not_conform : ¬ ModelConforms staleReadingClick := by
  intro hc
  have hfresh := modelConforms_reading_fresh staleReadingClick LiveField.Examples.pinA hc rfl
  exact (by simpa [MissionReading.FreshFor, staleReadingClick, staleReading,
    goodResolvedClick, loopReading, LiveField.Examples.pinA] using hfresh : False)

def badResolved : LifecycleClickFacts :=
  { goodResolvedClick with stepTokenCost := 11 }

theorem badResolved_not_modelConform : ¬ ModelConforms badResolved := by
  rintro ⟨model, h⟩
  have ho := h.2.2.2.2.2.2.1
  simp [ModelOutcomeObligations, badResolved, goodResolvedClick, goodBreadcrumb,
    ModelObservedObligations] at ho
  norm_num [goodBefore, state] at ho

theorem goodResolvedClick_isObserved : IsObserved goodResolvedClick :=
  ⟨goodObservation, rfl⟩

theorem goodResolvedClick_run :
    ClickRun ModelConforms goodBefore [goodResolvedClick] := by
  exact .cons goodResolvedClick_conforms rfl (.nil goodAfter)

/-- The fuel theorem is exercised on an actually nonempty observing run. -/
theorem goodResolvedClick_run_fuel_bound :
    [goodResolvedClick].length ≤ goodBefore.fuel.tokens := by
  exact modelConforms_fuelBoundsTheRun.1 goodBefore [goodResolvedClick]
    goodResolvedClick_run [goodResolvedClick] (.refl _)
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨goodResolvedClick_isObserved, "r", rfl⟩)

/-! ## Ruling 2: termination belongs to runs -/

/-- Every click before the last in a ruled run is an observed attempt. Thus an exhausted click or operator return ends this run, even though
the single-click rule remains composable. -/
def RespectsTerminalOutcome (run : List LifecycleClickFacts) : Prop :=
  ∀ c ∈ run.dropLast, IsObservedAttempt c

private theorem dropLast_sublist (run : List LifecycleClickFacts) :
    run.dropLast.Sublist run := by
  induction run with
  | nil => simp
  | cons c rest ih =>
      cases rest with
      | nil => simp
      | cons d ds =>
          simp only [List.dropLast_cons_cons]
          exact ih.cons₂ c

theorem terminalRun_length_le_fuel_add_one {s : LifecycleState}
    {run : List LifecycleClickFacts}
    (hrun : ClickRun ModelConforms s run) (hterminal : RespectsTerminalOutcome run) :
    run.length ≤ s.fuel.tokens + 1 := by
  have hdrop : run.dropLast.length ≤ s.fuel.tokens :=
    clickRun_observed_sublist_bound hrun run.dropLast (dropLast_sublist run) hterminal
  have hlen : run.length ≤ run.dropLast.length + 1 := by
    cases run <;> simp
  omega

theorem two_returns_refused_by_terminal_run :
    ¬ RespectsTerminalOutcome [goodReturnClick, goodReturnClick] := by
  intro h
  obtain ⟨_, id, hact⟩ := h goodReturnClick (by simp)
  cases hact

def returnRun : Nat → List LifecycleClickFacts
  | 0 => []
  | n + 1 => goodReturnClick :: returnRun n

theorem returnRun_clickRun (n : Nat) :
    ClickRun ModelConforms goodReturnState (returnRun n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons goodReturnClick_conforms rfl ih

theorem returnRun_length (n : Nat) : (returnRun n).length = n := by
  induction n <;> simp [returnRun, *]

/-- Raw `ClickRun` remains unbounded because it does not encode terminality:
the same conforming operator return can repeat. Ruling 2 is enforced by
`RespectsTerminalOutcome`, not by making a terminal click ill-typed. -/
theorem arbitrarily_long_clickRuns_without_terminal_rule (n : Nat) :
    ∃ run, ClickRun ModelConforms goodReturnState run ∧ run.length = n :=
  ⟨returnRun n, returnRun_clickRun n, returnRun_length n⟩

end DarkTower.WarMachine.LifecycleProperties
