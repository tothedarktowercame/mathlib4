import DarkTower.WarMachine.LifecycleClickModel

/-! # Lifecycle adapter properties

The six build-plan properties are proved for the current model-bearing adapter
rule. This module is theorem-only: no live click or runtime data is read.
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
  have ho := h.2.2.2.2.2.2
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
      exact le_of_eq ho.2.2.2.2.2
  | fuelExhausted state =>
      simp only [ModelOutcomeObligations, OutcomeObligations, hout] at ho
      exact le_of_eq ho.2.2.2.2

theorem modelConforms_observed_spends_fuel (c : LifecycleClickFacts)
    (hc : ModelConforms c) (hobs : IsObserved c) :
    c.after.fuel.tokens + 1 ≤ c.before.fuel.tokens := by
  obtain ⟨model, h⟩ := hc
  obtain ⟨o, hr⟩ := hobs
  have ho := h.2.2.2.2.2.2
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
      obtain ⟨k, hk⟩ := ho.1
      rw [hr] at hk
      cases hk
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
      (∀ c ∈ observing, IsObserved c) → observing.length ≤ s.fuel.tokens := by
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
          have hcobs : IsObserved c := hall c (by simp)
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
    have ho := h.2.2.2.2.2.2
    unfold ModelOutcomeObligations OutcomeObligations at ho
    rw [hout] at ho
    exact ho.2.2.2.1

theorem exhausted_receives_nothing (c : LifecycleClickFacts) (state : LifecycleState)
    (hc : ModelConforms c) (hout : c.outcome = .fuelExhausted state) :
    ∃ cost, c.received = .nothing cost := by
  obtain ⟨model, h⟩ := hc
  have ho := h.2.2.2.2.2.2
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

theorem loopClick_conforms : ModelConforms loopClick := by
  refine ⟨loopModel, ?_⟩
  rw [modelAdapter_iff_of_not_observed]
  · refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor, loopClick,
        loopReading, LiveField.Examples.pinA]⟩
    · intro id
      by_cases hid : id = "r" <;> simp [loopClick, loopState, state, hid] <;> norm_num
    · intro id
      by_cases hid : id = "r" <;> simp [loopClick, loopState, state, hid] <;> norm_num
    · norm_num [StepCostValid, loopClick, exhaustedClick, base]
    · simp [BoundaryValid, loopClick, exhaustedClick, base, loopState]
      exact LegalPhaseMove.stay _
    · simp [OutcomeObligations, loopClick, exhaustedClick, base, BeliefsUnchanged]
      norm_num [loopState, state]
  · intro id crumb h
    simp [loopClick] at h
  · intro id crumb h
    simp [loopClick] at h

def loopRun : Nat → List LifecycleClickFacts
  | 0 => []
  | n + 1 => loopClick :: loopRun n

theorem loopRun_conforms (n : Nat) : ClickRun ModelConforms loopState (loopRun n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
      exact .cons loopClick_conforms (by rfl) ih

theorem loopRun_length (n : Nat) : (loopRun n).length = n := by
  induction n <;> simp [loopRun, *]

/-- The current rule does not bound no-observation clicks: the same exhausted
self-loop can be repeated arbitrarily often without spending fuel. -/
theorem arbitrarily_long_conforming_runs (n : Nat) :
    ∃ run, ClickRun ModelConforms loopState run ∧ run.length = n :=
  ⟨loopRun n, loopRun_conforms n, loopRun_length n⟩

/-! ## P5: operator-reserved residuals -/

def ModelStep (s : LifecycleState) (a : LifecycleAction) (out : LifecycleOutcome) : Prop :=
  ∃ c, ModelConforms c ∧ c.before = s ∧ c.selectedAction = a ∧ c.outcome = out

theorem operator_attempt_clause_false :
    ¬ (∀ s r out, r ∈ s.residuals → r.resolver = .operator →
      ¬ ModelStep s (.attemptFill r.id) out) := by
  intro h
  exact h loopState operatorResidual (.fuelExhausted loopState)
    (by simp [loopState, state, operatorResidual]) rfl
    ⟨loopClick, loopClick_conforms, rfl, rfl, rfl⟩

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

theorem returnLoopClick_conforms : ModelConforms returnLoopClick := by
  refine ⟨loopModel, ?_⟩
  rw [modelAdapter_iff_of_not_observed]
  · refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor, returnLoopClick,
        loopClick, loopReading, LiveField.Examples.pinA]⟩
    · intro id
      by_cases hid : id = "r" <;> simp [returnLoopClick, loopClick, loopState, state, hid] <;> norm_num
    · intro id
      by_cases hid : id = "r" <;> simp [returnLoopClick, loopClick, loopState, state, hid] <;> norm_num
    · norm_num [StepCostValid, returnLoopClick, loopClick, exhaustedClick, base]
    · simp [BoundaryValid, returnLoopClick, returnLoopAction, loopClick, exhaustedClick,
        base, loopState]
      exact LegalPhaseMove.stay _
    · simp [OutcomeObligations, returnLoopClick, loopClick, exhaustedClick, base,
        BeliefsUnchanged]
      norm_num [loopState, state]
  · intro id crumb h
    simp [returnLoopClick, loopClick] at h
  · intro id crumb h
    simp [returnLoopClick, loopClick] at h

theorem operator_return_clause_false :
    ¬ (∀ s r request out, r ∈ s.residuals → r.resolver = .operator →
      ModelStep s (.returnToOperator r.id request) out →
        ∃ ending, out = .operatorReturn r.id request ending) := by
  intro h
  obtain ⟨ending, heq⟩ := h loopState operatorResidual reservedRequest
    (.fuelExhausted loopState) (by simp [loopState, state, operatorResidual]) rfl
    ⟨returnLoopClick, returnLoopClick_conforms, rfl, rfl, rfl⟩
  cases heq

theorem operatorResidualOnlyReturns_false :
    ¬ OperatorResidualOnlyReturns ModelStep := by
  intro h
  exact operator_attempt_clause_false h.1

def ResidualIdsUnique (s : LifecycleState) : Prop :=
  ∀ r₁, r₁ ∈ s.residuals → ∀ r₂, r₂ ∈ s.residuals →
    r₁.id = r₂.id → r₁ = r₂

/-- With unique residual ids, a conforming observed click cannot observe an
operator-reserved residual. Without uniqueness, BoundaryValid's existential
agent residual may be a distinct record with the same id. -/
theorem no_observation_of_operator_residual_of_unique_ids
    (c : LifecycleClickFacts) (o : ResidualObservation) (r : Residual)
    (hc : ModelConforms c) (hreceived : c.received = .observed o)
    (hmem : r ∈ c.before.residuals) (hid : r.id = o.residual)
    (hresolver : r.resolver = .operator) (hunique : ResidualIdsUnique c.before) : False := by
  obtain ⟨model, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  obtain ⟨r', hr'mem, hr'id, hr'nonop⟩ := hb.2.2.2.2.2.2.2.2.2.2
  have heq : r = r' := hunique r hmem r' hr'mem (hid.trans hr'id.symm)
  subst r'
  exact hr'nonop hresolver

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

theorem residualChangingClick_conforms : ModelConforms residualChangingClick := by
  refine ⟨loopModel, ?_⟩
  rw [modelAdapter_iff_of_not_observed]
  · refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor,
        residualChangingClick, loopClick, loopReading, LiveField.Examples.pinA]⟩
    · intro id
      by_cases hid : id = "r" <;>
        simp [residualChangingClick, loopClick, loopState, state, hid] <;> norm_num
    · intro id
      by_cases hid : id = "r" <;>
        simp [residualChangingClick, changedResidualState, loopClick, loopState, state, hid] <;>
          norm_num
    · norm_num [StepCostValid, residualChangingClick, loopClick, exhaustedClick, base]
    · simp [BoundaryValid, residualChangingClick, changedResidualState, loopClick,
        exhaustedClick, base, loopState]
      exact LegalPhaseMove.stay _
    · simp [OutcomeObligations, residualChangingClick, changedResidualState, loopClick,
        exhaustedClick, base, BeliefsUnchanged]
      norm_num [loopState, state]
  · intro id crumb h
    simp [residualChangingClick, loopClick] at h
  · intro id crumb h
    simp [residualChangingClick, loopClick] at h

/-- Contrary to the proposed separation theorem, the current adapter permits
a click to change the residual list. -/
theorem conforming_click_can_change_residuals :
    ∃ c, ModelConforms c ∧ c.before.residuals ≠ c.after.residuals := by
  refine ⟨residualChangingClick, residualChangingClick_conforms, ?_⟩
  simp [residualChangingClick, changedResidualState, loopClick, loopState, state]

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

theorem goodResolvedClick_adapter : AdapterConsistent goodResolvedClick := by
  refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨LiveField.Examples.pinA, rfl, by
      simp [MissionReading.FreshFor, goodResolvedClick, loopReading, LiveField.Examples.pinA]⟩
  · intro id
    by_cases hid : id = "r" <;> simp [goodResolvedClick, goodBefore, state, hid] <;> norm_num
  · intro id
    by_cases hid : id = "r" <;> simp [goodResolvedClick, goodAfter, state, hid] <;> norm_num
  · norm_num [StepCostValid, goodResolvedClick, resolvedClick, base]
  · simp [BoundaryValid, goodResolvedClick, resolvedClick, base, goodBefore, goodAfter,
      agentResidual, goodObservation, obs]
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
  exact exact_modelAdapter_of_legacy goodResolvedClick
    (instrument (9/10) (by norm_num) (by norm_num)) goodResolvedClick_adapter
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
  refine ⟨loopModel, ?_⟩
  rw [modelAdapter_iff_of_not_observed]
  · refine ⟨?_, LiveField.Examples.good_accepted, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor,
        goodReturnClick, loopReading, LiveField.Examples.pinA]⟩
    · intro id
      by_cases hid : id = "r" <;> simp [goodReturnClick, goodReturnState, state, hid] <;> norm_num
    · intro id
      by_cases hid : id = "r" <;> simp [goodReturnClick, goodReturnState, state, hid] <;> norm_num
    · norm_num [StepCostValid, goodReturnClick, operatorClick, base]
    · simp [BoundaryValid, goodReturnClick, goodReturnAction, operatorClick, base,
        goodReturnState]
      exact LegalPhaseMove.stay _
    · simp [OutcomeObligations, goodReturnClick, goodReturnAction, goodReturnRequest,
        goodReturnState, operatorClick, base, BeliefsUnchanged, OperatorReturnValid,
        loopReading, state, operatorResidual]
  · intro id crumb h
    simp [goodReturnClick] at h
  · intro id crumb h
    simp [goodReturnClick] at h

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
  have ho := h.2.2.2.2.2.2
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
      exact goodResolvedClick_isObserved)

end DarkTower.WarMachine.LifecycleProperties
