import DarkTower.WarMachine.LifecycleUpper
import DarkTower.WarMachine.LifecycleClickReader
import DarkTower.WarMachine.LifecycleClickTransitions

/-! # Lower click adapter with an explicit handed distribution

Frozen U5 (`AgreesWithLifecycle`) equates the upper share with a lifecycle
scalar as a proposition. It has no callers; O5 restates U5 as publication
of the upper record's own filtered estimate. Record descent does not use the
lower breadcrumb scalar as an upper forecast.
-/

namespace DarkTower.WarMachine.LifecycleClickModelD
open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.ExactBeliefTrajectory DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine DarkTower.WarMachine.LiveField
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel

set_option maxHeartbeats 1600000

def holdsMass (d : SliceState → ℝ) : ℝ := d (.holds, .probed) + d (.holds, .notProbed)

noncomputable def forwardModelD (m : ClickModel) (d : Belief SliceState) :
    ForwardModel SliceState SliceObservation SliceAction where
  A := m.A
  A_nonneg := m.A_nonneg
  A_colsum := m.A_rowsum
  B := m.B
  B_nonneg := m.B_nonneg
  B_rowsum := m.B_rowsum
  q₀ := d.p
  q₀_nonneg := d.nonneg
  q₀_sum := d.sum_one

def ModelClaimBeliefTransitionD (m : ModelledClickFacts) (d : Belief SliceState) : Prop :=
  let r := m.facts.selectedAction.residual
  holdsMass d.p = m.facts.before.claimBelief r ∧
  ∃ q, bayesUpdate (forwardModelD m.model d) (m.model.B (selectedSliceAction m.facts.selectedAction))
      (m.model.B_nonneg _) m.facts.received.payload d = some q ∧
    holdsMass q.p = m.facts.after.claimBelief r ∧
    ∀ id, id ≠ r → m.facts.after.claimBelief id = m.facts.before.claimBelief id

def ModelObservedObligationsD (m : ModelledClickFacts) (d : Belief SliceState) (id : ResidualId)
    (b : Breadcrumb) : Prop :=
  ∃ o, m.facts.received = .observed o ∧ id = o.residual ∧ b.prior = m.facts.before ∧
    b.posterior = m.facts.after ∧ b.observation = o ∧
    (ClaimBeliefsBounded b.prior ∧ ClaimBeliefsBounded b.posterior ∧
      ModelClaimBeliefTransitionD m d) ∧
    0 < m.facts.stepTokenCost ∧ m.facts.stepTokenCost ≤ m.facts.before.fuel.tokens ∧
    m.facts.after.fuel.tokens = m.facts.before.fuel.tokens-m.facts.stepTokenCost

/-- Observed attempts and returns use the generic-model belief rule.
Fuel exhaustion retains the structural outcome rule. -/
def ModelOutcomeObligationsD (m : ModelledClickFacts) (d : Belief SliceState) : Prop :=
  match m.facts.outcome with
  | .residualResolved id b => ModelObservedObligationsD m d id b ∧
      Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id)
  | .residualObserved id b => ModelObservedObligationsD m d id b ∧
      ¬ Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id)
  | .operatorReturn .. => OutcomeObligations m.facts ∧
      ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
      ModelClaimBeliefTransitionD m d
  | .fuelExhausted _ => OutcomeObligations m.facts

/-- Lower click adapter with an explicit incoming distribution. The record route
attaches `d` cell by cell and uses the record's in-use A and B tables. -/
def ModelAdapterConsistentD (m : ModelledClickFacts) (d : Belief SliceState) : Prop :=
  (∃ live, m.facts.liveClick.selectedSource = some live ∧ m.facts.reading.FreshFor live) ∧
  LiveField.RunsAgainstLiveField m.facts.publication m.facts.liveClick ∧
  ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
  StepCostValid m.facts ∧ BoundaryValid m.facts ∧
  ModelOutcomeObligationsD m d ∧ RuledClauses m.facts

def ModelConformsD (c : LifecycleClickFacts) : Prop := ∃ m d, ModelAdapterConsistentD ⟨c, m⟩ d

namespace CheckedProperties
open LifecycleProperties
/-! ## P6: live field -/

theorem modelConforms_runsAgainstLiveField :
    ConformingClickRunsAgainstLiveField ModelConformsD := by
  intro c hc
  obtain ⟨model, d, h⟩ := hc
  exact h.2.1

/-! ## P1: independent judgment -/

theorem modelConforms_authorObservationCannotDecide :
    AuthorObservationCannotDecide ModelConformsD := by
  intro c o hc hreceived
  obtain ⟨model, d, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  exact hb.2.2.2.2.2.2.2.2.1

/-! ## P4: pinned reading -/

theorem modelConforms_reading_fresh (c : LifecycleClickFacts) (live : SourcePin)
    (hc : ModelConformsD c) (hsource : c.liveClick.selectedSource = some live) :
    c.reading.FreshFor live := by
  obtain ⟨model, d, h⟩ := hc
  obtain ⟨live', hs, hfresh⟩ := h.1
  rw [hsource] at hs
  cases hs
  exact hfresh

theorem modelConforms_has_selected_source (c : LifecycleClickFacts)
    (hc : ModelConformsD c) : ∃ live, c.liveClick.selectedSource = some live := by
  obtain ⟨model, d, h⟩ := hc
  obtain ⟨live, hs, _⟩ := h.1
  exact ⟨live, hs⟩

def AcceptedReading (r : MissionReading) (live : SourcePin) : Prop :=
  ∃ c, ModelConformsD c ∧ c.reading = r ∧ c.liveClick.selectedSource = some live

theorem modelConforms_refusesStaleReading : RefusesStaleReading AcceptedReading := by
  intro r live hstale
  rintro ⟨c, hc, rfl, hs⟩
  exact hstale (modelConforms_reading_fresh c live hc hs)

/-! ## P2: fuel -/

theorem modelConforms_fuel_nonincrease (c : LifecycleClickFacts)
    (hc : ModelConformsD c) : c.after.fuel.tokens ≤ c.before.fuel.tokens := by
  obtain ⟨model, d, h⟩ := hc
  have ho := h.2.2.2.2.2.2.1
  cases hout : c.outcome with
  | residualResolved id crumb =>
      simp only [ModelOutcomeObligationsD, hout] at ho
      rcases ho.1 with ⟨o, _, _, _, _, _, _, _, _, hfuel⟩
      rw [hfuel]
      exact Nat.sub_le _ _
  | residualObserved id crumb =>
      simp only [ModelOutcomeObligationsD, hout] at ho
      rcases ho.1 with ⟨o, _, _, _, _, _, _, _, _, hfuel⟩
      rw [hfuel]
      exact Nat.sub_le _ _
  | operatorReturn id request state =>
      simp only [ModelOutcomeObligationsD, OutcomeObligations, hout] at ho
      exact le_of_eq ho.1.2.2.2.2.2.1
  | fuelExhausted state =>
      simp only [ModelOutcomeObligationsD, OutcomeObligations, hout] at ho
      exact le_of_eq ho.2.2.2.2

theorem modelConforms_observed_spends_fuel (c : LifecycleClickFacts)
    (hc : ModelConformsD c) (hobs : IsObservedAttempt c) :
    c.after.fuel.tokens + 1 ≤ c.before.fuel.tokens := by
  obtain ⟨model, d, h⟩ := hc
  obtain ⟨⟨o, hr⟩, id, hattempt⟩ := hobs
  have ho := h.2.2.2.2.2.2.1
  cases hout : c.outcome with
  | residualResolved id crumb =>
      simp only [ModelOutcomeObligationsD, hout] at ho
      rcases ho.1 with ⟨o', _, _, _, _, _, _, hpos, hle, hfuel⟩
      dsimp only at hpos hle hfuel ⊢
      rw [hfuel]
      exact Nat.succ_le_iff.mpr (Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos)
  | residualObserved id crumb =>
      simp only [ModelOutcomeObligationsD, hout] at ho
      rcases ho.1 with ⟨o', _, _, _, _, _, _, hpos, hle, hfuel⟩
      dsimp only at hpos hle hfuel ⊢
      rw [hfuel]
      exact Nat.succ_le_iff.mpr (Nat.sub_lt (lt_of_lt_of_le hpos hle) hpos)
  | operatorReturn id request state =>
      simp only [ModelOutcomeObligationsD, OutcomeObligations, hout] at ho
      have hreturn := ho.1.2.1
      rw [hattempt] at hreturn
      cases hreturn
  | fuelExhausted state =>
      simp only [ModelOutcomeObligationsD, OutcomeObligations, hout] at ho
      obtain ⟨k, hk⟩ := ho.1
      rw [hr] at hk
      cases hk

theorem clickRun_fuel_nonincrease {s : LifecycleState} {run : List LifecycleClickFacts}
    (h : ClickRun ModelConformsD s run) :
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
    (h : ClickRun ModelConformsD s run) :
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

theorem modelConforms_fuelBoundsTheRun : FuelBoundsTheRun ModelConformsD := by
  constructor
  · intro s run hrun observing hsub hall
    exact clickRun_observed_sublist_bound hrun observing hsub hall
  · intro c state hc hout
    obtain ⟨model, d, h⟩ := hc
    have ho := h.2.2.2.2.2.2.1
    unfold ModelOutcomeObligationsD OutcomeObligations at ho
    rw [hout] at ho
    exact ho.2.2.2.1

theorem exhausted_receives_nothing (c : LifecycleClickFacts) (state : LifecycleState)
    (hc : ModelConformsD c) (hout : c.outcome = .fuelExhausted state) :
    ∃ cost, c.received = .nothing cost := by
  obtain ⟨model, d, h⟩ := hc
  have ho := h.2.2.2.2.2.2.1
  unfold ModelOutcomeObligationsD OutcomeObligations at ho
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

def ModelStep (s : LifecycleState) (a : LifecycleAction) (out : LifecycleOutcome) : Prop :=
  ∃ c, ModelConformsD c ∧ c.before = s ∧ c.selectedAction = a ∧ c.outcome = out

theorem modelStep_operatorResidualOnlyReturns :
    OperatorResidualOnlyReturns ModelStep := by
  constructor
  · intro s r out hmem hop
    rintro ⟨c, ⟨model, d, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    have hnonop := hrules.2.2.2.1 r.id haction r (by simpa [hbefore] using hmem) rfl
    exact hnonop hop
  · intro s r request out hmem hop
    rintro ⟨c, ⟨model, d, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    obtain ⟨ending, hending⟩ := hrules.2.2.2.2.2 r.id request haction
    exact ⟨ending, hout.symm.trans hending⟩

def ResidualIdsUnique (s : LifecycleState) : Prop :=
  ∀ r₁, r₁ ∈ s.residuals → ∀ r₂, r₂ ∈ s.residuals →
    r₁.id = r₂.id → r₁ = r₂

/-- With unique residual ids, an observed attempt cannot observe an
operator-reserved residual. Use the witness in the attempt boundary. -/
theorem no_observation_of_operator_residual_of_unique_ids
    (c : LifecycleClickFacts) (o : ResidualObservation) (r : Residual)
    (hc : ModelConformsD c) (hreceived : c.received = .observed o)
    (_hattempt : c.selectedAction = .attemptFill o.residual)
    (hmem : r ∈ c.before.residuals) (hid : r.id = o.residual)
    (hresolver : r.resolver = .operator) (hunique : ResidualIdsUnique c.before) : False := by
  obtain ⟨model, d, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  obtain ⟨r', hr'mem, hr'id, hr'nonop⟩ := hb.2.2.2.2.2.2.2.2.2.2
  have heq : r = r' := hunique r hmem r' hr'mem (hid.trans hr'id.symm)
  subst r'
  exact hr'nonop hresolver

/-- Ruling 4 removes the former uniqueness premise: selecting the attempted
residual itself proves every matching residual is not operator-reserved. -/
theorem no_observation_of_operator_residual
    (c : LifecycleClickFacts) (o : ResidualObservation) (r : Residual)
    (hc : ModelConformsD c) (_hreceived : c.received = .observed o)
    (hattempt : c.selectedAction = .attemptFill o.residual)
    (hmem : r ∈ c.before.residuals) (hid : r.id = o.residual)
    (hresolver : r.resolver = .operator) : False := by
  obtain ⟨model, d, h⟩ := hc
  have hrules := h.2.2.2.2.2.2.2
  exact hrules.2.2.2.1 o.residual hattempt r hmem hid hresolver

/-- Ruling 3: a click receiving nothing changes neither phase nor residuals. -/
theorem no_observation_click_preserves_phase_and_residuals
    (c : LifecycleClickFacts) (cost : CostBucket)
    (hc : ModelConformsD c) (hreceived : c.received = .nothing cost) :
    c.after.phase = c.before.phase ∧ c.after.residuals = c.before.residuals := by
  obtain ⟨model, d, h⟩ := hc
  exact h.2.2.2.2.2.2.2.2.2.1 cost hreceived

/-! ## P3: splitting residuals -/

-- Splitting does not consume a click model; these are the frozen P3 facts.
theorem splitResidual_preserves_belief :
    SplitWithoutObservationPreservesBelief LifecycleProperties.splitResidual :=
  LifecycleProperties.splitResidual_preserves_belief

theorem splitResidual_preserves_fuel (s : LifecycleState) (parent : ResidualId)
    (children : List Residual) : (LifecycleProperties.splitResidual s parent children).fuel = s.fuel :=
  LifecycleProperties.splitResidual_preserves_fuel s parent children

end CheckedProperties

end DarkTower.WarMachine.LifecycleClickModelD
namespace DarkTower.WarMachine.LifecycleClickModelD
open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.ExactBeliefTrajectory DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine DarkTower.WarMachine.LiveField
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel LifecycleProperties

private theorem states : (Finset.univ : Finset SliceState) =
    {(.holds, .notProbed), (.holds, .probed), (.fails, .notProbed), (.fails, .probed)} := by decide

private theorem np : Probe.notProbed ≠ Probe.probed := by decide
private theorem pn : Probe.probed ≠ Probe.notProbed := by decide
private theorem hf : ClaimTruth.holds ≠ ClaimTruth.fails := by decide
private theorem fh : ClaimTruth.fails ≠ ClaimTruth.holds := by decide

private theorem sum_states (f : SliceState → ℝ) : (∑ s, f s) =
    f (.holds, .notProbed) + (f (.holds, .probed) + (f (.fails, .notProbed) + f (.fails, .probed))) := by
  rw [states]
  have hn1 : ((.holds, .notProbed) : SliceState) ∉ ({(.holds, .probed), (.fails, .notProbed), (.fails, .probed)} : Finset SliceState) := by decide
  have hn2 : ((.holds, .probed) : SliceState) ∉ ({(.fails, .notProbed), (.fails, .probed)} : Finset SliceState) := by decide
  have hn3 : ((.fails, .notProbed) : SliceState) ∉ ({(.fails, .probed)} : Finset SliceState) := by decide
  simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]

noncomputable def leakyD : Belief SliceState where
  p := fun s => if s.2 = .probed then 1/259 else 257/518
  nonneg := by rintro ⟨t,p⟩; cases p <;> norm_num [np]
  sum_one := by norm_num [sum_states, np]

theorem leaky_marginal : holdsMass leakyD.p = (1/2 : ℝ) := by norm_num [holdsMass, leakyD, np]

theorem leaky_not_scalar_prior : leakyD.p ≠ prior (1/2) := by
  intro h
  have hh := congrFun h (.holds, .probed)
  norm_num [leakyD, prior, initial] at hh

-- A stochastic return table: both probed inputs send their mass to holds;
-- notProbed inputs preserve their truth. Every reachable cell is notProbed.
private def leakSensitiveB (s s' : SliceState) : ℝ :=
  if s' = (if s.2 = .probed then .holds else s.1, .notProbed) then 1 else 0

noncomputable def leakSensitiveModel : ClickModel where
  A := loopModel.A
  A_nonneg := loopModel.A_nonneg
  A_rowsum := loopModel.A_rowsum
  B := fun _ => leakSensitiveB
  B_nonneg := by intro _ s s'; unfold leakSensitiveB; split_ifs <;> norm_num
  B_rowsum := by intro _ s; simp [leakSensitiveB]

private noncomputable def update (d : Belief SliceState) :=
  bayesUpdate (forwardModelD leakSensitiveModel d) (leakSensitiveModel.B .returnToOperator)
    (leakSensitiveModel.B_nonneg _) (none, .low) d

private noncomputable def scalarHalf : Belief SliceState :=
  ⟨prior (1/2), prior_nonneg _ (by norm_num) (by norm_num), prior_sum _⟩

private theorem update_calc (d : Belief SliceState) (a : ℝ)
    (hd : ∀ s, predictedState leakSensitiveB d.p s =
      if s.2 = .probed then 0 else if s.1 = .holds then a else 1-a) :
    ∃ q, update d = some q ∧ holdsMass q.p = a := by
  have hcalc : exactUpdate leakSensitiveModel.A leakSensitiveB (none, .low) d.p =
      some (fun s => if s.2 = .probed then 0 else if s.1 = .holds then a else 1-a) := by
    have hal (t : ClaimTruth) : leakSensitiveModel.A (t, .notProbed) (none, .low) = (1/4 : ℝ) := by
      norm_num [leakSensitiveModel, loopModel, ClickModel.exact, LifecycleTurnModel.likelihood, LifecycleTurn.adapterLikelihood, quarterMass]
    have hz : observationProbability leakSensitiveModel.A leakSensitiveB (none, .low) d.p = 1/4 := by
      simp [observationProbability, sum_states, hd, hal, np, pn, hf, fh]
      ring
    rw [exactUpdate, hz, if_neg (by norm_num : (1/4 : ℝ) ≠ 0)]
    congr 1
    funext s
    obtain ⟨t,p⟩ := s
    cases p <;> simp [hd, hal, np] <;> ring
  have hmap := bayesUpdate_p (forwardModelD leakSensitiveModel d) (leakSensitiveModel.B .returnToOperator)
    (leakSensitiveModel.B_nonneg _) (none, .low) d
  rw [exactBeliefUpdate_def] at hmap
  change (update d).map (·.p) = exactUpdate leakSensitiveModel.A leakSensitiveB (none, .low) d.p at hmap
  rw [hcalc] at hmap
  obtain ⟨q, hq, hp⟩ := Option.map_eq_some_iff.mp hmap
  refine ⟨q, hq, ?_⟩
  simp [holdsMass, hp]

theorem leaky_and_frozen_updates_differ :
    (∃ q, update scalarHalf = some q ∧ holdsMass q.p = (1/2 : ℝ)) ∧
    (∃ q, update leakyD = some q ∧ holdsMass q.p = (261/518 : ℝ)) := by
  constructor
  · apply update_calc
    rintro ⟨t,p⟩
    cases t <;> cases p <;>
      norm_num [predictedState, sum_states, leakSensitiveB, scalarHalf, prior, initial, np, pn, hf, fh]
  · apply update_calc
    rintro ⟨t,p⟩
    cases t <;> cases p <;> norm_num [predictedState, sum_states, leakSensitiveB, leakyD, np, pn, hf, fh]

theorem same_before_scalar_old_passes_new_fails :
    ModelClaimBeliefTransition ⟨goodReturnClick, leakSensitiveModel⟩ ∧
      ¬ ModelClaimBeliefTransitionD ⟨goodReturnClick, leakSensitiveModel⟩ leakyD := by
  obtain ⟨⟨q, hq, hm⟩, ⟨q', hq', hm'⟩⟩ := leaky_and_frozen_updates_differ
  constructor
  · refine ⟨by norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.residual, state],
      by norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.residual, state], q, hq, ?_, ?_⟩
    · norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.residual, state, holdsMass] at hm ⊢
      exact hm
    · intro id _; rfl
  · rintro ⟨_, q'', hq'', hm'', _⟩
    have he : q' = q'' := Option.some.inj (hq'.symm.trans hq'')
    rw [← he, hm'] at hm''
    norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.residual, state] at hm''

end DarkTower.WarMachine.LifecycleClickModelD

namespace DarkTower.WarMachine.LifecycleClickModelD
open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.ExactBeliefTrajectory DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine DarkTower.WarMachine.LiveField
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel LifecycleProperties

private theorem reset_prediction (d : Belief SliceState) (b : ℚ) (hm : holdsMass d.p = b)
    (a : SliceAction) : predictedState (LifecycleTurnModel.transition a) d.p = predictedState (LifecycleTurnModel.transition a) (prior b) := by
  have hs := d.sum_one
  rw [sum_states] at hs
  unfold holdsMass at hm
  funext s
  obtain ⟨t,p⟩ := s
  cases a <;> cases t <;> cases p <;>
    simp [predictedState, LifecycleTurnModel.transition, sum_states, prior, initial, np, pn, hf, fh] <;> linarith

theorem reset_transition_transport (m : ModelledClickFacts) (d : Belief SliceState)
    (hm : holdsMass d.p = m.facts.before.claimBelief m.facts.selectedAction.residual)
    (hB : m.model.B = LifecycleTurnModel.transition) (h : ModelClaimBeliefTransition m) : ModelClaimBeliefTransitionD m d := by
  obtain ⟨hb0, hb1, q, hq, hmarg, hother⟩ := h
  let b := m.facts.before.claimBelief m.facts.selectedAction.residual
  let a := selectedSliceAction m.facts.selectedAction
  let o := m.facts.received.payload
  let f := m.model.forwardModel b hb0 hb1
  have hp : predictedState (m.model.B a) d.p = predictedState (m.model.B a) (prior b) := by
    rw [hB]
    exact reset_prediction d b hm a
  have he : exactUpdate m.model.A (m.model.B a) o d.p =
      exactUpdate m.model.A (m.model.B a) o (prior b) := by
    simp only [exactUpdate, observationProbability, hp]
  have hq0 := bayesUpdate_eq_some f (m.model.B a) (m.model.B_nonneg a) o
    (initialBeliefAsBelief f) q hq
  rw [exactBeliefUpdate_def] at hq0
  have hqd := bayesUpdate_p (forwardModelD m.model d) (m.model.B a) (m.model.B_nonneg a) o d
  rw [exactBeliefUpdate_def] at hqd
  change _ = exactUpdate m.model.A (m.model.B a) o d.p at hqd
  rw [he, (show exactUpdate m.model.A (m.model.B a) o (prior b) = some q.p from hq0)] at hqd
  obtain ⟨q', hq', hsame⟩ := Option.map_eq_some_iff.mp hqd
  exact ⟨hm, q', hq', (congrArg holdsMass hsame).trans hmarg, hother⟩

theorem reset_adapter_transport (m : ModelledClickFacts) (d : Belief SliceState)
    (hm : holdsMass d.p = m.facts.before.claimBelief m.facts.selectedAction.residual)
    (hB : m.model.B = LifecycleTurnModel.transition) (h : ModelAdapterConsistent m) : ModelAdapterConsistentD m d := by
  rcases h with ⟨fresh, live, hb0, hb1, fuel, bounds, out, ruled⟩
  refine ⟨fresh, live, hb0, hb1, fuel, bounds, ?_, ruled⟩
  have obs (id : ResidualId) (b : Breadcrumb) : ModelObservedObligations m id b → ModelObservedObligationsD m d id b := by
    rintro ⟨o, hrec, hid, hp, hq, hobs, ⟨hbb, hab, ht⟩, rest⟩
    exact ⟨o, hrec, hid, hp, hq, hobs, ⟨hbb, hab, reset_transition_transport m d hm hB ht⟩, rest⟩
  cases ho : m.facts.outcome with
  | residualResolved id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    exact ⟨obs id b out.1, out.2⟩
  | residualObserved id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    exact ⟨obs id b out.1, out.2⟩
  | operatorReturn id req st =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    exact ⟨out.1, out.2.1, out.2.2.1, reset_transition_transport m d hm hB out.2.2.2⟩
  | fuelExhausted st => simpa only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] using out

end DarkTower.WarMachine.LifecycleClickModelD
namespace DarkTower.WarMachine.LifecycleClickModelD.Witnesses
open DarkTower.AIF DarkTower.WarMachine DarkTower.WarMachine.LiveField
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel LifecycleProperties
theorem goodReturnAdapter : ModelAdapterConsistent ⟨goodReturnClick, loopModel⟩ := by
  have hbound : ClaimBeliefsBounded goodReturnState := by
    intro id
    by_cases hid : id = "r" <;> simp [goodReturnState, state, hid] <;> norm_num
  refine ⟨?_, LiveField.Examples.good_accepted, hbound, hbound, ?_, ?_, ?_, ?_⟩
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

theorem goodReturn (d : Belief SliceState) (hm : holdsMass d.p = (1/2 : ℝ)) :
    ModelAdapterConsistentD ⟨goodReturnClick, loopModel⟩ d := by
  apply reset_adapter_transport _ d _ rfl goodReturnAdapter
  norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.residual, state, hm]

/-- The frozen adapter is not claimed for stacked clicks; the D-aware sibling is.
The adapters agree when D = `prior b` with the same A/B. They can also agree on a
leaky D when the common B gives the same predicted distribution from D and from
`prior b`, as the truth-preserving probe-reset example does. -/
theorem frozen_adapter_not_D : ModelAdapterConsistent ⟨goodReturnClick, leakSensitiveModel⟩ ∧
    ¬ ModelAdapterConsistentD ⟨goodReturnClick, leakSensitiveModel⟩ leakyD := by
  obtain ⟨hl, hv, hb, ha, hc, hd, ho, hr⟩ := goodReturnAdapter
  change OutcomeObligations goodReturnClick ∧ ClaimBeliefsBounded goodReturnState ∧
    ClaimBeliefsBounded goodReturnState ∧ ModelClaimBeliefTransition ⟨goodReturnClick, loopModel⟩ at ho
  refine ⟨⟨hl, hv, hb, ha, hc, hd, ?_, hr⟩, ?_⟩
  · exact ⟨ho.1, hb, ha, same_before_scalar_old_passes_new_fails.1⟩
  · intro h
    exact same_before_scalar_old_passes_new_fails.2 h.2.2.2.2.2.2.1.2.2.2

end DarkTower.WarMachine.LifecycleClickModelD.Witnesses
namespace DarkTower.WarMachine.LifecycleClickModelD
open DarkTower.AIF DarkTower.WarMachine DarkTower.WarMachine.LiveField
open LifecycleTurn LifecycleClickModel

theorem outcome_iff_of_not_observed (m : ModelledClickFacts) (d : Belief LifecycleTurnModel.SliceState)
    (h1 : ∀ id b, m.facts.outcome ≠ .residualResolved id b)
    (h2 : ∀ id b, m.facts.outcome ≠ .residualObserved id b)
    (hr : ∀ id req s, m.facts.outcome ≠ .operatorReturn id req s) :
    ModelOutcomeObligationsD m d ↔ OutcomeObligations m.facts := by
  unfold ModelOutcomeObligationsD
  split
  · exact absurd ‹_› (h1 _ _)
  · exact absurd ‹_› (h2 _ _)
  · exact absurd ‹_› (hr _ _ _)
  · rfl

theorem adapter_iff_of_not_observed (m : ModelledClickFacts) (d : Belief LifecycleTurnModel.SliceState)
    (h1 : ∀ id b, m.facts.outcome ≠ .residualResolved id b)
    (h2 : ∀ id b, m.facts.outcome ≠ .residualObserved id b)
    (hr : ∀ id req s, m.facts.outcome ≠ .operatorReturn id req s) :
    ModelAdapterConsistentD m d ↔
      ((∃ live, m.facts.liveClick.selectedSource = some live ∧ m.facts.reading.FreshFor live) ∧
        RunsAgainstLiveField m.facts.publication m.facts.liveClick ∧
        ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
        StepCostValid m.facts ∧ BoundaryValid m.facts ∧ OutcomeObligations m.facts) ∧ RuledClauses m.facts := by
  unfold ModelAdapterConsistentD
  rw [outcome_iff_of_not_observed m d h1 h2 hr]
  tauto

end DarkTower.WarMachine.LifecycleClickModelD
namespace DarkTower.WarMachine.LifecycleClickModelD.Witnesses
open DarkTower.AIF DarkTower.WarMachine
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel

/-- The requested "only when D = prior b" direction is false even for
an accepted click with a truth-preserving probe-reset B. -/
theorem adapters_agree_on_leaky_reset :
    ModelAdapterConsistent ⟨LifecycleProperties.goodReturnClick, LifecycleProperties.loopModel⟩ ∧
    ModelAdapterConsistentD ⟨LifecycleProperties.goodReturnClick, LifecycleProperties.loopModel⟩ leakyD ∧
    LifecycleProperties.loopModel.B = LifecycleTurnModel.transition ∧
    leakyD.p ≠ prior (LifecycleProperties.goodReturnClick.before.claimBelief LifecycleProperties.goodReturnClick.selectedAction.residual) := by
  refine ⟨Witnesses.goodReturnAdapter, Witnesses.goodReturn leakyD leaky_marginal, rfl, ?_⟩
  change leakyD.p ≠ prior (1/2)
  exact leaky_not_scalar_prior

end DarkTower.WarMachine.LifecycleClickModelD.Witnesses

namespace DarkTower.WarMachine.LifecycleClickModelD.Reader

set_option maxHeartbeats 800000
set_option maxRecDepth 100000

open LifecycleTurn LifecycleClickModel LifecycleProperties LiveField
open LifecycleTurn.Examples
open RequirementsReader

open LifecycleClickReader

/-- A conforming total click cannot be rejected by any computed clause. Only
belief boundedness and the model outcome remain proof-producing checks. -/
theorem total_conforming_not_violated (c : LifecycleClickFacts) (model : ClickModel)
    (d : DarkTower.AIF.Belief LifecycleTurnModel.SliceState) (h : DarkTower.WarMachine.LifecycleClickModelD.ModelAdapterConsistentD ⟨c, model⟩ d) (clause : LifecycleClause)
    (hc : readerDecidable clause = true) (detail : String) :
    verdictFor (.total c model) clause ≠ .violated detail := by
  rcases h with ⟨hfresh, hlive, hb0, hb1, hcost, hboundary, houtcome, hrules⟩
  have hadmitted : c.liveClick.admitted.Nodup := by
    have h := hlive.2.1
    simpa [admittedUnique] using h
  have hexcluded : (c.liveClick.excluded.map (·.target)).Nodup := by
    have h := hlive.2.2.1
    simpa [excludedUnique, excludedTargets] using h
  rcases hboundary with ⟨hreading, hphase, haction, hes, hee, hcommit, hobservation⟩
  rcases hrules with ⟨hdistinctBefore, hdistinctAfter, hnothing,
    hoperator, hexhaustion, hreturn⟩
  have hdistinct := And.intro hdistinctBefore hdistinctAfter
  have hphaseBool := (legalPhase_true_iff _ _).2 hphase
  cases clause <;> simp only [readerDecidable] at hc
  case boundaryObservation => simp [boundaryObservation_complete c model hobservation]
  case ruledDistinctResiduals =>
    rw [(ruledDistinct_holds_iff c model).2 hdistinct]
    simp
  case ruledNothingPreservesState =>
    rw [(ruledNothing_holds_iff c model).2 hnothing]
    simp
  case ruledNoOperatorAttempt =>
    rw [(ruledNoOperatorAttempt_holds_iff c model).2 hoperator]
    simp
  case ruledExhaustionAttempt =>
    rw [(ruledExhaustion_holds_iff c model).2 hexhaustion]
    simp
  case ruledReturnOutcome =>
    rw [(ruledReturn_holds_iff c model).2 hreturn]
    simp
  all_goals
    simp_all (config := { autoUnfold := true }) [verdictFor, PartialLifecycleClickFacts.total, MissionReading.FreshFor, RunsAgainstLiveField, StepCostValid,
      JudgeIndependent, admittedExcludedDisjoint, completePublishedField,
      exclusionsTyped, selectedPublished, selectedAdmitted, excludedTargets]


theorem conforms_not_violated (c : LifecycleClickFacts) (h : ModelConformsD c) :
    ∃ model, ∀ clause, readerDecidable clause = true → ∀ detail,
      verdictFor (.total c model) clause ≠ .violated detail := by
  obtain ⟨model, d, h⟩ := h
  exact ⟨model, total_conforming_not_violated c model d h⟩

end DarkTower.WarMachine.LifecycleClickModelD.Reader

namespace DarkTower.WarMachine.LifecycleClickModelD

open DarkTower.AIF DarkTower.AIF.PolicyRollout
open LifecycleTurn LifecycleTurnModel LifecycleClickModel

private theorem holdsMass_prior (b : ℚ) : holdsMass (prior b) = (b : ℝ) := by
  simp [holdsMass, prior, initial]

/-- With equal incoming vectors the two adapters run the same Bayes update,
whatever the common in-use B is. -/
theorem transitionD_iff_of_prior (m : ModelledClickFacts) (d : Belief SliceState)
    (hd : d.p = prior (m.facts.before.claimBelief m.facts.selectedAction.residual)) :
    ModelClaimBeliefTransitionD m d ↔ ModelClaimBeliefTransition m := by
  let b := m.facts.before.claimBelief m.facts.selectedAction.residual
  have hb0 : 0 ≤ b := by exact_mod_cast (show (0 : ℝ) ≤ (b : ℝ) by
    simpa [hd, prior, initial] using d.nonneg (.holds, .notProbed))
  have hb1 : b ≤ 1 := by exact_mod_cast (show (b : ℝ) ≤ 1 by
    have h := d.nonneg (.fails, .notProbed)
    rw [hd] at h
    simp [prior, initial] at h
    linarith)
  have hf : forwardModelD m.model d = m.model.forwardModel b hb0 hb1 := by
    cases m with
    | mk facts model =>
      cases model
      simp only [forwardModelD, ClickModel.forwardModel, ForwardModel.mk.injEq, true_and]
      exact hd
  have hi : d = initialBeliefAsBelief (m.model.forwardModel b hb0 hb1) := Belief.ext_p hd
  unfold ModelClaimBeliefTransitionD ModelClaimBeliefTransition
  dsimp only
  constructor
  · rintro ⟨_, q, hq, hmass, hframe⟩
    exact ⟨hb0, hb1, q, by rw [← hf]; exact hq, hmass, hframe⟩
  · rintro ⟨_, _, q, hq, hmass, hframe⟩
    refine ⟨by rw [hd, holdsMass_prior], q, ?_, hmass, hframe⟩
    rw [hf, hi]
    exact hq

theorem modelAdapterD_iff_of_prior (m : ModelledClickFacts) (d : Belief SliceState)
    (hd : d.p = prior (m.facts.before.claimBelief m.facts.selectedAction.residual)) :
    ModelAdapterConsistentD m d ↔ ModelAdapterConsistent m := by
  have ht := transitionD_iff_of_prior m d hd
  have ho : ModelOutcomeObligationsD m d ↔ ModelOutcomeObligations m := by
    cases h : m.facts.outcome <;>
      simp [ModelOutcomeObligationsD, ModelOutcomeObligations, ModelObservedObligationsD,
        ModelObservedObligations, h, ht]
  simp only [ModelAdapterConsistentD, ModelAdapterConsistent, ho]

open LifecycleClickTransitions (ClickRecord)
open LifecycleCountSlice (stateEquiv)

/-- The adapter starts at the exact `dHanded` in the retained record under its
state encoding. No marginal equality can substitute for this attachment. -/
def HandedPriorFor (record : ClickRecord) (d : Belief SliceState) : Prop :=
  ∃ handed, record.trialRecord.dHanded = some handed ∧
    ∀ s, d.p s = handed (record.stateIndex (stateEquiv s))

/-- The precise bridge premise for a click originating with the scalar prior. -/
def ScalarPriorRecord (record : ClickRecord) : Prop :=
  ∃ handed, record.trialRecord.dHanded = some handed ∧ ∀ s,
    prior (record.facts.before.claimBelief record.facts.selectedAction.residual) s =
      handed (record.stateIndex (stateEquiv s))

open DarkTower.AIF.PolicyPrecision

/-- Record representation with the exact lower holds marginal in the `before`
claim. Only the existing record-to-trial table comparisons have tolerance. -/
def ModelRecordRepresentsTrialWithinD {S U O : Type*} [Fintype S] [DecidableEq S]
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
      prior (c.stateIndex (truthState .holds .probed)) +
        prior (c.stateIndex (truthState .holds .notProbed)) =
        c.facts.before.claimBelief c.facts.selectedAction.residual) ∧
    match c.facts.received with
    | .observed o => r₁.obs = c.observationIndex (observedOf (some o.value) o.cost) ∧
        ∃ posterior, r₁.belief c.policy = some posterior ∧
          posterior (c.stateIndex (truthState .holds .probed)) +
            posterior (c.stateIndex (truthState .holds .notProbed)) =
          c.facts.after.claimBelief c.facts.selectedAction.residual
    | .nothing cost => r₁.obs = c.observationIndex (observedOf none cost) ∧
        (selectedSliceAction c.facts.selectedAction = .returnToOperator →
          ∃ posterior, r₁.belief c.policy = some posterior ∧
            posterior (c.stateIndex (truthState .holds .probed)) +
              posterior (c.stateIndex (truthState .holds .notProbed)) =
              c.facts.after.claimBelief c.facts.selectedAction.residual)

end DarkTower.WarMachine.LifecycleClickModelD

namespace DarkTower.WarMachine.LifecycleClickModelD

open DarkTower.AIF DarkTower.AIF.ExactBeliefTrajectory
open LifecycleTurn LifecycleTurnModel LifecycleClickModel LifecycleUpper

/-- Sum the two holds cells of the frozen link theorem; `b` is the predicted
upper outcome share, not the published filtered share. -/
theorem holdsMass_of_descent {ι : Type} [Fintype ι] (counts : UpperCounts)
    (P : UpperObservation ι → ℝ) (b : ℚ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (hb : (b : ℝ) = predictedHolds P) :
    holdsMass (fun s => ∑ o, toLowerState counts o s * P o) =
      (2 * counts.leak + (1 - counts.leak) * (b : ℝ)) / (1 + 3 * counts.leak) := by
  dsimp only [holdsMass]
  rw [handsDownClaimBelief counts P b hP hsum hb, handsDownClaimBelief counts P b hP hsum hb]
  simp only [initial, mul_zero, add_zero, ← add_div]
  congr 1
  ring

namespace Witnesses

open LifecycleProperties

/-- These are the counts used for the two link computations. Only `leak`
participates in descent. -/
noncomputable def descentCounts : UpperCounts :=
  ⟨1, zero_lt_one, 1, zero_lt_one, 1/256, by norm_num, 1, zero_lt_one, 1, zero_lt_one⟩

noncomputable def asymmetricD : Belief SliceState where
  p := fun s => if s.2 = .probed then 1/259 else if s.1 = .holds then 769/1036 else 259/1036
  nonneg := by rintro ⟨t,p⟩; cases t <;> cases p <;> norm_num [np, fh]
  sum_one := by norm_num [sum_states, np, fh]

theorem symmetric_descent {ι : Type} [Fintype ι] (P : UpperObservation ι → ℝ)
    (hp : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) (hb : (1/2 : ℝ) = predictedHolds P) :
    ∀ s, (∑ o, toLowerState descentCounts o s * P o) = leakyD.p s := by
  rintro ⟨t,p⟩
  rw [handsDownClaimBelief descentCounts P (1/2) hp hsum (by simpa using hb)]
  cases t <;> cases p <;> norm_num [descentCounts, leakyD, initial, np]

theorem asymmetric_descent {ι : Type} [Fintype ι] (P : UpperObservation ι → ℝ)
    (hp : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) (hb : (3/4 : ℝ) = predictedHolds P) :
    ∀ s, (∑ o, toLowerState descentCounts o s * P o) = asymmetricD.p s := by
  rintro ⟨t,p⟩
  rw [handsDownClaimBelief descentCounts P (3/4) hp hsum (by simpa using hb)]
  cases t <;> cases p <;> norm_num [descentCounts, asymmetricD, initial, np, fh]

theorem asymmetric_marginal : holdsMass asymmetricD.p = (773/1036 : ℝ) := by
  norm_num [holdsMass, asymmetricD, np]

theorem asymmetric_differs_from_forecast : holdsMass asymmetricD.p ≠ (3/4 : ℝ) := by
  rw [asymmetric_marginal]
  norm_num

private def withShare (b : ℚ) : LifecycleState :=
  { goodReturnState with claimBelief := fun id => if id = "r" then b else goodReturnState.claimBelief id }

/-- Same checkable unanswered return, now with the two marginals from the
asymmetric descent and the probe-sensitive B. -/
def asymmetricReturn : LifecycleClickFacts :=
  { goodReturnClick with
    before := withShare (773/1036)
    after := withShare (777/1036)
    outcome := .operatorReturn "r" goodReturnRequest (withShare (777/1036)) }

theorem asymmetric_return_accepted :
    ModelAdapterConsistentD ⟨asymmetricReturn, leakSensitiveModel⟩ asymmetricD := by
  obtain ⟨hfresh, hl, _, _, hcost, hbnd, hout, hr⟩ := goodReturnAdapter
  have hb (b : ℚ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : ClaimBeliefsBounded (withShare b) := by
    intro id
    by_cases hi : id = "r"
    · simpa [withShare, hi] using And.intro h0 h1
    · simp [withShare, goodReturnState, LifecycleTurn.Examples.state, hi]
  have hb0 := hb (773/1036) (by norm_num) (by norm_num)
  have hb1 := hb (777/1036) (by norm_num) (by norm_num)
  refine ⟨hfresh, hl, hb0, hb1, hcost, hbnd, ?_, ?_⟩
  · change OutcomeObligations asymmetricReturn ∧ _ ∧ _ ∧ _
    refine ⟨?_, hb0, hb1, ?_⟩
    · have ho : OutcomeObligations goodReturnClick := hout.1
      exact ⟨rfl, ho.2⟩
    · obtain ⟨q, hq, hm⟩ := update_calc asymmetricD (777/1036) (by
        rintro ⟨t,p⟩
        cases t <;> cases p <;>
          norm_num [predictedState, sum_states, leakSensitiveB, asymmetricD, np, pn, hf, fh])
      refine ⟨?_, q, hq, ?_, fun id hid => ?_⟩
      · norm_num [asymmetric_marginal, asymmetricReturn, withShare, goodReturnClick,
          goodReturnAction, LifecycleAction.residual]
      · norm_num [hm, asymmetricReturn, withShare, goodReturnClick, goodReturnAction,
          LifecycleAction.residual]
      · change id ≠ "r" at hid
        simp [asymmetricReturn, withShare, hid]
  · refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_, ?_⟩
    · intro st he
      cases he
    · intro id req ha
      change goodReturnAction = .returnToOperator id req at ha
      cases ha
      exact ⟨_, rfl⟩

/-- Unanswered low-cost return at the symmetric leaky seed. -/
theorem symmetric_return_accepted :
    ModelAdapterConsistentD ⟨goodReturnClick, loopModel⟩ leakyD := goodReturn _ leaky_marginal

end Witnesses
end DarkTower.WarMachine.LifecycleClickModelD
