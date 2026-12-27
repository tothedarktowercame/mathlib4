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

def activeBelief (c : LifecycleClickFacts) : ℚ :=
  match c.selectedAction with
  | .typeHole id _ => c.before.typingBelief id
  | action => c.before.claimBelief action.holeId

theorem activeBelief_bounded (m : ModelledClickFacts) (h : ModelAdapterConsistent m) :
    0 ≤ activeBelief m.facts ∧ activeBelief m.facts ≤ 1 := by
  rcases h with ⟨_, _, hb, _, _, _, hout, _⟩
  cases ha : m.facts.selectedAction with
  | attemptFill id => simpa [activeBelief, ha, LifecycleAction.holeId] using hb id
  | returnToOperator id request =>
      simpa [activeBelief, ha, LifecycleAction.holeId] using hb id
  | typeHole id proposal =>
      cases ho : m.facts.outcome with
      | holeTyped id' b | typingObserved id' b =>
          simp only [ModelOutcomeObligations, ho] at hout
          obtain ⟨o, _, _, hp, _, _, hbounded, _⟩ := hout.1
          simpa [activeBelief, ha, LifecycleAction.holeId, hp] using hbounded.1 id
      | holeFilled id' b | holeObserved id' b =>
          simp [ModelOutcomeObligations, ModelObservedObligations, ho, ha] at hout
      | operatorReturn id' request state =>
          simp [ModelOutcomeObligations, OutcomeObligations, ho, ha] at hout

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
  let r := m.facts.selectedAction.holeId
  holdsMass d.p = m.facts.before.claimBelief r ∧
  ∃ q, bayesUpdate (forwardModelD m.model d) (m.model.B (selectedSliceAction m.facts.selectedAction))
      (m.model.B_nonneg _) m.facts.received.payload d = some q ∧
    holdsMass q.p = m.facts.after.claimBelief r ∧
    ∀ id, id ≠ r → m.facts.after.claimBelief id = m.facts.before.claimBelief id

def ModelTypingBeliefTransitionD (m : ModelledClickFacts) (d : Belief SliceState) : Prop :=
  let r := m.facts.selectedAction.holeId
  holdsMass d.p = m.facts.before.typingBelief r ∧
  ∃ q, bayesUpdate (forwardModelD m.model d) (m.model.B (selectedSliceAction m.facts.selectedAction))
      (m.model.B_nonneg _) m.facts.received.payload d = some q ∧
    holdsMass q.p = m.facts.after.typingBelief r ∧
    (∀ id, id ≠ r → m.facts.after.typingBelief id = m.facts.before.typingBelief id) ∧
    BeliefsUnchanged m.facts.before m.facts.after

def ModelObservedObligationsD (m : ModelledClickFacts) (d : Belief SliceState) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, m.facts.received = .observed o ∧ id = o.holeId ∧ b.prior = m.facts.before ∧
    b.posterior = m.facts.after ∧ b.observation = o ∧
    (ClaimBeliefsBounded b.prior ∧ ClaimBeliefsBounded b.posterior ∧
      ModelClaimBeliefTransitionD m d) ∧
    0 < m.facts.stepTokenCost ∧ m.facts.selectedAction = .attemptFill id

def ModelTypingObligationsD (m : ModelledClickFacts) (d : Belief SliceState) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, m.facts.received = .observed o ∧ id = o.holeId ∧ b.prior = m.facts.before ∧
    b.posterior = m.facts.after ∧ b.observation = o ∧
    (TypingBeliefsBounded b.prior ∧ TypingBeliefsBounded b.posterior ∧
      ModelTypingBeliefTransitionD m d) ∧
    0 < m.facts.stepTokenCost

/-- Observed attempts and returns use the generic-model belief rule. -/
def ModelOutcomeObligationsD (m : ModelledClickFacts) (d : Belief SliceState) : Prop :=
  match m.facts.outcome with
  | .holeTyped id b => ModelTypingObligationsD m d id b ∧
      Resolved m.facts.after.threshold.value (m.facts.after.typingBelief id) ∧
      ∃ proposal, m.facts.selectedAction = .typeHole id proposal ∧
        ∃ hole ∈ m.facts.before.holes, hole.id = id ∧ hole.typing = .untyped ∧
          m.facts.after.holes = m.facts.before.holes.map (fun current =>
            if current.id = id then { current with typing := .typed proposal } else current)
  | .typingObserved id b => ModelTypingObligationsD m d id b ∧
      ¬ Resolved m.facts.after.threshold.value (m.facts.after.typingBelief id) ∧
      (∃ proposal, m.facts.selectedAction = .typeHole id proposal) ∧
      m.facts.after.holes = m.facts.before.holes
  | .holeFilled id b => ModelObservedObligationsD m d id b ∧
      Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id) ∧
      (∃ hole ∈ m.facts.before.holes, hole.id = id ∧ ∃ statement,
        hole.typing = .typed statement ∧
        m.facts.after.holes = m.facts.before.holes.map (fun current =>
          if current.id = id then { current with typing := .filled statement } else current)) ∧
      TypingBeliefsUnchanged m.facts.before m.facts.after
  | .holeObserved id b => ModelObservedObligationsD m d id b ∧
      ¬ Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id) ∧
      m.facts.after.holes = m.facts.before.holes ∧
      TypingBeliefsUnchanged m.facts.before m.facts.after
  | .operatorReturn .. => OutcomeObligations m.facts ∧
      ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
      ModelClaimBeliefTransitionD m d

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

def ModelStep (s : LifecycleState) (a : LifecycleAction) (out : LifecycleOutcome) : Prop :=
  ∃ c, ModelConformsD c ∧ c.before = s ∧ c.selectedAction = a ∧ c.outcome = out

theorem modelStep_operatorHoleOnlyReturns :
    OperatorHoleOnlyReturns ModelStep := by
  constructor
  · intro s r out hmem hop
    rintro ⟨c, ⟨model, d, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    have hnonop := hrules.2.2.2.1 r.id haction r (by simpa [hbefore] using hmem) rfl
    exact hnonop hop
  · intro s r request out hmem hop
    rintro ⟨c, ⟨model, d, hc⟩, hbefore, haction, hout⟩
    have hrules := hc.2.2.2.2.2.2.2
    obtain ⟨ending, hending⟩ := hrules.2.2.2.2 r.id request haction
    exact ⟨ending, hout.symm.trans hending⟩

def HoleIdsUnique (s : LifecycleState) : Prop :=
  ∀ r₁, r₁ ∈ s.holes → ∀ r₂, r₂ ∈ s.holes →
    r₁.id = r₂.id → r₁ = r₂

/-- With unique hole ids, an observed attempt cannot observe an
operator-reserved hole. Use the witness in the attempt boundary. -/
theorem no_observation_of_operator_hole_of_unique_ids
    (c : LifecycleClickFacts) (o : HoleObservation) (r : LifecycleHole.Hole)
    (hc : ModelConformsD c) (hreceived : c.received = .observed o)
    (_hattempt : c.selectedAction = .attemptFill o.holeId)
    (hmem : r ∈ c.before.holes) (hid : r.id = o.holeId)
    (hresolver : r.resolver = .operator) (hunique : HoleIdsUnique c.before) : False := by
  obtain ⟨model, d, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  rcases hb.2.2.2.2.2.2 with ⟨_, _, _, hfill | htyping⟩
  · obtain ⟨_, r', hr'mem, hr'id, hr'nonop, -⟩ := hfill
    have heq : r = r' := hunique r hmem r' hr'mem (hid.trans hr'id.symm)
    subst r'
    exact hr'nonop hresolver
  · obtain ⟨proposal, hselected, -⟩ := htyping
    rw [_hattempt] at hselected
    cases hselected

/-- Ruling 4 removes the former uniqueness premise: selecting the attempted
hole itself proves every matching hole is not operator-reserved. -/
theorem no_observation_of_operator_hole
    (c : LifecycleClickFacts) (o : HoleObservation) (r : LifecycleHole.Hole)
    (hc : ModelConformsD c) (_hreceived : c.received = .observed o)
    (hattempt : c.selectedAction = .attemptFill o.holeId)
    (hmem : r ∈ c.before.holes) (hid : r.id = o.holeId)
    (hresolver : r.resolver = .operator) : False := by
  obtain ⟨model, d, h⟩ := hc
  have hrules := h.2.2.2.2.2.2.2
  exact hrules.2.2.2.1 o.holeId hattempt r hmem hid hresolver

/-- Ruling 3: a click receiving nothing changes neither phase nor holes. -/
theorem no_observation_click_preserves_phase_and_holes
    (c : LifecycleClickFacts) (cost : CostBucket)
    (hc : ModelConformsD c) (hreceived : c.received = .nothing cost) :
    c.after.phase = c.before.phase ∧ c.after.holes = c.before.holes := by
  obtain ⟨model, d, h⟩ := hc
  exact h.2.2.2.2.2.2.2.2.2.1 cost hreceived

/-! ## P3: splitting holes -/

-- Splitting does not consume a click model; these are the frozen P3 facts.
theorem splitHole_preserves_belief :
    SplitWithoutObservationPreservesBelief LifecycleProperties.splitHole :=
  LifecycleProperties.splitHole_preserves_belief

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
  · refine ⟨by norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.holeId, state],
      by norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.holeId, state], q, hq, ?_, ?_⟩
    · norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.holeId, state, holdsMass] at hm ⊢
      exact hm
    · intro id _; rfl
  · rintro ⟨_, q'', hq'', hm'', _⟩
    have he : q' = q'' := Option.some.inj (hq'.symm.trans hq'')
    rw [← he, hm'] at hm''
    norm_num [goodReturnClick, goodReturnAction, goodReturnState, LifecycleAction.holeId, state] at hm''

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
    (hm : holdsMass d.p = m.facts.before.claimBelief m.facts.selectedAction.holeId)
    (hB : m.model.B = LifecycleTurnModel.transition) (h : ModelClaimBeliefTransition m) : ModelClaimBeliefTransitionD m d := by
  obtain ⟨hb0, hb1, q, hq, hmarg, hother⟩ := h
  let b := m.facts.before.claimBelief m.facts.selectedAction.holeId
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

theorem reset_typing_transition_transport (m : ModelledClickFacts) (d : Belief SliceState)
    (hm : holdsMass d.p = m.facts.before.typingBelief m.facts.selectedAction.holeId)
    (hB : m.model.B = LifecycleTurnModel.transition)
    (h : ModelTypingBeliefTransition m) : ModelTypingBeliefTransitionD m d := by
  obtain ⟨hb0, hb1, q, hq, hmarg, hother, hclaim⟩ := h
  let b := m.facts.before.typingBelief m.facts.selectedAction.holeId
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
  exact ⟨hm, q', hq', (congrArg holdsMass hsame).trans hmarg, hother, hclaim⟩

theorem reset_adapter_transport (m : ModelledClickFacts) (d : Belief SliceState)
    (hm : holdsMass d.p = activeBelief m.facts)
    (hB : m.model.B = LifecycleTurnModel.transition) (h : ModelAdapterConsistent m) : ModelAdapterConsistentD m d := by
  rcases h with ⟨fresh, live, hb0, hb1, cost, bounds, out, ruled⟩
  refine ⟨fresh, live, hb0, hb1, cost, bounds, ?_, ruled⟩
  have obs (id : HoleId) (b : Breadcrumb) : ModelObservedObligations m id b → ModelObservedObligationsD m d id b := by
    rintro ⟨o, hrec, hid, hp, hq, hobs, ⟨hbb, hab, ht⟩, rest⟩
    have hm' : holdsMass d.p = m.facts.before.claimBelief m.facts.selectedAction.holeId := by
      calc
        holdsMass d.p = activeBelief m.facts := hm
        _ = m.facts.before.claimBelief m.facts.selectedAction.holeId := by
          simp [activeBelief, rest.2, LifecycleAction.holeId]
    exact ⟨o, hrec, hid, hp, hq, hobs, ⟨hbb, hab, reset_transition_transport m d hm' hB ht⟩, rest⟩
  have typingObs (id : HoleId) (b : Breadcrumb) (proposal : LifecycleHole.HoleStatement)
      (hselected : m.facts.selectedAction = .typeHole id proposal) :
      ModelTypingObligations m id b → ModelTypingObligationsD m d id b := by
    rintro ⟨o, hrec, hid, hp, hq, hobs, ⟨hbb, hab, ht⟩, hcost⟩
    exact ⟨o, hrec, hid, hp, hq, hobs,
      ⟨hbb, hab, reset_typing_transition_transport m d
        (by simpa [activeBelief, hselected, LifecycleAction.holeId] using hm) hB ht⟩,
      hcost⟩
  cases ho : m.facts.outcome with
  | holeTyped id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    obtain ⟨proposal, hselected, hrest⟩ := out.2.2
    exact ⟨typingObs id b proposal hselected out.1, out.2.1, proposal, hselected, hrest⟩
  | typingObserved id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    obtain ⟨proposal, hselected⟩ := out.2.2.1
    exact ⟨typingObs id b proposal hselected out.1, out.2⟩
  | holeFilled id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    exact ⟨obs id b out.1, out.2⟩
  | holeObserved id b =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    exact ⟨obs id b out.1, out.2⟩
  | operatorReturn id req st =>
    simp only [ModelOutcomeObligations, ModelOutcomeObligationsD, ho] at out ⊢
    have hout := out.1
    unfold OutcomeObligations at hout
    rw [ho] at hout
    have hm' : holdsMass d.p = m.facts.before.claimBelief m.facts.selectedAction.holeId := by
      calc
        holdsMass d.p = activeBelief m.facts := hm
        _ = m.facts.before.claimBelief m.facts.selectedAction.holeId := by
          simp [activeBelief, hout.2.1, LifecycleAction.holeId]
    exact ⟨out.1, out.2.1, out.2.2.1, reset_transition_transport m d hm' hB out.2.2.2⟩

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
        operatorHole, TypingBeliefsUnchanged]
    · have hb0 : (0 : ℚ) ≤ 1/2 := by norm_num
      have hb1 : (1/2 : ℚ) ≤ 1 := by norm_num
      obtain ⟨q, hq, hm⟩ := LifecycleTurnPerception.return_posterior_claim
        (instrument (9/10) (by norm_num) (by norm_num)) quarterMass quarterMass
        quarterMass_nonneg quarterMass_sum quarterMass_nonneg quarterMass_sum
        (1/2) hb0 hb1 .low (by norm_num [quarterMass])
      unfold ModelClaimBeliefTransition
      refine ⟨(hbound "r").1, (hbound "r").2, q, ?_, ?_, ?_⟩
      · simpa [goodReturnClick, goodReturnAction, goodReturnState, state, operatorClick, base,
          ClickReceived.payload, LifecycleAction.holeId, selectedSliceAction, loopModel,
          ClickModel.forwardModel, ClickModel.exact, LifecycleTurnPerception.M,
          LifecycleTurnModel.forwardModel, prior] using hq
      · simpa [goodReturnClick, goodReturnAction, goodReturnState, state,
          LifecycleAction.holeId, add_comm] using hm
      · intro id _
        rfl
  · simp [RuledClauses, goodReturnClick, goodReturnAction, goodReturnState, operatorClick,
      base, state, operatorHole]

theorem goodReturn (d : Belief SliceState) (hm : holdsMass d.p = (1/2 : ℝ)) :
    ModelAdapterConsistentD ⟨goodReturnClick, loopModel⟩ d := by
  apply reset_adapter_transport _ d _ rfl goodReturnAdapter
  norm_num [activeBelief, goodReturnClick, goodReturnAction, goodReturnState,
    LifecycleAction.holeId, state, hm]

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
namespace DarkTower.WarMachine.LifecycleClickModelD.Witnesses
open DarkTower.AIF DarkTower.WarMachine
open LifecycleTurn LifecycleTurn.Examples LifecycleTurnModel LifecycleClickModel

/-- The requested "only when D = prior b" direction is false even for
an accepted click with a truth-preserving probe-reset B. -/
theorem adapters_agree_on_leaky_reset :
    ModelAdapterConsistent ⟨LifecycleProperties.goodReturnClick, LifecycleProperties.loopModel⟩ ∧
    ModelAdapterConsistentD ⟨LifecycleProperties.goodReturnClick, LifecycleProperties.loopModel⟩ leakyD ∧
    LifecycleProperties.loopModel.B = LifecycleTurnModel.transition ∧
    leakyD.p ≠ prior (LifecycleProperties.goodReturnClick.before.claimBelief LifecycleProperties.goodReturnClick.selectedAction.holeId) := by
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
    hoperator, hreturn⟩
  have hdistinct := And.intro hdistinctBefore hdistinctAfter
  have hphaseBool := (legalPhase_true_iff _ _).2 hphase
  cases clause <;> simp only [readerDecidable] at hc
  case boundaryObservation => simp [boundaryObservation_complete c model hobservation]
  case ruledDistinctHoles =>
    rw [(ruledDistinct_holds_iff c model).2 hdistinct]
    simp
  case ruledNothingPreservesState =>
    rw [(ruledNothing_holds_iff c model).2 hnothing]
    simp
  case ruledNoOperatorAttempt =>
    rw [(ruledNoOperatorAttempt_holds_iff c model).2 hoperator]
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
    (hd : d.p = prior (m.facts.before.claimBelief m.facts.selectedAction.holeId)) :
    ModelClaimBeliefTransitionD m d ↔ ModelClaimBeliefTransition m := by
  let b := m.facts.before.claimBelief m.facts.selectedAction.holeId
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

theorem typingTransitionD_iff_of_prior (m : ModelledClickFacts) (d : Belief SliceState)
    (hd : d.p = prior (m.facts.before.typingBelief m.facts.selectedAction.holeId)) :
    ModelTypingBeliefTransitionD m d ↔ ModelTypingBeliefTransition m := by
  let b := m.facts.before.typingBelief m.facts.selectedAction.holeId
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
  unfold ModelTypingBeliefTransitionD ModelTypingBeliefTransition
  dsimp only
  constructor
  · rintro ⟨_, q, hq, hmass, hframe, hclaim⟩
    exact ⟨hb0, hb1, q, by rw [← hf]; exact hq, hmass, hframe, hclaim⟩
  · rintro ⟨_, _, q, hq, hmass, hframe, hclaim⟩
    refine ⟨by rw [hd, holdsMass_prior], q, ?_, hmass, hframe, hclaim⟩
    rw [hf, hi]
    exact hq

theorem modelAdapterD_iff_of_prior (m : ModelledClickFacts) (d : Belief SliceState)
    (hd : d.p = prior (activeBelief m.facts)) :
    ModelAdapterConsistentD m d ↔ ModelAdapterConsistent m := by
  have ho : ModelOutcomeObligationsD m d ↔ ModelOutcomeObligations m := by
    cases ha : m.facts.selectedAction with
    | attemptFill id =>
        have ht := transitionD_iff_of_prior m d (by simpa [activeBelief, ha] using hd)
        cases h : m.facts.outcome <;>
          simp [ModelOutcomeObligationsD, ModelOutcomeObligations, ModelObservedObligationsD,
            ModelObservedObligations, ModelTypingObligationsD, ModelTypingObligations, h, ha, ht]
    | returnToOperator id request =>
        have ht := transitionD_iff_of_prior m d (by simpa [activeBelief, ha] using hd)
        cases h : m.facts.outcome <;>
          simp [ModelOutcomeObligationsD, ModelOutcomeObligations, ModelObservedObligationsD,
            ModelObservedObligations, ModelTypingObligationsD, ModelTypingObligations, h, ha, ht]
    | typeHole id proposal =>
        have ht := typingTransitionD_iff_of_prior m d (by
          calc
            d.p = prior (activeBelief m.facts) := hd
            _ = prior (m.facts.before.typingBelief m.facts.selectedAction.holeId) := by
              simp [activeBelief, ha, LifecycleAction.holeId])
        cases h : m.facts.outcome <;>
          simp [ModelOutcomeObligationsD, ModelOutcomeObligations, ModelObservedObligationsD,
            ModelObservedObligations, ModelTypingObligationsD, ModelTypingObligations,
            OutcomeObligations, h, ha, ht]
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
    prior (activeBelief record.facts) s =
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
          goodReturnAction, LifecycleAction.holeId]
      · norm_num [hm, asymmetricReturn, withShare, goodReturnClick, goodReturnAction,
          LifecycleAction.holeId]
      · change id ≠ "r" at hid
        simp [asymmetricReturn, withShare, hid]
  · refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_⟩
    intro id req ha
    change goodReturnAction = .returnToOperator id req at ha
    cases ha
    exact ⟨_, rfl⟩

/-- Unanswered low-cost return at the symmetric leaky seed. -/
theorem symmetric_return_accepted :
    ModelAdapterConsistentD ⟨goodReturnClick, loopModel⟩ leakyD := goodReturn _ leaky_marginal

end Witnesses
end DarkTower.WarMachine.LifecycleClickModelD
