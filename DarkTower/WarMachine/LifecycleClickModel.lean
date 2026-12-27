import DarkTower.WarMachine.LifecycleTurnPerception

/-! # Model-bearing lifecycle clicks

This is the current lifecycle acceptance rule. It pairs a click with the full
A/B tables actually used for that click and checks the retained scalar belief
against generic full-state Bayes. The old instance predicates were removed on
2026-12-21: stock generic records place action selection and the resulting
reading in consecutive steps, while those predicates required one step.

## Departures and assumptions

The probe component is scaffolding within one click and the prior is supported
on `notProbed`. The retained breadcrumb is the claim-truth marginal. An exact
model reuses the original slice likelihood and transition definitions.

## Not yet proved

A complete live `ModelLifecycleTurnInstance` remains data work rather than
a missing rule.
-/

namespace DarkTower.WarMachine.LifecycleClickModel

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleTurnPerception

/-- Full stochastic tables carried alongside one lifecycle click. -/
structure ClickModel where
  A : SliceState → SliceObservation → ℝ
  A_nonneg : ∀ s o, 0 ≤ A s o
  A_rowsum : ∀ s, ∑ o, A s o = 1
  B : SliceAction → SliceState → SliceState → ℝ
  B_nonneg : ∀ u s s', 0 ≤ B u s s'
  B_rowsum : ∀ u s, ∑ s', B u s s' = 1

structure ModelledClickFacts where
  facts : LifecycleClickFacts
  model : ClickModel

noncomputable def prior (b : ℚ) : SliceState → ℝ := initial b

theorem prior_nonneg (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∀ s, 0 ≤ prior b s := initial_nonneg b hb0 hb1

theorem prior_sum (b : ℚ) : ∑ s, prior b s = 1 := initial_sum b

noncomputable def ClickModel.forwardModel (model : ClickModel) (b : ℚ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : ForwardModel SliceState SliceObservation SliceAction where
  A := model.A
  A_nonneg := model.A_nonneg
  A_colsum := model.A_rowsum
  B := model.B
  B_nonneg := model.B_nonneg
  B_rowsum := model.B_rowsum
  q₀ := prior b
  q₀_nonneg := prior_nonneg b hb0 hb1
  q₀_sum := prior_sum b

def selectedSliceAction : LifecycleAction → SliceAction
  | .typeHole _ _ => .attempt
  | .attemptFill _ => .attempt
  | .returnToOperator _ _ => .returnToOperator

/-- The scalar breadcrumb is the truth marginal of the generic update under
the tables carried by this click. -/
def ModelClaimBeliefTransition (c : ModelledClickFacts) : Prop :=
  let holeId := c.facts.selectedAction.holeId
    ∃ hb0 : 0 ≤ c.facts.before.claimBelief holeId,
    ∃ hb1 : c.facts.before.claimBelief holeId ≤ 1,
    ∃ q, bayesUpdate
      (c.model.forwardModel (c.facts.before.claimBelief holeId) hb0 hb1)
      (c.model.B (selectedSliceAction c.facts.selectedAction))
      (c.model.B_nonneg _) c.facts.received.payload
      (initialBeliefAsBelief
        (c.model.forwardModel (c.facts.before.claimBelief holeId) hb0 hb1)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) =
        c.facts.after.claimBelief holeId ∧
      ∀ id, id ≠ holeId →
        c.facts.after.claimBelief id = c.facts.before.claimBelief id

def ModelTypingBeliefTransition (c : ModelledClickFacts) : Prop :=
  let holeId := c.facts.selectedAction.holeId
    ∃ hb0 : 0 ≤ c.facts.before.typingBelief holeId,
    ∃ hb1 : c.facts.before.typingBelief holeId ≤ 1,
    ∃ q, bayesUpdate
      (c.model.forwardModel (c.facts.before.typingBelief holeId) hb0 hb1)
      (c.model.B (selectedSliceAction c.facts.selectedAction))
      (c.model.B_nonneg _) c.facts.received.payload
      (initialBeliefAsBelief
        (c.model.forwardModel (c.facts.before.typingBelief holeId) hb0 hb1)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) =
        c.facts.after.typingBelief holeId ∧
      (∀ id, id ≠ holeId →
        c.facts.after.typingBelief id = c.facts.before.typingBelief id) ∧
      BeliefsUnchanged c.facts.before c.facts.after

/-- `ObservedObligations` with the reliability-number belief rule replaced by
the model rule. Every other clause is the original text. -/
def ModelObservedObligations (m : ModelledClickFacts) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, m.facts.received = .observed o ∧ id = o.holeId ∧ b.prior = m.facts.before ∧
    b.posterior = m.facts.after ∧ b.observation = o ∧
    (ClaimBeliefsBounded b.prior ∧ ClaimBeliefsBounded b.posterior ∧
      ModelClaimBeliefTransition m) ∧
    0 < m.facts.stepTokenCost ∧ m.facts.selectedAction = .attemptFill id

def ModelTypingObligations (m : ModelledClickFacts) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, m.facts.received = .observed o ∧ id = o.holeId ∧ b.prior = m.facts.before ∧
    b.posterior = m.facts.after ∧ b.observation = o ∧
    (TypingBeliefsBounded b.prior ∧ TypingBeliefsBounded b.posterior ∧
      ModelTypingBeliefTransition m) ∧
    0 < m.facts.stepTokenCost

/-- Observed attempts and returns use the generic-model belief rule. -/
def ModelOutcomeObligations (m : ModelledClickFacts) : Prop :=
  match m.facts.outcome with
  | .holeTyped id b => ModelTypingObligations m id b ∧
      Resolved m.facts.after.threshold.value (m.facts.after.typingBelief id) ∧
      ∃ proposal, m.facts.selectedAction = .typeHole id proposal ∧
        ∃ hole ∈ m.facts.before.holes, hole.id = id ∧ hole.typing = .untyped ∧
          m.facts.after.holes = m.facts.before.holes.map (fun current =>
            if current.id = id then { current with typing := .typed proposal } else current)
  | .typingObserved id b => ModelTypingObligations m id b ∧
      ¬ Resolved m.facts.after.threshold.value (m.facts.after.typingBelief id) ∧
      (∃ proposal, m.facts.selectedAction = .typeHole id proposal) ∧
      m.facts.after.holes = m.facts.before.holes
  | .holeFilled id b => ModelObservedObligations m id b ∧
      Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id) ∧
      (∃ hole ∈ m.facts.before.holes, hole.id = id ∧ ∃ statement,
        hole.typing = .typed statement ∧
        m.facts.after.holes = m.facts.before.holes.map (fun current =>
          if current.id = id then { current with typing := .filled statement } else current)) ∧
      TypingBeliefsUnchanged m.facts.before m.facts.after
  | .holeObserved id b => ModelObservedObligations m id b ∧
      ¬ Resolved m.facts.after.threshold.value (m.facts.after.claimBelief id) ∧
      m.facts.after.holes = m.facts.before.holes ∧
      TypingBeliefsUnchanged m.facts.before m.facts.after
  | .operatorReturn .. => OutcomeObligations m.facts ∧
      ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
      ModelClaimBeliefTransition m

/-- Joe’s lifecycle rulings on holes, clicks without observations, and returns. -/
def RuledClauses (c : LifecycleClickFacts) : Prop :=
  (c.before.holes.map (·.id)).Nodup ∧
  (c.after.holes.map (·.id)).Nodup ∧
  (∀ cost, c.received = .nothing cost →
    c.after.phase = c.before.phase ∧ c.after.holes = c.before.holes) ∧
  (∀ id, c.selectedAction = .attemptFill id →
    ∀ r ∈ c.before.holes, r.id = id → r.resolver ≠ .operator) ∧
  (∀ id request, c.selectedAction = .returnToOperator id request →
    ∃ ending, c.outcome = .operatorReturn id request ending)

/-- The current adapter rule: live evidence, bounded beliefs, boundary and
cost checks, a generic-model belief update, and the operator's lifecycle rulings. -/
def ModelAdapterConsistent (m : ModelledClickFacts) : Prop :=
  (∃ live, m.facts.liveClick.selectedSource = some live ∧ m.facts.reading.FreshFor live) ∧
  LiveField.RunsAgainstLiveField m.facts.publication m.facts.liveClick ∧
  ClaimBeliefsBounded m.facts.before ∧ ClaimBeliefsBounded m.facts.after ∧
  StepCostValid m.facts ∧ BoundaryValid m.facts ∧
  ModelOutcomeObligations m ∧ RuledClauses m.facts

/-- Both carried tables are the tables of the represented generic trial. The
predicate reads the trial and the three encodings only; no cost-mass field of
the old carriers enters. -/
def ModelCorrespondence {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
    (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
    (model : ClickModel) : Prop :=
  (∀ truth probe value cost,
    model.A (truth, probe) (value, cost) =
      trial.gen.model.A (truthState truth probe) (observedOf value cost)) ∧
  ∀ action truth probe truth' probe',
    model.B action (truth, probe) (truth', probe') =
      trial.gen.model.B (actionOf action)
        (truthState truth probe) (truthState truth' probe')

/-- The generic record lays a click out over two consecutive steps: the step
that receives nothing and records the selected action, and the next step,
which records the reading and the belief after it. The original
`RecordRepresentsTrial` asked for both in one step and for the after-belief to
be the mass of one state; this predicate asks for two steps and for the
claim-truth share of the recorded belief.
An unanswered return also retains the generic posterior marginal; an
unobserved attempt need only match the received observation index. -/
def ModelRecordRepresentsTrial {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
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
      (∀ s o, r.A (c.stateIndex s) (c.observationIndex o) = trial.gen.model.A s o) ∧
      (∀ u s s', r.B (c.actionIndex u) (c.stateIndex s) (c.stateIndex s') =
        trial.gen.model.B u s s') ∧
      (∀ s, r.D (c.stateIndex s) = trial.gen.model.q₀ s) ∧
      (∀ n o, r.C n (c.observationIndex o) = trial.gen.C.mass n.val o) ∧
      (∀ p, (r.E p).value = trial.gen.E.weight (c.policyOf p)) ∧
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

structure ModelLifecycleTurnInstance {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
    (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
    (modelled : ModelledClickFacts)
    (c : LifecycleClickRecord S U O nP nS nO nU H) (epsilon : ℝ) : Prop where
  facts_eq : c.facts = modelled.facts
  adapter : ModelAdapterConsistent modelled
  correspondence : ModelCorrespondence trial truthState observedOf actionOf modelled.model
  represents : ModelRecordRepresentsTrial trial truthState observedOf actionOf c
  genericValid : c.trialRecord.Valid epsilon

/-- The original exact-zero likelihood and deterministic transition, reused
without retyping either table. -/
noncomputable def ClickModel.exact (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1) : ClickModel where
  A := likelihood instrument attemptCostMass returnCostMass
  A_nonneg := likelihood_nonneg instrument attemptCostMass returnCostMass ha0 hr0
  A_rowsum := by
    rintro ⟨truth, probe⟩
    cases probe
    · exact likelihood_rowsum_probed instrument attemptCostMass returnCostMass ha1 truth
    · exact likelihood_rowsum_notProbed instrument attemptCostMass returnCostMass hr1 truth
  B := transition
  B_nonneg := by
    intro action state next
    cases action <;> simp only [LifecycleTurnModel.transition] <;> split <;> norm_num
  B_rowsum := transition_rowsum

/-- The accepted old adapter transition supplies the generalized generic
Bayes transition at the exact click model. The converse needs observation-cost
positivity to identify the generic posterior and is therefore not claimed by
this hypothesis-free compatibility theorem. -/
theorem exact_modelTransition_of_legacy (c : LifecycleClickFacts)
    (o : HoleObservation) (hreceived : c.received = .observed o)
    (hselected : c.selectedAction = .attemptFill o.holeId)
    (hlegacy : ClaimBeliefTransition c.before c.after o)
    (hbounded : ClaimBeliefsBounded c.before)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
    (hk : 0 < attemptCostMass o.cost) :
    ModelClaimBeliefTransition
      ⟨c, .exact o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1⟩ := by
  obtain ⟨q, hq, hm⟩ := click_transition_agrees attemptCostMass returnCostMass
    ha0 ha1 hr0 hr1 c o hreceived hlegacy hbounded hk
  unfold ModelClaimBeliefTransition
  simp only [hselected, LifecycleAction.holeId, hreceived, ClickReceived.payload,
    selectedSliceAction]
  refine ⟨(hbounded o.holeId).1, (hbounded o.holeId).2, q, ?_, hm, hlegacy.2.2⟩
  simpa [ClickModel.forwardModel, ClickModel.exact, M, forwardModel, prior] using hq

theorem exact_modelTypingTransition_of_legacy (c : LifecycleClickFacts)
    (o : HoleObservation) (hreceived : c.received = .observed o)
    (hselected : c.selectedAction = .typeHole o.holeId proposal)
    (hlegacy : TypingBeliefTransition c.before c.after o)
    (hbounded : TypingBeliefsBounded c.before)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
    (hk : 0 < attemptCostMass o.cost) :
    ModelTypingBeliefTransition
      ⟨c, .exact o.instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1⟩ := by
  let c' : LifecycleClickFacts :=
    { c with
      before := { c.before with claimBelief := c.before.typingBelief }
      after := { c.after with claimBelief := c.after.typingBelief }
      selectedAction := .attemptFill o.holeId }
  have htransition : ClaimBeliefTransition c'.before c'.after o := by
    exact ⟨hlegacy.1, hlegacy.2.1, hlegacy.2.2.1⟩
  have hbound : ClaimBeliefsBounded c'.before := hbounded
  have hm := exact_modelTransition_of_legacy c' o (by simpa [c', hreceived]) rfl
    htransition hbound attemptCostMass returnCostMass ha0 ha1 hr0 hr1 hk
  unfold ModelClaimBeliefTransition at hm
  unfold ModelTypingBeliefTransition
  obtain ⟨hb0, hb1, q, hq, hmargin, hother⟩ := hm
  simpa [c', hselected, selectedSliceAction, LifecycleAction.holeId] using
    ⟨hb0, hb1, q, hq, hmargin, hother, hlegacy.2.2.2⟩

/-- A named mismatching A entry mechanically refuses correspondence. -/
theorem correspondence_refuses_A_mismatch {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (trial : Trial S O U H) (truthState : ClaimTruth → Probe → S)
    (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
    (model : ClickModel) (truth : ClaimTruth) (probe : Probe)
    (value : Option ObservationValue) (cost : CostBucket)
    (hneq : model.A (truth, probe) (value, cost) ≠
      trial.gen.model.A (truthState truth probe) (observedOf value cost)) :
    ¬ ModelCorrespondence trial truthState observedOf actionOf model := by
  intro h
  exact hneq (h.1 truth probe value cost)

/-- A proposed after-belief different from every generic posterior marginal
mechanically refuses the model transition. -/
theorem transition_refuses_wrong_marginal (c : ModelledClickFacts)
    (o : HoleObservation) (hreceived : c.facts.received = .observed o)
    (hid : c.facts.selectedAction.holeId = o.holeId)
    (hwrong : ∀ (hb0 : 0 ≤ c.facts.before.claimBelief o.holeId)
      (hb1 : c.facts.before.claimBelief o.holeId ≤ 1) q,
      bayesUpdate
        (c.model.forwardModel (c.facts.before.claimBelief o.holeId) hb0 hb1)
        (c.model.B (selectedSliceAction c.facts.selectedAction)) (c.model.B_nonneg _)
        (some o.value, o.cost)
        (initialBeliefAsBelief
          (c.model.forwardModel (c.facts.before.claimBelief o.holeId) hb0 hb1)) = some q →
      q.p (.holds, .probed) + q.p (.holds, .notProbed) ≠
        c.facts.after.claimBelief o.holeId) :
    ¬ ModelClaimBeliefTransition c := by
  unfold ModelClaimBeliefTransition
  simp only [hid, hreceived, ClickReceived.payload]
  rintro ⟨hb0, hb1, q, hq, hm, _⟩
  exact hwrong hb0 hb1 q hq hm

/-- The original adapter rule implies the model rule at the exact tables. The
hypotheses beyond the original rule are those of
`exact_modelTransition_of_legacy`: the exact model is built from the observing
instrument, and the observed cost has positive attempt-cost mass. -/
theorem exact_modelAdapter_of_components (c : LifecycleClickFacts) (instrument : Instrument)
    (h : (∃ live, c.liveClick.selectedSource = some live ∧ c.reading.FreshFor live) ∧
      LiveField.RunsAgainstLiveField c.publication c.liveClick ∧ ClaimBeliefsBounded c.before ∧
      ClaimBeliefsBounded c.after ∧ StepCostValid c ∧ BoundaryValid c ∧ OutcomeObligations c)
    (hrules : RuledClauses c)
    (hreturn : ∀ id request state, c.outcome ≠ .operatorReturn id request state)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1)
    (hinst : ∀ o, c.received = .observed o → o.instrument = instrument)
    (hk : ∀ o, c.received = .observed o → 0 < attemptCostMass o.cost) :
    ModelAdapterConsistent
      ⟨c, .exact instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1⟩ := by
  obtain ⟨hl, hrun, hb, ha, hs, hbv, ho⟩ := h
  have key : ∀ id b, ObservedObligations c id b →
      ModelObservedObligations
        ⟨c, .exact instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1⟩ id b := by
    rintro id b ⟨o, hrec, hid, hp, hq, hobs, hvalid, rest⟩
    refine ⟨o, hrec, hid, hp, hq, hobs, ⟨hvalid.1, hvalid.2.1, ?_⟩, rest⟩
    have ht : ClaimBeliefTransition c.before c.after o := by
      have h3 := hvalid.2.2
      rw [hp, hq, hobs] at h3
      exact h3
    have hsel : c.selectedAction = .attemptFill o.holeId := by
      simpa [hid] using rest.2
    have hi := hinst o hrec
    subst hi
    exact exact_modelTransition_of_legacy c o hrec hsel ht hb attemptCostMass returnCostMass
      ha0 ha1 hr0 hr1 (hk o hrec)
  have typingKey : ∀ id b proposal, TypingObligations c id b →
      c.selectedAction = .typeHole id proposal →
      ModelTypingObligations
        ⟨c, .exact instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1⟩ id b := by
    rintro id b proposal ⟨o, hrec, hid, hp, hq, hobs, hvalid, rest⟩ hsel
    refine ⟨o, hrec, hid, hp, hq, hobs, ⟨hvalid.1, hvalid.2.1, ?_⟩, rest⟩
    have htransition : TypingBeliefTransition c.before c.after o := by
      have ht := hvalid.2.2
      rw [hp, hq, hobs] at ht
      exact ht
    have hi := hinst o hrec
    subst hi
    have htb : TypingBeliefsBounded c.before := by
      simpa [hp] using hvalid.1
    exact exact_modelTypingTransition_of_legacy c o hrec (by simpa [hid] using hsel)
      htransition htb
      attemptCostMass returnCostMass ha0 ha1 hr0 hr1 (hk o hrec)
  refine ⟨hl, hrun, hb, ha, hs, hbv, ?_, hrules⟩
  unfold ModelOutcomeObligations
  split
  · rename_i id b heq
    unfold OutcomeObligations at ho
    rw [show c.outcome = _ from heq] at ho
    obtain ⟨proposal, hsel, hrest⟩ := ho.2.2
    exact ⟨typingKey _ _ proposal ho.1 hsel, ho.2.1, proposal, hsel, hrest⟩
  · rename_i id b heq
    unfold OutcomeObligations at ho
    rw [show c.outcome = _ from heq] at ho
    obtain ⟨proposal, hsel⟩ := ho.2.2.1
    exact ⟨typingKey _ _ proposal ho.1 hsel, ho.2⟩
  · rename_i id b heq
    unfold OutcomeObligations at ho
    rw [show c.outcome = _ from heq] at ho
    exact ⟨key _ _ ho.1, ho.2⟩
  · rename_i id b heq
    unfold OutcomeObligations at ho
    rw [show c.outcome = _ from heq] at ho
    exact ⟨key _ _ ho.1, ho.2⟩
  · exact (hreturn _ _ _ ‹_›).elim

/-- Re-encoding states and observations along a bijection commutes with the
exact belief update. Used to carry a generic update on an encoded trial back to
the adapter's named states. -/
theorem exactUpdate_pullback {S S' O O' : Type*} [Fintype S] [Fintype S']
    (e : S ≃ S') (f : O → O') (A : S' → O' → ℝ) (B : S' → S' → ℝ) (o : O) (p : S' → ℝ) :
    ExactBeliefTrajectory.exactUpdate (fun s o => A (e s) (f o))
        (fun s s' => B (e s) (e s')) o (fun s => p (e s)) =
      (ExactBeliefTrajectory.exactUpdate A B (f o) p).map (fun q s => q (e s)) := by
  have hpred : ∀ x, ExactBeliefTrajectory.predictedState (fun s s' => B (e s) (e s'))
      (fun s => p (e s)) x = ExactBeliefTrajectory.predictedState B p (e x) := by
    intro x
    unfold ExactBeliefTrajectory.predictedState
    exact e.sum_comp (fun s' => B s' (e x) * p s')
  have hobs : ExactBeliefTrajectory.observationProbability (fun s o => A (e s) (f o))
      (fun s s' => B (e s) (e s')) o (fun s => p (e s)) =
      ExactBeliefTrajectory.observationProbability A B (f o) p := by
    unfold ExactBeliefTrajectory.observationProbability
    simp_rw [hpred]
    exact e.sum_comp (fun x => A x (f o) * ExactBeliefTrajectory.predictedState B p x)
  unfold ExactBeliefTrajectory.exactUpdate
  rw [hobs]
  split_ifs with h
  · rfl
  · simp only [Option.map_some]
    congr 1
    funext x
    rw [hpred]

end DarkTower.WarMachine.LifecycleClickModel
