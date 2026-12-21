import DarkTower.WarMachine.LifecycleTurnPerception

/-! # Model-bearing lifecycle clicks

This downstream adapter leaves the original lifecycle structures unchanged.
It pairs a click with the full A/B tables actually used for that click and
checks the retained scalar belief against generic full-state Bayes.

## Departures and assumptions

The probe component is scaffolding within one click and the prior is supported
on `notProbed`. The retained breadcrumb is the claim-truth marginal. An exact
model reuses the original slice likelihood and transition definitions.

## Not yet proved

The reverse exact-model belief implication without a positive observed-cost
mass, and a full count-derived lifecycle instance.
-/

namespace DarkTower.WarMachine.LifecycleClickModel

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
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
  | .attemptFill _ => .attempt
  | .returnToOperator _ _ => .returnToOperator

/-- The scalar breadcrumb is the truth marginal of the generic update under
the tables carried by this click. -/
def ModelClaimBeliefTransition (c : ModelledClickFacts) : Prop :=
  ∃ o, c.facts.received = .observed o ∧
    ∃ hb0 : 0 ≤ c.facts.before.claimBelief o.residual,
    ∃ hb1 : c.facts.before.claimBelief o.residual ≤ 1,
    ∃ q, bayesUpdate
      (c.model.forwardModel (c.facts.before.claimBelief o.residual) hb0 hb1)
      (c.model.B (selectedSliceAction c.facts.selectedAction))
      (c.model.B_nonneg _) (some o.value, o.cost)
      (initialBeliefAsBelief
        (c.model.forwardModel (c.facts.before.claimBelief o.residual) hb0 hb1)) = some q ∧
      q.p (.holds, .probed) + q.p (.holds, .notProbed) =
        c.facts.after.claimBelief o.residual ∧
      ∀ id, id ≠ o.residual →
        c.facts.after.claimBelief id = c.facts.before.claimBelief id

/-- Both carried tables are the tables of the represented generic trial. -/
def ModelCorrespondence {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (x : LifecycleTurnCarriers S U O H) (actionOf : SliceAction → U)
    (model : ClickModel) : Prop :=
  (∀ truth probe value cost,
    model.A (truth, probe) (value, cost) =
      x.trial.gen.model.A (x.truthState truth probe) (x.observedOf value cost)) ∧
  ∀ action truth probe truth' probe',
    model.B action (truth, probe) (truth', probe') =
      x.trial.gen.model.B (actionOf action)
        (x.truthState truth probe) (x.truthState truth' probe')

def ModelRecordRepresentsTrial {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (x : LifecycleTurnCarriers S U O H)
    (c : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  RecordRepresentsTrial x c

structure ModelLifecycleTurnInstance {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (x : LifecycleTurnCarriers S U O H)
    (actionOf : SliceAction → U) (modelled : ModelledClickFacts)
    (c : LifecycleClickRecord S U O nP nS nO nU H) (epsilon : ℝ) : Prop where
  facts_eq : c.facts = modelled.facts
  adapter : AdapterConsistent modelled.facts
  beliefTransition : ModelClaimBeliefTransition modelled
  correspondence : ModelCorrespondence x actionOf modelled.model
  represents : ModelRecordRepresentsTrial x c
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

/-- Exact A-correspondence is precisely the old instrument correspondence;
the generalized predicate additionally asks for the explicitly displayed B
equality. -/
theorem exact_modelCorrespondence_iff {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (x : LifecycleTurnCarriers S U O H) (actionOf : SliceAction → U)
    (instrument : Instrument) (ha0 : ∀ k, 0 ≤ x.attemptCostMass k)
    (hr0 : ∀ k, 0 ≤ x.returnCostMass k) :
    ModelCorrespondence x actionOf
      (.exact instrument x.attemptCostMass x.returnCostMass ha0 x.attemptCostMass_sum
        hr0 x.returnCostMass_sum) ↔
      InstrumentLikelihoodCorrespondence x instrument ∧
      ∀ action truth probe truth' probe',
        transition action (truth, probe) (truth', probe') =
          x.trial.gen.model.B (actionOf action)
            (x.truthState truth probe) (x.truthState truth' probe') := by
  simp only [ModelCorrespondence, ClickModel.exact,
    InstrumentLikelihoodCorrespondence, LifecycleTurnModel.likelihood]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨fun t p v k => (hA t p v k).symm, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨fun t p v k => (hA t p v k).symm, hB⟩

/-- The accepted old adapter transition supplies the generalized generic
Bayes transition at the exact click model. The converse needs observation-cost
positivity to identify the generic posterior and is therefore not claimed by
this hypothesis-free compatibility theorem. -/
theorem exact_modelTransition_of_legacy (c : LifecycleClickFacts)
    (o : ResidualObservation) (hreceived : c.received = .observed o)
    (hselected : c.selectedAction = .attemptFill o.residual)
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
  refine ⟨o, hreceived, (hbounded o.residual).1, (hbounded o.residual).2, q, ?_⟩
  refine ⟨?_, hm, hlegacy.2.2⟩
  have hs : selectedSliceAction c.selectedAction = .attempt := by
    simp [hselected, selectedSliceAction]
  simp only [hs]
  simpa [ClickModel.forwardModel, ClickModel.exact, M, forwardModel, prior] using hq

/-- A named mismatching A entry mechanically refuses correspondence. -/
theorem correspondence_refuses_A_mismatch {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (x : LifecycleTurnCarriers S U O H) (actionOf : SliceAction → U)
    (model : ClickModel) (truth : ClaimTruth) (probe : Probe)
    (value : Option ObservationValue) (cost : CostBucket)
    (hneq : model.A (truth, probe) (value, cost) ≠
      x.trial.gen.model.A (x.truthState truth probe) (x.observedOf value cost)) :
    ¬ ModelCorrespondence x actionOf model := by
  intro h
  exact hneq (h.1 truth probe value cost)

/-- A proposed after-belief different from every generic posterior marginal
mechanically refuses the model transition. -/
theorem transition_refuses_wrong_marginal (c : ModelledClickFacts)
    (o : ResidualObservation) (hreceived : c.facts.received = .observed o)
    (hwrong : ∀ (hb0 : 0 ≤ c.facts.before.claimBelief o.residual)
      (hb1 : c.facts.before.claimBelief o.residual ≤ 1) q,
      bayesUpdate
        (c.model.forwardModel (c.facts.before.claimBelief o.residual) hb0 hb1)
        (c.model.B (selectedSliceAction c.facts.selectedAction)) (c.model.B_nonneg _)
        (some o.value, o.cost)
        (initialBeliefAsBelief
          (c.model.forwardModel (c.facts.before.claimBelief o.residual) hb0 hb1)) = some q →
      q.p (.holds, .probed) + q.p (.holds, .notProbed) ≠
        c.facts.after.claimBelief o.residual) :
    ¬ ModelClaimBeliefTransition c := by
  rintro ⟨o', ho', hb0, hb1, q, hq, hm, _⟩
  rw [hreceived] at ho'
  cases ho'
  exact hwrong hb0 hb1 q hq hm

end DarkTower.WarMachine.LifecycleClickModel
