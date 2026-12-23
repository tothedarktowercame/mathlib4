import DarkTower.AIF.PrecisionExists
import DarkTower.WarMachine.LifecycleCountSliceEFE
import DarkTower.WarMachine.LifecycleClickModel

/-! # Run record for the count-derived lifecycle slice

## Departures and assumptions

D is handed down; positive leak counts replace structural zeros; the
not-probed row is shared; there is one residual and horizon one. Preferences
and novelty come from counts, fuel remains an adapter cap, and policy
temperature is free.

## What is proved here

`count_modelTransition`: the table-level belief rule follows from the trial's
generic update. `step_one_belief_eq_update` is the seed result for the old hard
stream. `exact_model_refused_by_count`: a closed refusal. The receipt-aware
click instance lives downstream in `LifecycleCountSliceClick`.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceInstance

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice
open DarkTower.WarMachine.LifecycleCountSliceEFE
open DarkTower.WarMachine.LifecycleClickModel

abbrev PolicyN := Fintype.card (Policy (Fin ActionN) 1)

noncomputable def policyEquiv : Fin PolicyN ≃ Policy (Fin ActionN) 1 :=
  (Fintype.equivFin (Policy (Fin ActionN) 1)).symm

noncomputable def observations (initialCost : CostBucket)
    (value : ObservationValue) (cost : CostBucket) : ℕ → Fin ObservationN
  | 0 => observationEquiv (none, initialCost)
  | _ => observationEquiv (some value, cost)

/-- The full-support normalized A/B tables of the count trial, transported
back to the adapter's named state, observation, and action types. -/
noncomputable def countClickModel (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ClickModel where
  A := fun s o => (trial counts β b hb0 hb1).gen.model.A (stateEquiv s) (observationEquiv o)
  A_nonneg := fun s o => (trial counts β b hb0 hb1).gen.model.A_nonneg _ _
  A_rowsum := by
    intro s
    rw [observationEquiv.sum_comp]
    exact (trial counts β b hb0 hb1).gen.model.A_colsum _
  B := fun u s s' => (trial counts β b hb0 hb1).gen.model.B
    (actionEquiv u) (stateEquiv s) (stateEquiv s')
  B_nonneg := fun u s s' => (trial counts β b hb0 hb1).gen.model.B_nonneg _ _ _
  B_rowsum := by
    intro u s
    rw [stateEquiv.sum_comp]
    exact (trial counts β b hb0 hb1).gen.model.B_rowsum _ _

theorem countClickModel_correspondence (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ModelCorrespondence (trial counts β b hb0 hb1) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (countClickModel counts β b hb0 hb1) := by
  constructor <;> intros <;> rfl

/-- A closed refusal: the exact-zero tables do not correspond to a count
trial. They put 0 on "probed and no reading"; the count trial puts positive
mass there. -/
theorem exact_model_refused_by_count (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1) :
    ¬ ModelCorrespondence (trial counts β b hb0 hb1) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (.exact instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1) := by
  intro h
  have h0 := h.1 .holds .probed none .low
  have hpos := trial_A_pos counts β b hb0 hb1 (stateEquiv (.holds, .probed))
    (observationEquiv (none, .low))
  rw [← h0] at hpos
  simp [ClickModel.exact, LifecycleTurnModel.likelihood, adapterLikelihood] at hpos

theorem trial_q₀ (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (s : SliceState) :
    (trial counts β b hb0 hb1).gen.model.q₀ (stateEquiv s) = LifecycleClickModel.prior b s := by
  change LifecycleTurnModel.initial b (stateEquiv.symm (stateEquiv s)) = _
  simp [LifecycleClickModel.prior]

/-- The count click model's belief rule holds whenever the retained after-belief
is the claim-truth share of the count trial's own generic update. The update on
the encoded trial is carried back to the named states by `exactUpdate_pullback`;
it always exists because every count is positive. -/
theorem count_modelTransition (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (c : LifecycleClickFacts)
    (o : ResidualObservation) (hreceived : c.received = .observed o)
    (hselected : c.selectedAction = .attemptFill o.residual)
    (hb0 : 0 ≤ c.before.claimBelief o.residual) (hb1 : c.before.claimBelief o.residual ≤ 1)
    (hafter : ∀ q, bayesUpdate (trial counts β _ hb0 hb1).gen.model
        ((trial counts β _ hb0 hb1).gen.model.B
          (actionEquiv (selectedSliceAction c.selectedAction)))
        ((trial counts β _ hb0 hb1).gen.model.B_nonneg _)
        (observationEquiv (some o.value, o.cost))
        (initialBeliefAsBelief (trial counts β _ hb0 hb1).gen.model) = some q →
      q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
        c.after.claimBelief o.residual)
    (hothers : ∀ id, id ≠ o.residual → c.after.claimBelief id = c.before.claimBelief id) :
    ModelClaimBeliefTransition
      ⟨c, countClickModel counts β (c.before.claimBelief o.residual) hb0 hb1⟩ := by
  obtain ⟨q, hq, _⟩ := posterior_claim_formula counts β _ hb0 hb1
    (actionEquiv (selectedSliceAction c.selectedAction))
    (observationEquiv (some o.value, o.cost))
  have hp := bayesUpdate_eq_some _ _ _ _ _ q hq
  rw [exactBeliefUpdate_def] at hp
  unfold ModelClaimBeliefTransition
  simp only [hselected, LifecycleAction.residual, hreceived, ClickReceived.payload]
  refine ⟨hb0, hb1, ?_⟩
  set cm := countClickModel counts β (c.before.claimBelief o.residual) hb0 hb1 with hcm
  set fm := cm.forwardModel (c.before.claimBelief o.residual) hb0 hb1 with hfm
  have hpull := exactUpdate_pullback stateEquiv observationEquiv
    (trial counts β _ hb0 hb1).gen.model.A
    ((trial counts β _ hb0 hb1).gen.model.B
      (actionEquiv (selectedSliceAction c.selectedAction)))
    ((some o.value, o.cost) : SliceObservation)
    (initialBeliefAsBelief (trial counts β _ hb0 hb1).gen.model).p
  rw [hp] at hpull
  have hprior : (fun s => (initialBeliefAsBelief (trial counts β _ hb0 hb1).gen.model).p
      (stateEquiv s)) = (initialBeliefAsBelief fm).p := by
    funext s
    exact trial_q₀ counts β _ hb0 hb1 s
  rw [hprior] at hpull
  have hmap : (bayesUpdate fm (cm.B (selectedSliceAction c.selectedAction))
      (cm.B_nonneg _) (some o.value, o.cost) (initialBeliefAsBelief fm)).map (·.p) =
      some (fun s => q.p (stateEquiv s)) := by
    rw [bayesUpdate_p, exactBeliefUpdate_def]
    exact hpull
  obtain ⟨q', hq', hqp⟩ := Option.map_eq_some_iff.mp hmap
  refine ⟨q', ?_, ?_, hothers⟩
  · simpa only [hselected] using hq'
  · rw [hqp]
    exact hafter q hq

/-- The two not-probed states have the same normalized likelihood row. -/
theorem trial_A_notProbed_shared (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (o : Fin ObservationN) :
    (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.fails, .notProbed)) o =
      (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.holds, .notProbed)) o := by
  have h := fun ob => congrFun (aCount_notProbed_shared counts) ob
  change (concentrations counts).model.A _ _ = (concentrations counts).model.A _ _
  simp only [Concentrations.model_A, concentrations, Equiv.symm_apply_apply]
  simp_rw [h]

/-- The initial "no reading yet" observation does not move the handed prior:
the prior sits on the not-probed states, and their likelihood rows agree. -/
theorem beliefUnder_zero_eq_prior (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (o : ℕ → Fin ObservationN) (cost : CostBucket)
    (ho : o 0 = observationEquiv (none, cost)) (π : Policy (Fin ActionN) 1) :
    (trial counts β b hb0 hb1).beliefUnder o π 0 =
      some (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model) := by
  have hapos := trial_A_pos counts β b hb0 hb1 (stateEquiv (.holds, .notProbed)) (o 0)
  have hmul : ∀ s, (trial counts β b hb0 hb1).gen.model.A s (o 0) *
      (trial counts β b hb0 hb1).gen.model.q₀ s =
      (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.holds, .notProbed)) (o 0) *
        (trial counts β b hb0 hb1).gen.model.q₀ s := by
    intro s
    obtain ⟨s', rfl⟩ := stateEquiv.surjective s
    rw [trial_q₀]
    rcases s' with ⟨t, p⟩
    cases t <;> cases p <;>
      simp [LifecycleClickModel.prior, LifecycleTurnModel.initial, trial_A_notProbed_shared]
  have hobs : ExactBeliefTrajectory.observationProbability
      (trial counts β b hb0 hb1).gen.model.A noTransition (o 0)
      (trial counts β b hb0 hb1).gen.model.q₀ =
      (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.holds, .notProbed)) (o 0) := by
    unfold ExactBeliefTrajectory.observationProbability
    rw [predictedState_noTransition]
    simp_rw [hmul]
    rw [← Finset.mul_sum, (trial counts β b hb0 hb1).gen.model.q₀_sum, mul_one]
  have hex : exactBeliefUpdate (trial counts β b hb0 hb1).gen.model.A noTransition (o 0)
      (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model).p =
      some (trial counts β b hb0 hb1).gen.model.q₀ := by
    rw [exactBeliefUpdate_def]
    unfold ExactBeliefTrajectory.exactUpdate
    rw [show (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model).p =
      (trial counts β b hb0 hb1).gen.model.q₀ from rfl, hobs, if_neg hapos.ne']
    congr 1
    funext s
    rw [predictedState_noTransition, hmul]
    field_simp
  have hmap := bayesUpdate_p (trial counts β b hb0 hb1).gen.model noTransition
    noTransition_nonneg (o 0) (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model)
  rw [hex] at hmap
  obtain ⟨q', hq', hqp⟩ := Option.map_eq_some_iff.mp hmap
  have hq'' : q' = initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model := by
    cases q'
    simp only [initialBeliefAsBelief]
    congr
  show bayesUpdate (trial counts β b hb0 hb1).gen.model noTransition noTransition_nonneg (o 0)
    (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model) = _
  rw [hq', hq'']

/-- The trial's generic belief at step 1 under the attempt policy is the
generic update of the handed prior on the reading, as used by
`count_modelTransition`. -/
theorem step_one_belief_eq_update (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (initialCost : CostBucket) (value : ObservationValue) (cost : CostBucket) :
    (trial counts β b hb0 hb1).beliefUnder (observations initialCost value cost)
        attemptPolicy 1 =
      bayesUpdate (trial counts β b hb0 hb1).gen.model
        ((trial counts β b hb0 hb1).gen.model.B (actionEquiv .attempt))
        ((trial counts β b hb0 hb1).gen.model.B_nonneg _)
        (observationEquiv (some value, cost))
        (initialBeliefAsBelief (trial counts β b hb0 hb1).gen.model) := by
  rw [Trial.beliefUnder_succ _ _ _ 0
    (beliefUnder_zero_eq_prior counts β b hb0 hb1 _ initialCost rfl attemptPolicy)]
  rfl

end DarkTower.WarMachine.LifecycleCountSliceInstance
