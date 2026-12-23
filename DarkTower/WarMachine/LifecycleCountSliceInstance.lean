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

`exists_count_instance`: for an observed attempt, the count-derived click is a
`ModelLifecycleTurnInstance` at tolerance 0, on the stock run record.
`count_modelTransition`: the table-level belief rule follows from the trial's
generic update. `step_one_belief_eq_update`: the record's step-1 belief is that
same update. `exact_model_refused_by_count`: a closed refusal.

## Hypotheses the instance keeps

Click facts no table determines (live field, boundary, step cost, fuel,
threshold); that the retained after-belief is the claim-truth share of the
generic belief; and that the generic turn's action is the attempt. When the
turn selects the attempt is the policy-ordering result in
`LifecycleCountSliceEFE`; the two are not joined here.

## Not yet proved

A count-derived instance for an operator return. The adapter keeps the belief
unchanged on return, while the count transition table lets the generic belief
move by the leak; the instance predicate asks only the prior clause there.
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

/-- Full-support A and C make F and G finite, so `exists_yields` supplies the
one turn. The resulting stopped run is passed to the stock `runRecord`; its
validity hypotheses are: output agreement (definitionally the same output),
positive habit (`Habit.uniform`), a nonnegative learning rate `η`, and
forgetting rates `ρ` whose validity is carried by `ForgetRates`. -/
theorem exists_valid_runRecord (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (initialCost : CostBucket) (value : ObservationValue) (cost : CostBucket)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    ∃ (r : StoppedRun (trial counts β b hb0 hb1) (fun _ => (1 : ℝ) ≤ 0))
      (out : Fin 1 → TurnOutput (Fin ActionN)),
      ((concentrations counts).runRecord (hd := some (handedPrior b hb0 hb1))
        β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) r out
        ρ η hη).Valid 0 := by
  let x := trial counts β b hb0 hb1
  let obs := observations initialCost value cost
  have hbelief := initial_belief_exists counts β b hb0 hb1 initialCost attemptPolicy
  obtain ⟨q, hq⟩ := hbelief
  have hF : x.freeEnergy obs attemptPolicy 0 ≠ ⊤ := by
    exact x.freeEnergy_ne_top_of_beliefUnder_some obs attemptPolicy 0 hq
  have hG : x.expectedFreeEnergy obs attemptPolicy 0 ≠ ⊤ := by
    exact expectedFreeEnergy_ne_top counts β b hb0 hb1 initialCost attemptPolicy
  have hhabit : 0 < x.gen.E.weight attemptPolicy := by
    change 0 < (Habit.uniform (Policy (Fin ActionN) 1)).weight attemptPolicy
    norm_num [Habit.uniform]
  obtain ⟨turn, hturn⟩ := x.exists_yields obs 0 (by norm_num)
    ⟨attemptPolicy, hhabit, hF, hG⟩
  let stopped : StoppedRun x (fun _ => (1 : ℝ) ≤ 0) :=
    { obs := obs
      halt :=
        { stop := 1
          stop_le := le_rfl
          turn := fun _ _ => turn
          stopTemperature := x.betaPrior
          yields := by
            intro t ht
            have ht0 : t = 0 := by omega
            subst t
            exact (x.softYields_point obs 0 (by norm_num) turn).mpr hturn
          settled := (x.settledFrom_last_iff _ _ _).mpr rfl
          not_before := by intros; norm_num
          met := by intros; omega } }
  let out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => turn
  have hagree : stopped.halt.Agrees out := by
    intro t ht
    rfl
  have hE : ∃ π, 0 < (concentrations counts).e.weight π := by
    refine ⟨attemptPolicy, ?_⟩
    norm_num [concentrations, Habit.uniform]
  refine ⟨stopped, out, ?_⟩
  exact (concentrations counts).runRecord_valid (hd := some (handedPrior b hb0 hb1))
    β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) stopped out
    ρ η hη hagree hE

/-- The click record of the count slice: the stock run record with identity
indices, the reading at step 1, the attempt policy, and the supplied learning
and forgetting rates. -/
noncomputable def countClickRecord (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (c : LifecycleClickFacts)
    (r : StoppedRun (trial counts β b hb0 hb1) (fun _ => (1 : ℝ) ≤ 0))
    (out : Fin 1 → TurnOutput (Fin ActionN))
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    LifecycleClickRecord (Fin StateN) (Fin ActionN) (Fin ObservationN)
      PolicyN StateN ObservationN ActionN 1 where
  facts := c
  step := 1
  policy := policyEquiv.symm attemptPolicy
  stateIndex := id
  actionIndex := id
  observationIndex := id
  policyOf := policyEquiv
  trialRecord := (concentrations counts).runRecord (hd := some (handedPrior b hb0 hb1))
    β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) r out
    ρ η hη

/-- **A count-derived click is an instance of the generic turn.** For an
observed attempt there is a stopped run of the count trial, with the click's
reading as its step-1 observation, whose stock run record with forgetting
rates `ρ` and nonnegative learning rate `η` is valid at tolerance 0 and,
when the generic turn's action is the attempt, makes the click a
`ModelLifecycleTurnInstance`.

Hypotheses on the click that no table determines: `hadapter` (live field,
boundary, step cost, fuel, threshold, and the table-level belief rule, which
`count_modelTransition` supplies from the trial's update), and `hrecord`: the
retained after-belief is the claim-truth share of the trial's generic belief at
step 1 under the attempt policy. -/
theorem exists_count_instance (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (c : LifecycleClickFacts)
    (o : ResidualObservation) (hreceived : c.received = .observed o)
    (hselected : c.selectedAction = .attemptFill o.residual)
    (hb0 : 0 ≤ c.before.claimBelief o.residual) (hb1 : c.before.claimBelief o.residual ≤ 1)
    (initialCost : CostBucket)
    (hadapter : ModelAdapterConsistent
      ⟨c, countClickModel counts β (c.before.claimBelief o.residual) hb0 hb1⟩)
    (hrecord : ∀ q, (trial counts β _ hb0 hb1).beliefUnder
        (observations initialCost o.value o.cost) attemptPolicy 1 = some q →
      q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
        c.after.claimBelief o.residual)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    ∃ (r : StoppedRun (trial counts β _ hb0 hb1) (fun _ => (1 : ℝ) ≤ 0))
      (out : Fin 1 → TurnOutput (Fin ActionN)),
      r.obs = observations initialCost o.value o.cost ∧
      ((out 0).action = actionEquiv .attempt →
        ModelLifecycleTurnInstance (trial counts β _ hb0 hb1)
          (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv
          ⟨c, countClickModel counts β (c.before.claimBelief o.residual) hb0 hb1⟩
          (countClickRecord counts β _ hb0 hb1 c r out ρ η hη) 0) := by
  let x := trial counts β (c.before.claimBelief o.residual) hb0 hb1
  let obs := observations initialCost o.value o.cost
  obtain ⟨q0, hq0⟩ := initial_belief_exists counts β _ hb0 hb1 initialCost attemptPolicy
  have hF : x.freeEnergy obs attemptPolicy 0 ≠ ⊤ :=
    x.freeEnergy_ne_top_of_beliefUnder_some obs attemptPolicy 0 hq0
  have hG : x.expectedFreeEnergy obs attemptPolicy 0 ≠ ⊤ :=
    expectedFreeEnergy_ne_top counts β _ hb0 hb1 initialCost attemptPolicy
  have hhabit : 0 < x.gen.E.weight attemptPolicy := by
    change 0 < (Habit.uniform (Policy (Fin ActionN) 1)).weight attemptPolicy
    norm_num [Habit.uniform]
  obtain ⟨turn, hturn⟩ := x.exists_yields obs 0 (by norm_num)
    ⟨attemptPolicy, hhabit, hF, hG⟩
  let stopped : StoppedRun x (fun _ => (1 : ℝ) ≤ 0) :=
    { obs := obs
      halt :=
        { stop := 1
          stop_le := le_rfl
          turn := fun _ _ => turn
          stopTemperature := x.betaPrior
          yields := by
            intro t ht
            have ht0 : t = 0 := by omega
            subst t
            exact (x.softYields_point obs 0 (by norm_num) turn).mpr hturn
          settled := (x.settledFrom_last_iff _ _ _).mpr rfl
          not_before := by intros; norm_num
          met := by intros; omega } }
  let out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => turn
  have hagree : stopped.halt.Agrees out := by
    intro t ht
    rfl
  have hE : ∃ π, 0 < (concentrations counts).e.weight π := by
    refine ⟨attemptPolicy, ?_⟩
    norm_num [concentrations, Habit.uniform]
  refine ⟨stopped, out, rfl, fun hact => ?_⟩
  let R := (concentrations counts).runStep (hd := some (handedPrior _ hb0 hb1))
    β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) stopped out
  refine
    { facts_eq := rfl
      adapter := hadapter
      correspondence := countClickModel_correspondence counts β _ hb0 hb1
      represents := ?_
      genericValid := (concentrations counts).runRecord_valid
        (hd := some (handedPrior _ hb0 hb1)) β (by norm_num) policyEquiv
        (f := fun _ => 1) (χ := 0) stopped out ρ η hη hagree hE }
  refine ⟨0, R 0, R 1, rfl, Function.bijective_id, Function.bijective_id,
    Function.bijective_id, policyEquiv.bijective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (if_pos (Nat.zero_le 1) : (if (0 : ℕ) ≤ 1 then some (R 0) else none) = some (R 0))
  · exact (if_pos (Nat.le_refl 1) : (if (1 : ℕ) ≤ 1 then some (R 1) else none) = some (R 1))
  · exact (if_pos (Nat.le_refl 1) :
      (if (1 : ℕ) ≤ 1 then some (Rcv.said (R 1).obs) else none) = some (Rcv.said (R 1).obs))
  · show _ = some (actionEquiv (selectedSliceAction c.selectedAction))
    rw [hselected]
    exact congrArg some hact
  · intro r hr
    rcases hr with rfl | rfl <;>
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ => rfl, fun _ _ => rfl⟩
  · refine ⟨x.gen.model.q₀, rfl, ?_⟩
    show x.gen.model.q₀ (stateEquiv (.holds, .notProbed)) =
      ((c.before.claimBelief c.selectedAction.residual : ℚ) : ℝ)
    rw [trial_q₀, hselected]
    rfl
  · simp only [show (countClickRecord counts β _ hb0 hb1 c stopped out ρ η hη).facts.received =
      ClickReceived.observed o from hreceived]
    refine ⟨rfl, ?_⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
      (x.beliefUnder_isSome_of_pos obs (trial_A_pos counts β _ hb0 hb1) attemptPolicy 1)
    refine ⟨q.p, ?_, ?_⟩
    · show (x.beliefUnder obs (policyEquiv (policyEquiv.symm attemptPolicy)) 1).map (·.p) =
        some q.p
      rw [Equiv.apply_symm_apply, hq]
      rfl
    · change q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
        (c.after.claimBelief c.selectedAction.residual : ℝ)
      simpa only [hselected, LifecycleAction.residual] using hrecord q hq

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
generic update of the handed prior on the reading. So the record hypothesis of
`exists_count_instance` and the update hypothesis of `count_modelTransition`
speak of the same belief. -/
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
