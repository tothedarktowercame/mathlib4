import DarkTower.WarMachine.LifecycleCountSliceStart
import DarkTower.WarMachine.LifecycleClickModel

/-! # Receipt-aware count-slice click records

The ordinary counted run starts with nothing received, stores one action, and
stops after receiving a real observation cell. Its selected action is the
result of the soft turn, not an input supplied by the click adapter.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceClick

open DarkTower.AIF
open LifecycleTurn LifecycleTurnModel LifecycleCountSlice LifecycleCountSliceGeneral
open LifecycleCountSliceStart LifecycleClickModel PolicyPrecision
open _root_.DarkTower.WarMachine.LifecycleCountSliceInstance
  (PolicyN policyEquiv countClickModel countClickModel_correspondence count_modelTransition)

/-- A witnessed result of the first turn, before any cell is received. -/
structure StartTurn (c : SliceTables) (β : PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (cell : Fin ObservationN) where
  output : TurnOutput (Fin ActionN)
  yields : let x := generalTrial c β b hb0 hb1
    x.SoftYields x.gen.model.A x.gen.model.A_nonneg (PointReceipts.vector (startReceipts cell))
      0 Nat.one_pos output

section StartRun

variable {c : SliceTables} {β : PolicyTemperature} {b : ℚ} {hb0 : 0 ≤ b} {hb1 : b ≤ 1}
variable {cell : Fin ObservationN}

local notation "X" => generalTrial c β b hb0 hb1
local notation "ξ" => PointReceipts.vector (startReceipts cell)
local notation "bel" => startBelief c β b hb0 hb1 cell
local notation "F₀" => startF c β b hb0 hb1 cell

theorem exists_startTurn (hE : ∃ π, 0 < c.e.weight π) : Nonempty (StartTurn c β b hb0 hb1 cell) := by
  have hF (π : Policy (Fin ActionN) 1) : F₀ π 0 = 0 := startF_zero c β b hb0 hb1 cell π
  obtain ⟨π, hπ⟩ := hE
  obtain ⟨turn, hy⟩ := (X).exists_softYields (X).gen.model.A (X).gen.model.A_nonneg ξ 0
    Nat.one_pos (fun p => show F₀ p 0 ≠ ⊥ by rw [hF]; exact EReal.coe_ne_bot 0)
    ⟨π, hπ, show F₀ π 0 ≠ ⊤ by rw [hF]; exact EReal.coe_ne_top 0,
      startG_zero_ne_top c β b hb0 hb1 cell π⟩
  exact ⟨⟨turn, hy⟩⟩

variable (turn : StartTurn c β b hb0 hb1 cell)

def StartTurn.out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => turn.output

/-- One step is taken; the stop is the horizon, not a receipt test. -/
noncomputable def StartTurn.stopped :
    (X).Stopped (X).gen.model.A (X).gen.model.A_nonneg ξ (fun _ => (1 : ℝ) ≤ 0) where
  stop := 1
  stop_le := le_rfl
  turn := fun _ _ => turn.output
  stopTemperature := (X).betaPrior
  yields := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact turn.yields
  settled := ((X).settledFrom_last_iff _ _ _).mpr rfl
  not_before := by intros; norm_num
  met := by intros; omega

theorem StartTurn.agrees : turn.stopped.Agrees turn.out := by
  intro t ht
  rfl

theorem startBelief_one_isSome (π : Policy (Fin ActionN) 1) : (bel π 1).isSome := by
  rw [step_one_belief_eq_update]
  exact (X).bayesUpdate_isSome_of_pos
    (Concentrations.trial_A_pos c (hd := some (handedPrior b hb0 hb1)) β Nat.one_pos)
    _ _ ((X).gen.model.B_rowsum _) _ _

theorem StartTurn.softLive (hE : ∃ π, 0 < c.e.weight π) :
    Concentrations.SoftLive c β Nat.one_pos (hd := some (handedPrior b hb0 hb1))
      policyEquiv turn.stopped := by
  intro t ht
  change t ≤ 1 at ht
  obtain ⟨π, hπ⟩ := hE
  refine ⟨policyEquiv.symm π, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hπ
  · change (bel (policyEquiv (policyEquiv.symm π)) t).isSome = true
    rw [Equiv.apply_symm_apply]
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · rw [startBelief_zero]
      rfl
    · exact startBelief_one_isSome π

variable (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

/-- Exactly the ordinary record of the stopped counted run, with the same
receipt vector used for inference and learning. -/
noncomputable def startRunRecord : TrialRecord PolicyN StateN ObservationN ActionN 1 :=
  Concentrations.pointRunRecord c β Nat.one_pos policyEquiv (startReceipts cell)
    turn.stopped turn.out ρ η hη

theorem startRunRecord_valid (hE : ∃ π, 0 < c.e.weight π) :
    (startRunRecord turn ρ η hη).Valid 0 :=
  Concentrations.pointRunRecord_valid c β Nat.one_pos policyEquiv (startReceipts cell)
    turn.stopped turn.out ρ η hη turn.agrees (turn.softLive hE)

theorem exists_valid_startRunRecord (hE : ∃ π, 0 < c.e.weight π) :
    ∃ turn : StartTurn c β b hb0 hb1 cell, (startRunRecord turn ρ η hη).Valid 0 := by
  obtain ⟨turn⟩ : Nonempty (StartTurn c β b hb0 hb1 cell) := exists_startTurn hE
  exact ⟨turn, startRunRecord_valid turn ρ η hη hE⟩

@[simp] theorem startRunRecord_rcv_zero : (startRunRecord turn ρ η hη).rcv 0 = some .nothing :=
  Concentrations.pointRunRecord_rcv_zero c β Nat.one_pos policyEquiv (startReceipts cell)
    turn.stopped turn.out ρ η hη rfl

@[simp] theorem startRunRecord_rcv_one : (startRunRecord turn ρ η hη).rcv 1 = some (.said cell) :=
  Concentrations.pointRunRecord_said c β Nat.one_pos policyEquiv (startReceipts cell)
    turn.stopped turn.out ρ η hη 1 (by exact le_rfl) rfl

/-- The actual action in the one-turn output determines the stored policy.
The representation proof relates that action to the click adapter's action. -/
noncomputable def startClickRecord (facts : LifecycleClickFacts) :
    LifecycleClickRecord (Fin StateN) (Fin ActionN) (Fin ObservationN)
      PolicyN StateN ObservationN ActionN 1 where
  facts := facts
  step := 1
  policy := policyEquiv.symm (fun _ => turn.output.action)
  stateIndex := id
  actionIndex := id
  observationIndex := id
  policyOf := policyEquiv
  trialRecord := startRunRecord turn ρ η hη

private noncomputable def firstStep : StepRecord PolicyN StateN ObservationN ActionN 1 :=
  { (X).softTurnRecord policyEquiv (X).gen.model.A (X).gen.model.A_nonneg ξ 0 0 Nat.one_pos turn.out with
    logEvidence := fun _ => none }

private noncomputable def lastStep : StepRecord PolicyN StateN ObservationN ActionN 1 :=
  { (X).softStepRecord policyEquiv (X).gen.model.A (X).gen.model.A_nonneg ξ 0 1
      (X).betaPrior none none with obs := cell }

private theorem firstStep_eq :
    (startRunRecord turn ρ η hη).step 0 = some (firstStep turn) := rfl

private theorem lastStep_eq :
    (startRunRecord turn ρ η hη).step 1 = some (lastStep (c := c) (β := β) (b := b)
      (hb0 := hb0) (hb1 := hb1) (cell := cell)) := rfl

/-- The record represents either action once its output, cell and retained
beliefs agree with the adapter. This correspondence is independent of the
seed tables and of the proof of the adapter's other obligations. -/
theorem startClickRecord_represents (facts : LifecycleClickFacts)
    (hact : turn.output.action = actionEquiv (selectedSliceAction facts.selectedAction))
    (hcell : cell = observationEquiv facts.received.payload)
    (hprior : b = facts.before.claimBelief facts.selectedAction.residual)
    (hafter : ∀ q, bel (fun _ => turn.output.action) 1 = some q →
      q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
        facts.after.claimBelief facts.selectedAction.residual) :
    ModelRecordRepresentsTrial (X) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv (startClickRecord turn ρ η hη facts) := by
  let p : Policy (Fin ActionN) 1 := fun _ => turn.output.action
  let r₀ := firstStep turn
  let r₁ := lastStep (c := c) (β := β) (b := b) (hb0 := hb0) (hb1 := hb1) (cell := cell)
  refine ⟨0, r₀, r₁, rfl, Function.bijective_id, Function.bijective_id, Function.bijective_id,
    policyEquiv.bijective, firstStep_eq turn ρ η hη, lastStep_eq turn ρ η hη,
    startRunRecord_rcv_zero turn ρ η hη, startRunRecord_rcv_one turn ρ η hη, ?_, ?_, ?_, ?_⟩
  · exact congrArg some hact
  · intro r hr
    rcases hr with rfl | rfl <;>
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ => rfl, fun _ _ => rfl⟩
  · refine ⟨(X).gen.model.q₀, rfl, ?_⟩
    change LifecycleTurnModel.initial b (stateEquiv.symm (stateEquiv (.holds, .notProbed))) = _
    simp only [Equiv.symm_apply_apply]
    exact congrArg (fun n : ℚ => (n : ℝ)) hprior
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (startBelief_one_isSome p)
    have hb : r₁.belief (policyEquiv.symm p) = some q.p := by
      change (bel (policyEquiv (policyEquiv.symm p)) 1).map (·.p) = some q.p
      rw [Equiv.apply_symm_apply, hq]
      rfl
    have hq' := hafter q hq
    change match facts.received with
      | .observed o => cell = observationEquiv (some o.value, o.cost) ∧
          ∃ posterior, r₁.belief (policyEquiv.symm p) = some posterior ∧
            posterior (stateEquiv (.holds, .probed)) + posterior (stateEquiv (.holds, .notProbed)) =
              facts.after.claimBelief facts.selectedAction.residual
      | .nothing cost => cell = observationEquiv (none, cost) ∧
          (selectedSliceAction facts.selectedAction = .returnToOperator →
            ∃ posterior, r₁.belief (policyEquiv.symm p) = some posterior ∧
              posterior (stateEquiv (.holds, .probed)) + posterior (stateEquiv (.holds, .notProbed)) =
                facts.after.claimBelief facts.selectedAction.residual)
    cases hr : facts.received with
    | observed o => exact ⟨by simpa only [hr, ClickReceived.payload] using hcell, q.p, hb, hq'⟩
    | nothing cost =>
      exact ⟨by simpa only [hr, ClickReceived.payload] using hcell, fun _ => ⟨q.p, hb, hq'⟩⟩

end StartRun

section Attempt

variable (counts : SliceCounts) (β : PolicyTemperature) (facts : LifecycleClickFacts)
variable (o : ResidualObservation)
variable (hb0 : 0 ≤ facts.before.claimBelief o.residual)
variable (hb1 : facts.before.claimBelief o.residual ≤ 1)

local notation "b₀" => LifecycleState.claimBelief (LifecycleClickFacts.before facts)
  (ResidualObservation.residual o)
local notation "cell₁" => observationEquiv (some (ResidualObservation.value o), ResidualObservation.cost o)
local notation "X" => trial counts β b₀ hb0 hb1
local notation "M" => ModelledClickFacts.mk facts (countClickModel counts β b₀ hb0 hb1)

/-- The retained claim belief is the marginal of the attempt's generic Bayes update. -/
def AttemptAfter : Prop :=
  ∀ q, bayesUpdate (X).gen.model ((X).gen.model.B (actionEquiv .attempt))
      ((X).gen.model.B_nonneg _) cell₁ (initialBeliefAsBelief (X).gen.model) = some q →
    q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
      facts.after.claimBelief o.residual

/-- A witnessed attempt, not merely a requested attempt, supplies the
instance. The retained after-belief premise is shared by the adapter rule
and the record, because both use the Bayes update from the handed D. -/
theorem start_attempt_instance_of_selected
    (hreceived : facts.received = .observed o)
    (hselected : facts.selectedAction = .attemptFill o.residual)
    (hadapter : ModelClaimBeliefTransition M → ModelAdapterConsistent M)
    (hafter : AttemptAfter counts β facts o hb0 hb1)
    (hothers : ∀ id, id ≠ o.residual → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (hE : ∃ π, 0 < (concentrations counts).e.weight π)
    (turn : StartTurn (concentrations counts) β b₀ hb0 hb1 cell₁)
    (hact : turn.output.action = actionEquiv .attempt) :
    ModelLifecycleTurnInstance (X) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv M
      (startClickRecord turn ρ η hη facts) 0 := by
  have htransition := count_modelTransition counts β facts o hreceived hselected hb0 hb1
    (by simpa only [hselected, selectedSliceAction, AttemptAfter] using hafter) hothers
  refine ⟨rfl, hadapter htransition, countClickModel_correspondence counts β b₀ hb0 hb1,
    ?_, startRunRecord_valid turn ρ η hη hE⟩
  rw [trial_eq_generalTrial]
  exact startClickRecord_represents turn ρ η hη facts
    (by simpa only [hselected, selectedSliceAction] using hact)
    (by rw [hreceived]; rfl) (by rw [hselected]; rfl) (by
      intro q hq
      rw [step_one_belief_eq_update] at hq
      have hu := hafter q (by
        rw [hact] at hq
        exact hq)
      simpa only [hselected, LifecycleAction.residual] using hu)

/-- There is a valid stopped record. As in the hard-stream predecessor, the
observed-attempt instance is conditional on the turn actually selecting the
attempt; no assumption on the habits forces that action. -/
theorem exists_start_attempt_instance
    (hreceived : facts.received = .observed o)
    (hselected : facts.selectedAction = .attemptFill o.residual)
    (hadapter : ModelClaimBeliefTransition M → ModelAdapterConsistent M)
    (hafter : AttemptAfter counts β facts o hb0 hb1)
    (hothers : ∀ id, id ≠ o.residual → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (hE : ∃ π, 0 < (concentrations counts).e.weight π) :
    ∃ turn : StartTurn (concentrations counts) β b₀ hb0 hb1 cell₁,
      (startRunRecord turn ρ η hη).Valid 0 ∧
      (turn.output.action = actionEquiv .attempt →
        ModelLifecycleTurnInstance (X) (fun t p => stateEquiv (t, p))
          (fun v k => observationEquiv (v, k)) actionEquiv M
          (startClickRecord turn ρ η hη facts) 0) := by
  obtain ⟨turn, hv⟩ := exists_valid_startRunRecord (β := β) (hb0 := hb0) (hb1 := hb1)
    (cell := cell₁) ρ η hη hE
  exact ⟨turn, hv, start_attempt_instance_of_selected counts β facts o hb0 hb1
    hreceived hselected hadapter hafter hothers ρ η hη hE turn⟩

end Attempt

section Plants

private abbrev SliceClickRecord := LifecycleClickRecord (Fin StateN) (Fin ActionN) (Fin ObservationN)
  PolicyN StateN ObservationN ActionN 1

/-- Change just one receipt without changing its step or any of the click facts. -/
def replaceClickReceipt (click : SliceClickRecord) (t : Fin 2)
    (receipt : Rcv StateN ObservationN) : SliceClickRecord :=
  { click with trialRecord := { click.trialRecord with
      rcv := fun i => if i = t then some receipt else click.trialRecord.rcv i } }

variable (x : Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1) (click : SliceClickRecord)

/-- Putting the old pseudo-observation in the receipt at step 0 violates
representation even if all other fields are left unchanged. -/
theorem pseudo_observation_at_start_refused :
    ¬ ModelRecordRepresentsTrial x (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (replaceClickReceipt click 0 (.said (observationEquiv (none, .low)))) := by
  rintro ⟨t, r₀, r₁, ht, _, _, _, _, _, _, hrcv, _⟩
  change t.val + 1 = click.step.val at ht
  have hs : click.step.val < 2 := click.step.isLt
  have ht₀val : t.val = 0 := by omega
  have ht₀ : t = 0 := Fin.ext ht₀val
  subst t
  simp [replaceClickReceipt] at hrcv

/-- The second step needs a real cell even when its content says the operator
has not answered. Generic nothing in that slot violates representation. -/
theorem nothing_at_observation_refused :
    ¬ ModelRecordRepresentsTrial x (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (replaceClickReceipt click click.step .nothing) := by
  rintro ⟨t, r₀, r₁, _, _, _, _, _, _, _, _, hrcv, _⟩
  simp [replaceClickReceipt] at hrcv

end Plants

end DarkTower.WarMachine.LifecycleCountSliceClick
