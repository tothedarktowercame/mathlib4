import DarkTower.WarMachine.LifecycleCountSliceStart
import DarkTower.WarMachine.LifecycleClickModel
import DarkTower.WarMachine.LifecycleProperties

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

section TablesModel

open ExactBeliefTrajectory
open scoped BigOperators

variable (c : SliceTables) (β : PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)

local notation "X" => generalTrial c β b hb0 hb1

private noncomputable def clickModelOfTrial
    (x : Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1) : ClickModel where
  A := fun s o => x.gen.model.A (stateEquiv s) (observationEquiv o)
  A_nonneg := fun _ _ => x.gen.model.A_nonneg _ _
  A_rowsum := by
    intro s
    rw [observationEquiv.sum_comp]
    exact x.gen.model.A_colsum _
  B := fun u s s' => x.gen.model.B (actionEquiv u) (stateEquiv s) (stateEquiv s')
  B_nonneg := fun _ _ _ => x.gen.model.B_nonneg _ _ _
  B_rowsum := by
    intro u s
    rw [stateEquiv.sum_comp]
    exact x.gen.model.B_rowsum _ _

/-- Read the adapter's named A and B from the same normalised tables as the trial. -/
noncomputable def tablesClickModel : ClickModel := clickModelOfTrial (X)

theorem tablesClickModel_correspondence :
    ModelCorrespondence (X) (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k))
      actionEquiv (tablesClickModel c β b hb0 hb1) := by
  constructor <;> intros <;> rfl

theorem tablesClickModel_seed (counts : SliceCounts) :
    tablesClickModel (concentrations counts) β b hb0 hb1 = countClickModel counts β b hb0 hb1 := by
  unfold tablesClickModel; rw [← trial_eq_generalTrial]; rfl

/-- Bayes in the encoded trial, at the action taken and the real payload cell. -/
noncomputable def tablesBayes (action : SliceAction) (payload : SliceObservation) :
    Option (Belief (Fin StateN)) :=
  bayesUpdate (X).gen.model ((X).gen.model.B (actionEquiv action)) ((X).gen.model.B_nonneg _)
    (observationEquiv payload) (handedPrior b hb0 hb1).first

theorem tablesBayes_isSome (action : SliceAction) (payload : SliceObservation) :
    (tablesBayes c β b hb0 hb1 action payload).isSome :=
  (X).bayesUpdate_isSome_of_pos
    (Concentrations.trial_A_pos c (hd := some (handedPrior b hb0 hb1)) β Nat.one_pos)
    _ _ ((X).gen.model.B_rowsum _) _ _

private theorem tablesBayes_pullback (action : SliceAction) (payload : SliceObservation) :
    let m := tablesClickModel c β b hb0 hb1
    let fm := m.forwardModel b hb0 hb1
    (bayesUpdate fm (m.B action) (m.B_nonneg _) payload (initialBeliefAsBelief fm)).map (·.p) =
      (tablesBayes c β b hb0 hb1 action payload).map (fun q s => q.p (stateEquiv s)) := by
  dsimp only
  unfold tablesBayes
  rw [show (fun (q : Belief (Fin StateN)) s => q.p (stateEquiv s)) =
    (fun (q : Fin StateN → ℝ) s => q (stateEquiv s)) ∘ (fun (q : Belief (Fin StateN)) => q.p) by rfl, ← Option.map_map]
  simp only [bayesUpdate_p, exactBeliefUpdate_def]
  have hp := exactUpdate_pullback stateEquiv observationEquiv (X).gen.model.A
    ((X).gen.model.B (actionEquiv action)) payload (handedPrior b hb0 hb1).first.p
  have hprior (s : SliceState) : (handedPrior b hb0 hb1).first.p (stateEquiv s) = prior b s := by
    simp [handedPrior, prior]
  simp_rw [hprior] at hp
  exact hp

end TablesModel

section TablesTransition

variable (c : SliceTables) (β : PolicyTemperature) (facts : LifecycleClickFacts)
local notation "rid" => LifecycleAction.residual (LifecycleClickFacts.selectedAction facts)
local notation "b₀" => LifecycleState.claimBelief (LifecycleClickFacts.before facts) rid
local notation "payload" => ClickReceived.payload (LifecycleClickFacts.received facts)
local notation "action" => selectedSliceAction (LifecycleClickFacts.selectedAction facts)
local notation "cell₁" => observationEquiv payload

/-- The adapter's retained marginal is read from the same update for an attempt,
an external answer, or an unanswered return. -/
def TablesAfter (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1) : Prop :=
  ∀ q, tablesBayes c β b₀ hb0 hb1 action payload = some q →
    q.p (stateEquiv (.holds, .probed)) + q.p (stateEquiv (.holds, .notProbed)) =
      facts.after.claimBelief rid

theorem tables_modelTransition_iff (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1) :
    ModelClaimBeliefTransition ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ ↔ TablesAfter c β facts hb0 hb1 ∧
      (∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id) := by
  let m := tablesClickModel c β b₀ hb0 hb1
  let fm := m.forwardModel b₀ hb0 hb1
  let named := bayesUpdate fm (m.B action) (m.B_nonneg _) payload (initialBeliefAsBelief fm)
  let enc := tablesBayes c β b₀ hb0 hb1 action payload
  have hp : named.map (·.p) = enc.map (fun q s => q.p (stateEquiv s)) :=
    tablesBayes_pullback c β b₀ hb0 hb1 action payload
  constructor
  · rintro ⟨_, _, q', hq', hm, hh⟩
    refine ⟨fun q hq => ?_, hh⟩
    change named = some q' at hq'
    change enc = some q at hq
    rw [hq', hq] at hp
    have he := Option.some.inj hp
    change q'.p = (fun s => q.p (stateEquiv s)) at he
    rw [congrFun he (.holds, .probed), congrFun he (.holds, .notProbed)] at hm
    exact hm
  · rintro ⟨ha, hh⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (tablesBayes_isSome c β b₀ hb0 hb1 action payload)
    rw [show enc = some q from hq] at hp
    obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.mp hp
    change q'.p = (fun s => q.p (stateEquiv s)) at he
    refine ⟨hb0, hb1, q', hq', ?_, hh⟩
    rw [congrFun he (.holds, .probed), congrFun he (.holds, .notProbed)]
    exact ha q hq

theorem tables_modelTransition (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id) :
    ModelClaimBeliefTransition ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ :=
  (tables_modelTransition_iff c β facts hb0 hb1).mpr ⟨hafter, hothers⟩

/-- The old seed model transition is the specialization to `concentrations`. -/
theorem tables_modelTransition_seed (counts : SliceCounts) (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (hafter : TablesAfter (concentrations counts) β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id) :
    ModelClaimBeliefTransition ⟨facts, countClickModel counts β b₀ hb0 hb1⟩ := by
  simpa only [tablesClickModel_seed] using tables_modelTransition (concentrations counts) β facts hb0 hb1 hafter hothers

/-- The selected-output condition cannot be replaced by a claim about which
policy all positive tables will prefer. -/
theorem tables_instance_of_selected (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (hadapter : ModelClaimBeliefTransition ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ → ModelAdapterConsistent ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩)
    (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hE : ∃ π, 0 < c.e.weight π)
    (turn : StartTurn c β b₀ hb0 hb1 cell₁) (hact : turn.output.action = actionEquiv action) :
    ModelLifecycleTurnInstance (generalTrial c β b₀ hb0 hb1) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩
      (startClickRecord turn ρ η hη facts) 0 := by
  refine ⟨rfl, hadapter (tables_modelTransition c β facts hb0 hb1 hafter hothers),
    tablesClickModel_correspondence c β b₀ hb0 hb1, ?_, startRunRecord_valid turn ρ η hη hE⟩
  refine startClickRecord_represents turn ρ η hη facts hact rfl rfl ?_
  intro q hq
  rw [step_one_belief_eq_update, hact] at hq
  exact hafter q hq

/-- A valid ordinary stopped record exists, with full correspondence when the
witnessed soft turn selects the action written in the click. -/
def TablesClickFor (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1) (act : SliceAction) (obs : SliceObservation)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) : Prop :=
  ∃ turn : StartTurn c β b₀ hb0 hb1 (observationEquiv obs),
    (startRunRecord turn ρ η hη).Valid 0 ∧
    (turn.output.action = actionEquiv act →
      ModelLifecycleTurnInstance (generalTrial c β b₀ hb0 hb1) (fun t p => stateEquiv (t, p))
        (fun v k => observationEquiv (v, k)) actionEquiv ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ (startClickRecord turn ρ η hη facts) 0)

theorem exists_tables_instance (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (hadapter : ModelClaimBeliefTransition ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ → ModelAdapterConsistent ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩)
    (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hE : ∃ π, 0 < c.e.weight π) :
    TablesClickFor c β facts hb0 hb1 action payload ρ η hη := by
  obtain ⟨turn, hv⟩ := exists_valid_startRunRecord (β := β) (hb0 := hb0) (hb1 := hb1)
    (cell := cell₁) ρ η hη hE
  exact ⟨turn, hv, tables_instance_of_selected c β facts hb0 hb1 hadapter hafter hothers ρ η hη hE turn⟩

end TablesTransition

/-- Non-model premises of an operator return. In particular `pause` checks the
request and unchanged phase, residual list, and fuel, not unchanged beliefs. -/
structure ReturnChecks (facts : LifecycleClickFacts) (id : ResidualId)
    (request : OperatorReturnRequest) : Prop where
  fresh : ∃ live, facts.liveClick.selectedSource = some live ∧ facts.reading.FreshFor live
  live : LiveField.RunsAgainstLiveField facts.publication facts.liveClick
  beforeBounded : ClaimBeliefsBounded facts.before
  afterBounded : ClaimBeliefsBounded facts.after
  stepCost : StepCostValid facts
  boundary : BoundaryValid facts
  outcome : facts.outcome = .operatorReturn id request facts.after
  pause : OutcomeObligations facts
  ruled : RuledClauses facts

theorem ReturnChecks.adapter {facts : LifecycleClickFacts} {id : ResidualId}
    {request : OperatorReturnRequest} (h : ReturnChecks facts id request) (model : ClickModel)
    (ht : ModelClaimBeliefTransition ⟨facts, model⟩) : ModelAdapterConsistent ⟨facts, model⟩ := by
  refine ⟨h.fresh, h.live, h.beforeBounded, h.afterBounded, h.stepCost, h.boundary, ?_, h.ruled⟩
  simpa only [ModelOutcomeObligations, h.outcome] using And.intro h.pause
    (And.intro h.beforeBounded (And.intro h.afterBounded ht))

section NamedInstances

variable (c : SliceTables) (β : PolicyTemperature) (facts : LifecycleClickFacts)
local notation "rid" => LifecycleAction.residual (LifecycleClickFacts.selectedAction facts)
local notation "b₀" => LifecycleState.claimBelief (LifecycleClickFacts.before facts) rid

theorem exists_tables_attempt_instance (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (o : ResidualObservation) (hreceived : facts.received = .observed o)
    (hselected : facts.selectedAction = .attemptFill o.residual)
    (hadapter : ModelClaimBeliefTransition ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩ →
      ModelAdapterConsistent ⟨facts, tablesClickModel c β b₀ hb0 hb1⟩)
    (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hE : ∃ π, 0 < c.e.weight π) :
    TablesClickFor c β facts hb0 hb1 .attempt (some o.value, o.cost) ρ η hη := by
  simpa only [hselected, selectedSliceAction, hreceived, ClickReceived.payload] using
    exists_tables_instance c β facts hb0 hb1 hadapter hafter hothers ρ η hη hE

/-- The successful answered-return boundary itself certifies external judgment. -/
theorem answered_return_externalJudgment {facts : LifecycleClickFacts}
    {id : ResidualId} {request : OperatorReturnRequest} {o : ResidualObservation}
    (hselected : facts.selectedAction = .returnToOperator id request)
    (hreceived : facts.received = .observed o) (h : BoundaryValid facts) :
    o.evidence.isExternalJudgment = true := by
  have hb := h.2.2.2.2.2.2
  rw [hreceived] at hb
  obtain ⟨_, _, _, _, r, _, _, hr⟩ := hb
  simpa only [hselected] using hr

/-- For an answered return we expose the boundary's external-judgment proof
alongside the instance. The pause and boundary are exactly the L3a predicates. -/
theorem exists_tables_answered_return_instance (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (id : ResidualId) (request : OperatorReturnRequest) (o : ResidualObservation)
    (hreceived : facts.received = .observed o)
    (hselected : facts.selectedAction = .returnToOperator id request)
    (hreturn : ReturnChecks facts id request) (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hE : ∃ π, 0 < c.e.weight π) :
    o.evidence.isExternalJudgment = true ∧
      TablesClickFor c β facts hb0 hb1 .returnToOperator (some o.value, o.cost) ρ η hη := by
  refine ⟨answered_return_externalJudgment hselected hreceived hreturn.boundary, ?_⟩
  simpa only [hselected, selectedSliceAction, hreceived, ClickReceived.payload] using
    exists_tables_instance c β facts hb0 hb1 (hreturn.adapter _) hafter hothers ρ η hη hE

/-- An unanswered return still uses a real cell and retains its posterior. -/
theorem exists_tables_unanswered_return_instance (hb0 : 0 ≤ b₀) (hb1 : b₀ ≤ 1)
    (id : ResidualId) (request : OperatorReturnRequest) (cost : CostBucket)
    (hreceived : facts.received = .nothing cost)
    (hselected : facts.selectedAction = .returnToOperator id request)
    (hreturn : ReturnChecks facts id request) (hafter : TablesAfter c β facts hb0 hb1)
    (hothers : ∀ id, id ≠ rid → facts.after.claimBelief id = facts.before.claimBelief id)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hE : ∃ π, 0 < c.e.weight π) :
    TablesClickFor c β facts hb0 hb1 .returnToOperator (none, cost) ρ η hη := by
  simpa only [hselected, selectedSliceAction, hreceived, ClickReceived.payload] using
    exists_tables_instance c β facts hb0 hb1 (hreturn.adapter _) hafter hothers ρ η hη hE

end NamedInstances

namespace TablesExample

open ExactBeliefTrajectory
open scoped BigOperators

/-- Off-seed A from the step-0 plant; unit B counts for an explicit prediction;
only the return policy has positive habit in this demonstration. -/
noncomputable def numericTables (base : SliceTables) : SliceTables :=
  { plantTables base with
    b := fun _ _ _ => 1
    b_pos := fun _ _ _ => zero_lt_one
    e := ⟨fun π => if π 0 = actionEquiv .returnToOperator then 1 else 0,
      by intro π; split_ifs <;> norm_num⟩ }

local notation "sH" => stateEquiv (ClaimTruth.holds, Probe.notProbed)
local notation "sF" => stateEquiv (ClaimTruth.fails, Probe.notProbed)
local notation "sP" => stateEquiv (ClaimTruth.holds, Probe.probed)
local notation "half₀" => (show (0 : ℚ) ≤ 1/2 by norm_num)
local notation "half₁" => (show (1/2 : ℚ) ≤ 1 by norm_num)

private theorem likelihood_low (base : SliceTables) (s : Fin StateN) (value : Option ObservationValue) :
    (numericTables base).model.A s (observationEquiv (value, .low)) =
      if s = sH then (if value = none then (2/13 : ℝ) else 1/13) else 1/12 := by
  rw [Concentrations.model_A]
  have hV : Fintype.card ObservationValue = 2 := by decide
  have hC : Fintype.card CostBucket = 4 := by decide
  have ho : observationEquiv (value, CostBucket.low) = observationEquiv (none, CostBucket.low) ↔
      value = none := by simp
  by_cases h : s = sH
  · subst s
    by_cases hv : value = none <;>
      norm_num [numericTables, plantTables, Finset.sum_add_distrib, hV, hC, ho, hv]
  · norm_num [numericTables, plantTables, Finset.sum_add_distrib, hV, hC, h]

private theorem numeric_prediction (base : SliceTables) :
    predictedState ((numericTables base).model.B (actionEquiv .returnToOperator))
      (handedPrior (1/2) half₀ half₁).first.p = fun _ => (1/4 : ℝ) := by
  have hN : Fintype.card (Fin StateN) = 4 := by decide
  have hB (s s' : Fin StateN) : (numericTables base).model.B (actionEquiv .returnToOperator) s s' = 1/4 := by
    rw [Concentrations.model_B]
    change 1 / (∑ _ : Fin StateN, (1 : ℝ)) = 1/4
    rw [Finset.sum_const, Finset.card_univ, hN]
    norm_num
  funext s
  simp_rw [predictedState, hB]
  rw [← Finset.mul_sum, (handedPrior (1/2) half₀ half₁).first.sum_one, mul_one]

/-- With D = 1/2 and uniform prediction, the low-cost no-answer cell gives
37/63; either low-cost answered cell gives 25/51. -/
theorem low_return_marginal (base : SliceTables) (β : PolicyTemperature)
    (value : Option ObservationValue) (q : Belief (Fin StateN))
    (hq : tablesBayes (numericTables base) β (1/2) half₀ half₁ .returnToOperator (value, .low) = some q) :
    q.p sP + q.p sH = if value = none then (37/63 : ℝ) else 25/51 := by
  have ht : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  have hp : (Finset.univ : Finset Probe) = {.probed, .notProbed} := by decide
  let B := (numericTables base).model.B (actionEquiv .returnToOperator)
  let D := (handedPrior (1/2) half₀ half₁).first.p
  have hZ : observationProbability (numericTables base).model.A B (observationEquiv (value, .low)) D =
      if value = none then (63/624 : ℝ) else 51/624 := by
    unfold observationProbability
    rw [show predictedState B D = fun _ => (1/4 : ℝ) from numeric_prediction base,
      ← stateEquiv.sum_comp]
    simp only [likelihood_low, Fintype.sum_prod_type, ht, hp]
    have htf : ClaimTruth.holds ∉ ({.fails} : Finset ClaimTruth) := by decide
    have hpf : Probe.probed ∉ ({.notProbed} : Finset Probe) := by decide
    simp only [Finset.sum_insert htf, Finset.sum_insert hpf, Finset.sum_singleton]
    have hnp : Probe.probed ≠ Probe.notProbed := by decide
    have hnf : ClaimTruth.fails ≠ ClaimTruth.holds := by decide
    by_cases h : value = none <;> norm_num [h, hnp, hnf]
  have hex := bayesUpdate_eq_some _ _ _ _ _ _ hq
  rw [exactBeliefUpdate_def] at hex
  change exactUpdate (numericTables base).model.A B (observationEquiv (value, .low)) D = some q.p at hex
  rw [exactUpdate, hZ, show predictedState B D = fun _ => (1/4 : ℝ) from numeric_prediction base] at hex
  have hN : sP ≠ sH := fun h => by cases stateEquiv.injective h
  by_cases hv : value = none <;>
    simp only [hv, if_true, if_false] at hex ⊢ <;> norm_num at hex ⊢
  · rw [← congrFun hex sP, ← congrFun hex sH]
    norm_num [likelihood_low, hv, hN]
  · rw [← congrFun hex sP, ← congrFun hex sH]
    norm_num [likelihood_low, hv, hN]

/-- No seed adapter can represent these tables, even for an attempt. The
seed ties the two not-probed likelihoods; the actual model separates them. -/
theorem seed_adapter_refused (base : SliceTables) (counts : SliceCounts)
    (β : PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ¬ ModelCorrespondence (generalTrial (numericTables base) β b hb0 hb1)
      (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv
      (countClickModel counts β b hb0 hb1) := by
  intro h
  have hf := h.1 .fails .notProbed none .low
  have hh := h.1 .holds .notProbed none .low
  change (trial counts β b hb0 hb1).gen.model.A sF (observationEquiv (none, .low)) =
    (numericTables base).model.A sF (observationEquiv (none, .low)) at hf
  change (trial counts β b hb0 hb1).gen.model.A sH (observationEquiv (none, .low)) =
    (numericTables base).model.A sH (observationEquiv (none, .low)) at hh
  have hg := LifecycleCountSliceInstance.trial_A_notProbed_shared counts β b hb0 hb1
    (observationEquiv (none, .low))
  rw [hf, hh] at hg
  have hn : sF ≠ sH := fun h => by cases stateEquiv.injective h
  norm_num [likelihood_low, hn] at hg

/-- An answered return whose after-belief was left at the handed 1/2 cannot
have the model outcome of an operator return (and hence no full instance). -/
theorem unchanged_answered_return_refused (base : SliceTables) (β : PolicyTemperature)
    (facts : LifecycleClickFacts) (id : ResidualId) (request : OperatorReturnRequest)
    (o : ResidualObservation) (hselected : facts.selectedAction = .returnToOperator id request)
    (hreceived : facts.received = .observed o) (hcost : o.cost = .low)
    (hout : facts.outcome = .operatorReturn id request facts.after)
    (hbefore : facts.before.claimBelief facts.selectedAction.residual = 1/2)
    (hunchanged : facts.after.claimBelief facts.selectedAction.residual =
      facts.before.claimBelief facts.selectedAction.residual)
    (hb0 : 0 ≤ facts.before.claimBelief facts.selectedAction.residual)
    (hb1 : facts.before.claimBelief facts.selectedAction.residual ≤ 1) :
    ¬ ModelAdapterConsistent ⟨facts, tablesClickModel (numericTables base) β
      (facts.before.claimBelief facts.selectedAction.residual) hb0 hb1⟩ := by
  intro h
  have hm := h.2.2.2.2.2.2.1
  change ModelOutcomeObligations _ at hm
  simp only [ModelOutcomeObligations, hout] at hm
  have ha := ((tables_modelTransition_iff (numericTables base) β facts hb0 hb1).mp hm.2.2.2).1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
    (tablesBayes_isSome (numericTables base) β (facts.before.claimBelief facts.selectedAction.residual)
      hb0 hb1 (selectedSliceAction facts.selectedAction) facts.received.payload)
  have hmarg := ha q hq
  have hx : tablesBayes (numericTables base) β (1/2) half₀ half₁ .returnToOperator (some o.value, .low) = some q := by
    have hh : facts.before.claimBelief id = 1/2 := by
      simpa only [hselected, LifecycleAction.residual] using hbefore
    simpa only [hselected, LifecycleAction.residual, hh, selectedSliceAction, hreceived,
      ClickReceived.payload, hcost] using hq
  rw [low_return_marginal base β _ _ hx, hunchanged, hbefore] at hmarg
  have hn : some o.value ≠ (none : Option ObservationValue) := by simp
  norm_num [hn] at hmarg

private theorem numeric_habit (base : SliceTables) : ∃ π, 0 < (numericTables base).e.weight π :=
  ⟨returnPolicy, by simp [numericTables, returnPolicy]⟩

private theorem return_selected (base : SliceTables) (β : PolicyTemperature) (cell : Fin ObservationN)
    (turn : StartTurn (numericTables base) β (1/2) half₀ half₁ cell) :
    turn.output.action = actionEquiv .returnToOperator := by
  let c := numericTables base
  let x := generalTrial c β (1/2) half₀ half₁
  let bel := startBelief c β (1/2) half₀ half₁ cell
  let F := startF c β (1/2) half₀ half₁ cell
  let γ := turn.output.temperature
  let a := actionEquiv .returnToOperator
  let P := x.posteriorFrom bel F γ 0
  have hne : attemptPolicy 0 ≠ a := by
    intro h
    cases actionEquiv.injective h
  have hpa : P attemptPolicy = 0 := by
    have h := (posteriorFrom_zero_eq_two_G_softmax c β (1/2) half₀ half₁ cell γ
      (numeric_habit base) attemptPolicy).1
    change P attemptPolicy = _ at h
    simpa [c, numericTables, hne, a] using h
  have hpr : P returnPolicy = 1 := by
    have h := (posteriorFrom_zero_eq_two_G_softmax c β (1/2) half₀ half₁ cell γ
      (numeric_habit base) returnPolicy).1
    change P returnPolicy = _ at h
    rw [h]
    simp only [c, numericTables, show attemptPolicy 0 ≠ actionEquiv .returnToOperator from hne,
      if_false, lt_self_iff_false, returnPolicy, if_true, zero_add, zero_lt_one]
    exact ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top
  have hp (p : Policy (Fin ActionN) 1) (h : p ≠ returnPolicy) : P p = 0 := by
    have hn : p 0 ≠ a := by
      intro he
      apply h
      funext i
      fin_cases i
      exact he
    have he := (posteriorFrom_zero_eq_two_G_softmax c β (1/2) half₀ half₁ cell γ
      (numeric_habit base) p).1
    change P p = _ at he
    simpa [c, numericTables, hn, a] using he
  have hmass (u : Fin ActionN) : x.actionMassFrom bel F γ 0 Nat.one_pos u = if a = u then 1 else 0 := by
    unfold Trial.actionMassFrom
    change (∑ p : Policy (Fin ActionN) 1, if p 0 = u then P p else 0) = _
    rw [Finset.sum_eq_single returnPolicy]
    · rw [hpr]
      rfl
    · intro p _ hn
      simp [hp p hn]
    · simp
  have hsel : x.SelectsFrom bel F γ 0 Nat.one_pos turn.output.action := turn.yields.2
  have hm := hsel a
  rw [hmass, hmass, if_pos rfl] at hm
  by_contra hn
  rw [if_neg (Ne.symm hn)] at hm
  exact (not_le_of_gt zero_lt_one) hm

open _root_.DarkTower.WarMachine.LifecycleProperties
  (goodReturnClick goodReturnClick_conforms goodReturnState goodReturnAction goodReturnRequest loopReading)
open LifecycleTurn.Examples (state operatorClick base operatorResidual)

/-- Prepared click used only to check the numeric theorem. It keeps the
existing return fixture's boundary but changes the retained belief to 37/63. -/
def numericUnansweredClick : LifecycleClickFacts :=
  let after := { goodReturnState with claimBelief := (state (37/63) 10).claimBelief }
  { goodReturnClick with after := after, outcome := .operatorReturn "r" goodReturnRequest after }

private theorem numericReturn_checks : ReturnChecks numericUnansweredClick "r" goodReturnRequest := by
  obtain ⟨_, hgood⟩ := goodReturnClick_conforms
  refine ⟨hgood.1, hgood.2.1, hgood.2.2.1, ?_, hgood.2.2.2.2.1,
    hgood.2.2.2.2.2.1, rfl, ?_, ?_⟩
  · intro id
    by_cases hid : id = "r" <;> norm_num [numericUnansweredClick, state, hid]
  · simp [OutcomeObligations, numericUnansweredClick, goodReturnClick, goodReturnAction,
      goodReturnRequest, goodReturnState, operatorClick, base, OperatorReturnValid, loopReading,
      state, operatorResidual]
  · simp [RuledClauses, numericUnansweredClick, goodReturnClick, goodReturnAction,
      goodReturnState, operatorClick, base, state, operatorResidual]

/-- The prepared click retains precisely the marginal of the real no-answer cell. -/
theorem numeric_unanswered_retains_bayes (base : SliceTables) (β : PolicyTemperature) :
    TablesAfter (numericTables base) β numericUnansweredClick half₀ half₁ := by
  intro q hq
  exact (low_return_marginal base β none q hq).trans (by
    norm_num [numericUnansweredClick, goodReturnClick, goodReturnAction, LifecycleAction.residual, state])

/-- A full unanswered-return instance on the off-seed example tables. Its
handed claim belief is 1/2 and its retained Bayes marginal is 37/63. The
ordinary record uses unit learning rates and no forgetting in this example. -/
theorem numeric_unanswered_instance (base : SliceTables) (β : PolicyTemperature) :
    let facts := numericUnansweredClick
    let c := numericTables base
    ∃ turn : StartTurn c β (1/2) half₀ half₁ (observationEquiv (none, .low)),
      turn.output.action = actionEquiv .returnToOperator ∧
      ModelLifecycleTurnInstance (generalTrial c β (1/2) half₀ half₁)
        (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv
        ⟨facts, tablesClickModel c β (1/2) half₀ half₁⟩
        (startClickRecord turn ForgetRates.one 1 zero_le_one facts) 0 ∧
      facts.after.claimBelief "r" = 37/63 ∧ facts.after.claimBelief "r" ≠ facts.before.claimBelief "r" := by
  dsimp only
  have hh (id : ResidualId) (hi : id ≠ numericUnansweredClick.selectedAction.residual) :
      numericUnansweredClick.after.claimBelief id = numericUnansweredClick.before.claimBelief id := by
    change id ≠ "r" at hi
    simp [numericUnansweredClick, goodReturnClick, goodReturnState, state, hi]
  obtain ⟨turn, _, hi⟩ := exists_tables_unanswered_return_instance (numericTables base) β
    numericUnansweredClick half₀ half₁ "r" goodReturnRequest .low rfl rfl numericReturn_checks
    (numeric_unanswered_retains_bayes base β) hh ForgetRates.one 1 zero_le_one (numeric_habit base)
  have hact := return_selected base β _ turn
  exact ⟨turn, hact, hi hact, rfl, by
    norm_num [numericUnansweredClick, goodReturnClick, goodReturnState, state]⟩

end TablesExample

end DarkTower.WarMachine.LifecycleCountSliceClick
