import DarkTower.WarMachine.LifecycleClickLevel
import DarkTower.AIF.TaskModelContract

/-!
# Enacted-action transition learning for the receipt-aware click

Only B changes: A/C/D/E and the stock point record are those of the existing click.
A sidecar binds the enacted action and B before/after to that run; it does not certify
carry to the next click (G2). Upper B learning and upper carry are separate.
-/

namespace DarkTower.WarMachine.LifecycleClickTransitions

open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleClickLevel LifecycleCountSlice LifecycleCountSliceGeneral LifecycleCountSliceStart
open LifecycleClickModel LifecycleUpper LifecycleTurn
open LifecycleCountSliceInstance (PolicyN policyEquiv)

/-- The one-step statistic in record order `u s' s`. `none` is stop 0: no
transition. For `some a`, the unique compatible policy uses `a`, so use its
product of smoothed marginals, not the product of policy-averaged marginals. -/
noncomputable def oneStepPairMass {S O U Ω : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [DecidableEq U] [Fintype Ω] (x : Trial S O U 1) (K : S → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (enacted : Option U) (u : U) (s' s : S) : ℝ :=
  match enacted with
  | none => 0
  | some a => if u = a then
      x.softSmoothedMassUpTo K ξ 1 (fun _ => a) 1 s' *
        x.softSmoothedMassUpTo K ξ 1 (fun _ => a) 0 s
    else 0

@[simp] theorem oneStepPairMass_none {S O U Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [DecidableEq U] [Fintype Ω] (x : Trial S O U 1) (K : S → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (u : U) (s' s : S) : oneStepPairMass x K ξ none u s' s = 0 := rfl

/-- When no action was enacted because the run stopped at 0, the B update
is forgetting alone. The receipt-aware `ClickRun` itself always stops at 1. -/
theorem oneStep_forget_only_at_stop_zero {S O U Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [DecidableEq U] [Fintype Ω]
    (x : Trial S O U 1) (K : S → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (ω η before : ℝ) (u : U) (s' s : S) :
    ω * before + η * oneStepPairMass x K ξ none u s' s = ω * before := by simp

section Click

variable {c : SliceTables} {β : PolicyTemperature} {h : HandedDown (Fin StateN)}
  (r : ClickRun c β h)

local notation "X" => c.trialOf β Nat.one_pos (some h)
local notation "ξ" => PointReceipts.vector (startReceipts r.cell)

/-- The click always stops at 1. Its selected action is tied to enactment below. -/
noncomputable def mass : Fin ActionN → Fin StateN → Fin StateN → ℝ :=
  oneStepPairMass X (X).gen.model.A ξ (some r.output.action)

theorem mass_off_action (u : Fin ActionN) (hu : u ≠ r.output.action) (s' s : Fin StateN) :
    mass r u s' s = 0 := if_neg hu

/-- The actual enacted slice is not zero: each of its two smoothed marginals
is normalized under the click's positive likelihood kernel. -/
theorem mass_enacted_sum : ∑ s', ∑ s, mass r r.output.action s' s = 1 := by
  let p : Policy (Fin ActionN) 1 := fun _ => r.output.action
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((X).softBeliefUnder_isSome_of_pos (X).gen.model.A (X).gen.model.A_nonneg ξ (c.trial_A_pos β Nat.one_pos) p 1)
  have h₀ := (X).sum_softSmoothedMassUpTo_of_some (X).gen.model.A (X).gen.model.A_nonneg ξ
    1 p 0 (by decide) hb
  have h₁ := (X).sum_softSmoothedMassUpTo_of_some (X).gen.model.A (X).gen.model.A_nonneg ξ
    1 p 1 le_rfl hb
  change ∑ s', ∑ s, (if r.output.action = r.output.action then
      (X).softSmoothedMassUpTo (X).gen.model.A ξ 1 p 1 s' *
        (X).softSmoothedMassUpTo (X).gen.model.A ξ 1 p 0 s else 0) = 1
  simp only [if_true, ← Finset.mul_sum, h₀, mul_one, h₁]

noncomputable def afterE (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) : SliceTables :=
  { r.after ρ η hη with
    b := fun u s s' => ρ.b.val * c.b u s s' + η * mass r u s' s
    b_pos := fun u s s' => by
      apply add_pos_of_pos_of_nonneg (mul_pos ρ.b.pos (c.b_pos u s s'))
      apply mul_nonneg hη
      unfold mass oneStepPairMass
      dsimp only
      split_ifs
      · exact mul_nonneg ((X).softSmoothedMassUpTo_nonneg _ (X).gen.model.A_nonneg _ _ _ _ _)
          ((X).softSmoothedMassUpTo_nonneg _ (X).gen.model.A_nonneg _ _ _ _ _)
      · exact le_rfl }

/-- Concentration order is `u s s'`; the stored statistic is `u s' s`. -/
theorem afterE_b (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (u s s') :
    (afterE r ρ η hη).b u s s' = ρ.b.val * c.b u s s' + η * mass r u s' s := rfl

theorem afterE_b_off_action (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (u : Fin ActionN) (hu : u ≠ r.output.action) (s s' : Fin StateN) :
    (afterE r ρ η hη).b u s s' = ρ.b.val * c.b u s s' := by
  rw [afterE_b, mass_off_action r u hu, mul_zero, add_zero]

theorem afterE_other_counts (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    let a := afterE r ρ η hη
    let b := r.after ρ η hη
    a.a = b.a ∧ a.c = b.c ∧ a.d = b.d ∧ a.e = b.e := ⟨rfl, rfl, rfl, rfl⟩

noncomputable def clickLevelE (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    Level (Fin StateN) :=
  { clickLevel β ρ η hη with next := fun r => afterE r ρ η hη }

noncomputable def clickRecordedE (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    LevelRecorded (clickLevelE β ρ η hη) ClickRecLevel where
  Ok := fun {c} {_} _ => ∃ π, 0 < c.e.weight π
  Records := fun r R => R = r.record ρ η hη
  exists_records := fun r _ => ⟨r.record ρ η hη, rfl⟩
  valid := fun r R hr hOk => hr ▸ r.record_valid ρ η hη hOk
  handed := fun _ _ hr => by rcases hr with rfl; rfl
  passed := fun _ _ hr => by rcases hr with rfl; rfl
  prior_counts := fun _ _ hr _ => by rcases hr with rfl; rfl
  carries := fun {_ _ c' _} r _ _ _ hc hr hr' => by
    rcases hr with rfl
    rcases hr' with rfl
    subst c'
    exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

noncomputable def clickKeptE (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    (clickRecordedE β ρ η hη).Kept where
  Good := fun c => ∃ π, 0 < c.e.weight π
  ok_of_good := fun _ hE => hE
  good_next := fun r ⟨π, hπ⟩ => ⟨π, r.after_habit_pos ρ η hη π hπ⟩

abbrev ClickRecord := LifecycleClickRecord (Fin StateN) (Fin ActionN) (Fin ObservationN)
  PolicyN StateN ObservationN ActionN 1

/-- A correspondence proof plus the identity of the actual stock click record
and its indices binds the run's action to the enacted lifecycle action. -/
theorem output_action_eq_enacted (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (R : ClickRecord) (hrecord : R.trialRecord = r.record ρ η hη)
    (hstep : R.step = 1) (hindex : R.actionIndex = id)
    (hb : BoundaryValid R.facts)
    (hrep : ModelRecordRepresentsTrial X (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv R) :
    r.output.action = actionEquiv (selectedSliceAction R.facts.enactedAction) := by
  obtain ⟨t₀, r₀, r₁, ht, _, _, _, _, h₀, _, _, _, ha, _⟩ := hrep
  have hz : t₀ = 0 := by
    rw [hstep] at ht
    apply Fin.ext
    change t₀.val + 1 = 1 at ht
    simpa using ht
  rw [hz, hrecord] at h₀
  have hrun : ((r.record ρ η hη).step 0).bind StepRecord.action = some r.output.action := rfl
  rw [h₀] at hrun
  change r₀.action = some r.output.action at hrun
  rw [hindex, hb.2.2.1] at ha
  exact Option.some.inj (hrun.symm.trans ha)

/-- The explicit enactment field accompanies, rather than changes, the stock
`LearnedTransitions` table. -/
structure TransitionSidecar where
  enacted : Fin ActionN
  table : LearnedTransitions StateN ActionN

/-- Numeric validity plus ties to the independently bound action, the actual
run statistic, both raw tables and the run's settings. -/
def TransitionSidecar.ValidFor (R : TransitionSidecar) (facts : LifecycleClickFacts)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) : Prop :=
  R.table.Valid ∧
    R.enacted = actionEquiv (selectedSliceAction facts.enactedAction) ∧
    R.table.pairMass = mass r ∧
    R.table.before = (fun u s' s => c.b u s s') ∧
    R.table.after = (fun u s' s => (afterE r ρ η hη).b u s s') ∧
    R.table.omega = ρ.b.val ∧ R.table.eta = η ∧ R.enacted = r.output.action

noncomputable def sidecar (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) : TransitionSidecar where
  enacted := r.output.action
  table := {
    before := fun u s' s => c.b u s s'
    after := fun u s' s => (afterE r ρ η hη).b u s s'
    omega := ρ.b.val
    eta := η
    pairMass := mass r }

theorem sidecar_valid (facts : LifecycleClickFacts) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (henacted : r.output.action = actionEquiv (selectedSliceAction facts.enactedAction)) :
    (sidecar r ρ η hη).ValidFor r facts ρ η hη :=
  ⟨⟨ρ.b.pos, ρ.b.le_one, hη, fun u s' s => c.b_pos u s s', fun _ _ _ => rfl⟩,
    henacted, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Certify the sidecar for any represented click with the actual stock record
and the same action indexing. -/
theorem sidecar_valid_of_record (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (R : ClickRecord) (hrecord : R.trialRecord = r.record ρ η hη)
    (hstep : R.step = 1) (hindex : R.actionIndex = id)
    (hb : BoundaryValid R.facts)
    (hrep : ModelRecordRepresentsTrial X (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv R) :
    (sidecar r ρ η hη).ValidFor r R.facts ρ η hη :=
  sidecar_valid r R.facts ρ η hη (output_action_eq_enacted r ρ η hη R hrecord hstep hindex hb hrep)

/-- The certificate for a represented start click uses the actual enacted
lifecycle action, not an asserted alternative action or pair mass. -/
theorem start_sidecar_valid {b : ℚ} {hb0 : 0 ≤ b} {hb1 : b ≤ 1} {cell : Fin ObservationN}
    (turn : LifecycleCountSliceClick.StartTurn c β b hb0 hb1 cell)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (facts : LifecycleClickFacts)
    (hb : BoundaryValid facts)
    (hrep : ModelRecordRepresentsTrial (c.trialOf β Nat.one_pos (some (handedPrior b hb0 hb1)))
      (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv
      (LifecycleCountSliceClick.startClickRecord turn ρ η hη facts)) :
    (sidecar (ofStartTurn turn) ρ η hη).ValidFor (ofStartTurn turn) facts ρ η hη := by
  exact sidecar_valid_of_record (ofStartTurn turn) ρ η hη
    (LifecycleCountSliceClick.startClickRecord turn ρ η hη facts)
    (record_ofStartTurn turn ρ η hη).symm rfl rfl hb hrep

section Plants

private noncomputable def plantRates : ForgetRates :=
  { ForgetRates.one with b := ⟨3 / 4, by norm_num, by norm_num⟩ }

private theorem plantEta_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num

private noncomputable def basePlant : TransitionSidecar := sidecar r plantRates (1 / 2) plantEta_nonneg

private noncomputable def otherAction (u : Fin ActionN) : Fin ActionN :=
  if u = actionEquiv .attempt then actionEquiv .returnToOperator else actionEquiv .attempt

private theorem otherAction_ne (u : Fin ActionN) : otherAction u ≠ u := by
  unfold otherAction
  split_ifs with h
  · rw [h]
    exact fun heq => LifecycleTurnModel.SliceAction.noConfusion (actionEquiv.injective heq)
  · exact Ne.symm h

/-- A producer can change the statistic and repair the equation. -/
private noncomputable def reform (B : LearnedTransitions StateN ActionN)
    (f : Fin ActionN → Fin StateN → Fin StateN → ℝ) : LearnedTransitions StateN ActionN :=
  { B with pairMass := f, after := fun u s' s => B.omega * B.before u s' s + B.eta * f u s' s }

private theorem reform_valid (B : LearnedTransitions StateN ActionN)
    (f : Fin ActionN → Fin StateN → Fin StateN → ℝ) (h : B.Valid) : (reform B f).Valid :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ _ => rfl⟩

private theorem basePlant_valid : (basePlant r).table.Valid :=
  ⟨plantRates.b.pos, plantRates.b.le_one, plantEta_nonneg, fun u s' s => c.b_pos u s s',
    fun _ _ _ => rfl⟩

noncomputable def plantUnenactedCredit : TransitionSidecar :=
  { basePlant r with table := reform (basePlant r).table (fun u s' s =>
      if (u, s', s) = (otherAction r.output.action, 0, 0) then 1 else mass r u s' s) }

/-- (i) A positive off-action cell survives numeric validity, but not the
actual run-statistic tie. -/
theorem plant_unenacted_credit (facts : LifecycleClickFacts) :
    (plantUnenactedCredit r).table.Valid ∧
    ¬ (plantUnenactedCredit r).ValidFor r facts plantRates (1 / 2) plantEta_nonneg := by
  refine ⟨reform_valid _ _ (basePlant_valid r), ?_⟩
  intro hv
  have hm := congrFun (congrFun (congrFun hv.2.2.1 (otherAction r.output.action)) 0) 0
  change (if (otherAction r.output.action, (0 : Fin StateN), (0 : Fin StateN)) =
      (otherAction r.output.action, 0, 0) then 1 else _) = _ at hm
  rw [if_pos rfl, mass_off_action r _ (otherAction_ne _) 0 0] at hm
  norm_num at hm

noncomputable def plantWrongAction : TransitionSidecar :=
  let wrong := otherAction r.output.action
  { enacted := wrong
    table := reform (basePlant r).table (fun u s' s =>
      if u = wrong then mass r r.output.action s' s else 0) }

/-- (ii) Moving the entire slice to the other action survives arithmetic and
a support test against the forged field, but fails the enacted-field tie. -/
theorem plant_wrong_action (facts : LifecycleClickFacts)
    (henacted : r.output.action = actionEquiv (selectedSliceAction facts.enactedAction)) :
    (plantWrongAction r).table.Valid ∧
    (∀ u s' s, u ≠ (plantWrongAction r).enacted → (plantWrongAction r).table.pairMass u s' s = 0) ∧
    ¬ (plantWrongAction r).ValidFor r facts plantRates (1 / 2) plantEta_nonneg := by
  refine ⟨reform_valid _ _ (basePlant_valid r), fun u s' s hu => if_neg hu, ?_⟩
  intro hv
  exact otherAction_ne _ (hv.2.1.trans henacted.symm)

/-- The swapped slice contains all the original enacted mass, not a vacuous
copy of a zero slice. The run itself has zero mass at this index. -/
theorem plant_wrong_action_moves_mass :
    (∑ s', ∑ s, (plantWrongAction r).table.pairMass (plantWrongAction r).enacted s' s) = 1 ∧
    (∑ s', ∑ s, mass r (plantWrongAction r).enacted s' s) = 0 := by
  constructor
  · change (∑ s', ∑ s, (if otherAction r.output.action = otherAction r.output.action then
      mass r r.output.action s' s else 0)) = 1
    simp only [if_true, mass_enacted_sum]
  · change (∑ s', ∑ s, mass r (otherAction r.output.action) s' s) = 0
    simp [mass_off_action r _ (otherAction_ne _)]

noncomputable def plantAfterCount : TransitionSidecar :=
  let B := (basePlant r).table
  { basePlant r with table := { B with after := fun u s' s =>
      if (u, s', s) = (r.output.action, 0, 0) then B.after u s' s + 1 else B.after u s' s } }

/-- (iii) Perturb one after cell with η = 1/2 and ω_B = 3/4. The actual
before, pair mass and rates have not changed, so the after tie refuses it. -/
theorem plant_after_count (facts : LifecycleClickFacts) :
    ¬ (plantAfterCount r).ValidFor r facts plantRates (1 / 2) plantEta_nonneg := by
  intro hv
  have ha := congrFun (congrFun (congrFun hv.2.2.2.2.1 r.output.action) 0) 0
  change (if (r.output.action, (0 : Fin StateN), (0 : Fin StateN)) = (r.output.action, 0, 0)
    then (afterE r plantRates (1 / 2) plantEta_nonneg).b r.output.action 0 0 + 1 else _) = _ at ha
  rw [if_pos rfl] at ha
  linarith

end Plants

end Click

section Stack

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperState ι) := ⟨(Classical.choice ‹Nonempty ι›, fun _ => .holds)⟩
local instance : Nonempty (UpperObservation ι) := ⟨(Classical.choice ‹Nonempty ι›, .holds, false)⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

/-- U8 for the receipt-aware click level. This records a supplied stacked run;
it does not construct one or choose the upper counts `d` and `e`. -/
theorem u8_record_of_click_runE (counts : UpperCounts) (F : UpperField ι M Bn)
    (d : Fin (UpperStateN ι) → ℝ) (d_pos : ∀ s, 0 < d s)
    (e : Habit (Policy (Fin (UpperActionN ι)) 1)) (hE : ∃ π, 0 < e.weight π)
    (β : PolicyTemperature) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
    (f : (Fin (UpperStateN ι) → ℝ) → ℝ) (χ : ℝ) (h : HandedDown (Fin (UpperStateN ι)))
    (β₁ : PolicyTemperature) (ρ₁ : ForgetRates) (η₁ : ℝ) (hη₁ : 0 ≤ η₁)
    (c₁ : SliceTables) (h₁ : ∃ π, 0 < c₁.e.weight π)
    (R : StoppedDeepRunOver (clickLevelE β₁ ρ₁ η₁ hη₁)
      ((upperLink ι counts).join (S₂ := Fin (UpperStateN ι)))
      ((upperTables counts F d d_pos e).trialOf β Nat.one_pos (some h)) c₁ (fun p => f p ≤ χ)) :
    ∃ S, (upperTables counts F d d_pos e).StackRecords (clickRecordedE β₁ ρ₁ η₁ hη₁)
      (upperPol ι) (upperLink ι counts) β Nat.one_pos η hη ρ f χ h R S ∧ S.Valid 0 := by
  let G := clickKeptE β₁ ρ₁ η₁ hη₁
  exact u8_record_of_run counts F d d_pos e hE β η hη ρ f χ h _ R fun t ht =>
    G.ok_of_good _ (StoppedDeepRunOver.lowerState_good (upperLink ι counts) G R h₁ t
      (Nat.le_succ_of_le ht))

end Stack

#print axioms sidecar_valid
#print axioms output_action_eq_enacted
#print axioms sidecar_valid_of_record
#print axioms start_sidecar_valid
#print axioms u8_record_of_click_runE

end DarkTower.WarMachine.LifecycleClickTransitions
