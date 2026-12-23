import DarkTower.WarMachine.LifecycleCountSliceClick
import DarkTower.WarMachine.LifecycleUpper

/-! # The receipt-aware click as a recorded lower level

The first turn receives nothing; the stop reads the actual observation cell.
A stacked run may hand down any belief on the slice states, not only a
`handedPrior` built from a rational scalar. At that scalar prior, this is
exactly the existing `StartTurn` and `startRunRecord`.
-/

namespace DarkTower.WarMachine.LifecycleClickLevel

open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleCountSlice LifecycleCountSliceGeneral LifecycleCountSliceStart LifecycleUpper
open LifecycleCountSliceInstance (PolicyN policyEquiv)

/-- One turn on the start receipt stream, from the prior handed to this click. -/
structure ClickRun (c : SliceTables) (β : PolicyTemperature) (h : HandedDown (Fin StateN)) where
  cell : Fin ObservationN
  output : TurnOutput (Fin ActionN)
  yields : let x := c.trialOf β Nat.one_pos (some h)
    x.SoftYields x.gen.model.A x.gen.model.A_nonneg (PointReceipts.vector (startReceipts cell))
      0 Nat.one_pos output

section Run

variable {c : SliceTables} {β : PolicyTemperature} {h : HandedDown (Fin StateN)}
  (r : ClickRun c β h)

local notation "X" => c.trialOf β Nat.one_pos (some h)
local notation "ξ" => PointReceipts.vector (startReceipts r.cell)

def ClickRun.out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => r.output

/-- Stop at the one-step horizon after reading the real cell. -/
noncomputable def ClickRun.stopped :
    (X).Stopped (X).gen.model.A (X).gen.model.A_nonneg ξ (fun _ => (1 : ℝ) ≤ 0) where
  stop := 1
  stop_le := le_rfl
  turn := fun _ _ => r.output
  stopTemperature := (X).betaPrior
  yields := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact r.yields
  settled := ((X).settledFrom_last_iff _ _ _).mpr rfl
  not_before := by intros; norm_num
  met := by intros; omega

theorem ClickRun.agrees : r.stopped.Agrees r.out := fun _ _ => rfl

theorem ClickRun.softLive (hE : ∃ π, 0 < c.e.weight π) :
    c.SoftLive β Nat.one_pos policyEquiv r.stopped := by
  intro t _
  obtain ⟨π, hπ⟩ := hE
  refine ⟨policyEquiv.symm π, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using hπ
  · rw [Equiv.apply_symm_apply]
    exact (X).softBeliefUnder_isSome_of_pos _ _ ξ (c.trial_A_pos β Nat.one_pos) π t

/-- The estimate of the first state, smoothed after receipt of the step-1 cell. -/
noncomputable def ClickRun.estimate : Fin StateN → ℝ := c.softRunEstimate β Nat.one_pos r.stopped 0

theorem ClickRun.estimate_nonneg (s : Fin StateN) : 0 ≤ r.estimate s :=
  (X).softStateEstimateUpTo_nonneg _ _ ξ _ _ _ s

variable (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

/-- Forget once and learn from the same point stream as the record. -/
noncomputable def ClickRun.after : SliceTables :=
  c.softRunAfter β Nat.one_pos r.stopped ξ (PointReceipts.vector_nonneg _) ρ η hη

noncomputable def ClickRun.record : TrialRecord PolicyN StateN ObservationN ActionN 1 :=
  c.pointRunRecord β Nat.one_pos policyEquiv (startReceipts r.cell) r.stopped r.out ρ η hη

theorem ClickRun.record_valid (hE : ∃ π, 0 < c.e.weight π) : (r.record ρ η hη).Valid 0 :=
  c.pointRunRecord_valid β Nat.one_pos policyEquiv (startReceipts r.cell) r.stopped r.out ρ η hη
    r.agrees (r.softLive hE)

theorem ClickRun.record_rcv_zero : (r.record ρ η hη).rcv 0 = some .nothing :=
  c.pointRunRecord_rcv_zero β Nat.one_pos policyEquiv (startReceipts r.cell) r.stopped r.out ρ η hη rfl

theorem ClickRun.record_rcv_one : (r.record ρ η hη).rcv 1 = some (.said r.cell) :=
  c.pointRunRecord_said β Nat.one_pos policyEquiv (startReceipts r.cell) r.stopped r.out ρ η hη
    1 le_rfl rfl

theorem ClickRun.after_habit_pos (π : Policy (Fin ActionN) 1) (hπ : 0 < c.e.weight π) :
    0 < (r.after ρ η hη).e.weight π := by
  change 0 < ρ.e.val * c.e.weight π + η * _
  exact add_pos_of_pos_of_nonneg (mul_pos ρ.e.pos hπ)
    (mul_nonneg hη (Trial.softPosteriorAt_nonneg _ _ _ _ _ _ _))

end Run

/-- The machine's scalar-prior start is a specialization of `ClickRun`. -/
def ofStartTurn {c : SliceTables} {β : PolicyTemperature} {b : ℚ} {hb0 : 0 ≤ b}
    {hb1 : b ≤ 1} {cell : Fin ObservationN}
    (turn : LifecycleCountSliceClick.StartTurn c β b hb0 hb1 cell) :
    ClickRun c β (handedPrior b hb0 hb1) :=
  ⟨cell, turn.output, turn.yields⟩

theorem record_ofStartTurn {c : SliceTables} {β : PolicyTemperature} {b : ℚ} {hb0 : 0 ≤ b}
    {hb1 : b ≤ 1} {cell : Fin ObservationN}
    (turn : LifecycleCountSliceClick.StartTurn c β b hb0 hb1 cell)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    (ofStartTurn turn).record ρ η hη = LifecycleCountSliceClick.startRunRecord turn ρ η hη := rfl

noncomputable def clickLevel (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    Level (Fin StateN) where
  State := SliceTables
  prior := fun c => initialBeliefAsBelief (c.trial β Nat.one_pos).gen.model
  Run := fun c h => ClickRun c β h
  estimate := fun r => r.estimate
  estimate_nonneg := fun r => r.estimate_nonneg
  steps := fun _ => 2
  totalSteps := fun _ => 2
  next := fun r => r.after ρ η hη

abbrev ClickRecLevel := RecLevel.ofTrial PolicyN StateN ObservationN ActionN 1

noncomputable def clickRecorded (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    LevelRecorded (clickLevel β ρ η hη) ClickRecLevel where
  Ok := fun {c} {_} _ => ∃ π, 0 < c.e.weight π
  Records := fun r R => R = r.record ρ η hη
  exists_records := fun r _ => ⟨r.record ρ η hη, rfl⟩
  valid := fun r R hr hOk => by
    rcases hr with rfl
    exact r.record_valid ρ η hη hOk
  handed := fun _ _ hr => by rcases hr with rfl; rfl
  passed := fun _ _ hr => by rcases hr with rfl; rfl
  prior_counts := fun _ _ hr _ => by rcases hr with rfl; rfl
  carries := fun {_ _ c' _} r _ _ _ hc hr hr' => by
    rcases hr with rfl
    rcases hr' with rfl
    subst c'
    exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

noncomputable def clickKept (β : PolicyTemperature) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    (clickRecorded β ρ η hη).Kept where
  Good := fun c => ∃ π, 0 < c.e.weight π
  ok_of_good := fun _ hE => hE
  good_next := fun r ⟨π, hπ⟩ => ⟨π, r.after_habit_pos ρ η hη π hπ⟩

/-- Plant the old start cell in the receipt only: it cannot record this run. -/
theorem pseudo_observation_not_records {c : SliceTables} {β : PolicyTemperature}
    {h : HandedDown (Fin StateN)} (r : ClickRun c β h) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    ¬ (clickRecorded β ρ η hη).Records r
      { r.record ρ η hη with rcv := fun t =>
          if t = 0 then Option.some (Rcv.said (observationEquiv (none, .low)))
          else (r.record ρ η hη).rcv t } := by
  intro hr
  change _ = _ at hr
  have hrcv := congrArg (fun R : ClickRecLevel.Rec => R.rcv 0) hr
  change (if (0 : Fin 2) = 0 then some (.said (observationEquiv (none, .low)))
    else (r.record ρ η hη).rcv 0) = (r.record ρ η hη).rcv 0 at hrcv
  rw [if_pos rfl, r.record_rcv_zero] at hrcv
  cases hrcv

section Stack

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperState ι) := ⟨(Classical.choice ‹Nonempty ι›, fun _ => .holds)⟩
local instance : Nonempty (UpperObservation ι) := ⟨(Classical.choice ‹Nonempty ι›, .holds, false)⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

/-- U8 for the receipt-aware click level. This records a supplied stacked run;
it does not construct one or choose the upper counts `d` and `e`. -/
theorem u8_record_of_click_run (counts : UpperCounts) (F : UpperField ι M Bn)
    (d : Fin (UpperStateN ι) → ℝ) (d_pos : ∀ s, 0 < d s)
    (e : Habit (Policy (Fin (UpperActionN ι)) 1)) (hE : ∃ π, 0 < e.weight π)
    (β : PolicyTemperature) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
    (f : (Fin (UpperStateN ι) → ℝ) → ℝ) (χ : ℝ) (h : HandedDown (Fin (UpperStateN ι)))
    (β₁ : PolicyTemperature) (ρ₁ : ForgetRates) (η₁ : ℝ) (hη₁ : 0 ≤ η₁)
    (c₁ : SliceTables) (h₁ : ∃ π, 0 < c₁.e.weight π)
    (R : StoppedDeepRunOver (clickLevel β₁ ρ₁ η₁ hη₁)
      ((upperLink ι counts).join (S₂ := Fin (UpperStateN ι)))
      ((upperTables counts F d d_pos e).trialOf β Nat.one_pos (some h)) c₁ (fun p => f p ≤ χ)) :
    ∃ S, (upperTables counts F d d_pos e).StackRecords (clickRecorded β₁ ρ₁ η₁ hη₁)
      (upperPol ι) (upperLink ι counts) β Nat.one_pos η hη ρ f χ h R S ∧ S.Valid 0 := by
  let G := clickKept β₁ ρ₁ η₁ hη₁
  exact u8_record_of_run counts F d d_pos e hE β η hη ρ f χ h _ R fun t ht =>
    G.ok_of_good _ (StoppedDeepRunOver.lowerState_good (upperLink ι counts) G R h₁ t
      (Nat.le_succ_of_le ht))

end Stack

end DarkTower.WarMachine.LifecycleClickLevel
