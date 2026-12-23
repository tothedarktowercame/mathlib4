import Mathlib.Data.Fintype.Pi
import DarkTower.AIF.LevelRecordOfRun
import DarkTower.AIF.Levels
import DarkTower.WarMachine.LifecycleCountSlice

/-! # The upper lifecycle level: which residual the next click works on

This file defines the upper level's types and count tables, proves U1–U3,
and proves U8 for a supplied stacked run. It does not construct the run.

Joe, 2026-12-22: the choice of residual or mission is the upper level of a
two-level model with its own expected free energy; the old outer choice is
not kept. Joe, 2026-12-23: what the upper level prefers is "benefits
delivered by missions", read from the existing mission to benefit links.

## The model

* **Candidates** (`ι`) are the open residuals of the missions the live field
  admits at the start of the upper trial. `UpperField` gives each candidate
  its mission and its residual, and each mission the one benefit it is scored
  against, with the pin of the link that says so.
* **State** (`UpperState`): the candidate in focus, and one `ClaimTruth` per
  candidate. This is one finite type, so the joint over all candidates is an
  ordinary state of the generic theory (SP-6, Q1).
* **Action**: a candidate. Choosing `c` puts `c` in focus and lets work
  happen on `c`: a claim that fails comes to hold with the share
  `work / (work + stay + leak)`, a claim that holds stays. No other
  candidate's truth moves.
* **Outcome** (`UpperObservation`): the candidate in focus, the truth of its
  claim, and whether its mission is delivered, that is, whether every
  candidate of that mission holds.
* **Preference**: two counts, one for a delivered outcome and one for an
  undelivered one. It does not depend on which mission or which benefit.
* **Link to the lower slice**: the predicted truth of the focused claim
  is handed down with weight 1 on `(truth, notProbed)` and weight `leak`
  on every other lower state, then normalised. What the lower click passes
  up is read by the upper level as in `Levels`.

## Declared

* **One benefit per mission, and no figure combined across benefits** (Joe,
  2026-12-04). A mission is delivered or not; the benefit it is scored
  against is recorded and its link pinned, and does not weight the
  preference.
* **Work changes truth only at the upper level.** Within one click the lower
  slice holds claim truth fixed and measures it. Between clicks the upper
  transition may move the focused claim from fails to holds.
* **The candidate set is fixed for one upper trial.** A split or a newly
  found residual starts a new upper trial; the relation between the two
  trials is the refinement of SP-6 (packets SP-6a to SP-6d), not stated here.
* **Positive counts throughout**, with `leak` in every cell idealised as
  impossible, as in `LifecycleCountSlice`.
* **Fuel is not in this model.** It stays in the lifecycle adapter.

## Open, for review before any proof

1. **The first lower run of an upper trial.** In `DeepRunOver` the lower
   level runs at every upper step, the first included, before the upper level
   has taken a turn. So the focus of the first click comes from the upper
   first-state belief, not from a choice made in this trial. Either the
   focus part of that belief is carried from the previous trial's last
   choice, or the first step needs different treatment.
2. **The handed-down prior is read twice.** The lower estimate that is passed
   up already contains the prior the upper level handed down. `Levels`
   follows the reference here; whether that is wanted for claim truth should
   be decided before the instance is proved.
3. **The work share cannot be learned under the present record clause.**
   `QLearn` covers a, c, d and e, and has no clause for b.
4. **Size.** The state type has `card ι * 2 ^ card ι` elements. The engine
   will need a factorised belief (one factor per candidate, joined within a
   mission); that is an assumption to state and is the held question about a
   parent's belief over its children.
5. **Returning to the operator** is an action of the lower slice only. An
   upper-level return (no candidate worth the fuel) is not modelled.
-/

namespace DarkTower.WarMachine.LifecycleUpper

open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.PolicyPrecision DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel

/-- The candidates of one upper trial, read from the live field. `ι` indexes
the open residuals of admitted missions, `M` the missions, `Bn` the benefits. -/
structure UpperField (ι M Bn : Type) where
  mission : ι → M
  residual : ι → ResidualId
  /-- The one benefit the mission is scored against. -/
  benefit : M → Bn
  /-- Path and hash of the mission to benefit link that was read. -/
  benefitLinkPath : M → String
  benefitLinkHash : M → String

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [DecidableEq M]

/-- The candidate in focus, and the truth of every candidate's claim. -/
abbrev UpperState (ι : Type) := ι × (ι → ClaimTruth)

/-- An upper action names the candidate the next click works on. -/
abbrev UpperAction (ι : Type) := ι

/-- The candidate in focus, the truth of its claim, and whether its mission
is delivered. -/
abbrev UpperObservation (ι : Type) := ι × ClaimTruth × Bool

/-- A mission is delivered when every one of its candidates holds. -/
def delivered (F : UpperField ι M Bn) (truth : ι → ClaimTruth) (m : M) : Bool :=
  decide (∀ c, F.mission c = m → truth c = .holds)

/-- The outcome a state gives when nothing leaks. -/
def outcomeOf (F : UpperField ι M Bn) (s : UpperState ι) : UpperObservation ι :=
  (s.1, s.2 s.1, delivered F s.2 (F.mission s.1))

/-- Positive seeds for the upper level. -/
structure UpperCounts where
  /-- Count for a failing claim coming to hold when it is worked on. -/
  work : ℝ
  work_pos : 0 < work
  /-- Count for a failing claim still failing after it is worked on. -/
  stay : ℝ
  stay_pos : 0 < stay
  leak : ℝ
  leak_pos : 0 < leak
  /-- Preference count for an outcome whose mission is delivered. -/
  deliveredPreference : ℝ
  deliveredPreference_pos : 0 < deliveredPreference
  /-- Preference count for an outcome whose mission is not delivered. -/
  undeliveredPreference : ℝ
  undeliveredPreference_pos : 0 < undeliveredPreference

/-- The count for the focused claim's move under work. -/
def truthCount (counts : UpperCounts) : ClaimTruth → ClaimTruth → ℝ
  | .holds, .holds => 1
  | .holds, .fails => counts.leak
  | .fails, .holds => counts.work
  | .fails, .fails => counts.stay

/-- Transition counts. Under action `c` the focus moves to `c`, the truth of
`c` moves by `truthCount`, and no other truth moves; every other successor
has `leak`. -/
def bCount (counts : UpperCounts) (c : UpperAction ι) (s next : UpperState ι) : ℝ :=
  if next.1 = c ∧ ∀ j, j ≠ c → next.2 j = s.2 j then
    truthCount counts (s.2 c) (next.2 c)
  else counts.leak

/-- Likelihood counts: unit count on the state's own outcome, `leak`
elsewhere. -/
def aCount (counts : UpperCounts) (F : UpperField ι M Bn)
    (o : UpperObservation ι) (s : UpperState ι) : ℝ :=
  if o = outcomeOf F s then 1 else counts.leak

/-- Preference counts: by the delivered flag only. -/
def cCount (counts : UpperCounts) (o : UpperObservation ι) : ℝ :=
  if o.2.2 then counts.deliveredPreference else counts.undeliveredPreference

/-- The outcome's truth `t` goes to `(t, notProbed)` with weight 1; every
other lower state has weight `leak`. The weights are normalised. -/
noncomputable def toLowerState (counts : UpperCounts) (o : UpperObservation ι) (s : SliceState) : ℝ :=
  (if s = (o.2.1, Probe.notProbed) then 1 else counts.leak) / (1 + 3 * counts.leak)

/-- The belief that the focused claim holds, read from a predicted outcome. -/
def predictedHolds (P : UpperObservation ι → ℝ) : ℝ :=
  ∑ o, if o.2.1 = ClaimTruth.holds then P o else 0

/-- The share of an upper belief on states where candidate `c` holds. -/
def holdsShare (q : UpperState ι → ℝ) (c : ι) : ℝ :=
  ∑ s, if s.2 c = ClaimTruth.holds then q s else 0

/-! ## Proved here, from the definitions -/

omit [Fintype ι] [DecidableEq ι] in
/-- **The preference does not depend on the mission or the benefit.** Two
outcomes with the same delivered flag have the same preference count. -/
theorem cCount_eq_of_flag (counts : UpperCounts) (o o' : UpperObservation ι)
    (h : o.2.2 = o'.2.2) : cCount counts o = cCount counts o' := by
  simp [cCount, h]

omit [Fintype ι] [DecidableEq ι] in
theorem cCount_pos (counts : UpperCounts) (o : UpperObservation ι) :
    0 < cCount counts o := by
  unfold cCount
  split
  · exact counts.deliveredPreference_pos
  · exact counts.undeliveredPreference_pos

/-! ## Proved here: U1–U3 -/

/-- U1. Every transition and likelihood count is positive, so the tables are
`Concentrations` and the stock record theorems apply. -/
def CountsPositive (counts : UpperCounts) (F : UpperField ι M Bn) : Prop :=
  (∀ (c : ι) (s next : UpperState ι), 0 < bCount counts c s next) ∧
    ∀ (o : UpperObservation ι) (s : UpperState ι), 0 < aCount counts F o s

/-- U2. `toLowerState` is a `Link`: each row is a distribution. -/
def LinkRowsSum (counts : UpperCounts) : Prop :=
  ∀ o : UpperObservation ι, ∑ s, toLowerState counts o s = 1

/-- U3. For a predicted outcome distribution `P`, the descent through
`toLowerState` is the lower slice's first-state belief `initial b` mixed with
leak, equal to `initial b` when leak is 0. The rational `b` is fixed by the
predicted belief that the focused claim holds. -/
def HandsDownClaimBelief (counts : UpperCounts) : Prop :=
  ∀ (P : UpperObservation ι → ℝ) (b : ℚ), (∀ o, 0 ≤ P o) → ∑ o, P o = 1 →
    (b : ℝ) = predictedHolds P →
    ∀ s : SliceState, ∑ o, toLowerState counts o s * P o =
      (counts.leak + (1 - counts.leak) * LifecycleTurnModel.initial b s) /
        (1 + 3 * counts.leak)

theorem countsPositive (counts : UpperCounts) (F : UpperField ι M Bn) :
    CountsPositive counts F := by
  constructor
  · intro c s next
    unfold bCount
    split
    · cases s.2 c <;> cases next.2 c <;>
        first | exact zero_lt_one | exact counts.leak_pos | exact counts.work_pos |
          exact counts.stay_pos
    · exact counts.leak_pos
  · intro o s
    unfold aCount
    split
    · exact zero_lt_one
    · exact counts.leak_pos

omit [Fintype ι] [DecidableEq ι] in
theorem linkRowsSum (counts : UpperCounts) : LinkRowsSum (ι := ι) counts := by
  intro o
  have hs : (Finset.univ : Finset SliceState) =
      {(.holds, .probed), (.holds, .notProbed), (.fails, .probed), (.fails, .notProbed)} :=
    by decide
  have hden : 1 + 3 * counts.leak ≠ 0 := by linarith [counts.leak_pos]
  unfold toLowerState
  rw [← Finset.sum_div, hs]
  rcases o with ⟨c, t, d⟩
  cases t <;> simp <;> rw [div_eq_iff hden] <;> ring

omit [Fintype ι] [DecidableEq ι] in
theorem toLowerState_pos (counts : UpperCounts) (o : UpperObservation ι) (s : SliceState) :
    0 < toLowerState counts o s := by
  unfold toLowerState
  apply div_pos _ (by linarith [counts.leak_pos])
  split
  · exact zero_lt_one
  · exact counts.leak_pos

omit [DecidableEq ι] in
theorem handsDownClaimBelief (counts : UpperCounts) : HandsDownClaimBelief (ι := ι) counts := by
  intro P b _ hsum hb s
  have hpartition : predictedHolds P + (∑ o, if o.2.1 = ClaimTruth.fails then P o else 0) = 1 := by
    rw [predictedHolds, ← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro o _
    cases o.2.1 <;> simp
  have hinitial : (∑ o, if s = (o.2.1, Probe.notProbed) then P o else 0) =
      LifecycleTurnModel.initial b s := by
    rcases s with ⟨t, p⟩
    cases t <;> cases p <;> simp [LifecycleTurnModel.initial, eq_comm (a := ClaimTruth.holds),
      eq_comm (a := ClaimTruth.fails)]
    · exact hb.symm
    · linarith
  calc
    (∑ o, toLowerState counts o s * P o) =
        (∑ o, (counts.leak * P o + (1 - counts.leak) *
          (if s = (o.2.1, Probe.notProbed) then P o else 0))) / (1 + 3 * counts.leak) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro o _
      unfold toLowerState
      split <;> simp only [div_mul_eq_mul_div, one_mul, mul_zero, add_zero]
      · congr 1
        ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                    hsum, mul_one, hinitial]

/-! ## Remaining statements: U4–U7 -/

/-- U4. Work on `c` does not move belief about any other candidate, up to
leak: for a state distribution `q` and `j ≠ c`, the share on `j` holding
after the count-normalised transition under `c` differs from the share
before by at most the leaked mass. Stated with the normalised row `B`
supplied, to be instantiated at the row `bCount` gives. -/
def WorkIsLocal (counts : UpperCounts)
    (B : UpperAction ι → UpperState ι → UpperState ι → ℝ) (leakMass : ℝ) : Prop :=
  (∀ c s next, B c s next = bCount counts c s next / ∑ n, bCount counts c s n) →
  ∀ (q : UpperState ι → ℝ) (c j : ι), j ≠ c → (∀ s, 0 ≤ q s) → ∑ s, q s = 1 →
    |holdsShare (fun next => ∑ s, q s * B c s next) j - holdsShare q j| ≤ leakMass

/-- U5. The upper belief and the lifecycle state agree: the share on each
candidate holding is the claim belief the lifecycle state keeps for that
candidate's residual. This is the clause that ties the adapter's
`claimBelief` to the upper level's state belief. -/
def AgreesWithLifecycle (F : UpperField ι M Bn) (q : UpperState ι → ℝ)
    (st : LifecycleState) : Prop :=
  ∀ c, holdsShare q c = (st.claimBelief (F.residual c) : ℝ)

/-- U6. The lower click works on what the upper level chose: its selected
residual is the chosen candidate's residual, whether or not anything was received. -/
def ClickWorksOnChosen (F : UpperField ι M Bn) (chosen : UpperAction ι)
    (facts : LifecycleClickFacts) : Prop :=
  facts.selectedAction.residual = F.residual chosen

omit [Fintype ι] [DecidableEq ι] [DecidableEq M] in
/-- When an observation agrees with the click's selected residual, U6 also
identifies the observed residual with the chosen candidate's residual. -/
theorem clickWorksOnChosen_observation (F : UpperField ι M Bn) (chosen : UpperAction ι)
    (facts : LifecycleClickFacts) (o : ResidualObservation)
    (h : ClickWorksOnChosen F chosen facts)
    (hobs : facts.selectedAction.residual = o.residual) : o.residual = F.residual chosen :=
  hobs.symm.trans h

/-- A residual still needs work: its claim is not yet believed to hold at the
state's threshold. A residual resolved as failing still needs work. -/
def NeedsWork (st : LifecycleState) (r : Residual) : Prop :=
  ¬ st.threshold.value ≤ st.claimBelief r.id

/-- U7. The candidates are the live field's: every candidate's residual is a
residual of an admitted mission that still needs work, and every such
residual is a candidate. The lifecycle state keeps a residual in its list
after it is resolved, so the list alone would admit finished work.
`admitted` and `stateOf` come from the intake record of the click. -/
def CandidatesAreLive (F : UpperField ι M Bn) (admitted : M → Prop)
    (stateOf : M → LifecycleState) : Prop :=
  (∀ c, admitted (F.mission c) ∧
    ∃ r ∈ (stateOf (F.mission c)).residuals,
      r.id = F.residual c ∧ NeedsWork (stateOf (F.mission c)) r) ∧
  ∀ m, admitted m → ∀ r ∈ (stateOf m).residuals, NeedsWork (stateOf m) r →
    ∃ c, F.mission c = m ∧ F.residual c = r.id

/-! ## U8: a valid record of a supplied stacked run -/

section StackRecord

abbrev UpperStateN (ι : Type) [Fintype ι] [DecidableEq ι] := Fintype.card (UpperState ι)
abbrev UpperObservationN (ι : Type) [Fintype ι] := Fintype.card (UpperObservation ι)
abbrev UpperActionN (ι : Type) [Fintype ι] := Fintype.card (UpperAction ι)
abbrev UpperPolicyN (ι : Type) [Fintype ι] := Fintype.card (Policy (Fin (UpperActionN ι)) 1)

variable [Nonempty ι]

local instance : Nonempty (UpperState ι) :=
  ⟨(Classical.choice ‹Nonempty ι›, fun _ => .holds)⟩
local instance : Nonempty (UpperObservation ι) :=
  ⟨(Classical.choice ‹Nonempty ι›, .holds, false)⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

/-- Index the upper count tables. The first-state counts and policy habit are
supplied by the caller, not chosen by the lifecycle model here. -/
noncomputable def upperTables (counts : UpperCounts) (F : UpperField ι M Bn)
    (d : Fin (UpperStateN ι) → ℝ) (d_pos : ∀ s, 0 < d s)
    (e : Habit (Policy (Fin (UpperActionN ι)) 1)) :
    Concentrations (Fin (UpperStateN ι)) (Fin (UpperObservationN ι)) (Fin (UpperActionN ι)) 1 where
  a := ⟨fun o s => aCount counts F ((Fintype.equivFin _).symm o) ((Fintype.equivFin _).symm s),
    fun _ _ => (countsPositive counts F).2 _ _⟩
  b := fun u s s' => bCount counts ((Fintype.equivFin _).symm u) ((Fintype.equivFin _).symm s)
    ((Fintype.equivFin _).symm s')
  b_pos := fun _ _ _ => (countsPositive counts F).1 _ _ _
  c := fun o => cCount counts ((Fintype.equivFin _).symm o : UpperObservation ι)
  c_pos := fun _ => cCount_pos counts _
  d := d
  d_pos := d_pos
  e := e

noncomputable def upperPol (ι : Type) [Fintype ι] :
    Fin (UpperPolicyN ι) ≃ Policy (Fin (UpperActionN ι)) 1 :=
  (Fintype.equivFin _).symm

/-- The one-kind descent, from indexed upper outcomes to indexed slice states. -/
noncomputable def upperLink (ι : Type) [Fintype ι] (counts : UpperCounts) :
    Link (Fin (UpperObservationN ι)) (Fin LifecycleCountSlice.StateN) where
  toState := fun o s => toLowerState counts ((Fintype.equivFin (UpperObservation ι)).symm o)
    (LifecycleCountSlice.stateEquiv.symm s)
  nonneg := fun _ _ => (toLowerState_pos counts _ _).le
  sum_one := fun o => by
    rw [LifecycleCountSlice.stateEquiv.symm.sum_comp]
    exact linkRowsSum counts ((Fintype.equivFin (UpperObservation ι)).symm o)

omit [DecidableEq ι] in
theorem upperLink_hL (counts : UpperCounts) : ∀ s, ∃ o, 0 < (upperLink ι counts).toState o s :=
  fun _ => ⟨0, toLowerState_pos counts _ _⟩

variable (counts : UpperCounts) (F : UpperField ι M Bn)
  (d : Fin (UpperStateN ι) → ℝ) (d_pos : ∀ s, 0 < d s)
  (e : Habit (Policy (Fin (UpperActionN ι)) 1)) (hE : ∃ π, 0 < e.weight π)
  (β : PolicyTemperature) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin (UpperStateN ι) → ℝ) → ℝ) (χ : ℝ) (h : HandedDown (Fin (UpperStateN ι)))

include hE in
/-- U8: a given stopped run over any recorded lower level on the slice state
space has an exact valid stacked record if its lower runs meet `W.Ok`.
This theorem records the supplied run; it does not construct one. -/
theorem u8_record_of_run {lower : Level (Fin LifecycleCountSlice.StateN)}
    {rl : RecLevel LifecycleCountSlice.StateN} (W : LevelRecorded lower rl) {c₁ : lower.State}
    (R : StoppedDeepRunOver lower ((upperLink ι counts).join (S₂ := Fin (UpperStateN ι)))
      ((upperTables counts F d d_pos e).trialOf β (by decide) (some h)) c₁ (fun p => f p ≤ χ))
    (hlow : ∀ t (ht : t ≤ R.halt.stop), W.Ok (R.run t ht)) :
    ∃ S, (upperTables counts F d d_pos e).StackRecords W (upperPol ι) (upperLink ι counts)
      β (by decide) η hη ρ f χ h R S ∧ S.Valid 0 := by
  have hOk : (upperTables counts F d d_pos e).StackOk W (upperPol ι) (upperLink ι counts)
      β (by decide) f χ h R :=
    Concentrations.stackOk_of_link (upperLink_hL counts) hE hlow
  obtain ⟨S, hS⟩ := Concentrations.stackRecords_exists (η := η) (hη := hη) (ρ := ρ) hOk
  exact ⟨S, hS, Concentrations.StackRecords.valid hS hOk⟩

abbrev SlicePolicyN := Fintype.card (Policy (Fin LifecycleCountSlice.ActionN) 1)

/-- The hard-observation base with the slice's one-step horizon. -/
noncomputable def sliceBase (β₁ : PolicyTemperature) (η₁ : ℝ) (hη₁ : 0 ≤ η₁) (ρ₁ : ForgetRates) :=
  Level.ofForgettingTrial (S := Fin LifecycleCountSlice.StateN)
    (O := Fin LifecycleCountSlice.ObservationN) (U := Fin LifecycleCountSlice.ActionN)
    (T := 1) β₁ (by decide) η₁ hη₁ ρ₁ (fun _ => (1 : ℝ) ≤ 0)

noncomputable def sliceRecorded (β₁ : PolicyTemperature) (η₁ : ℝ) (hη₁ : 0 ≤ η₁)
    (ρ₁ : ForgetRates) :
    LevelRecorded (sliceBase β₁ η₁ hη₁ ρ₁)
      (RecLevel.ofTrial SlicePolicyN LifecycleCountSlice.StateN LifecycleCountSlice.ObservationN
        LifecycleCountSlice.ActionN 1) :=
  LevelRecorded.ofForgettingTrial (Fintype.equivFin (Policy (Fin LifecycleCountSlice.ActionN) 1)).symm
    β₁ (by decide) η₁ hη₁ ρ₁ (fun _ => 1) 0

include hE in
/-- For the hard-stream slice base (`Level.ofForgettingTrial`, hard observations
at every step), positive initial lower habit supplies `W.Ok` at all lower runs, by
preservation under carry. The stacked run is still supplied.

This base is **not** the click the machine runs: since L3b the click is the
receipt-aware start (`LifecycleCountSliceClick.StartTurn`, `startRunRecord`), with
nothing received at step 0. That level's `LevelRecorded` is not given here. -/
theorem u8_record_of_slice_run (β₁ : PolicyTemperature) (η₁ : ℝ) (hη₁ : 0 ≤ η₁) (ρ₁ : ForgetRates)
    (c₁ : (sliceBase β₁ η₁ hη₁ ρ₁).State) (h₁ : ∃ π, 0 < c₁.e.weight π)
    (R : StoppedDeepRunOver (sliceBase β₁ η₁ hη₁ ρ₁) ((upperLink ι counts).join (S₂ := Fin (UpperStateN ι)))
      ((upperTables counts F d d_pos e).trialOf β (by decide) (some h)) c₁ (fun p => f p ≤ χ)) :
    ∃ S, (upperTables counts F d d_pos e).StackRecords (sliceRecorded β₁ η₁ hη₁ ρ₁)
      (upperPol ι) (upperLink ι counts) β (by decide) η hη ρ f χ h R S ∧ S.Valid 0 := by
  let G : (sliceRecorded β₁ η₁ hη₁ ρ₁).Kept :=
    LevelRecorded.ofForgettingTrial_kept (Fintype.equivFin (Policy (Fin LifecycleCountSlice.ActionN) 1)).symm
      β₁ (by decide) η₁ hη₁ ρ₁ (fun _ => 1) 0
  exact u8_record_of_run counts F d d_pos e hE β η hη ρ f χ h _ R fun t ht =>
    G.ok_of_good _ (StoppedDeepRunOver.lowerState_good (upperLink ι counts) G R h₁ t
      (Nat.le_succ_of_le ht))

end StackRecord

/-!
## Owed after review, not yet stated formally

* U8 is `u8_record_of_run`; see `u8_record_of_slice_run` for the hard slice base.
* U9. Closed form of the upper expected free energy for a one-step policy:
  risk in the predicted delivered flag, plus information gain about the
  focused claim; and the comparison of two candidates in the same mission
  and in different missions.
* U10. A mission one failing claim from delivery is preferred, other things
  equal, to a mission several claims from delivery.
-/

end DarkTower.WarMachine.LifecycleUpper
