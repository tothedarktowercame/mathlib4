import DarkTower.WarMachine.LifecycleUpperTransitionRec

/-! # A joint lifecycle numeric fixture (J1)

One prepared record; singleton upper with one policy, so it does not exercise selection among
candidates, box dominance between distinct actions, or the cross-candidate effect of an answer
(existing plants cover those); ε = 0 with real-valued logs, so the cap is met trivially and this is
not evidence about the engine's tolerance. Live count 0 of 1.
-/

namespace DarkTower.WarMachine.LifecycleJointFixture

open scoped BigOperators
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon Modalities OutsideKindEnactedB
  OutsideKindRecord OutsideKindRecordOfRun
open LifecycleUpper LifecycleUpperOutside LifecycleUpperTransitionRec LifecycleAnswerRuleRec
  LifecycleClickLevel LifecycleCountSlice LifecycleCountSliceGeneral LifecycleCountSliceStart
  LifecycleTurn LifecycleTurnModel

noncomputable section

set_option maxHeartbeats 1800000

abbrev I := Fin 1
abbrev L := UpperObservationN I
abbrev E := ReplyN I
abbrev S := UpperStateN I
abbrev A := UpperActionN I
abbrev P := UpperPolicyN I
abbrev O := WholeN I
local instance : NeZero L := ⟨by decide⟩
local instance : NeZero E := ⟨by decide⟩
local instance : NeZero S := ⟨by decide⟩
local instance : NeZero O := ⟨by decide⟩
local instance : NeZero A := ⟨by decide⟩
local instance : Subsingleton (Fin A) := by
  have h : A = 1 := by decide
  exact h ▸ (inferInstance : Subsingleton (Fin 1))
local instance : ∀ m, Nonempty (Outcomes L E m)
  | true => inferInstanceAs (Nonempty (Fin L))
  | false => inferInstanceAs (Nonempty (Fin E))

def counts : UpperCounts := ⟨1, one_pos, 1, one_pos, 1/256, by norm_num,
  1, one_pos, 1, one_pos⟩
def β : PolicyTemperature := ⟨1, one_pos⟩

def lowerCounts : SliceCounts where
  instrument := fun _ _ => 1
  instrument_pos := fun _ _ => one_pos
  attemptCost := fun _ => 1
  attemptCost_pos := fun _ => one_pos
  returnCost := fun _ => 1
  returnCost_pos := fun _ => one_pos
  leak := 1
  leak_pos := one_pos
  preference := fun _ => 1
  preference_pos := fun _ => one_pos

def returnPolicy : Policy (Fin ActionN) 1 := fun _ => actionEquiv .returnToOperator

def lowerStart : SliceTables :=
  { concentrations lowerCounts with
    e := ⟨fun p => if p = returnPolicy then 1 else 0, fun p => by split <;> norm_num⟩ }

private theorem lowerHabit : 0 < lowerStart.e.weight returnPolicy := by simp [lowerStart]
def lowCell : Fin ObservationN := observationEquiv (none, .low)

def lowerClick (c : SliceTables) (h : HandedDown (Fin StateN))
    (hE : ∃ π, 0 < c.e.weight π) : ClickRun c β h := by
  let x := c.trialOf β Nat.one_pos (some h)
  let v := PointReceipts.vector (startReceipts lowCell)
  have hb (p : Policy (Fin ActionN) 1) : (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v p 0).isSome :=
    x.softBeliefUnder_isSome_of_pos _ _ _ (c.trial_A_pos β Nat.one_pos) p 0
  have hg (p : Policy (Fin ActionN) 1) : x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg v) p 0 ≠ ⊤ :=
    (x.soft_expectedFreeEnergy_ne_top_iff LifecycleCountSliceInstance.policyEquiv
      x.gen.model.A x.gen.model.A_nonneg v 0 0
      (fun τ hτ o => (c.trial_C β Nat.one_pos τ hτ).1 o) p).mpr (hb p)
  have he : ∃ out, x.SoftYields x.gen.model.A x.gen.model.A_nonneg v 0 Nat.one_pos out := by
    apply x.exists_softYields _ _ _ _ _ (fun p => x.softFreeEnergy_ne_bot _ _ _ p 0)
    obtain ⟨p, hp⟩ := hE
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (hb p)
    exact ⟨p, hp, x.softFreeEnergy_ne_top_of_some _ _ _ p 0 hb', hg p⟩
  exact ⟨lowCell, Classical.choose he, Classical.choose_spec he⟩

private def lnum : Fin L ≃ UpperObservation I := (Fintype.equivFin _).symm
private def snum : Fin S ≃ UpperState I := (Fintype.equivFin _).symm
private def linkedCount (o : UpperObservation I) : ℝ := if o.2.1 = .holds then 3 else 1
private theorem linkedCount_pos (o : UpperObservation I) : 0 < linkedCount o := by unfold linkedCount; split <;> norm_num

def ac : KindCounts (Fin S) (Outcomes L E) where
  a := fun m => match m with
    | true => fun _ o => linkedCount (lnum o)
    | false => fun _ _ => 1
  a_pos := fun m => match m with
    | true => fun _ o => linkedCount_pos (lnum o)
    | false => fun _ _ => one_pos
  c := fun _ _ => 1
  c_pos := fun _ _ => one_pos

private def stateProb (s : Fin S) : ℝ := if (snum s).2 0 = .holds then 3/4 else 1/4
private theorem stateProb_pos (s : Fin S) : 0 < stateProb s := by unfold stateProb; split <;> norm_num
private theorem stateProb_sum : ∑ s, stateProb s = 1 := by
  unfold stateProb
  rw [snum.sum_comp (fun x : UpperState I => if x.2 0 = .holds then (3/4 : ℝ) else 1/4)]
  have h : (Finset.univ : Finset (UpperState I)) =
      {(0, fun _ => .holds), (0, fun _ => .fails)} := by decide
  norm_num [h, show ClaimTruth.fails ≠ ClaimTruth.holds from by decide, Finset.sum_insert, Finset.sum_singleton, show (fun _ : I => ClaimTruth.holds) ≠ (fun _ => .fails) from by decide]

def handed : HandedDown (Fin S) := ⟨⟨stateProb, fun s => (stateProb_pos s).le, stateProb_sum⟩⟩

def bRaw : RawB (Fin S) (Fin A) := ⟨fun _ _ => stateProb, fun _ _ => stateProb_pos⟩

private def fixed : ForwardModel (Fin S) (Fin L) (Fin A) where
  B := fun _ _ => stateProb
  B_nonneg := fun _ _ s => (stateProb_pos s).le
  B_rowsum := fun _ _ => stateProb_sum
  A := fun s o => ac.likelihood.A true s o
  A_nonneg := fun s o => ac.likelihood.A_nonneg true s o
  A_colsum := fun s => ac.likelihood.A_sum true s
  q₀ := stateProb
  q₀_nonneg := fun s => (stateProb_pos s).le
  q₀_sum := stateProb_sum

private def replyPrior : Belief (Fin E) := ⟨fun _ => 1/2, fun _ => by norm_num, by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show E = 2 by decide]; norm_num⟩

def cfg : Setup (clickLevel β .one 1 zero_le_one) (Fin L) (Fin E) (Fin S) (Fin A) (Fin L) where
  link := upperLink I counts
  outsidePrior := replyPrior
  fixed := fixed
  habit := Habit.uniform _
  β := β
  ηAC := 1
  hηAC := zero_le_one
  ρAC := declaredRates
  ηB := 1
  hηB := zero_le_one
  ωB := .one
  test := fun _ => False
  lowerRecords := ClickRecLevel
  recording := clickRecorded β .one 1 zero_le_one
  -- Numeric enactment only: J2 supplies the boundary and chosen-candidate facts.
  ground := fun _ _ u => u = 0

def start : State (clickLevel β .one 1 zero_le_one) (Fin S) (Fin A) (Fin L) (Fin E) :=
  ((ac, bRaw), lowerStart)

abbrev X := (cfg.upper start.1).trialFrom start.1.1 handed
abbrev J : Join (Joint L E) (Fin StateN × Option (Fin E)) (Fin S) (Tagged L E) :=
  outsideJoinOptional (O₂ := Fin L) (Oe := Fin E) (S₂ := Fin S) cfg.link

def forecast : Joint L E → ℝ := X.gen.model.A 0
private theorem forecast_nonneg : ∀ o, 0 ≤ forecast o := X.gen.model.A_nonneg 0
private theorem forecast_sum : ∑ o, forecast o = 1 := X.gen.model.A_colsum 0

def jointHand (c : SliceTables) : HandedDown (Fin StateN × Option (Fin E)) :=
  Join.hand J forecast forecast_nonneg forecast_sum (cfg.wrapped.prior c)

abbrev LowerSeed := {c : SliceTables // 0 < c.e.weight returnPolicy}

/-- Advance the lower A/C/D/E tables using the same receipt used for inference. -/
def lowerState : ℕ → LowerSeed
  | 0 => ⟨lowerStart, lowerHabit⟩
  | t + 1 =>
    let c := lowerState t
    let r := lowerClick c.val (jointHand c.val).dropOutside ⟨_, c.property⟩
    ⟨r.after .one 1 zero_le_one, r.after_habit_pos .one 1 zero_le_one _ c.property⟩

def lowerRun (t : ℕ) : ClickRun (lowerState t).val β (jointHand (lowerState t).val).dropOutside :=
  lowerClick _ _ ⟨_, (lowerState t).property⟩

def wrappedRun (outside : ℕ → Option (Supplied (Fin E))) (t : ℕ) :
    cfg.wrapped.Run (lowerState t).val (jointHand (lowerState t).val) :=
  (lowerRun t, outside t)

def passed (outside : ℕ → Option (Supplied (Fin E))) (t : ℕ) : Fin StateN × Option (Fin E) → ℝ :=
  cfg.wrapped.estimate (wrappedRun outside t)

local notation "κ" => Join.kernel J X.gen.model.A
local notation "hκ" => Join.kernel_nonneg J X.gen.model.A X.gen.model.A_nonneg
local notation "ξ" => fun out t => Join.up J (passed out t)

private theorem rawKernel_pos (s : Fin S) (w : Tagged L E) : 0 < κ s w := by
  change 0 < marginal (X.gen.model.A s) w.1 w.2
  rw [show marginal (X.gen.model.A s) w.1 w.2 = ac.likelihood.A w.1 s w.2 from
    Modal.marginal_joint ac.likelihood s w.1 w.2]
  exact div_pos (ac.a_pos _ _ _) (ac.aTotal_pos _ _)

private theorem live (out : ℕ → Option (Supplied (Fin E))) (p : Policy (Fin A) 1) (t : ℕ) :
    (X.softBeliefUnder κ hκ (ξ out) p t).isSome :=
  X.softBeliefUnder_isSome_of_pos _ _ _ rawKernel_pos p t

private theorem finiteG (out : ℕ → Option (Supplied (Fin E))) (p : Policy (Fin A) 1) :
    X.gFrom (X.softBeliefUnder κ hκ (ξ out)) p 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live out p 0)
  have hC (t : ℕ) (o : Joint L E) : 0 < X.gen.C.mass t o := by
    change 0 < ∏ m, ac.preference m (o m)
    exact Finset.prod_pos fun m _ => ac.preference_pos m (o m)
  unfold Trial.gFrom
  simp only [hb, dif_pos Nat.one_pos, expectedFreeEnergy, PolicyHorizon.horizonEFE_one]
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨o, _, ho⟩ => (ne_of_gt (hC _ _)) (by simpa [Preference.shift] using ho))]
  simp only [← EReal.coe_add, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

private theorem turnExists (out : ℕ → Option (Supplied (Fin E))) :
    ∃ z, X.SoftYields κ hκ (ξ out) 0 Nat.one_pos z := by
  apply X.exists_softYields _ _ _ _ _ (fun p => X.softFreeEnergy_ne_bot _ _ _ p 0)
  let p : Policy (Fin A) 1 := fun _ => 0
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live out p 0)
  exact ⟨p, one_pos, X.softFreeEnergy_ne_top_of_some _ _ _ p 0 hb, finiteG out p⟩

private def halt (out : ℕ → Option (Supplied (Fin E))) : X.Stopped κ hκ (ξ out) cfg.test where
  stop := 1
  stop_le := le_rfl
  turn := fun _ _ => Classical.choose (turnExists out)
  stopTemperature := β
  yields := fun t ht => by
    obtain rfl : t = 0 := by omega
    exact Classical.choose_spec (turnExists out)
  settled := (X.settledFrom_last_iff _ _ _).2 rfl
  not_before := fun _ _ h => h
  met := fun ht => (Nat.lt_irrefl _ ht).elim

private theorem forecast_eq (out : ℕ → Option (Supplied (Fin E)))
    (turns : Fin 1 → TurnOutput (Fin A)) (t : ℕ) (ht : t ≤ 1) (o : Joint L E) :
    X.predictedOutcomeAt κ hκ (ξ out) turns t o = forecast o := by
  have ha (s : Fin S) : X.gen.model.A s o = forecast o := rfl
  unfold Trial.predictedOutcomeAt
  simp only [ha, ← Finset.mul_sum]
  suffices ∑ s, X.predictedStateAt κ hκ (ξ out) turns t s = 1 by rw [this, mul_one]
  interval_cases t
  · exact X.gen.model.q₀_sum
  · simp only [Trial.predictedStateAt, dif_pos Nat.one_pos]
    rw [Finset.sum_comm]
    trans ∑ p, X.softPosteriorAt κ hκ (ξ out) (turns 0).temperature 0 p
    · apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.sum_mul, X.gen.model.B_rowsum, one_mul]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live out p 0)
      simp only [Trial.softMass, hb, b.sum_one, mul_one, Trial.softPosteriorAt]
      rfl
    · unfold Trial.softPosteriorAt Trial.posteriorFrom
      apply PrecisionExists.sum_toReal_posterior _ _ _ _
        (fun p => X.softFreeEnergy_ne_bot _ _ _ p 0) (fun p => X.gFrom_ne_bot _ p 0)
      let p : Policy (Fin A) 1 := fun _ => 0
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live out p 0)
      exact ⟨p, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2
        ⟨one_ne_zero, X.softFreeEnergy_ne_top_of_some _ _ _ p 0 hb, finiteG out p⟩⟩

def stock (out : ℕ → Option (Supplied (Fin E))) : StockRun cfg start handed where
  passedState := passed out
  halt := halt out
  predicted := fun _ => forecast
  predicted_nonneg := fun _ => forecast_nonneg
  predicted_sum := fun _ => forecast_sum
  predicted_eq := fun t ht turns _ o => (forecast_eq out turns t ht o).symm
  lowerState := fun t => (lowerState t).val
  lowerState_zero := rfl
  run := fun t _ => wrappedRun out t
  ascended := fun _ _ => rfl
  carried := fun _ _ => rfl

def lowerRecord (t : ℕ) : ClickRecLevel.Rec := (lowerRun t).record .one 1 zero_le_one

def run (out : ℕ → Option (Supplied (Fin E))) : Run cfg start handed where
  stock := stock out
  stepOneRecord := fun _ => ⟨lowerRecord 1, rfl, Subsingleton.elim _ _⟩
  stat := expectedStat (stock out)
  stat_eq := rfl

private theorem upperHabit : HasHabit (K := cfg) := ⟨fun _ => 0, one_pos⟩
private theorem lowerOk (out : ℕ → Option (Supplied (Fin E))) : ActiveLowerOk (run out) :=
  fun t _ => ⟨_, (lowerState t).property⟩

/-- Prepare a stop-one record for this starting state. The outside stream is
independent of the two lower point receipts. -/
def record (out : ℕ → Option (Supplied (Fin E))) : LifecycleRecord I :=
  assemble (run out) (whole I) (upperPol I) upperHabit (lowerOk out)

theorem record_valid (out : ℕ → Option (Supplied (Fin E))) : (record out).Valid := by
  apply assemble_valid
  intro t ht _
  have hv := (lowerRun t).record_valid .one 1 zero_le_one ⟨_, (lowerState t).property⟩
  have hs := hv.smoothed_dist 0 (lowerRun t).estimate rfl
  change ∑ s, (lowerRun t).estimate s = 1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hs.2)

set_option maxHeartbeats 400000

theorem record_records (out : ℕ → Option (Supplied (Fin E))) : (record out).Records (run out) :=
  assemble_records (run out) (whole I) (upperPol I) upperHabit (lowerOk out)

theorem record_active (out : ℕ → Option (Supplied (Fin E))) : Active (record out) 1 := by
  have hs := (record_records out).2.1
  change (record out).core.stop.val = 1 at hs
  change 1 ≤ (record out).core.stop.val
  omega

theorem record_lower (out : ℕ → Option (Supplied (Fin E))) (t : Fin 2) :
    (record out).lower t = some (lowerRecord t.val) := by
  have ht : t.val ≤ (run out).stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record_records out
  obtain ⟨_, _, _, _, q, hq, he⟩ := observed t ht
  change q = lowerRecord t.val at he
  rwa [he] at hq

theorem record_handed (out : ℕ → Option (Supplied (Fin E))) (t : Fin 2) :
    (record out).handedFor t = some (fun o => forecast ((record out).whole o)) := by
  have ht : t.val ≤ (run out).stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record_records out
  exact (observed t ht).2.2.2.1

theorem lower_carry : TrialRecord.Carries (lowerRecord 0) (lowerRecord 1) :=
  (record_valid (fun _ => none)).adjacent _ _ (record_lower _ 0) (record_lower _ 1)

private theorem observations_univ : (Finset.univ : Finset (UpperObservation I)) =
    {(0, .holds, true), (0, .holds, false), (0, .fails, true), (0, .fails, false)} := by decide

private theorem linkedCount_sum : ∑ o, linkedCount o = 8 := by
  rw [observations_univ]
  norm_num [linkedCount, Finset.sum_insert, Finset.sum_singleton,
    show ClaimTruth.fails ≠ ClaimTruth.holds from by decide,
    show ClaimTruth.holds ≠ ClaimTruth.fails from by decide]

def linkedForecast (o : UpperObservation I) : ℝ := marginal forecast true (lnum.symm o)

private theorem linkedForecast_eq (o : UpperObservation I) : linkedForecast o = linkedCount o / 8 := by
  unfold linkedForecast forecast
  rw [show X.gen.model.A 0 = ac.likelihood.joint 0 from rfl, Modal.marginal_joint]
  change linkedCount (lnum (lnum.symm o)) / (∑ z, linkedCount (lnum z)) = _
  rw [lnum.apply_symm_apply, lnum.sum_comp, linkedCount_sum]

private theorem linkedForecast_nonneg (o : UpperObservation I) : 0 ≤ linkedForecast o :=
  marginal_nonneg forecast_nonneg true _

private theorem linkedForecast_sum : ∑ o, linkedForecast o = 1 := by
  simp only [linkedForecast_eq, ← Finset.sum_div, linkedCount_sum]
  norm_num

theorem forecast_holds : predictedHolds linkedForecast = 3/4 := by
  unfold predictedHolds
  rw [observations_univ]
  norm_num [linkedForecast_eq, linkedCount, Finset.sum_insert, Finset.sum_singleton,
    show ClaimTruth.fails ≠ ClaimTruth.holds from by decide,
    show ClaimTruth.holds ≠ ClaimTruth.fails from by decide]

/-- The lower hand-off reindexes the linked forecast; the outside prior sums away. -/
theorem hand_eq (c : SliceTables) (s : SliceState) :
    (jointHand c).dropOutside.first.p (stateEquiv s) =
    ∑ o, toLowerState counts o s * linkedForecast o := by
  let q := cfg.wrapped.prior c
  change (∑ x : Option (Fin E), cfg.link.descend (fun o => marginal forecast true o)
    (stateEquiv s) * ∑ z, q.p (z, x)) = _
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ), ← Fintype.sum_prod_type,
    q.sum_one, mul_one]
  change (∑ o : Fin L, toLowerState counts (lnum o) (stateEquiv.symm (stateEquiv s)) *
    marginal forecast true o) = _
  rw [stateEquiv.symm_apply_apply]
  have he (o : Fin L) : marginal forecast true o = linkedForecast (lnum o) := by
    simp [linkedForecast]
  simp_rw [he]
  exact lnum.sum_comp (fun o => toLowerState counts o s * linkedForecast o)

theorem lowerRecord_prior (t : ℕ) : (lowerRecord t).dHanded =
    some (jointHand (lowerState t).val).dropOutside.first.p := rfl

/-- Both carried clicks see the asymmetric holds marginal produced by the real leaky link. -/
theorem lower_holds (t : ℕ) :
    let D := (jointHand (lowerState t).val).dropOutside.first.p
    D (stateEquiv (.holds, .notProbed)) + D (stateEquiv (.holds, .probed)) = 773/1036 := by
  dsimp only
  rw [hand_eq, hand_eq]
  have hb : (((3/4 : ℚ)) : ℝ) = predictedHolds linkedForecast := by rw [forecast_holds]; norm_num
  rw [handsDownClaimBelief counts linkedForecast (3/4) linkedForecast_nonneg linkedForecast_sum hb,
    handsDownClaimBelief counts linkedForecast (3/4) linkedForecast_nonneg linkedForecast_sum hb]
  norm_num [counts, LifecycleTurnModel.initial]

def boxes : ActionBoxes A :=
  ⟨fun _ => 1, fun _ => 1, fun _ => le_rfl, false, by simp⟩

theorem record_certified (out : ℕ → Option (Supplied (Fin E))) : CertifiedEnactment (record out) := by
  have v := record_valid out
  have hs : (0 : Fin 2) < (record out).core.stop := by
    have h := record_active out
    change 1 ≤ (record out).core.stop.val at h
    exact Fin.lt_def.mpr (by omega)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((v.upper.run.step_iff 0).mpr hs.le)
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp ((v.upper.run.rcv_iff 0).mpr hs.le)
  have hi : r.step.val < 1 := by rw [v.upper.run.index 0 r hr]; decide
  have vr := v.upper.run.before 0 r rc hs hr hrc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (vr.action.action_iff.mpr hi)
  have he : (record out).enacted = some a := (v.upper.b.action r hr).symm.trans ha
  refine ⟨fun _ => ⟨a, boxes, he, ?_, ?_⟩, fun hn => (hn (record_active out)).elim⟩
  · exact .selected rfl ⟨fun u h => (h (Subsingleton.elim u a)).elim,
      fun u _ => Subsingleton.elim u a⟩
  · refine ⟨r, hr, ha, hi, fun u => ?_⟩
    have hpol (p : Fin P) : r.policy p ⟨r.step.val, hi⟩ = u := Subsingleton.elim _ _
    have hmass : r.actionMass hi u = 1 := by
      simpa only [StepRecord.actionMass, hpol, if_true] using
        sub_eq_zero.mp (abs_nonpos_iff.mp vr.posterior.posterior_dist.2)
    simp [boxes, hmass]


theorem record_b_valid (out : ℕ → Option (Supplied (Fin E))) : (record out).BValidWithin 0 :=
  ((record out).valid_iff_validWithin_zero.mp (record_valid out)).upper.b

theorem lower_records_distinct : lowerRecord 0 ≠ lowerRecord 1 := by
  have v := (lowerRun 0).record_valid .one 1 zero_le_one ⟨_, (lowerState 0).property⟩
  have hc := lower_carry.2.1.1
  intro he
  have hsame : (lowerRecord 0).dAfter = (lowerRecord 0).dBefore := hc.symm.trans (congrArg TrialRecord.dBefore he).symm
  have hs := v.smoothed_dist 0 (lowerRun 0).estimate rfl
  have hz (s : Fin StateN) : (lowerRun 0).estimate s = 0 := by
    have h := sub_eq_zero.mp (abs_nonpos_iff.mp (v.learn_d s))
    change (lowerRecord 0).dAfter s = 1 * (lowerRecord 0).dBefore s + (lowerRun 0).estimate s at h
    rw [hsame, one_mul] at h
    linarith
  have ha := sub_eq_zero.mp (abs_nonpos_iff.mp hs.2)
  simp [hz] at ha


def concrete : LifecycleRecord I := record (fun _ => none)

theorem concrete_descends (t : Fin 2) :
    ∃ d, (lowerRecord t.val).dHanded = some d ∧
      ∀ s, d s = ∑ o, concrete.link.toState (concrete.whole o true) s *
        forecast (concrete.whole o) := by
  have hv : concrete.Valid := record_valid (fun _ => none)
  have hl : concrete.lower t = some (lowerRecord t.val) := record_lower (fun _ => none) t
  have hh : concrete.handedFor t = some (fun o => forecast (concrete.whole o)) :=
    record_handed (fun _ => none) t
  exact hv.descend t (lowerRecord t.val) _ hl hh

theorem concrete_lower_holds (t : Fin 2) :
    ∃ q d, concrete.lower t = some q ∧ q.dHanded = some d ∧
      d (stateEquiv (.holds, .notProbed)) + d (stateEquiv (.holds, .probed)) = 773/1036 :=
  ⟨lowerRecord t.val, _, record_lower (fun _ => none) t, lowerRecord_prior t.val, lower_holds t.val⟩

/-- One prepared record; singleton upper with one policy, so it does not exercise selection among
candidates, box dominance between distinct actions, or the cross-candidate effect of an answer
(existing plants cover those); ε = 0 with real-valued logs, so the cap is met trivially and this is
not evidence about the engine's tolerance. Live count 0 of 1. -/
theorem concrete_valid_certified :
    concrete.ValidCapped epsilonMax 0 ∧ Active concrete 1 ∧ CertifiedEnactment concrete ∧
      concrete.lower 0 = some (lowerRecord 0) ∧ concrete.lower 1 = some (lowerRecord 1) ∧
      TrialRecord.Carries (lowerRecord 0) (lowerRecord 1) :=
  ⟨⟨LifecycleClickRecordTol.declaredTol_zero, (concrete.valid_iff_validWithin_zero).mp (record_valid (fun _ => none))⟩,
    record_active (fun _ => none), record_certified (fun _ => none),
    record_lower (fun _ => none) 0, record_lower (fun _ => none) 1, lower_carry⟩


#print axioms lowerHabit
#print axioms linkedCount_pos
#print axioms stateProb_pos
#print axioms stateProb_sum
#print axioms forecast_nonneg
#print axioms forecast_sum
#print axioms rawKernel_pos
#print axioms live
#print axioms finiteG
#print axioms turnExists
#print axioms forecast_eq
#print axioms upperHabit
#print axioms lowerOk
#print axioms record_valid
#print axioms record_records
#print axioms record_active
#print axioms record_lower
#print axioms record_handed
#print axioms lower_carry
#print axioms observations_univ
#print axioms linkedCount_sum
#print axioms linkedForecast_eq
#print axioms linkedForecast_nonneg
#print axioms linkedForecast_sum
#print axioms forecast_holds
#print axioms hand_eq
#print axioms lowerRecord_prior
#print axioms lower_holds
#print axioms record_certified
#print axioms record_b_valid
#print axioms lower_records_distinct
#print axioms concrete_descends
#print axioms concrete_lower_holds
#print axioms concrete_valid_certified

end
end DarkTower.WarMachine.LifecycleJointFixture
