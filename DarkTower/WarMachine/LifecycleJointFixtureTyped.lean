import DarkTower.WarMachine.LifecycleJointFixture

/-! # Typed attachments to the prepared lifecycle record (J2)

One prepared record; singleton upper with one policy, so it does not exercise selection among
candidates, box dominance between distinct actions, or the cross-candidate effect of an answer
(existing plants cover those); ε = 0 with real-valued logs, so the cap is met trivially and this is
not evidence about the engine's tolerance. Live count 0 of 1.
-/

namespace DarkTower.WarMachine.LifecycleJointFixtureTyped

open scoped BigOperators
open DarkTower.AIF PolicyRollout PolicyPrecision ExactBeliefTrajectory OutsideKindRecord Modalities
open LifecycleJointFixture LifecycleClickLevel LifecycleCountSlice LifecycleCountSliceGeneral
  LifecycleCountSliceStart LifecycleCountSliceInstance LifecycleClickModel LifecycleClickModelD
  LifecycleClickRecordTol LifecycleClickTransitions LifecycleTurn LifecycleTurnModel LifecycleAnswerRuleRec LifecycleUpper
open LifecycleProperties (loopReading goodReturnClick goodReturnState goodReturnAction goodReturnRequest)
open LifecycleTurn.Examples (state operatorClick base operatorResidual)

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : NeZero L := ⟨by decide⟩
local instance : NeZero E := ⟨by decide⟩
local instance : NeZero S := ⟨by decide⟩

abbrev LowerStep := StepRecord PolicyN StateN ObservationN ActionN 1
abbrev Q := TrialRecord PolicyN StateN ObservationN ActionN 1
abbrev hₜ (t : ℕ) := (jointHand (lowerState t).val).dropOutside
abbrev Xₜ (t : ℕ) : ClickTrial := (lowerState t).val.trialOf β Nat.one_pos (some (hₜ t))

def incoming (t : ℕ) : Belief SliceState where
  p := fun s => (hₜ t).first.p (stateEquiv s)
  nonneg := fun s => (hₜ t).first.nonneg (stateEquiv s)
  sum_one := (stateEquiv.sum_comp _).trans (hₜ t).first.sum_one

private theorem scard : Fintype.card (Fin StateN) = 4 := by decide
private theorem ocard : Fintype.card (Fin ObservationN) = 12 := by decide
private theorem sliceCard : Fintype.card SliceState = 4 := by decide

private theorem zeroAbs {x y : ℝ} (h : |x-y| ≤ 0) : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp h)
private theorem distSum {n : ℕ} {p : Fin n → ℝ} (h : IsDist 0 p) : ∑ s, p s = 1 := zeroAbs h.2

section ActualSteps
variable {c : SliceTables} {h : HandedDown (Fin StateN)} (r : ClickRun c β h)
local notation "RR" => r.record ForgetRates.one 1 zero_le_one
local notation "XX" => c.trialOf β Nat.one_pos (some h)

theorem steps (t : Fin 2) {z : LowerStep} (hz : (RR).step t = some z) :
    z.A = (XX).gen.model.A ∧ z.B = (XX).gen.model.B ∧ z.D = (XX).gen.model.q₀ ∧
      (∀ n o, z.C n o = (XX).gen.C.mass n.val o) ∧
      (∀ p, (z.E p).value = c.e.weight (policyEquiv p)) ∧ z.policy = policyEquiv := by
  change ((c.softRunRecord β Nat.one_pos policyEquiv r.stopped
    (PointReceipts.vector (startReceipts r.cell)) (PointReceipts.vector_nonneg _)
    r.out .one 1 zero_le_one).step t).map _ = some z at hz
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨_, rfl⟩ := c.eq_of_softRunRecord_step β Nat.one_pos policyEquiv r.stopped
    (PointReceipts.vector (startReceipts r.cell)) (PointReceipts.vector_nonneg _)
    r.out .one 1 zero_le_one ha
  obtain ⟨b, act, hand, he⟩ := c.softRunStep_eq β Nat.one_pos policyEquiv r.stopped r.out t
  rw [he]
  exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, rfl⟩

theorem obs_one {z : LowerStep} (hz : (RR).step 1 = some z) : z.obs = r.cell :=
  c.pointRunRecord_obs_said β Nat.one_pos policyEquiv (startReceipts r.cell) r.stopped
    r.out .one 1 zero_le_one 1 rfl hz

end ActualSteps

private theorem v (t : ℕ) : (lowerRecord t).Valid 0 :=
  (lowerRun t).record_valid .one 1 zero_le_one ⟨_, (lowerState t).property⟩

private theorem step_exists (t : ℕ) (j : Fin 2) : ∃ s, (lowerRecord t).step j = some s := by
  apply Option.isSome_iff_exists.mp
  apply ((v t).step_iff j).mpr
  change j ≤ (1 : Fin 2)
  exact Fin.le_def.mpr (by omega)

private def row (t : ℕ) (j : Fin 2) : LowerStep := Classical.choose (step_exists t j)
private theorem row_eq (t : ℕ) (j : Fin 2) : (lowerRecord t).step j = some (row t j) :=
  Classical.choose_spec (step_exists t j)

private theorem rcv_zero (t : ℕ) : (lowerRecord t).rcv 0 = some .nothing :=
  (lowerRun t).record_rcv_zero .one 1 zero_le_one
private theorem rcv_one (t : ℕ) : (lowerRecord t).rcv 1 = some (.said lowCell) :=
  (lowerRun t).record_rcv_one .one 1 zero_le_one
private theorem beforeV (t : ℕ) : (row t 0).ValidRcv .nothing 0 :=
  (v t).before 0 _ _ (by change (0 : Fin 2) < 1; decide) (row_eq t 0) (rcv_zero t)
private theorem stopV (t : ℕ) : (row t 1).ValidAtStop (.said lowCell) 0 :=
  (v t).atStop _ _ (row_eq t 1) (rcv_one t)

private def ret : Fin PolicyN := policyEquiv.symm LifecycleJointFixture.returnPolicy
private def aRet : Fin ActionN := actionEquiv .returnToOperator
private def uniform4 : Fin StateN → ℝ := fun _ => 1/4

private theorem rawB0 (u : Fin ActionN) (s s' : Fin StateN) : (lowerState 0).val.b u s s' = 1 := by
  change LifecycleCountSlice.bCount lowerCounts _ _ _ = _
  simp [LifecycleCountSlice.bCount, lowerCounts]

private theorem firstB (u : Fin ActionN) (s s' : Fin StateN) :
    (Xₜ 0).gen.model.B u s s' = 1/4 := by
  change (lowerState 0).val.model.B u s s' = _
  rw [Concentrations.model_B]
  simp only [rawB0, Finset.sum_const, Finset.card_univ, scard, nsmul_eq_mul]; norm_num

private theorem firstA (s : Fin StateN) (o : Fin ObservationN) :
    (Xₜ 0).gen.model.A s o = 1/12 := by
  have ha (s : Fin StateN) (o : Fin ObservationN) : (lowerState 0).val.a.conc o s = 1 := by
    change LifecycleCountSlice.aCount lowerCounts _ _ = _
    unfold LifecycleCountSlice.aCount
    split <;> simp [lowerCounts]
  change (lowerState 0).val.model.A s o = _
  rw [Concentrations.model_A]
  simp only [ha, Finset.sum_const, Finset.card_univ, ocard, nsmul_eq_mul]; norm_num

private theorem rowPrior (t : ℕ) (p : Fin PolicyN) :
    (row t 0).priorUnder p = some (hₜ t).first.p := by
  have hi : (row t 0).step.val = 0 := congrArg Fin.val ((v t).index 0 _ (row_eq t 0))
  have hb := ((row t 0).beliefValidRcv_nothing 0).mp (beforeV t).belief
  exact (hb.first hi p).1.trans (congrArg some (((v t).handed_D _ (lowerRecord_prior t)).2 _ _ (row_eq t 0)))

private theorem terminalBelief (t : ℕ)
    (hB : ∀ u s s', (Xₜ t).gen.model.B u s s' = 1/4)
    (z : ℝ) (hz : 0 < z) (hA : ∀ s, (Xₜ t).gen.model.A s lowCell = z)
    (p : Fin PolicyN) : (row t 1).belief p = some uniform4 := by
  let r₀ := row t 0
  let r₁ := row t 1
  let d := (hₜ t).first.p
  have hb0 : r₀.belief p = some d := by
    rw [((r₀.beliefValidRcv_nothing 0).mp (beforeV t).belief).belief_eq]
    exact rowPrior t p
  have hbr := (steps (lowerRun t) 0 (row_eq t 0)).2.1
  obtain ⟨pr, hpr, he⟩ := (v t).chain_some 0 (by decide) r₀ r₁ (row_eq t 0) (row_eq t 1) p d hb0
  have hu : pr = uniform4 := by
    funext s
    have hh := zeroAbs (he s).1
    rw [hbr] at hh
    simp only [hB, ← Finset.sum_mul, d, (hₜ t).first.sum_one, one_mul] at hh
    exact hh
  subst pr
  have hb : r₁.BeliefValidWith (fun s => r₁.A s lowCell) 0 := (stopV t).belief
  have hAr : r₁.A = (Xₜ t).gen.model.A := (steps (lowerRun t) 1 (row_eq t 1)).1
  have hEv : StepRecord.evidenceWith (fun s => r₁.A s lowCell) uniform4 = z := by
    simp only [StepRecord.evidenceWith, hAr, hA, uniform4, Finset.sum_const, Finset.card_univ,
      scard, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp ((hb.belief_iff p).mpr
    ⟨uniform4, hpr, hEv.symm ▸ hz⟩)
  have hb'' : b = uniform4 := by
    funext s
    rw [zeroAbs (hb.bayes p _ _ hpr hb' s), hEv, hAr, hA, uniform4]
    field_simp
  exact hb'' ▸ hb'

private theorem uniformBelief0 (p : Fin PolicyN) : (row 0 1).belief p = some uniform4 :=
  terminalBelief 0 firstB (1/12) (by norm_num) (fun s => firstA s lowCell) p

private theorem terminalSmooth0 (s : Fin StateN) : (lowerRecord 0).smoothedAt 1 s = 1/4 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (((v 0).smoothed_iff 1).mpr le_rfl)
  have he := zeroAbs ((v 0).smoothed_stop _ _ (row_eq 0 1) hb s)
  have hsum := distSum (stopV 0).posterior.posterior_dist
  have hEst := zeroAbs ((stopV 0).estimate s)
  rw [TrialRecord.smoothedAt, hb]
  change b s = 1/4
  rw [he, hEst]
  simp only [StepRecord.beliefMass, uniformBelief0, uniform4, ← Finset.sum_mul, hsum, one_mul]

private theorem nextAcounts (o : Fin ObservationN) (s : Fin StateN) :
    (lowerState 1).val.a.conc o s = 1 + if o = lowCell then 1/4 else 0 := by
  obtain ⟨w, hw⟩ := (v 0).whole_present
  have hw' : w = { aBefore := fun s o => (lowerState 0).val.a.conc o s,
                    aAfter := fun s o => (lowerState 1).val.a.conc o s,
                    cBefore := (lowerState 0).val.c,
                    cAfter := (lowerState 1).val.c } := Option.some.inj hw.symm
  have hl := zeroAbs ((v 0).learn_a w hw s o)
  rw [hw'] at hl
  have ha : (lowerState 0).val.a.conc o s = 1 := by
    change LifecycleCountSlice.aCount lowerCounts (observationEquiv.symm o) (stateEquiv.symm s) = _
    unfold LifecycleCountSlice.aCount
    split <;> simp [lowerCounts]
  have hv0 : (lowerRecord 0).vecAt 0 o = 0 := by simp [TrialRecord.vecAt, rcv_zero, Rcv.vec]
  have hv1 : (lowerRecord 0).vecAt 1 o = if o = lowCell then 1 else 0 := by
    simp [TrialRecord.vecAt, rcv_one, Rcv.vec]
  change _ = 1 * (lowerState 0).val.a.conc o s + 1 *
    ∑ t : Fin 2, (lowerRecord 0).vecAt t o * (lowerRecord 0).smoothedAt t s at hl
  rw [ha, Fin.sum_univ_two, hv0, hv1, terminalSmooth0] at hl
  split_ifs at hl ⊢ <;> simpa using hl

private def aqRaw (t : Fin 2) (o : Fin ObservationN) : ℚ :=
  if t = 0 then 1 else 1 + if o = lowCell then 1/4 else 0
private def aq (t : Fin 2) (o : Fin ObservationN) : ℚ := aqRaw t o / ∑ i, aqRaw t i

private theorem aCast (t : Fin 2) (s : Fin StateN) (o : Fin ObservationN) :
    (aq t o : ℝ) = (Xₜ t.val).gen.model.A s o := by
  have ha (i : Fin ObservationN) : (aqRaw t i : ℝ) = (lowerState t.val).val.a.conc i s := by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> decide
    · rw [show aqRaw (0 : Fin 2) i = 1 by simp [aqRaw]]
      push_cast
      symm
      change LifecycleCountSlice.aCount lowerCounts (observationEquiv.symm i) (stateEquiv.symm s) = _
      unfold LifecycleCountSlice.aCount
      split <;> simp [lowerCounts]
    · rw [show aqRaw (1 : Fin 2) i = 1 + (if i = lowCell then 1/4 else 0) by simp [aqRaw]]
      change _ = (lowerState 1).val.a.conc i s
      rw [nextAcounts]
      split_ifs <;> norm_num
  change _ = (lowerState t.val).val.model.A s o
  rw [Concentrations.model_A]
  simp [aq, ha]

private theorem aPos (t : Fin 2) : 0 < (aq t lowCell : ℝ) := by
  rw [aCast t (0 : Fin StateN)]
  exact (lowerState t.val).val.trial_A_pos β Nat.one_pos _ _

section RecordedBelief
variable {c : SliceTables} {h : HandedDown (Fin StateN)} (r : ClickRun c β h)
local notation "RR" => r.record ForgetRates.one 1 zero_le_one
local notation "XX" => c.trialOf β Nat.one_pos (some h)
local notation "stream" => PointReceipts.vector (startReceipts r.cell)

private theorem recordedBelief (j : Fin 2) {z : LowerStep} (hz : (RR).step j = some z) (p : Fin PolicyN) :
    z.belief p = ((XX).softBeliefUnder (XX).gen.model.A (XX).gen.model.A_nonneg stream
      (policyEquiv p) j.val).map (·.p) := by
  change ((c.softRunRecord β Nat.one_pos policyEquiv r.stopped stream
    (PointReceipts.vector_nonneg _) r.out .one 1 zero_le_one).step j).map _ = some z at hz
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨_, rfl⟩ := c.eq_of_softRunRecord_step β Nat.one_pos policyEquiv r.stopped
    stream (PointReceipts.vector_nonneg _) r.out .one 1 zero_le_one ha
  obtain ⟨b, act, hand, he⟩ := c.softRunStep_eq β Nat.one_pos policyEquiv r.stopped r.out j
  rw [he]
  rfl
end RecordedBelief

private theorem individualSmooth0 (p : Policy (Fin ActionN) 1) (s : Fin StateN) :
    (Xₜ 0).softSmoothedMassUpTo (Xₜ 0).gen.model.A
      (PointReceipts.vector (startReceipts lowCell)) 1 p 1 s = 1/4 := by
  let q := policyEquiv.symm p
  have h := (recordedBelief (lowerRun 0) 1 (row_eq 0 1) q).symm.trans (uniformBelief0 q)
  change ((Xₜ 0).softBeliefUnder (Xₜ 0).gen.model.A (Xₜ 0).gen.model.A_nonneg
    (PointReceipts.vector (startReceipts lowCell)) (policyEquiv (policyEquiv.symm p)) 1).map _ = _ at h
  rw [policyEquiv.apply_symm_apply] at h
  obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
  rw [(Xₜ 0).softSmoothedMassUpTo_self_of_some _ _ _ p 1 s hb, he]
  rfl

private theorem nextBrow (u : Fin ActionN) (s s' : Fin StateN) :
    (lowerState 1).val.b u s s' = (lowerState 1).val.b u s 0 := by
  let c := (lowerState 0).val
  let K := (Xₜ 0).gen.model.A
  let ξ := PointReceipts.vector (startReceipts lowCell)
  change 1 * c.b u s s' + 1 * (Xₜ 0).softTransitionCountUpTo K _ ξ β 1 u s s' =
    1 * c.b u s 0 + 1 * (Xₜ 0).softTransitionCountUpTo K _ ξ β 1 u s 0
  have hb : ∀ j, c.b u s j = 1 := rawB0 u s
  simp only [hb, Trial.softTransitionCountUpTo, Finset.range_one, Finset.sum_singleton,
    Nat.zero_add, K, ξ, individualSmooth0]

private theorem allB (t : Fin 2) (u : Fin ActionN) (s s' : Fin StateN) :
    (Xₜ t.val).gen.model.B u s s' = 1/4 := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  · exact firstB u s s'
  · change (lowerState 1).val.model.B u s s' = _
    rw [Concentrations.model_B]
    simp only [nextBrow, Finset.sum_const, Finset.card_univ, scard, nsmul_eq_mul]
    push_cast
    field_simp [ne_of_gt ((lowerState 1).val.b_pos u s 0)]

private theorem bothBeliefs (t : Fin 2) (p : Fin PolicyN) : (row t.val 1).belief p = some uniform4 :=
  terminalBelief t.val (allB t) (aq t lowCell) (aPos t) (fun s => (aCast t s lowCell).symm) p

private theorem E0_other (p : Fin PolicyN) (hp : p ≠ ret) : (lowerRecord 0).eBefore p = 0 := by
  have he : policyEquiv p ≠ LifecycleJointFixture.returnPolicy := by
    intro h
    exact hp (policyEquiv.injective (h.trans (policyEquiv.apply_symm_apply _).symm))
  change (if policyEquiv p = LifecycleJointFixture.returnPolicy then (1 : ℝ) else 0) = 0
  simp [he]

private theorem posterior_zero {r : LowerStep} {p : Fin PolicyN}
    (h : r.PosteriorValid 0) (he : (r.E p).value = 0) : r.posterior p = 0 := by
  apply h.posterior_none
  cases hlog : r.logPosterior p with
  | none => rfl
  | some l =>
    have H := (h.logPosterior_iff p).mp (by simp [hlog])
    exact ((not_lt_of_ge he.le) H.2).elim

private theorem sparse (t : Fin 2) (p : Fin PolicyN) (hp : p ≠ ret) :
    (lowerRecord t.val).eBefore p = 0 := by
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  · exact E0_other p hp
  · have hz := E0_other p hp
    have he := (v 0).model_E 1 _ (row_eq 0 1) p
    have he' := posterior_zero (stopV 0).posterior (he.trans hz)
    have hh := zeroAbs ((v 0).learn_e _ (row_eq 0 1) p)
    change (lowerRecord 0).eAfter p = 1 * (lowerRecord 0).eBefore p + 1 * (row 0 1).posterior p at hh
    change (lowerRecord 1).eBefore p = 0
    rw [lower_carry.2.1.2, hh, hz, he']
    norm_num

private theorem mass (t : Fin 2) (ht : (row t.val 0).step.val < 1) (u : Fin ActionN) :
    (row t.val 0).actionMass ht u = if u = aRet then 1 else 0 := by
  have hs := distSum (beforeV t.val).posterior.posterior_dist
  have hp0 (p : Fin PolicyN) (hp : p ≠ ret) : (row t.val 0).posterior p = 0 :=
    posterior_zero (beforeV t.val).posterior (((v t.val).model_E 0 _ (row_eq t.val 0) p).trans (sparse t p hp))
  have hret : (row t.val 0).posterior ret = 1 := by
    rw [← hs]
    exact (Finset.sum_eq_single ret (fun _ _ => hp0 _) (by simp)).symm
  unfold StepRecord.actionMass
  rw [Finset.sum_eq_single ret]
  · rw [hret, (steps (lowerRun t.val) 0 (row_eq t.val 0)).2.2.2.2.2]
    unfold ret
    rw [policyEquiv.apply_symm_apply]
    change (if aRet = u then (1 : ℝ) else 0) = _
    by_cases h : u = aRet <;> simp [h, eq_comm (a := aRet)]
  · intro p _ hp
    rw [hp0 p hp]
    split <;> rfl
  · simp

private theorem ret_action (t : Fin 2) : (row t.val 0).action = some aRet := by
  have hi : (row t.val 0).step.val < 1 := by rw [(v t.val).index 0 _ (row_eq t.val 0)]; decide
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((beforeV t.val).action.action_iff.mpr hi)
  have hh := (beforeV t.val).action.most hi a ha aRet
  rw [mass, mass, if_pos rfl, add_zero] at hh
  split_ifs at hh with he
  · exact he ▸ ha
  · norm_num at hh

private def beforeQ : ℚ := 773/1036
private def afterQ (_ : Fin 2) : ℚ := 1/2

def facts (t : Fin 2) : LifecycleClickFacts :=
  let before := { goodReturnState with claimBelief := (state beforeQ 10).claimBelief }
  let after := { goodReturnState with claimBelief := (state (afterQ t) 10).claimBelief }
  { goodReturnClick with
    before := before
    after := after
    outcome := .operatorReturn "r" goodReturnRequest after }

def clickRecord (t : Fin 2) : ClickRecord where
  facts := facts t
  step := 1
  policy := ret
  stateIndex := id
  actionIndex := id
  observationIndex := id
  policyOf := policyEquiv
  trialRecord := lowerRecord t.val

def clickModel (t : ℕ) : ClickModel where
  A := fun s o => (Xₜ t).gen.model.A (stateEquiv s) (observationEquiv o)
  A_nonneg := fun _ _ => (Xₜ t).gen.model.A_nonneg _ _
  A_rowsum := fun s => (observationEquiv.sum_comp _).trans ((Xₜ t).gen.model.A_colsum (stateEquiv s))
  B := fun u s s' => (Xₜ t).gen.model.B (actionEquiv u) (stateEquiv s) (stateEquiv s')
  B_nonneg := fun _ _ _ => (Xₜ t).gen.model.B_nonneg _ _ _
  B_rowsum := fun u s => (stateEquiv.sum_comp _).trans ((Xₜ t).gen.model.B_rowsum (actionEquiv u) (stateEquiv s))

private theorem tables (t : Fin 2) : RationalDecisionTables (clickRecord t) := by
  refine ⟨fun _ o => aq t o, fun _ _ _ => 1/4, ?_⟩
  intro j r hr
  have h := steps (lowerRun t.val) j hr
  constructor
  · intro s o
    rw [h.1]
    exact aCast t s o
  · intro u s s'
    rw [h.2.1, allB t]
    norm_num

private theorem priorMarg (t : Fin 2) : holdsMass (incoming t.val).p = beforeQ := by
  change (hₜ t.val).first.p (stateEquiv (.holds, .probed)) +
    (hₜ t.val).first.p (stateEquiv (.holds, .notProbed)) = (beforeQ : ℝ)
  rw [add_comm, lower_holds]
  norm_num [beforeQ]

private abbrev StateOf (t : ClaimTruth) (p : Probe) := stateEquiv (t, p)
private abbrev ObservationOf (v : Option ObservationValue) (c : CostBucket) := observationEquiv (v, c)

private theorem correspondence (t : Fin 2) :
    ModelCorrespondenceRec StateOf ObservationOf actionEquiv (clickRecord t) (clickModel t.val) := by
  intro j r _ hr
  have h := steps (lowerRun t.val) j hr
  constructor
  · intros; rw [h.1]; rfl
  · intros; rw [h.2.1]; rfl

private theorem represents (t : Fin 2) :
    ModelRecordRepresentsTrialWithinD 0 (Xₜ t.val) StateOf ObservationOf actionEquiv (clickRecord t) := by
  refine ⟨0, row t.val 0, row t.val 1, rfl, Function.bijective_id, Function.bijective_id,
    Function.bijective_id, policyEquiv.bijective, row_eq _ _, row_eq _ _, rcv_zero _, ?_,
    ret_action t, ?_, ?_, ?_⟩
  · have ho := obs_one (lowerRun t.val) (row_eq t.val 1)
    rw [ho]
    exact rcv_one _
  · intro r hr
    have h (j : Fin 2) (hr' : r = row t.val j) := steps (lowerRun t.val) j (hr'.symm ▸ row_eq t.val j)
    obtain ⟨hA,hB,hD,hC,hE,hP⟩ := hr.elim (h 0) (h 1)
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
    · simp [clickRecord, hA]
    · simp [clickRecord, hB]
    · simp [clickRecord, hD]
    · simp [clickRecord, hC]
    · simp [clickRecord, hE, Concentrations.trialOf_E]
    · simp [clickRecord, hP]
  · refine ⟨(hₜ t.val).first.p, rowPrior _ _, ?_⟩
    simpa [clickRecord, facts, goodReturnClick, goodReturnAction, StateOf, state,
      LifecycleAction.residual, holdsMass, incoming] using priorMarg t
  · refine ⟨obs_one (lowerRun t.val) (row_eq t.val 1), fun _ => ⟨uniform4, bothBeliefs t ret, ?_⟩⟩
    norm_num [clickRecord, uniform4, facts, goodReturnClick, goodReturnAction,
      LifecycleAction.residual, state, afterQ]

private theorem modelUpdate (t : Fin 2) :
    ∃ q, bayesUpdate (forwardModelD (clickModel t.val) (incoming t.val))
      ((clickModel t.val).B .returnToOperator) ((clickModel t.val).B_nonneg _)
      (none, .low) (incoming t.val) = some q ∧ ∀ s, q.p s = 1/4 := by
  let m := clickModel t.val
  let d := incoming t.val
  let f := forwardModelD m d
  let a : ℝ := aq t lowCell
  let o : SliceObservation := (none, .low)
  have hB (s s' : SliceState) : m.B .returnToOperator s s' = 1/4 :=
    allB t _ _ _
  have hA (s : SliceState) : f.A s o = a := (aCast t (stateEquiv s) lowCell).symm
  have hp (s : SliceState) : predictedState (m.B .returnToOperator) d.p s = 1/4 := by
    simp only [predictedState, hB, ← Finset.mul_sum, d.sum_one, mul_one]
  have hZ : observationProbability f.A (m.B .returnToOperator) o d.p = a := by
    simp only [observationProbability, hA, hp, Finset.sum_const, Finset.card_univ, sliceCard, nsmul_eq_mul]
    push_cast
    ring
  have ha : a ≠ 0 := (aPos t).ne'
  have he : exactUpdate f.A (m.B .returnToOperator) o d.p = some (fun _ => 1/4) := by
    unfold exactUpdate
    rw [hZ, if_neg ha]
    congr 1
    funext s
    rw [hA, hp]
    field_simp
  have hb := bayesUpdate_p f (m.B .returnToOperator) (m.B_nonneg _) o d
  rw [exactBeliefUpdate_def, he] at hb
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨q, hq, congrFun hq'⟩

private theorem after_bounded (t : Fin 2) : ClaimBeliefsBounded (facts t).after := by
  intro id
  by_cases hn : id = "r" <;> norm_num [facts, state, afterQ, hn]
private theorem before_bounded (t : Fin 2) : ClaimBeliefsBounded (facts t).before := by
  intro id
  by_cases hn : id = "r" <;> norm_num [facts, state, beforeQ, hn]

private theorem adapter (t : Fin 2) : ModelAdapterConsistentD ⟨facts t, clickModel t.val⟩ (incoming t.val) := by
  refine ⟨?_, LiveField.Examples.good_accepted, before_bounded t, after_bounded t, ?_, ?_, ?_, ?_⟩
  · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor,
      facts, goodReturnClick, loopReading, LiveField.Examples.pinA]⟩
  · norm_num [StepCostValid, facts, goodReturnClick, operatorClick, base]
  · simp [BoundaryValid, facts, goodReturnClick, goodReturnAction, operatorClick, base, goodReturnState]
    exact LegalPhaseMove.stay _
  · change OutcomeObligations (facts t) ∧ ClaimBeliefsBounded (facts t).before ∧
      ClaimBeliefsBounded (facts t).after ∧ ModelClaimBeliefTransitionD ⟨facts t, clickModel t.val⟩ (incoming t.val)
    refine ⟨?_, before_bounded t, after_bounded t, ?_⟩
    · simp [OutcomeObligations, facts, goodReturnClick, goodReturnAction, goodReturnRequest,
        goodReturnState, operatorClick, base, OperatorReturnValid, loopReading, state, operatorResidual]
    · obtain ⟨q, hq, he⟩ := modelUpdate t
      refine ⟨?_, q, hq, ?_, ?_⟩
      · simpa [facts, goodReturnClick, goodReturnAction, LifecycleAction.residual, state] using priorMarg t
      · norm_num [holdsMass, he, facts, goodReturnClick, goodReturnAction,
          LifecycleAction.residual, state, afterQ]
      · intro id h
        have hn : id ≠ "r" := h
        simp [facts, state, hn]
  · simp [RuledClauses, facts, goodReturnClick, goodReturnAction, goodReturnState, operatorClick,
      base, state, operatorResidual]

private def pointBoxes : ActionBoxes ActionN := by
  let p := fun u => if u = aRet then (1 : ℚ) else 0
  exact ⟨p, p, fun _ => le_rfl, false, by simp⟩
private theorem boxes_valid : pointBoxes.Certified (some aRet) := by
  apply ActionBoxes.Certified.selected rfl
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · simp [pointBoxes, hu]
  · by_contra hn
    have h := hu aRet (Ne.symm hn)
    norm_num [pointBoxes, hn] at h

private theorem certified (t : Fin 2) : CertifiedClick (clickRecord t) pointBoxes := by
  have hi : (row t.val 0).step.val < 1 := by rw [(v t.val).index 0 _ (row_eq t.val 0)]; decide
  refine ⟨⟨row t.val 0, aRet, row_eq _ _, ret_action t, hi, boxes_valid⟩, ?_⟩
  intro r hr ht u
  have he : r = row t.val 0 := Option.some.inj (hr.symm.trans (row_eq t.val 0))
  subst r
  rw [mass]
  by_cases hu : u = aRet <;> simp [pointBoxes, hu]

def typedClick (t : Fin 2) : TypedClickRec (Xₜ t.val) 0 where
  record := clickRecord t
  rational := tables t
  step := rfl
  index := rfl
  model := clickModel t.val
  incoming := incoming t.val
  handedModel := ⟨_, lowerRecord_prior t.val, fun _ => rfl⟩
  adapter := adapter t
  correspondence := correspondence t
  represents := represents t
  valid := v t.val
  cap := declaredTol_zero
  boxes := pointBoxes
  certified := certified t

abbrev trial : Trials concrete := fun t _ => Xₜ t.val

def field : UpperField I Unit Unit where
  mission := fun _ => ()
  residual := fun _ => "r"
  benefit := fun _ => ()
  benefitLinkPath := fun _ => "prepared-benefit"
  benefitLinkHash := fun _ => "prepared-benefit-hash"

def setup : LifecycleUpperTransitions.Setup I Unit Unit where
  counts := counts
  field := field
  β := β
  η := 1
  hη := zero_le_one
  ρ := .one
  score := fun _ => 1
  bound := 0
  lowerβ := β
  lowerρ := .one
  lowerη := 1
  lowerη_nonneg := zero_le_one

/-- The outside vector does not change these two lower records: it is read by
this upper run, not supplied as either lower click's `.said` observation. -/
def typedStepsFor (out : ℕ → Option (Supplied (Fin E))) :
    TypedStepsRec field 0 (record out) (fun t _ => Xₜ t.val) where
  valid := (record out).valid_iff_validWithin_zero.mp (record_valid out)
  cap := declaredTol_zero
  click := fun t _ => typedClick t
  stored_lower := fun t _ => record_lower out t
  handed := fun t _ => lowerRecord_prior t.val
  chosen := fun ht => by
    obtain ⟨u, bs, he, hc, hen⟩ := (record_certified out).1 ht
    exact ⟨u, bs, he, hc, hen, rfl⟩

/-- Even when the prepared upper carries an outside receipt, each attachment
uses exactly the lower record already stored by that upper run. -/
theorem typed_for_exact_slot (out : ℕ → Option (Supplied (Fin E))) (t : Fin 2)
    (ht : Active (record out) t) :
    ((typedStepsFor out).click t ht).record.trialRecord = lowerRecord t.val := rfl

/-- One prepared record; singleton upper with one policy, so it does not exercise selection among
candidates, box dominance between distinct actions, or the cross-candidate effect of an answer
(existing plants cover those); ε = 0 with real-valued logs, so the cap is met trivially and this is
not evidence about the engine's tolerance. Live count 0 of 1. -/
def typedSteps : TypedStepsRec field 0 concrete trial := typedStepsFor (fun _ => none)

theorem concrete_execution (ht : Active concrete 1) :
    ∃ u, Nonempty (ExecutionRec setup (trial 1 ht) 0 concrete (lowerRecord 1) u) :=
  typedSteps.toExecutionRec setup ht

theorem actual_distinct_slots (h₀ : Active concrete 0) (h₁ : Active concrete 1) :
    concrete.lower 0 = some (typedSteps.click 0 h₀).record.trialRecord ∧
    concrete.lower 1 = some (typedSteps.click 1 h₁).record.trialRecord ∧
    (typedSteps.click 0 h₀).record.trialRecord ≠ (typedSteps.click 1 h₁).record.trialRecord :=
  ⟨typedSteps.stored_lower 0 h₀, typedSteps.stored_lower 1 h₁, lower_records_distinct⟩

/-- At the learned slot the likelihood changes, even though both resulting
holds marginals are exactly one half. -/
theorem low_likelihoods (s : Fin StateN) :
    (Xₜ 0).gen.model.A s lowCell = 1/12 ∧ (Xₜ 1).gen.model.A s lowCell = 5/49 := by
  refine ⟨firstA s lowCell, ?_⟩
  change (Xₜ ((1 : Fin 2).val)).gen.model.A s lowCell = _
  rw [← aCast (1 : Fin 2) s lowCell]
  have h (o : Fin ObservationN) : aqRaw 1 o = 1 + if o = lowCell then 1/4 else 0 := by
    simp [aqRaw]
  have hs : ∑ o, aqRaw 1 o = (49/4 : ℚ) := by
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ocard, nsmul_eq_mul]
    norm_num
  rw [aq, hs, h, if_pos rfl]
  norm_num

/-- For either slot, read the posterior of the very policy stored in that
click's terminal record, not a representative state or the other slot. -/
theorem stored_after (t : Fin 2) (ht : Active concrete t) :
    ∃ r p, (typedSteps.click t ht).record.trialRecord.step 1 = some r ∧
      r.belief (typedSteps.click t ht).record.policy = some p ∧
      p (stateEquiv (.holds, .probed)) + p (stateEquiv (.holds, .notProbed)) = (1/2 : ℝ) ∧
      ((typedSteps.click t ht).record.facts.after.claimBelief "r" : ℝ) = 1/2 := by
  refine ⟨row t.val 1, uniform4, row_eq t.val 1, bothBeliefs t ret, ?_, ?_⟩
  · norm_num [uniform4]
  · change ((state (afterQ t) 10).claimBelief "r" : ℝ) = 1/2
    norm_num [state, afterQ]

/-- Discharge U1's exact descent theorem against J1's numbered hand-down and
linked forecast, separately at each active upper slot. -/
theorem before_from_descent (t : Fin 2) (ht : Active concrete t) :
    ((typedSteps.click t ht).record.facts.before.claimBelief
      (typedSteps.click t ht).record.facts.selectedAction.residual : ℝ) = 773/1036 := by
  let d := fun o => forecast (concrete.whole o)
  have hd : concrete.handedFor t = some d := record_handed (fun _ => none) t
  obtain ⟨d', hd', he⟩ := typedSteps.handed_descent t ht
  have hj : d' = d := Option.some.inj (hd'.symm.trans hd)
  subst d'
  have hex (i : Fin StateN) : (trial t ht).gen.model.q₀ i =
      ∑ o, concrete.link.toState (concrete.whole o true) i * d o := zeroAbs (he i)
  have hrows (s : SliceState) :
      (∑ o, concrete.link.toState (concrete.whole o true)
        ((typedSteps.click t ht).record.stateIndex (stateEquiv s)) * d o) =
      ∑ o, toLowerState counts o s * linkedForecast o := by
    change (∑ o, concrete.link.toState (concrete.whole o true) (stateEquiv s) * d o) = _
    rw [← hex (stateEquiv s)]
    exact hand_eq (lowerState t.val).val s
  have hP (o : UpperObservation I) : 0 ≤ linkedForecast o :=
    marginal_nonneg ((LifecycleJointFixture.X).gen.model.A_nonneg 0) true _
  have hSum : ∑ o, linkedForecast o = 1 := by
    unfold linkedForecast
    rw [Equiv.sum_comp]
    exact (marginal_sum forecast true).trans ((LifecycleJointFixture.X).gen.model.A_colsum 0)
  have hb : (((3/4 : ℚ)) : ℝ) = predictedHolds linkedForecast := by rw [forecast_holds]; norm_num
  have h := typedSteps.before_of_exact_descent t ht counts linkedForecast (3/4) hP hSum hb hd hex hrows
  calc
    _ = _ := h
    _ = _ := by norm_num [counts]


#print axioms scard
#print axioms ocard
#print axioms sliceCard
#print axioms zeroAbs
#print axioms distSum
#print axioms steps
#print axioms obs_one
#print axioms v
#print axioms step_exists
#print axioms row_eq
#print axioms rcv_zero
#print axioms rcv_one
#print axioms beforeV
#print axioms stopV
#print axioms rawB0
#print axioms firstB
#print axioms firstA
#print axioms rowPrior
#print axioms terminalBelief
#print axioms uniformBelief0
#print axioms terminalSmooth0
#print axioms nextAcounts
#print axioms aCast
#print axioms aPos
#print axioms recordedBelief
#print axioms individualSmooth0
#print axioms nextBrow
#print axioms allB
#print axioms bothBeliefs
#print axioms E0_other
#print axioms posterior_zero
#print axioms sparse
#print axioms mass
#print axioms ret_action
#print axioms tables
#print axioms priorMarg
#print axioms correspondence
#print axioms represents
#print axioms modelUpdate
#print axioms after_bounded
#print axioms before_bounded
#print axioms adapter
#print axioms boxes_valid
#print axioms certified
#print axioms typed_for_exact_slot
#print axioms concrete_execution
#print axioms actual_distinct_slots
#print axioms low_likelihoods
#print axioms stored_after
#print axioms before_from_descent

end
end DarkTower.WarMachine.LifecycleJointFixtureTyped
