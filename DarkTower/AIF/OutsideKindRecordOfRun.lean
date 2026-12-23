import DarkTower.AIF.OutsideKindRecord
import DarkTower.AIF.ReindexSoftInput
import DarkTower.AIF.ReindexObservations

/-! Record a supplied optional-outside run. `upper` records the upper data
and active estimates and receipts; `assemble` fills just the lower slots,
retaining the original step-one enactment witness when present. -/

namespace DarkTower.AIF.OutsideKindRecordOfRun

set_option linter.unusedSectionVars false

open scoped BigOperators
open OutsideKindEnactedB OutsideKindRecord PolicyRollout PolicyPrecision Modalities

variable {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE] [NeZero nS] [NeZero nO]
  {lower : Level (Fin n₁)} {O₀ : Type} [Fintype O₀] [DecidableEq O₀]
  {K : Setup lower (Fin nL) (Fin nE) (Fin nS) (Fin nU) O₀}
  {c : State lower (Fin nS) (Fin nU) (Fin nL) (Fin nE)} {h : HandedDown (Fin nS)}
  (R : Run K c h) (whole : Fin nO ≃ Joint nL nE) (pol : Fin nP ≃ Policy (Fin nU) 1)

local notation "X" => StoppingUpper.trialFrom (Setup.upper K (Prod.fst c)) (Prod.fst (Prod.fst c)) h
local notation "J" => outsideJoinOptional (S₂ := Fin nS) K.link
local notation "κ" => Join.kernel J (ForwardModel.A (GenerativeModel.model (Trial.gen X)))
local notation "hκ" => Join.kernel_nonneg J _ (ForwardModel.A_nonneg (GenerativeModel.model (Trial.gen X)))
local notation "ξ" => fun t => Join.up J (StoppedDeepRunOver.passedState (Run.stock R) t)
local notation "ξcut" => fun t => Join.up J (StoppedDeepRunOver.passedTo (Run.stock R) t)

noncomputable def tags (nL nE : ℕ) : Fin (Fintype.card (Tagged nL nE)) ≃ Tagged nL nE :=
  (Fintype.equivFin _).symm

local notation "Etag" => tags nL nE
local notation "kn" => fun s i => κ s (Etag i)
local notation "hkn" => fun s i => hκ s (Etag i)
local notation "vn" => fun t i => (ξ) t (Etag i)

/-- The setup stores a predicate, not a scalar score. Record its truth as 0
when met and 1 otherwise, with bound zero. This exactly preserves the test
on the actual run's tested estimates, without inventing a magnitude. -/
noncomputable def testCode (test : (Fin nS → ℝ) → Prop) (p : Fin nS → ℝ) : ℝ := by
  classical
  exact if test p then 0 else 1

@[simp] theorem testCode_le_zero (test : (Fin nS → ℝ) → Prop) (p : Fin nS → ℝ) :
    testCode test p ≤ 0 ↔ test p := by
  classical
  by_cases ht : test p <;> simp [testCode, ht]

/-- A single habit liveness assumption suffices: positive raw A counts make
both members of the tagged kernel positive. -/
def HasHabit : Prop := ∃ π, 0 < K.habit.weight π

include R in
private theorem raw_kernel_eq (s : Fin nS) (w : Tagged nL nE) :
    κ s w = c.1.1.likelihood.A w.1 s w.2 :=
  Modal.marginal_joint c.1.1.likelihood s w.1 w.2

include R in
private theorem raw_kernel_pos (s : Fin nS) (w : Tagged nL nE) : 0 < κ s w := by
  rw [raw_kernel_eq R]
  exact div_pos (c.1.1.a_pos _ _ _) (c.1.1.aTotal_pos _ _)

/-- Complete the planned turns only as needed by the generic record builder.
At stop zero the filler is never used by a stored move. -/
noncomputable def turns (hE : HasHabit (K := K)) (t : Fin 1) : TurnOutput (Fin nU) :=
  if ht : t.val < R.stock.halt.stop then R.stock.halt.turn t.val ht
  else ⟨K.β, Classical.choose hE 0⟩

theorem turns_agree (hE : HasHabit (K := K)) : R.stock.halt.Agrees (turns R hE) := by
  intro t ht
  exact dif_pos ht

noncomputable def numberedHalt : ((X).reindexObs whole).Stopped kn hkn vn
    (fun p => testCode K.test p ≤ 0) :=
  let s := (Trial.Stopped.reindexInput X κ hκ (ξ) kn hkn vn
    (softLikelihood_stream_equiv Etag κ (ξ)) R.stock.halt).reindexObs whole
  { s with
    not_before := fun t ht hp => s.not_before t ht ((testCode_le_zero _ _).mp hp)
    met := fun ht => (testCode_le_zero _ _).mpr (s.met ht) }

private theorem numbered_agree (hE : HasHabit (K := K)) :
    (numberedHalt R whole).Agrees (turns R hE) := turns_agree R hE

noncomputable def base : TrialRecord nP nS nO nU 1 where
  stop := 0
  step := fun _ => none
  rcv := fun _ => none
  smoothed := fun _ => none
  etaA := 0; etaC := 0; etaE := 0
  omegaA := 1; omegaC := 1; omegaD := 1; omegaE := 1
  testValue := fun _ => none
  testBound := 0
  wholeCounts := none
  dBefore := K.fixed.q₀
  dAfter := K.fixed.q₀
  eBefore := fun p => K.habit.weight (pol p)
  eAfter := fun p => K.habit.weight (pol p)
  dHanded := some h.first.p

noncomputable def core (hE : HasHabit (K := K)) : TrialRecord nP nS nO nU 1 :=
  ((X).reindexObs whole).stoppedRecordObs pol kn hkn vn (numberedHalt R whole)
    (fun _ => 0) (turns R hE) (fun _ => 0) (base (K := K) (h := h) pol)

theorem core_runValid (hE : HasHabit (K := K)) : (core R whole pol hE).RunValid 0 := by
  apply Trial.stoppedRecordObs_runValid
  · intro τ _
    refine ⟨fun o => ?_, ?_⟩
    · change 0 < ∏ m, c.1.1.preference m (whole o m)
      exact Finset.prod_pos fun m _ => c.1.1.preference_pos m (whole o m)
    · change ∑ o, prodMass c.1.1.preference (whole o) = 1
      rw [Equiv.sum_comp whole]
      exact c.1.1.preference_whole_sum
  · exact numbered_agree R whole hE
  · obtain ⟨π, hp⟩ := hE
    intro t _
    refine ⟨pol.symm π, ?_, ?_⟩
    · change 0 < K.habit.weight (pol (pol.symm π))
      rwa [Equiv.apply_symm_apply]
    · apply Trial.softBeliefUnder_isSome_of_pos
      intro s i
      exact raw_kernel_pos R s (Etag i)
  · intro d hd
    obtain rfl := Option.some.inj hd.symm
    exact ⟨⟨h.first.nonneg, by simp [h.first.sum_one]⟩, rfl⟩

/-- Produce upper data, leaving all lower record slots for O2-4. -/
noncomputable def upper (hE : HasHabit (K := K)) : Record K.lowerRecords nL nE nP nS nO nU where
  core := core R whole pol hE
  whole := whole
  tagged := Etag
  before := c.1.1
  after := afterAC R
  etaAC := K.ηAC
  rhoAC := K.ρAC
  bBefore := c.1.2
  bAfter := afterB R
  etaB := K.ηB
  omegaB := K.ωB
  B := payload (Equiv.refl _) (Equiv.refl _) R
  enacted := action R.stock
  link := K.link
  lower := fun _ => none
  passed := fun t => if ht : t.val ≤ R.stock.halt.stop then
    some (lower.estimate (R.stock.run t.val ht).1) else none
  outside := fun t => if ht : t.val ≤ R.stock.halt.stop then (R.stock.run t.val ht).2 else none


local notation "URec" => upper R whole pol
local notation "Halt" => numberedHalt R whole

/-- O1 scales a supplied outside vector by the lower estimate's total mass.
When there is no receipt, it does not need a lower normalization premise. -/
def SuppliedNormalizes : Prop :=
  ∀ t (ht : t ≤ R.stock.halt.stop), (R.stock.run t ht).2.isSome →
    ∑ s, lower.estimate (R.stock.run t ht).1 s = 1

private theorem cut_eq (t : ℕ) (ht : t ≤ R.stock.halt.stop) : (ξcut) t = (ξ) t := by
  change Join.up J (fun s => if t < R.stock.halt.stop + 1 then R.stock.passedState t s else 0) =
    Join.up J (R.stock.passedState t)
  simp only [if_pos (Nat.lt_succ_of_le ht)]

private theorem vec_eq (hE : HasHabit (K := K)) (hn : SuppliedNormalizes R)
    (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) (m : Bool) (o : Outcomes nL nE m) :
    (URec hE).vec t m o = (ξcut) t.val ⟨m, o⟩ := by
  have he := congrFun (congrFun (outsideOptional_passedTo_eq_direct K.link lower K.outsidePrior
    R.stock) t.val) ⟨m, o⟩
  refine Eq.trans ?_ he.symm
  simp only [directOutsideRunInput, dif_pos ht]
  cases m
  · change optionalOutsideVector ((URec hE).outside t) o = _
    rw [show (URec hE).outside t = (R.stock.run t.val ht).2 by simp [upper, ht]]
    change optionalOutsideVector (R.stock.run t.val ht).2 o =
      (∑ s, lower.estimate (R.stock.run t.val ht).1 s) *
        optionalOutsideVector (R.stock.run t.val ht).2 o
    cases hrc : (R.stock.run t.val ht).2 with
    | none => simp [optionalOutsideVector]
    | some z => rw [hn _ ht (by simp [hrc]), one_mul]
  · change ((URec hE).passed t).elim 0 (fun x => K.link.ascend x o) = _
    rw [show (URec hE).passed t = some (lower.estimate (R.stock.run t.val ht).1) by simp [upper, ht]]
    rfl

private theorem vec_after (hE : HasHabit (K := K)) (t : Fin 2)
    (ht : ¬ t.val ≤ R.stock.halt.stop) (m : Bool) (o : Outcomes nL nE m) :
    (URec hE).vec t m o = 0 := by
  cases m <;> simp [Record.vec, upper, ht, optionalOutsideVector]

private theorem stream_eq (hE : HasHabit (K := K)) (hn : SuppliedNormalizes R) :
    (URec hE).stream = ξcut := by
  funext t w
  rcases w with ⟨m,o⟩
  change (if ht : t ≤ R.stock.halt.stop then
    (URec hE).vec ⟨t, lt_of_le_of_lt ht (R.stock.halt.stop_le.trans_lt (by decide))⟩ m o else 0) = _
  by_cases ht : t ≤ R.stock.halt.stop
  · rw [dif_pos ht]
    exact vec_eq R whole pol hE hn _ ht m o
  · rw [dif_neg ht]
    have he := congrFun (congrFun (outsideOptional_passedTo_eq_direct K.link lower
      K.outsidePrior R.stock) t) ⟨m,o⟩
    simpa only [directOutsideRunInput, dif_neg ht] using he.symm

private theorem kernel_eq (hE : HasHabit (K := K)) : (URec hE).rawKernel = κ := by
  funext s w
  exact (raw_kernel_eq R s w).symm

private theorem smoothed_eq (hE : HasHabit (K := K)) (t : Fin 2)
    (ht : t.val ≤ R.stock.halt.stop) :
    (URec hE).core.smoothed t = some (outsideOptionalEstimate K.link X
      R.stock.halt.stopTemperature R.stock.halt.stop R.stock.passedTo t.val) := by
  change (if t.val ≤ (Halt).stop then some (((X).reindexObs whole).stoppedEstimate
    kn hkn vn (Halt) t.val) else none) = _
  rw [if_pos (show t.val ≤ (Halt).stop from ht)]
  congr 1
  funext s
  change ((X).reindexObs whole).softStateEstimateUpTo kn hkn vn R.stock.halt.stopTemperature
    R.stock.halt.stop t.val s = (X).softStateEstimateUpTo κ hκ (ξcut)
      R.stock.halt.stopTemperature R.stock.halt.stop t.val s
  rw [Trial.reindexObs_softStateEstimateUpTo,
    (X).softStateEstimateUpTo_input_eq κ hκ (ξ) kn hkn vn
      (softLikelihood_stream_equiv Etag κ (ξ))]
  exact (X).softStateEstimateUpTo_congr_upTo κ hκ (ξ) (ξcut) _ _
    (fun τ hτ => (cut_eq R τ hτ).symm) _ ht _

private theorem step_eq (hE : HasHabit (K := K)) (t : Fin 2) (r : StepRecord nP nS nO nU 1)
    (hr : (URec hE).core.step t = some r) : ∃ β a d,
    r = ((X).reindexObs whole).softStepRecord pol kn hkn vn 0 t β a d := by
  change (if t.val ≤ (Halt).stop then some (((X).reindexObs whole).stoppedStepObs
    pol kn hkn vn (Halt) (turns R hE) (fun _ => 0) t) else none) = some r at hr
  split at hr
  · obtain rfl := Option.some.inj hr.symm
    unfold Trial.stoppedStepObs
    split
    · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩
  · contradiction

private theorem step_action (hE : HasHabit (K := K)) (r : StepRecord nP nS nO nU 1)
    (hr : (URec hE).core.step 0 = some r) : r.action = action R.stock := by
  change (if (0 : Fin 2).val ≤ (Halt).stop then some (((X).reindexObs whole).stoppedStepObs
    pol kn hkn vn (Halt) (turns R hE) (fun _ => 0) 0) else none) = some r at hr
  rw [if_pos (show (0 : Fin 2).val ≤ (Halt).stop from Nat.zero_le _)] at hr
  obtain rfl := Option.some.inj hr.symm
  unfold Trial.stoppedStepObs action
  by_cases hs : 0 < R.stock.halt.stop
  · rw [dif_pos (show (0 : Fin 2).val < (Halt).stop from hs), dif_pos hs]
    change some (turns R hE 0).action = some (R.stock.halt.turn 0 hs).action
    unfold turns
    rw [dif_pos (show (0 : Fin 1).val < R.stock.halt.stop from hs)]
    rfl
  · rw [dif_neg (show ¬ (0 : Fin 2).val < (Halt).stop from hs), dif_neg hs]
    rfl

private theorem finite_sum (n : ℕ) (hn : n ≤ 1) (f : Fin 2 → ℝ) (g : ℕ → ℝ)
    (ha : ∀ t : Fin 2, t.val ≤ n → f t = g t.val) (hz : ∀ t : Fin 2, n < t.val → f t = 0) :
    (∑ t : Fin 2, f t) = ∑ t ∈ Finset.range (n + 1), g t := by
  rw [Fin.sum_univ_two]
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · rw [ha 0 (by decide), hz 1 (by decide)]
    simp
  · rw [ha 0 (by decide), ha 1 (by decide), Finset.sum_range_succ, Finset.sum_range_one]
    rfl

/-- The producer proves upper validity from the actual optional-outside run.
Lower record validity and their assembly are deliberately separate. -/
theorem upper_valid (hE : HasHabit (K := K)) (hn : SuppliedNormalizes R) :
    (URec hE).UpperValid := by
  refine {
    run := core_runValid R whole pol hE
    no_whole_counts := rfl
    eta_nonneg := K.hηAC
    d_nonneg := K.fixed.q₀_nonneg
    d_mass := by change 0 < ∑ s, K.fixed.q₀ s; rw [K.fixed.q₀_sum]; exact one_pos
    fixed_d := rfl
    fixed_e := rfl
    b := ?_
    model := ?_
    passed_iff := ?_
    outside_active := ?_
    receipt := ?_
    terminal := ?_
    learn_a := ?_
    learn_c := ?_ }
  · refine {
      table := (payload_valid (Equiv.refl _) (Equiv.refl _) R).1
      before_eq := fun _ _ _ => rfl
      after_eq := fun _ _ _ => rfl
      rates := ⟨rfl, rfl⟩
      action := step_action R whole pol hE
      active := ?_
      pair := ⟨X, rfl, rfl, ?_⟩ }
    · change (action R.stock).isSome ↔ 0 < R.stock.halt.stop
      by_cases ht : 0 < R.stock.halt.stop <;> simp [action, ht]
    · rw [stream_eq R whole pol hE hn, kernel_eq R whole pol hE]
      exact R.stat_eq
  · intro t r hr
    obtain ⟨β, a, d, rfl⟩ := step_eq R whole pol hE t r hr
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩
  · intro t
    change (if ht : t.val ≤ R.stock.halt.stop then some (lower.estimate (R.stock.run t.val ht).1)
      else none).isSome ↔ t.val ≤ R.stock.halt.stop
    split <;> simp_all
  · intro t ht
    change R.stock.halt.stop < t.val at ht
    exact dif_neg (Nat.not_le_of_lt ht)
  · intro t ht
    change t.val ≤ R.stock.halt.stop at ht
    change (if t.val ≤ (Halt).stop then some (Rcv.soft _ kn ((vn) t.val) 0) else none) = _
    rw [if_pos (show t.val ≤ (Halt).stop from ht)]
    congr 2
    · funext s i
      exact raw_kernel_eq R s (Etag i)
    · funext i
      change (ξ) t.val (Etag i) = (URec hE).vec t (Etag i).1 (Etag i).2
      rw [← cut_eq R t.val ht]
      exact (vec_eq R whole pol hE hn t ht (Etag i).1 (Etag i).2).symm
  · intro r hr
    change (if (Halt).stop ≤ (Halt).stop then some (((X).reindexObs whole).stoppedStepObs
      pol kn hkn vn (Halt) (turns R hE) (fun _ => 0) (core R whole pol hE).stop) else none) = some r at hr
    rw [if_pos le_rfl] at hr
    obtain rfl := Option.some.inj hr.symm
    unfold Trial.stoppedStepObs
    rw [dif_neg (show ¬ (core R whole pol hE).stop.val < (Halt).stop from Nat.lt_irrefl _)]
    exact ⟨rfl, rfl⟩
  · intro m s o
    change (afterAC R).a m s o = _
    rw [show (afterAC R).a m s o = _ from next_a R m s o]
    congr 2
    symm
    apply finite_sum _ R.stock.halt.stop_le
    · intro t ht
      rw [Record.aTerm, vec_eq R whole pol hE hn t ht, TrialRecord.smoothedAt, smoothed_eq R whole pol hE t ht]
      rfl
    · intro t ht
      rw [Record.aTerm, vec_after R whole pol hE t (Nat.not_le_of_lt ht), zero_mul]
  · intro m o
    change (afterAC R).c m o = _
    rw [show (afterAC R).c m o = _ from next_c R m o]
    congr 2
    symm
    exact finite_sum _ R.stock.halt.stop_le _ _ (fun t ht => vec_eq R whole pol hE hn t ht m o)
      (fun t ht => vec_after R whole pol hE t (Nat.not_le_of_lt ht) m o)


private theorem prediction_numbered (hE : HasHabit (K := K)) (t : ℕ) (o : Fin nO) :
    ((X).reindexObs whole).predictedOutcomeAt kn hkn vn (turns R hE) t o =
      (X).predictedOutcomeAt κ hκ (ξ) (turns R hE) t (whole o) := by
  have hb : ((X).reindexObs whole).softBeliefUnder kn hkn vn = (X).softBeliefUnder κ hκ (ξ) := by
    funext p τ
    rw [Trial.reindexObs_softBeliefUnder]
    exact (X).softBeliefUnder_input_eq κ hκ (ξ) kn hkn vn (softLikelihood_stream_equiv Etag κ (ξ)) p τ
  have hf : ((X).reindexObs whole).softFreeEnergy kn hkn vn = (X).softFreeEnergy κ hκ (ξ) := by
    funext p τ
    rw [Trial.reindexObs_softFreeEnergy]
    exact (X).softFreeEnergy_input_eq κ hκ (ξ) kn hkn vn (softLikelihood_stream_equiv Etag κ (ξ)) p τ
  unfold Trial.predictedOutcomeAt
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  cases t with
  | zero => rfl
  | succ t =>
    simp only [Trial.predictedStateAt, Trial.softMass, hb, hf, Trial.reindexObs_posteriorFrom]
    rfl

private theorem core_stepAt (hE : HasHabit (K := K)) (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) :
    (core R whole pol hE).step t = some (((X).reindexObs whole).stoppedStepObs pol kn hkn vn
      (Halt) (turns R hE) (fun _ => 0) t) := if_pos (show t.val ≤ (Halt).stop from ht)

private theorem handed_eq (hE : HasHabit (K := K)) (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) :
    (URec hE).handedFor t = some (fun o => R.stock.predicted t.val (whole o)) := by
  have hp : (fun o => ((X).reindexObs whole).predictedOutcomeAt kn hkn vn (turns R hE) t.val o) =
      (fun o => R.stock.predicted t.val (whole o)) := by
    funext o
    rw [prediction_numbered R whole hE]
    exact (R.stock.predicted_eq t.val ht _ (turns_agree R hE) (whole o)).symm
  rw [← hp]
  unfold Record.handedFor
  by_cases hz : t.val = 0
  · rw [dif_pos hz]
    change ((core R whole pol hE).step t).bind (·.handedFirst) = _
    rw [core_stepAt R whole pol hE t ht]
    unfold Trial.stoppedStepObs
    split
    · simp only [Trial.softTurnRecord, Trial.softStepRecord, Trial.softBaseRecord, Option.bind_some, hz, if_true]
      rfl
    · simp only [Trial.softStepRecord, Trial.softBaseRecord, Option.bind_some, hz, if_true]
      rfl
  · rw [dif_neg hz]
    have hprev : t.val - 1 < R.stock.halt.stop := by omega
    let prev : Fin 2 := ⟨t.val - 1, by omega⟩
    change ((core R whole pol hE).step prev).bind (·.handedDown) = _
    rw [core_stepAt R whole pol hE prev (Nat.le_of_lt hprev)]
    unfold Trial.stoppedStepObs
    rw [dif_pos (show prev.val < (Halt).stop from hprev)]
    simp only [Option.bind_some, Trial.softTurnRecord, Trial.softStepRecord]
    have hv : prev.val + 1 = t.val := by dsimp [prev]; omega
    rw [hv]

/-- The run-facing parts of `Record.Records` that do not store lower records.
In particular the prediction and upper smoothing are those of the actual
run. The same active-index equations can be carried into O2-4 unchanged. -/
structure UpperRecords (rec : Record K.lowerRecords nL nE nP nS nO nU) : Prop where
  b : rec.BValidFor R
  stop : rec.core.stop.val = R.stock.halt.stop
  handed : rec.core.dHanded = some h.first.p
  before : rec.before = c.1.1
  after : rec.after = afterAC R
  bBefore : rec.bBefore = c.1.2
  bAfter : rec.bAfter = afterB R
  settings : rec.etaAC = K.ηAC ∧ rec.rhoAC = K.ρAC ∧ rec.link = K.link
  fixedD : ∀ s, rec.core.dBefore s / (∑ z, rec.core.dBefore z) = K.fixed.q₀ s
  fixedE : ∀ step, rec.core.step 0 = some step → ∀ p,
    rec.core.eBefore p = K.habit.weight (step.policy p)
  observed : ∀ (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop),
    rec.core.smoothed t = some (outsideOptionalEstimate K.link X R.stock.halt.stopTemperature
      R.stock.halt.stop R.stock.passedTo t.val) ∧
    rec.passed t = some (lower.estimate (R.stock.run t.val ht).1) ∧
    rec.outside t = (R.stock.run t.val ht).2 ∧
    rec.handedFor t = some (fun o => R.stock.predicted t.val (rec.whole o))

theorem upper_records (hE : HasHabit (K := K)) : UpperRecords R (URec hE) where
  b := ⟨payload_valid (Equiv.refl _) (Equiv.refl _) R, rfl⟩
  stop := rfl
  handed := rfl
  before := rfl
  after := rfl
  bBefore := rfl
  bAfter := rfl
  settings := ⟨rfl, rfl, rfl⟩
  fixedD := fun s => by
    change K.fixed.q₀ s / (∑ z, K.fixed.q₀ z) = _
    rw [K.fixed.q₀_sum, div_one]
  fixedE := fun step hs p => by
    obtain ⟨β, a, d, rfl⟩ := step_eq R whole pol hE 0 step hs
    rfl
  observed := fun t ht => ⟨smoothed_eq R whole pol hE t ht,
    dif_pos ht, dif_pos ht, handed_eq R whole pol hE t ht⟩

include whole pol in
theorem upper_producer (hE : HasHabit (K := K)) (hn : SuppliedNormalizes R) :
    ∃ rec : Record K.lowerRecords nL nE nP nS nO nU, rec.UpperValid ∧ UpperRecords R rec :=
  ⟨URec hE, upper_valid R whole pol hE hn, upper_records R whole pol hE⟩


/-- The recording interface supplies a record only for a lower run that is
`Ok`. Ask for this on the actual active runs, including the enacted run. -/
def ActiveLowerOk : Prop :=
  ∀ t (ht : t ≤ R.stock.halt.stop), K.recording.Ok (R.stock.run t ht).1

private noncomputable def activeLower (hOk : ActiveLowerOk R) (t : Fin 2)
    (ht : t.val ≤ R.stock.halt.stop) :
    {L : K.lowerRecords.Rec // K.recording.Records (R.stock.run t.val ht).1 L} := by
  classical
  by_cases h1 : t = 1
  · subst t
    exact ⟨(R.stepOneRecord ht).val, (R.stepOneRecord ht).property.1⟩
  · let hex := K.recording.exists_records _ (hOk t.val ht)
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- The complete record: exactly the active lower runs, with the original
step-one enactment witness retained verbatim. -/
noncomputable def assemble (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R) :
    Record K.lowerRecords nL nE nP nS nO nU :=
  { URec hE with lower := fun t =>
      if ht : t.val ≤ R.stock.halt.stop then some (activeLower R hOk t ht).val else none }

local notation "ARec" => assemble R whole pol

private theorem lower_eq (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) :
    (ARec hE hOk).lower t = some (activeLower R hOk t ht).val := dif_pos ht

theorem lower_one (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    (ht : 0 < R.stock.halt.stop) : (ARec hE hOk).lower 1 = some (R.stepOneRecord ht).val := by
  rw [lower_eq R whole pol hE hOk 1 ht]
  simp [activeLower]

private theorem lower_of_some (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    {t : Fin 2} {L : K.lowerRecords.Rec} (he : (ARec hE hOk).lower t = some L) :
    ∃ ht : t.val ≤ R.stock.halt.stop, K.recording.Records (R.stock.run t.val ht).1 L := by
  change (if ht : t.val ≤ R.stock.halt.stop then some (activeLower R hOk t ht).val
    else none) = some L at he
  split at he
  · obtain rfl := Option.some.inj he
    exact ⟨_, (activeLower R hOk _ _).property⟩
  · contradiction

/-- Summing out the private outside tag removes the normalized lower prior;
then the linked marginal can be written as a sum over numbered joint outcomes. -/
private theorem dropOutside_eq (t : ℕ) (s : Fin n₁) :
    ((Join.hand J (R.stock.predicted t) (R.stock.predicted_nonneg t) (R.stock.predicted_sum t)
      (K.wrapped.prior (R.stock.lowerState t))).dropOutside).first.p s =
      ∑ o, K.link.toState (whole o true) s * R.stock.predicted t (whole o) := by
  classical
  let q := K.wrapped.prior (R.stock.lowerState t)
  change (∑ x : Option (Fin nE), K.link.descend (fun o => marginal
    (R.stock.predicted t) true o) s * ∑ z, q.p (z, x)) = _
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ), ← Fintype.sum_prod_type,
    q.sum_one, mul_one]
  rw [Equiv.sum_comp whole (fun o => K.link.toState (o true) s * R.stock.predicted t o)]
  unfold Link.descend marginal
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  simp only [mul_ite, mul_zero]
  let a : Fin nL := o true
  let f : Fin nL → ℝ := fun x => K.link.toState x s * R.stock.predicted t o
  change (∑ x : Fin nL, if a = x then f x else 0) = f a
  exact (Finset.sum_ite_eq Finset.univ a f).trans (if_pos (Finset.mem_univ a))

theorem assemble_valid (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    (hn : SuppliedNormalizes R) : (ARec hE hOk).Valid := by
  let u := upper_records R whole pol hE
  have hu := upper_valid R whole pol hE hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hu.run, hu.no_whole_counts, hu.eta_nonneg, hu.d_nonneg, hu.d_mass,
      hu.fixed_d, hu.fixed_e, ⟨hu.b.table, hu.b.before_eq, hu.b.after_eq,
        hu.b.rates, hu.b.action, hu.b.active, hu.b.pair⟩,
      hu.model, hu.passed_iff, hu.outside_active, hu.receipt, hu.terminal, hu.learn_a, hu.learn_c⟩
  · intro t
    change (if ht : t.val ≤ R.stock.halt.stop then some (activeLower R hOk t ht).val
      else none).isSome ↔ t.val ≤ R.stock.halt.stop
    split_ifs <;> simp_all
  · intro t L hl
    obtain ⟨ht, hr⟩ := lower_of_some R whole pol hE hOk hl
    exact K.recording.valid _ L hr (hOk t.val ht)
  · intro t ht
    change (URec hE).handedFor t |>.isSome
    rw [(u.observed t ht).2.2.2]
    rfl
  · intro t L d hl hd
    obtain ⟨ht, hr⟩ := lower_of_some R whole pol hE hOk hl
    change (URec hE).handedFor t = some d at hd
    rw [(u.observed t ht).2.2.2] at hd
    obtain rfl := Option.some.inj hd
    exact ⟨_, K.recording.handed _ L hr, dropOutside_eq R whole t.val⟩
  · intro t L hl
    obtain ⟨ht, hr⟩ := lower_of_some R whole pol hE hOk hl
    exact (u.observed t ht).2.1.trans (K.recording.passed _ L hr).symm
  · intro L L' hl hl'
    obtain ⟨ht, hr⟩ := lower_of_some R whole pol hE hOk hl
    obtain ⟨ht', hr'⟩ := lower_of_some R whole pol hE hOk hl'
    exact K.recording.carries _ _ L L' (R.stock.carried 0 ht) hr hr'

theorem assemble_records (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R) :
    (ARec hE hOk).Records R := by
  let u := upper_records R whole pol hE
  refine ⟨u.b, u.stop, u.handed, u.before, u.after, u.bBefore, u.bAfter,
    u.settings.1, u.settings.2.1, u.settings.2.2, u.fixedD, u.fixedE,
    lower_one R whole pol hE hOk, ?_, ?_⟩
  · intro t ht
    obtain ⟨hs, hp, ho, hh⟩ := u.observed t ht
    exact ⟨hs, hp, ho, hh, _, lower_eq R whole pol hE hOk t ht,
      (activeLower R hOk t ht).property⟩
  · intro t ht
    exact dif_neg (Nat.not_le_of_lt ht)

include whole pol in
theorem producer (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R) (hn : SuppliedNormalizes R) :
    ∃ rec : Record K.lowerRecords nL nE nP nS nO nU, rec.Valid ∧ rec.Records R :=
  ⟨ARec hE hOk, assemble_valid R whole pol hE hOk hn, assemble_records R whole pol hE hOk⟩

/-- At stop zero the upper record has no enacted action, and its raw B
contains forgetting only. This does not remove the active lower run at zero. -/
theorem assemble_b_stop_zero (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    (ht : R.stock.halt.stop = 0) :
    (ARec hE hOk).enacted = none ∧ ∀ u s s', (ARec hE hOk).bAfter.b u s s' =
      (ARec hE hOk).omegaB.val * (ARec hE hOk).bBefore.b u s s' := by
  constructor
  · change action R.stock = none
    simp [action, ht]
  · exact next_b_stop_zero R ht

/-- Two runs of the same setup and numbering, meeting at the real level-next
state. The lower seam starts at the first run's terminal lower index. -/
theorem assemble_carries (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    {c' : State lower (Fin nS) (Fin nU) (Fin nL) (Fin nE)} {h' : HandedDown (Fin nS)}
    (R' : Run K c' h') (hOk' : ActiveLowerOk R') (hc : c' = K.level.next R) :
    (ARec hE hOk).Carries (assemble R' whole pol hE hOk') := by
  have ha : c'.1.1 = afterAC R := congrArg (fun c => c.1.1) hc
  refine ⟨next_raw_carry R hc, congrArg KindCounts.a ha, congrArg KindCounts.c ha,
    rfl, rfl, rfl, rfl, ?_⟩
  intro L L' hl hl'
  obtain ⟨ht, hr⟩ := lower_of_some R whole pol hE hOk hl
  obtain ⟨ht', hr'⟩ := lower_of_some R' whole pol hE hOk' hl'
  refine K.recording.carries _ _ L L' ?_ hr hr'
  change R'.stock.lowerState 0 = lower.next (R.stock.run R.stock.halt.stop ht).1
  rw [R'.stock.lowerState_zero, hc, next_lower]
  exact R.stock.carried _ ht

theorem assemble_validStack (hE : HasHabit (K := K)) (hOk : ActiveLowerOk R)
    (hn : SuppliedNormalizes R)
    {c' : State lower (Fin nS) (Fin nU) (Fin nL) (Fin nE)} {h' : HandedDown (Fin nS)}
    (R' : Run K c' h') (hOk' : ActiveLowerOk R') (hn' : SuppliedNormalizes R')
    (hc : c' = K.level.next R) :
    ValidStack [ARec hE hOk, assemble R' whole pol hE hOk'] := by
  refine ⟨?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl)
    · exact assemble_valid R whole pol hE hOk hn
    · exact assemble_valid R' whole pol hE hOk' hn'
  · exact List.IsChain.cons_cons (assemble_carries R whole pol hE hOk R' hOk' hc)
      (List.IsChain.singleton _)


namespace Examples
open PolicyHorizon

private instance : ∀ m, Unique (Outcomes 1 1 m)
  | true => inferInstanceAs (Unique (Fin 1))
  | false => inferInstanceAs (Unique (Fin 1))

private def beliefOne : Belief (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

private def baseLevel : Level (Fin 1) where
  State := ℕ
  prior := fun _ => beliefOne
  Run := fun _ _ => Unit
  estimate := fun _ _ => 1
  estimate_nonneg := fun _ _ => zero_le_one
  steps := fun _ => 1
  totalSteps := fun _ => 1
  next := fun {c} _ => c + 1

private structure LowerRecord where
  start : ℕ
  handed : HandedDown (Fin 1)
  audit : Bool

private def below : RecLevel 1 where
  Rec := LowerRecord
  Valid := fun _ _ => True
  handed := fun r => some r.handed.first.p
  passed := fun _ => some fun _ => 1
  dCounts := fun _ _ => 1
  Carries := fun r r' => r'.start = r.start + 1

private def belowRecorded : LevelRecorded baseLevel below where
  Ok := fun _ => True
  Records := fun {c h} _ d => d.start = c ∧ d.handed = h
  exists_records := fun {c h} _ _ => ⟨⟨c, h, false⟩, rfl, rfl⟩
  valid := fun _ _ _ _ => True.intro
  handed := fun _ _ hd => congrArg (fun (h : HandedDown (Fin 1)) => some h.first.p) hd.2
  passed := fun _ _ _ => rfl
  prior_counts := fun _ _ _ _ => by simp [baseLevel, beliefOne, below]
  carries := fun _ _ _ _ hc hr hr' => hr'.1.trans (hc.trans (congrArg (· + 1) hr.1.symm))

private noncomputable def cfg : Setup baseLevel (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  link := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
  outsidePrior := beliefOne
  fixed := {
    B := fun _ _ _ => 1
    B_nonneg := fun _ _ _ => zero_le_one
    B_rowsum := fun _ _ => by simp
    A := fun _ _ => 1
    A_nonneg := fun _ _ => zero_le_one
    A_colsum := fun _ => by simp
    q₀ := fun _ => 1
    q₀_nonneg := fun _ => zero_le_one
    q₀_sum := by simp }
  habit := Habit.uniform _
  β := ⟨1, one_pos⟩
  ηAC := 1
  hηAC := zero_le_one
  ρAC := .one Bool
  ηB := 1
  hηB := zero_le_one
  ωB := ⟨1 / 2, by norm_num, by norm_num⟩
  test := fun _ => True
  lowerRecords := below
  recording := belowRecorded
  ground := fun _ q u => q.start = 1 ∧ u = 0

private def start : State baseLevel (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  ((⟨fun _ _ _ => 1, fun _ _ _ => one_pos, fun _ _ => 1, fun _ _ => one_pos⟩,
    ⟨fun _ _ _ => 1, fun _ _ _ => one_pos⟩), (0 : ℕ))

private def handed : HandedDown (Fin 1) := ⟨beliefOne⟩
private noncomputable abbrev demoX := (cfg.upper start.1).trialFrom start.1.1 handed
private noncomputable abbrev demoJ := outsideJoinOptional (S₂ := Fin 1) (Oe := Fin 1) cfg.link
private noncomputable def passed (_ : ℕ) : Fin 1 × Option (Fin 1) → ℝ :=
  cfg.wrapped.estimate (c := (0 : ℕ)) (h := ⟨cfg.wrapped.prior (0 : ℕ)⟩) ((), none)

local notation "demoK" => Join.kernel demoJ (ForwardModel.A (GenerativeModel.model (Trial.gen demoX)))
local notation "demoHK" => Join.kernel_nonneg demoJ _ (ForwardModel.A_nonneg (GenerativeModel.model (Trial.gen demoX)))
local notation "demoV" => fun t => Join.up demoJ (passed t)

private theorem demo_raw_one (s : Fin 1) (w : Tagged 1 1) : demoK s w = 1 := by
  change marginal (demoX.gen.model.A s) w.1 w.2 = 1
  rw [show marginal (demoX.gen.model.A s) w.1 w.2 = start.1.1.likelihood.A w.1 s w.2 from
    Modal.marginal_joint start.1.1.likelihood s w.1 w.2]
  rcases w with ⟨m, o⟩
  cases m <;> simp [KindCounts.likelihood, KindCounts.aTotal, start]

private theorem demo_live (π : Policy (Fin 1) 1) (t : ℕ) :
    (demoX.softBeliefUnder demoK demoHK demoV π t).isSome :=
  demoX.softBeliefUnder_isSome_of_pos demoK demoHK demoV
    (fun s w => (demo_raw_one s w).symm ▸ one_pos) π t

private theorem demo_g_finite (π : Policy (Fin 1) 1) :
    ∃ g : ℝ, demoX.gFrom (demoX.softBeliefUnder demoK demoHK demoV) π 0 = (g : EReal) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (demo_live π 0)
  have hC (t : ℕ) (o : Joint 1 1) : demoX.gen.C.mass t o = 1 := by
    change (∏ m, start.1.1.preference m (o m)) = 1
    have hm (m : Bool) : start.1.1.preference m (o m) = 1 := by
      cases m <;> simp [KindCounts.preference, KindCounts.cTotal, start]
    simp [hm]
  unfold Trial.gFrom
  simp only [hb, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one]
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨o, _, ho⟩ => by simp [Preference.shift, hC] at ho)]
  simp only [← EReal.coe_add, ← EReal.coe_sub]
  exact ⟨_, rfl⟩

private theorem demo_settled : ∃ β, demoX.SettledFrom (demoX.softBeliefUnder demoK demoHK demoV)
    (demoX.softFreeEnergy demoK demoHK demoV) β 0 := by
  apply demoX.exists_settledFrom _ _ _ (fun π => demoX.softFreeEnergy_ne_bot demoK demoHK demoV π 0)
  let π : Policy (Fin 1) 1 := fun _ => 0
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (demo_live π 0)
  obtain ⟨g, hg⟩ := demo_g_finite π
  exact ⟨π, one_pos, demoX.softFreeEnergy_ne_top_of_some demoK demoHK demoV π 0 hb,
    hg ▸ EReal.coe_ne_top g⟩

private noncomputable def demoStock : StockRun cfg start handed where
  passedState := passed
  halt := {
    stop := 0
    stop_le := by decide
    turn := fun _ ht => (Nat.not_lt_zero _ ht).elim
    stopTemperature := Classical.choose demo_settled
    yields := fun _ ht => (Nat.not_lt_zero _ ht).elim
    settled := Classical.choose_spec demo_settled
    not_before := fun _ ht => (Nat.not_lt_zero _ ht).elim
    met := fun _ => True.intro }
  predicted := fun _ _ => 1
  predicted_nonneg := fun _ _ => zero_le_one
  predicted_sum := fun _ => by simp
  predicted_eq := fun t ht _ _ o => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rw [Trial.predictedOutcomeAt]
    have ha (s : Fin 1) : demoX.gen.model.A s o = 1 := by
      have hh := demoX.gen.model.A_colsum s
      rw [Fintype.sum_unique] at hh
      simpa only [Unique.eq_default o] using hh
    simp only [ha, one_mul, Trial.predictedStateAt]
    exact demoX.gen.model.q₀_sum.symm
  lowerState := id
  lowerState_zero := rfl
  run := fun _ _ => ((), none)
  ascended := fun _ _ => rfl
  carried := fun _ _ => rfl

private noncomputable def demo : Run cfg start handed where
  stock := demoStock
  stepOneRecord := fun ht => (Nat.lt_irrefl _ ht).elim
  stat := expectedStat demoStock
  stat_eq := rfl

private theorem habitPositive : HasHabit (K := cfg) := ⟨fun _ => 0, one_pos⟩

private theorem suppliedNorm : SuppliedNormalizes demo := by
  intro t ht hs
  change (none : Option (Supplied (Fin 1))).isSome = true at hs
  cases hs

private def wholeOne : Fin 1 ≃ Joint 1 1 := Equiv.ofUnique _ _
private def polOne : Fin 1 ≃ Policy (Fin 1) 1 := Equiv.ofUnique _ _
private noncomputable abbrev prepared := upper demo wholeOne polOne habitPositive

private theorem prepared_valid : prepared.UpperValid :=
  upper_valid demo wholeOne polOne habitPositive suppliedNorm

/-- The actual none step has neutral outside likelihood and a linked A term
of one: the same linked estimate and smoothing as the direct O1 learner. -/
theorem none_keeps_linked : prepared.outside 0 = none ∧
    softLikelihood prepared.rawKernel (fun w => prepared.vec 0 w.1 w.2) 0 =
      softLikelihood (fun z o => prepared.rawKernel z ⟨true, o⟩) (prepared.vec 0 true) 0 ∧
    prepared.aTerm 0 true 0 (0 : Fin 1) = 1 := by
  refine ⟨rfl, prepared.absent_factor 0 rfl 0, ?_⟩
  have hs := prepared_valid.run.smoothed_dist _ _
    (smoothed_eq demo wholeOne polOne habitPositive 0 (Nat.zero_le _))
  have hsum : (∑ s : Fin 1, outsideOptionalEstimate cfg.link demoX demo.stock.halt.stopTemperature
      demo.stock.halt.stop demo.stock.passedTo 0 s) = 1 := by simpa [sub_eq_zero] using hs.2
  have hstate := hsum
  rw [Fin.sum_univ_one] at hstate
  rw [Record.aTerm, TrialRecord.smoothedAt, smoothed_eq demo wholeOne polOne habitPositive 0 (Nat.zero_le _)]
  have hv : prepared.vec 0 true (0 : Fin 1) = 1 := by
    change cfg.link.ascend (fun _ => 1) 0 = 1
    simp [Link.ascend, cfg]
  simp only [hv, one_mul]
  exact hstate

/-- Fixed D/E are from the setup used by the actual continuation. Merely
changing the stored D-after table of this upper record invalidates it. -/
theorem actual_fixed_de_and_refuses_changed_d :
    (cfg.trial (cfg.level.next demo).1).gen.model.q₀ = prepared.core.dAfter ∧
    (cfg.trial (cfg.level.next demo).1).gen.E.weight (polOne 0) = prepared.core.eAfter 0 ∧
    ¬ ({ prepared with core := { prepared.core with dAfter := fun _ => 2 } } :
      Record below 1 1 1 1 1 1).UpperValid := by
  refine ⟨rfl, rfl, fun hv => ?_⟩
  have he := congrFun hv.fixed_d 0
  change (1 : ℝ) = 2 at he
  norm_num at he

/-- The actual A and C outside summands are zero, and rates of one leave the
outside A/C counts unchanged in the produced after state. -/
theorem none_adds_no_outside_counts : prepared.aTerm 0 false 0 (0 : Fin 1) = 0 ∧
    prepared.vec 0 false (0 : Fin 1) = 0 ∧
    prepared.after.a false 0 (0 : Fin 1) = prepared.before.a false 0 (0 : Fin 1) ∧
    prepared.after.c false (0 : Fin 1) = prepared.before.c false (0 : Fin 1) := by
  refine ⟨prepared.absent_aTerm 0 rfl 0 0, prepared.absent_vec 0 rfl 0, ?_, ?_⟩
  · have hh := prepared_valid.learn_a false 0 (0 : Fin 1)
    have hz (t : Fin 2) : prepared.aTerm t false 0 (0 : Fin 1) = 0 := prepared.absent_aTerm t
      (by fin_cases t <;> rfl) 0 0
    rw [show (prepared.rhoAC.a false).val = 1 from rfl] at hh
    simpa only [hz, Finset.sum_const_zero, one_mul, mul_zero, add_zero] using hh
  · have hh := prepared_valid.learn_c false (0 : Fin 1)
    have hz (t : Fin 2) : prepared.vec t false (0 : Fin 1) = 0 := prepared.absent_vec t
      (by fin_cases t <;> rfl) 0
    rw [show (prepared.rhoAC.c false).val = 1 from rfl] at hh
    simpa only [hz, Finset.sum_const_zero, one_mul, mul_zero, add_zero] using hh

private theorem demoOk : ActiveLowerOk demo := fun _ _ => True.intro
private noncomputable abbrev zeroRecord := assemble demo wholeOne polOne habitPositive demoOk

/-- A genuine stop-zero run has one lower record and forgets (here by 1/2)
without adding enacted transition mass. -/
theorem stop_zero_case : zeroRecord.Valid ∧ zeroRecord.Records demo ∧
    (zeroRecord.lower 0).isSome ∧ zeroRecord.lower 1 = none ∧
    zeroRecord.bAfter.b 0 0 0 = 1 / 2 := by
  refine ⟨assemble_valid demo wholeOne polOne habitPositive demoOk suppliedNorm,
    assemble_records demo wholeOne polOne habitPositive demoOk, ?_, rfl, ?_⟩
  · rw [lower_eq demo wholeOne polOne habitPositive demoOk 0 (Nat.zero_le _)]
    rfl
  · calc
      zeroRecord.bAfter.b 0 0 0 = (1 / 2 : ℝ) * 1 :=
        (assemble_b_stop_zero demo wholeOne polOne habitPositive demoOk rfl).2 0 0 0
      _ = 1 / 2 := mul_one _

private noncomputable def replaceLower (r : Record below 1 1 1 1 1 1)
    (t : Fin 2) (L : below.Rec) : Record below 1 1 1 1 1 1 :=
  { r with lower := fun i => if i = t then some L else r.lower i }

/-- Even storing a genuine lower record in the inactive slot is refused. -/
theorem post_stop_refused :
    let r := replaceLower zeroRecord 1 (activeLower demo demoOk 0 (Nat.zero_le _)).val
    ¬ r.Valid ∧ ¬ r.Records demo := by
  dsimp only
  constructor
  · intro hv
    have ht := (hv.lower_iff 1).mp (by simp [replaceLower])
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) ht
  · intro hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, past⟩ := hr
    have hf := past 1 (by decide)
    simp [replaceLower] at hf

private noncomputable def cfgOne : Setup baseLevel (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  { cfg with test := fun _ => False }

private theorem choose_turn : ∃ r : TurnOutput (Fin 1),
    demoX.SoftYields demoK demoHK demoV 0 Nat.one_pos r := by
  apply demoX.exists_softYields _ _ _ _ _ (fun π => demoX.softFreeEnergy_ne_bot demoK demoHK demoV π 0)
  let π : Policy (Fin 1) 1 := fun _ => 0
  obtain ⟨g, hg⟩ := demo_g_finite π
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (demo_live π 0)
  exact ⟨π, one_pos, demoX.softFreeEnergy_ne_top_of_some demoK demoHK demoV π 0 hb,
    hg ▸ EReal.coe_ne_top g⟩

private noncomputable def output : TurnOutput (Fin 1) := Classical.choose choose_turn

private theorem predict_one (out : Fin 1 → TurnOutput (Fin 1)) (t : ℕ) (ht : t ≤ 1)
    (o : Joint 1 1) : demoX.predictedOutcomeAt demoK demoHK demoV out t o = 1 := by
  have ha (s : Fin 1) : demoX.gen.model.A s o = 1 := by
    have hh := demoX.gen.model.A_colsum s
    rw [Fintype.sum_unique] at hh
    simpa only [Unique.eq_default o] using hh
  interval_cases t
  · simp only [Trial.predictedOutcomeAt, ha, one_mul, Trial.predictedStateAt]
    exact demoX.gen.model.q₀_sum
  · simp only [Trial.predictedOutcomeAt, ha, one_mul, Trial.predictedStateAt, dif_pos Nat.one_pos]
    rw [Finset.sum_comm]
    trans ∑ π, demoX.softPosteriorAt demoK demoHK demoV (out 0).temperature 0 π
    · apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.sum_mul, demoX.gen.model.B_rowsum, one_mul]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (demo_live π 0)
      simp only [Trial.softMass, hb, b.sum_one, mul_one, Trial.softPosteriorAt]
      rfl
    · unfold Trial.softPosteriorAt Trial.posteriorFrom
      have hg (π : Policy (Fin 1) 1) : demoX.gFrom (demoX.softBeliefUnder demoK demoHK demoV) π 0 ≠ ⊥ := by
        obtain ⟨g, h⟩ := demo_g_finite π
        exact h ▸ EReal.coe_ne_bot g
      apply PrecisionExists.sum_toReal_posterior _ _ _ _
        (fun π => demoX.softFreeEnergy_ne_bot demoK demoHK demoV π 0) hg
      let π : Policy (Fin 1) 1 := fun _ => 0
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (demo_live π 0)
      obtain ⟨g, h⟩ := demo_g_finite π
      exact ⟨π, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2
        ⟨one_ne_zero, demoX.softFreeEnergy_ne_top_of_some demoK demoHK demoV π 0 hb,
          h ▸ EReal.coe_ne_top g⟩⟩

private noncomputable def stockOne : StockRun cfgOne start handed :=
  { demoStock with
    halt := {
      stop := 1
      stop_le := le_rfl
      turn := fun _ _ => output
      stopTemperature := cfgOne.β
      yields := fun t ht => by
        obtain rfl : t = 0 := by omega
        exact Classical.choose_spec choose_turn
      settled := (demoX.settledFrom_last_iff _ _ _).2 rfl
      not_before := fun _ _ h => h
      met := fun ht => (Nat.lt_irrefl _ ht).elim }
    predicted_eq := fun t ht out _ o => (predict_one out t ht o).symm
    run := fun _ _ => ((), none)
    ascended := fun _ _ => rfl
    carried := fun _ _ => rfl }

private noncomputable def demoOne : Run cfgOne start handed where
  stock := stockOne
  stepOneRecord := fun _ => ⟨⟨1, _, false⟩, ⟨rfl, rfl⟩, rfl, Subsingleton.elim _ _⟩
  stat := expectedStat stockOne
  stat_eq := rfl

private theorem oneHabit : HasHabit (K := cfgOne) := habitPositive
private theorem oneOk : ActiveLowerOk demoOne := fun _ _ => True.intro
private theorem oneNorm : SuppliedNormalizes demoOne := fun _ _ h => by cases h
private noncomputable abbrev oneRecord := assemble demoOne wholeOne polOne oneHabit oneOk
private noncomputable abbrev stepOne := (demoOne.stepOneRecord Nat.one_pos).val

/-- A genuine stop-one run has both active slots, and the second is the
original record that witnesses the enacted action. -/
theorem stop_one_case : oneRecord.Valid ∧ oneRecord.Records demoOne ∧
    (oneRecord.lower 0).isSome ∧ oneRecord.lower 1 = some stepOne :=
  ⟨assemble_valid demoOne wholeOne polOne oneHabit oneOk oneNorm,
    assemble_records demoOne wholeOne polOne oneHabit oneOk,
    by rw [lower_eq demoOne wholeOne polOne oneHabit oneOk 0 (Nat.zero_le _)]; rfl,
    lower_one demoOne wholeOne polOne oneHabit oneOk Nat.one_pos⟩

/-- A real record of step one cannot be substituted for the real step-zero
record, even though both runs produce exactly the same lower estimate. -/
theorem swapped_run_refused : ¬ (replaceLower oneRecord 0 stepOne).Records demoOne := by
  intro hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := hr
  obtain ⟨_, _, _, _, L, hl, hL⟩ := observed 0 (Nat.zero_le _)
  change some stepOne = some L at hl
  have he := Option.some.inj hl
  subst L
  exact (by decide : ¬ 1 = 0) hL.1

private noncomputable def badStart : below.Rec := { stepOne with start := 2 }

/-- Overwriting the lower count-state stamp leaves the individual lower
payload valid but breaks the adjacent lower carry. -/
theorem broken_adjacent_refused : below.Valid badStart 0 ∧
    ¬ (replaceLower oneRecord 0 badStart).Valid := by
  refine ⟨True.intro, fun hv => ?_⟩
  have h := hv.adjacent badStart stepOne rfl
    (show oneRecord.lower 1 = some stepOne from stop_one_case.2.2.2)
  exact (by decide : ¬ 1 = 2 + 1) h

private noncomputable def alternate : below.Rec := { stepOne with audit := true }

/-- Changing just a recording annotation can leave `LevelRecorded.Records`
true for the actual step-one run. The stronger enactment identity still fails. -/
theorem alternate_step_one_refused :
    cfgOne.recording.Records (demoOne.stock.run 1 Nat.one_pos).1 alternate ∧
    cfgOne.ground (demoOne.stock.run 1 Nat.one_pos).1 alternate output.action ∧
    ¬ (replaceLower oneRecord 1 alternate).Records demoOne := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, Subsingleton.elim _ _⟩, fun hr => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, exactStepOne, _, _⟩ := hr
  have he := exactStepOne Nat.one_pos
  change some alternate = some stepOne at he
  have ha := Option.some.inj he
  have hb : true = false := congrArg LowerRecord.audit ha
  cases hb

end Examples

#print axioms upper_producer
#print axioms producer
#print axioms assemble_b_stop_zero
#print axioms assemble_carries
#print axioms assemble_validStack
#print axioms Examples.stop_zero_case
#print axioms Examples.stop_one_case
#print axioms Examples.post_stop_refused
#print axioms Examples.swapped_run_refused
#print axioms Examples.broken_adjacent_refused
#print axioms Examples.alternate_step_one_refused
#print axioms Examples.none_keeps_linked
#print axioms Examples.actual_fixed_de_and_refuses_changed_d
#print axioms Examples.none_adds_no_outside_counts

end DarkTower.AIF.OutsideKindRecordOfRun
