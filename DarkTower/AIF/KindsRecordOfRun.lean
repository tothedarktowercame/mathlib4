import DarkTower.AIF.KindsSoftRun
import DarkTower.AIF.LevelRecordOfRun
import DarkTower.AIF.ReindexObservations
import DarkTower.AIF.ReindexSoftInput

/-!
# The record of a stopped run with kinds

This module constructs the record-side objects for a stopped kinds run.
The run is first transported from the dependent sum of kind outcomes to an
explicit `Fin` numbering of that sum, then its whole observations are
renamed by the supplied numbering.  The resulting `TrialRecord` satisfies
`RunValid` by the generic stopped-run theorem.

`Flattens.stored` records per-kind tempering, `Flattens.likelihood` records
the product of those tempered tables, and `Flattens.preference` records the
product of normalized per-kind preferences.

## Declared

* A stored step may give a kind a point vector, a general nonnegative soft
  vector, or nothing.  The mask and `MaskedVectors` govern these cases.
* No constructed step has every kind unreceived.  Such a step would need a
  `.nothing` receipt instead of the soft receipt built here.
* The stored whole outcome and learning vector `ℓ` are meaningful only when
  all per-kind vectors satisfy `KindTables.Points`.  No kinds clause reads
  `ℓ` otherwise, so a producer may store anything there.
* A kinds step is stored as `.soft` whenever any kind received, including
  when every kind received a point.  It is stored as `.nothing` when no kind
  received, and is never stored as `.said`.
* `TrialKinds.same` does not compare `nΩ` or `tagged` between steps.  Each
  step's `TrialKinds.input` clause uses that step's own numbering.
* `TrialKinds.input` refuses a record whose soft receipt uses a kernel or
  vector unrelated to the stored precise kind tables and per-kind vectors.
* Whole-observation counts are absent.  `CountsValid` is not claimed;
  `KindCountsValid` is the applicable count relation.
* No worked numeric instance is given.
* The stopped precision relation here supersedes P1's full-`TrialRun`
  relation for stopped kinds runs; no equality between those relations is
  claimed.
* `KindCountsValid.counts_pos` refuses nonpositive before or after kind
  counts, a nonpositive first-state count, or a negative habit count.
* `KindCountsValid.model_Ak` and `model_Ck` refuse kind trial tables that are
  not the normalized before-count tables.
* `KindCountsValid.model_D` and `model_E` refuse stored steps whose initial
  belief or habit is not read from the record's before counts.
* `KindCountsValid.eta_nonneg` and `omega_rate` refuse negative learning
  rates or forgetting rates outside `(0, 1]`.
* `KindCountsValid.learn_a` and `learn_c` refuse after-count tables that do
  not apply forgetting and the recorded masked per-kind vector updates.
* `KindCountsValid.learn_d` and `learn_e` refuse after counts that do not use
  the initial smoothed state and the stopped policy posterior.
* Positive weight for one habit policy implies liveness: positive kind counts
  make every entry of the union kernel positive.  The original `record_valid`
  theorem still accepts liveness explicitly, while `record_valid_of_habit`
  derives it from the positive habit.  The combined theorems are supplied a
  settled precision `z`.  Such a `z` exists by
  `KindConcentrations.exists_isStoppedPrecisionKind`.
* Part C assumes at least one kind (`NeZero nK`): with no kinds,
  `TrialKinds.mask` is false for a step that received.
* The incoming rate of every unmuted kind is assumed positive; otherwise it
  is not a gamma-prior rate and `Flattens.precision` is false.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open Modalities

namespace KindsRecordOfRun

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU nΩ H : ℕ}
  [NeZero nS] [NeZero nO] [∀ m, NeZero (nOk m)]

abbrev Obs (nK : ℕ) (nOk : Fin nK → ℕ) := ∀ m, Fin (nOk m)
abbrev Tagged (nK : ℕ) (nOk : Fin nK → ℕ) := Σ m, Fin (nOk m)

def pointVectors (obs : ℕ → Obs nK nOk) : ℕ → ∀ m, Fin (nOk m) → ℝ :=
  fun t m a => if a = obs t m then 1 else 0

theorem pointVectors_nonneg (obs : ℕ → Obs nK nOk) :
    ∀ t m a, 0 ≤ pointVectors obs t m a := by
  intro t m a; unfold pointVectors; split_ifs <;> norm_num

def pointMasked (obs : ℕ → Obs nK nOk) :
    KindConcentrations.MaskedVectors (pointVectors obs) (fun _ _ => true) where
  nonneg := pointVectors_nonneg obs
  zero_of_not_received := by simp

variable (c : KindConcentrations (Fin nS) (fun m : Fin nK => Fin (nOk m)) (Fin nU) H)
  (σ : PrecisionSettings (Fin nK)) (rate₀ : Fin nK → ℝ)
  (F : ForwardModel (Fin nS) (Fin nO) (Fin nU)) (β : PolicyTemperature) (hT : 0 < H)
  (whole : Fin nO ≃ Obs nK nOk) (tagged : Fin nΩ ≃ Tagged nK nOk)
  (obs : ℕ → Obs nK nOk)
  (v : ℕ → ∀ m, Fin (nOk m) → ℝ) (rcv : ℕ → Fin nK → Bool)
  (hv : KindConcentrations.MaskedVectors v rcv)

noncomputable def rawKernel : Fin nS → Tagged nK nOk → ℝ :=
  c.unionKernel (σ.priorPrecision rate₀)

def rawVector : ℕ → Tagged nK nOk → ℝ :=
  fun t => KindConcentrations.unionVector (v t)

noncomputable def numberedKernel : Fin nS → Fin nΩ → ℝ :=
  fun s i => rawKernel c σ rate₀ s (tagged i)

def numberedVector : ℕ → Fin nΩ → ℝ := fun t i => rawVector v t (tagged i)

theorem numberedKernel_nonneg (s i) : 0 ≤ numberedKernel c σ rate₀ tagged s i :=
  KindConcentrations.unionKernel_nonneg c _ _ _

/-- Positive kind counts make every entry of the union kernel positive,
including a muted kind whose tempering exponent is zero. -/
theorem rawKernel_pos (s : Fin nS) (o : Tagged nK nOk) :
    0 < rawKernel c σ rate₀ s o := by
  rcases o with ⟨m, a⟩
  unfold rawKernel KindConcentrations.unionKernel Modal.temper
  apply div_pos
  · apply Real.rpow_pos_of_pos
    exact div_pos (c.kinds.a_pos m s a) (c.kinds.aTotal_pos m s)
  · exact Modal.partition_pos _ _ m s

theorem numbered_likelihood (t s) :
    softLikelihood (numberedKernel c σ rate₀ tagged) (numberedVector tagged v t) s =
      softLikelihood (rawKernel c σ rate₀) (rawVector v t) s :=
  softLikelihood_equiv tagged _ _ _

variable {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (h : (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
    (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
    (rawVector v) (fun p => f p ≤ χ))

noncomputable def numberedStopped
    (h0 : (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
      (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
      (rawVector v) (fun p => f p ≤ χ)) :
    (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
      (numberedKernel c σ rate₀ tagged) (numberedKernel_nonneg c σ rate₀ tagged)
      (numberedVector tagged v) (fun p => f p ≤ χ) :=
  Trial.Stopped.reindexInput _ _ _ _ _ _ _ (numbered_likelihood c σ rate₀ tagged v) h0

noncomputable def recordStopped
    (h0 : (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
      (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
      (rawVector v) (fun p => f p ≤ χ)) :
    ((c.trialζ (σ.priorPrecision rate₀) F β hT).reindexObs whole).Stopped
      (numberedKernel c σ rate₀ tagged) (numberedKernel_nonneg c σ rate₀ tagged)
      (numberedVector tagged v) (fun p => f p ≤ χ) :=
  (numberedStopped c σ rate₀ F β hT tagged v h0).reindexObs whole

def wholeVector : ℕ → Fin nO → ℝ := fun t o => if o = whole.symm (obs t) then 1 else 0

/-- Liveness stated on the original dependent-sum input. -/
def OriginalRunLive (pol : Fin nP ≃ Policy (Fin nU) H) : Prop :=
  ∀ t, t ≤ h.stop → ∃ p, 0 < (c.trialζ (σ.priorPrecision rate₀) F β hT).gen.E.weight (pol p) ∧
    ((c.trialζ (σ.priorPrecision rate₀) F β hT).softBeliefUnder
      (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
      (rawVector v) (pol p) t).isSome

/-- A positive habit policy is live at every stored step because the union
kernel read from positive counts has no zero entry. -/
theorem originalRunLive_of_habit (pol : Fin nP ≃ Policy (Fin nU) H)
    (hE : ∃ π, 0 < c.e.weight π) :
    OriginalRunLive c σ rate₀ F β hT v h pol := by
  obtain ⟨π, hπ⟩ := hE
  intro t ht
  refine ⟨pol.symm π, ?_, ?_⟩
  · simpa [KindConcentrations.trialζ, KindCounts.trialζ] using hπ
  · apply (c.trialζ (σ.priorPrecision rate₀) F β hT).softBeliefUnder_isSome_of_pos
      (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
      (rawVector v) (rawKernel_pos c σ rate₀) (pol (pol.symm π)) t

variable (pol : Fin nP ≃ Policy (Fin nU) H) (out : Fin H → TurnOutput (Fin nU))

noncomputable def baseRecord
    (after : KindConcentrations (Fin nS) (fun m : Fin nK => Fin (nOk m)) (Fin nU) H)
    (ρ : ForgetRates) (η : ℝ) (χ0 : ℝ) : TrialRecord nP nS nO nU H where
  stop := 0; step := fun _ => none; rcv := fun _ => none; smoothed := fun _ => none
  etaA := η; etaC := η; etaE := η
  omegaA := ρ.a.val; omegaC := ρ.c.val; omegaD := ρ.d.val; omegaE := ρ.e.val
  testValue := fun _ => none; testBound := χ0
  wholeCounts := none
  dBefore := c.d; dAfter := after.d
  eBefore := fun p => c.e.weight (pol p); eAfter := fun p => after.e.weight (pol p)
  dHanded := none

noncomputable def record (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    TrialRecord nP nS nO nU H :=
  let x := (c.trialζ (σ.priorPrecision rate₀) F β hT).reindexObs whole
  let after := c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
    (hv) ρ η hη
  x.stoppedRecordObs pol (numberedKernel c σ rate₀ tagged) (numberedKernel_nonneg c σ rate₀ tagged)
    (numberedVector tagged v) (recordStopped c σ rate₀ F β hT whole tagged v h)
    (wholeVector whole obs) out (fun t => whole.symm (obs t)) (baseRecord c pol after ρ η χ)

/-- A record with kinds has no count tables over whole observations. -/
theorem record_wholeCounts_none (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).wholeCounts = none := by
  rfl

noncomputable def kindTableAt (t : ℕ) : KindTables nK nOk nS nO where
  nΩ := nΩ
  tagged := tagged
  Ak := c.kinds.likelihood.A
  zeta := fun m => σ.priorPrecision rate₀ m (0 : Fin nS)
  rate0 := rate₀
  muted := σ.muted
  rcvK := rcv t
  vecK := v t
  Az := (c.kinds.likelihood.temper (σ.priorPrecision rate₀)).A
  Ck := c.kinds.preference
  obsK := obs t
  whole := whole

noncomputable def kindTables : Fin (H + 1) → Option (KindTables nK nOk nS nO) :=
  fun t => if t.val ≤ h.stop then some (kindTableAt c σ rate₀ whole tagged obs v rcv t.val) else none

noncomputable def trialKindTable : KindTables nK nOk nS nO :=
  kindTableAt c σ rate₀ whole tagged obs v rcv 0

noncomputable def precisionRecord (z : Fin nK → ℝ) : TrialPrecision nK where
  zeta := z
  rate := fun m => c.kinds.likelihood.precisionRateKind (fun m _ => z m)
    rcv rate₀ h.stop (v)
    (c.stoppedStateEstimate σ rate₀ F β hT (v) h) m
  floor := σ.floor
  rate1 := σ.rate₁
  omega := σ.omega
  next := c.nextRateStopped σ rate₀ F β hT (v) rcv h z

noncomputable def kindCountTables (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    KindCountTables nK nOk nS :=
  let after := c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
    (hv) ρ η hη
  { aBefore := c.kinds.a
    aAfter := after.kinds.a
    cBefore := c.kinds.c
    cAfter := after.kinds.c }

/-- The constructed stopped record satisfies the run clauses. -/
theorem record_runValid (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (hout : h.Agrees out)
    (hlive : OriginalRunLive c σ rate₀ F β hT v h pol) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).RunValid 0 := by
  let x := c.trialζ (σ.priorPrecision rate₀) F β hT
  let hn := numberedStopped c σ rate₀ F β hT tagged v h
  let hr := recordStopped c σ rate₀ F β hT whole tagged v h
  apply (x.reindexObs whole).stoppedRecordObs_runValid pol _ _ _ hr _ out
    (fun t => whole.symm (obs t))
  · intro τ hτ
    constructor
    · intro o
      change 0 < ∏ m, c.kinds.preference m (whole o m)
      exact Finset.prod_pos fun m _ => c.kinds.preference_pos m (whole o m)
    · change ∑ o, prodMass c.kinds.preference (whole o) = 1
      rw [Equiv.sum_comp whole]
      exact c.kinds.preference_whole_sum
  · exact (Trial.Stopped.reindexObs_agrees (e := whole) (x := x)
      (K := numberedKernel c σ rate₀ tagged)
      (hK := numberedKernel_nonneg c σ rate₀ tagged)
      (ξ := numberedVector tagged v) hn out).mpr
      ((Trial.Stopped.reindexInput_agrees x _ _ _ _ _ _ _ h out).mpr hout)
  · intro t ht
    obtain ⟨p, hp, hb⟩ := hlive t ht
    refine ⟨p, hp, ?_⟩
    rw [Trial.reindexObs_softBeliefUnder]
    rw [x.softBeliefUnder_input_eq _ _ _ _ _ _
      (numbered_likelihood c σ rate₀ tagged v)]
    exact hb
  · simp [baseRecord]

/-- A stored smoothed estimate is the original stopped run's estimate. -/
theorem record_smoothedAt (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (ht : t.val ≤ h.stop) (s : Fin nS) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt t s =
      c.stoppedStateEstimate σ rate₀ F β hT (v) h t.val s := by
  let x := c.trialζ (σ.priorPrecision rate₀) F β hT
  let hn := numberedStopped c σ rate₀ F β hT tagged v h
  let hr := recordStopped c σ rate₀ F β hT whole tagged v h
  simp only [record, Trial.stoppedRecordObs, TrialRecord.smoothedAt]
  rw [if_pos (by simpa [hr, recordStopped, hn, numberedStopped] using ht)]
  change (x.reindexObs whole).softStateEstimateUpTo _ _ _
      hr.stopTemperature hr.stop t.val s = _
  rw [Trial.reindexObs_softStateEstimateUpTo]
  rw [x.softStateEstimateUpTo_input_eq _ _ _ _ _ _
    (numbered_likelihood c σ rate₀ tagged v)]
  rfl

/-- A smoothed estimate after the stop is zero. -/
theorem record_smoothedAt_after (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (ht : h.stop < t.val) (s : Fin nS) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt t s = 0 := by
  simp [record, Trial.stoppedRecordObs, TrialRecord.smoothedAt,
    recordStopped, numberedStopped, show ¬t.val ≤ h.stop by omega]

/-- The posterior stored at the stop is the posterior of the original run. -/
theorem record_stop_posterior (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (r : StepRecord nP nS nO nU H)
    (hr : (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).step
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).stop = some r)
    (p : Fin nP) :
    r.posterior p =
      (c.trialζ (σ.priorPrecision rate₀) F β hT).softPosteriorAt
        (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
        (rawVector v) h.stopTemperature h.stop (pol p) := by
  let x := c.trialζ (σ.priorPrecision rate₀) F β hT
  let hn := numberedStopped c σ rate₀ F β hT tagged v h
  let hs := recordStopped c σ rate₀ F β hT whole tagged v h
  simp only [record, Trial.stoppedRecordObs] at hr
  rw [if_pos (by simp [hs, recordStopped, hn, numberedStopped])] at hr
  injection hr with hr
  subst r
  simp only [Trial.stoppedStepObs, dif_neg (lt_irrefl _), Trial.softStepRecord,
    StepRecord.posterior]
  change (x.reindexObs whole).softPosteriorAt
    (numberedKernel c σ rate₀ tagged) (numberedKernel_nonneg c σ rate₀ tagged)
    (numberedVector tagged v) hs.stopTemperature hs.stop (pol p) = _
  rw [Trial.reindexObs_softPosteriorAt]
  rw [x.softPosteriorAt_input_eq _ _ _ _ _ _
    (numbered_likelihood c σ rate₀ tagged v)]
  rfl

/-- The record's masked per-kind vector is the supplied vector on stored
steps and zero after the stop. -/
theorem record_kindVecAt (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).kindVecAt
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) t m a =
      if t.val ≤ h.stop then v t.val m a else 0 := by
  by_cases ht : t.val ≤ h.stop
  · rw [if_pos ht]
    by_cases hm : rcv t.val m = true
    · simp [TrialRecord.kindVecAt, kindTables, kindTableAt, ht, hm]
    · have hm' : rcv t.val m = false := Bool.eq_false_of_not_eq_true hm
      rw [hv.zero_of_not_received t.val m hm']
      simp [TrialRecord.kindVecAt, kindTables, kindTableAt, ht, hm']
  · rw [if_neg ht]
    simp [TrialRecord.kindVecAt, kindTables, ht]

/-- An unreceived kind has zero recorded vector at that stored step. -/
theorem record_kindVecAt_unreceived (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (ht : t.val ≤ h.stop) (m : Fin nK)
    (hm : rcv t.val m = false) (a : Fin (nOk m)) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).kindVecAt
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) t m a = 0 := by
  simp [TrialRecord.kindVecAt, kindTables, kindTableAt, ht, hm]

/-- Consequently the unreceived kind contributes zero to `learn_a` at the
step. -/
theorem learn_a_step_unreceived (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (ht : t.val ≤ h.stop) (m : Fin nK)
    (hm : rcv t.val m = false) (a : Fin (nOk m)) (s : Fin nS) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).kindVecAt
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) t m a *
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt t s = 0 := by
  rw [record_kindVecAt_unreceived c σ rate₀ F β hT whole tagged obs v rcv hv h pol out
    ρ η hη t ht m hm a, zero_mul]

/-- The same unreceived kind's summand is left out of the precision rate at
the step. -/
theorem precision_rate_step_unreceived (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (ht : t.val ≤ h.stop) (m : Fin nK)
    (hm : rcv t.val m = false) (z : Fin nK → ℝ) (s : Fin nS) :
    (match kindTables c σ rate₀ F β hT whole tagged obs v rcv h t with
      | none => 0
      | some k' =>
        if k'.rcvK m = true then
          (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt t s *
            ∑ a, ((trialKindTable c σ rate₀ whole tagged obs v rcv).temperedAt z m s a -
              k'.vecK m a) * Real.log ((trialKindTable c σ rate₀ whole tagged obs v rcv).Ak m s a)
        else 0) = 0 := by
  simp [kindTables, kindTableAt, ht, hm]

/-- A sum over all planned record indices reduces to the indices through
the stop when every later summand is zero. -/
theorem sum_fin_to_stop (g : Fin (H + 1) → ℝ)
    (hzero : ∀ t : Fin (H + 1), h.stop < t.val → g t = 0) :
    ∑ t, g t = ∑ t ∈ Finset.univ.filter (fun t : Fin (H + 1) => t.val ≤ h.stop), g t := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hle : t.val ≤ h.stop
  · simp [hle]
  · simp [hle, hzero t (by omega)]

theorem sum_fin_eq_range (g : Fin (H + 1) → ℝ) (q : ℕ → ℝ)
    (heq : ∀ t : Fin (H + 1), t.val ≤ h.stop → g t = q t.val)
    (hzero : ∀ t : Fin (H + 1), h.stop < t.val → g t = 0) :
    ∑ t, g t = ∑ t ∈ Finset.range (h.stop + 1), q t := by
  rw [← sum_fin_upTo h.stop_le q]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hle : t.val ≤ h.stop
  · simp [hle, heq t hle]
  · simp [hle, hzero t (by omega)]

/-- The constructed per-kind count tables satisfy every count clause. -/
theorem record_kindCountsValid (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).KindCountsValid
      (kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη)
      (trialKindTable c σ rate₀ whole tagged obs v rcv)
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) 0 := by
  classical
  let after := c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
    (hv) ρ η hη
  let R := record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη
  constructor
  · simp only [record, Trial.stoppedRecordObs, baseRecord]
    exact ⟨c.kinds.a_pos, after.kinds.a_pos, c.kinds.c_pos, after.kinds.c_pos,
      c.d_pos, fun p => c.e.nonneg (pol p)⟩
  · intro m s o
    simp [trialKindTable, kindTableAt, kindCountTables, KindCounts.likelihood,
      KindCounts.aTotal]
  · intro m o
    simp [trialKindTable, kindTableAt, kindCountTables, KindCounts.preference,
      KindCounts.cTotal]
  · intro hd t r hr s
    simp [record, Trial.stoppedRecordObs, baseRecord] at hr ⊢
    rcases hr with ⟨ht, rfl⟩
    simp only [Trial.stoppedStepObs]
    split <;> simp [Trial.softTurnRecord, Trial.softStepRecord, Trial.softBaseRecord,
      Trial.reindexObs, GenerativeModel.reindexObs, KindConcentrations.trialζ,
      KindCounts.trialζ, Modal.whole, KindConcentrations.forward, reindexForwardModel]
  · intro t r hr p
    simp [record, Trial.stoppedRecordObs, baseRecord] at hr ⊢
    rcases hr with ⟨ht, rfl⟩
    simp only [Trial.stoppedStepObs]
    split <;> rfl
  · exact ⟨hη, hη, hη⟩
  · exact ⟨⟨ρ.a.pos, ρ.a.le_one⟩, ⟨ρ.c.pos, ρ.c.le_one⟩,
      ⟨ρ.d.pos, ρ.d.le_one⟩, ⟨ρ.e.pos, ρ.e.le_one⟩⟩
  · intro m s o
    rw [abs_nonpos_iff]
    change (c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
      (hv) ρ η hη).kinds.a m s o -
      (ρ.a.val * c.kinds.a m s o + η * ∑ t,
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).kindVecAt
          (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) t m o *
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt t s) = 0
    unfold KindConcentrations.learnStoppedMasked
    rw [KindConcentrations.learnStopped_a]
    apply sub_eq_zero.mpr
    congr 2
    symm
    apply sum_fin_eq_range (v := v) (h := h)
    · intro t ht
      rw [record_kindVecAt, if_pos ht]
      rw [record_smoothedAt (c := c) (σ := σ) (rate₀ := rate₀) (F := F) (β := β)
        (hT := hT) (whole := whole) (tagged := tagged) (obs := obs) (v := v) (rcv := rcv) (hv := hv) (h := h)
        (pol := pol) (out := out) ρ η hη t ht s]
      rfl
    · intro t ht
      rw [record_kindVecAt, if_neg (by omega)]
      simp
  · intro m o
    rw [abs_nonpos_iff]
    change (c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
      (hv) ρ η hη).kinds.c m o -
      (ρ.c.val * c.kinds.c m o + η * ∑ t,
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).kindVecAt
          (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) t m o) = 0
    unfold KindConcentrations.learnStoppedMasked
    simp only [KindConcentrations.learnStopped, KindConcentrations.learnForgetting]
    apply sub_eq_zero.mpr
    congr 2
    symm
    apply sum_fin_eq_range (v := v) (h := h)
    · intro t ht
      rw [record_kindVecAt, if_pos ht]
    · intro t ht
      rw [record_kindVecAt, if_neg (by omega)]
  · intro s
    rw [abs_nonpos_iff]
    change (c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
      (hv) ρ η hη).d s -
      (ρ.d.val * c.d s +
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).smoothedAt 0 s) = 0
    unfold KindConcentrations.learnStoppedMasked
    simp only [KindConcentrations.learnStopped, KindConcentrations.learnForgetting]
    apply sub_eq_zero.mpr
    congr 1
    exact (record_smoothedAt (c := c) (σ := σ) (rate₀ := rate₀) (F := F) (β := β)
      (hT := hT) (whole := whole) (tagged := tagged) (obs := obs) (v := v) (rcv := rcv) (hv := hv) (h := h)
      (pol := pol) (out := out) ρ η hη 0 (by simp) s).symm
  · intro r hr p
    rw [abs_nonpos_iff]
    change (c.learnStoppedMasked σ rate₀ F β hT (v) rcv h
      (hv) ρ η hη).e.weight (pol p) -
      (ρ.e.val * c.e.weight (pol p) + η * r.posterior p) = 0
    unfold KindConcentrations.learnStoppedMasked
    simp only [KindConcentrations.learnStopped, KindConcentrations.learnForgetting]
    rw [record_stop_posterior (c := c) (σ := σ) (rate₀ := rate₀) (F := F) (β := β)
      (hT := hT) (whole := whole) (tagged := tagged) (obs := obs) (v := v)
      (rcv := rcv) (hv := hv) (h := h) (pol := pol) (out := out) ρ η hη r hr p]
    unfold rawKernel rawVector
    ring

/-! ## The per-kind trial relation -/

variable [NeZero nK]

/-- Per-kind tables are present exactly at the stored steps. -/
theorem record_kinds_stored (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    ∀ t, (kindTables c σ rate₀ F β hT whole tagged obs v rcv h t).isSome ↔
      t ≤ (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).stop := by
  intro t
  simp only [kindTables, Option.isSome_ite, Option.isSome_some, decide_eq_true_eq,
    record, Trial.stoppedRecordObs, recordStopped, Trial.Stopped.reindexObs,
    numberedStopped, Trial.Stopped.reindexInput]
  rfl

/-- Every stored per-kind table has the trial's tables and settings. -/
theorem record_kinds_same (t : Fin (H + 1)) (k' : KindTables nK nOk nS nO)
    (hk : kindTables c σ rate₀ F β hT whole tagged obs v rcv h t = some k') :
    k'.Ak = (trialKindTable c σ rate₀ whole tagged obs v rcv).Ak ∧
      k'.zeta = (trialKindTable c σ rate₀ whole tagged obs v rcv).zeta ∧
      k'.rate0 = (trialKindTable c σ rate₀ whole tagged obs v rcv).rate0 ∧
      k'.muted = (trialKindTable c σ rate₀ whole tagged obs v rcv).muted ∧
      k'.Ck = (trialKindTable c σ rate₀ whole tagged obs v rcv).Ck ∧
      k'.whole = (trialKindTable c σ rate₀ whole tagged obs v rcv).whole := by
  simp only [kindTables] at hk
  split at hk
  · injection hk with hk
    subst k'
    simp [kindTableAt, trialKindTable]
  · contradiction

/-- A stored soft step with at least one received kind is not `nothing`. -/
theorem record_kinds_mask (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (hsome : ∀ τ ≤ h.stop, ∃ m, rcv τ m = true)
    (t : Fin (H + 1)) (k' : KindTables nK nOk nS nO)
    (hk : kindTables c σ rate₀ F β hT whole tagged obs v rcv h t = some k') :
    ((record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).rcv t =
        some .nothing ↔ ∀ m, k'.rcvK m = false) := by
  have ht : t.val ≤ h.stop := by
    simp only [kindTables] at hk
    split at hk
    · assumption
    · contradiction
  have hk' : k' = kindTableAt c σ rate₀ whole tagged obs v rcv t.val := by
    simp only [kindTables, if_pos ht] at hk
    exact Option.some.inj hk.symm
  subst k'
  constructor
  · intro hn
    simp [record, Trial.stoppedRecordObs, recordStopped, numberedStopped, ht] at hn
  · intro hall
    obtain ⟨m, hm⟩ := hsome t.val ht
    have := hall m
    simp [kindTableAt, hm] at this

/-- A stored step is exactly the whole-observation form of its kind tables. -/
theorem record_flattens (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (t : Fin (H + 1)) (r : StepRecord nP nS nO nU H)
    (hr : (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).step t = some r) :
    (kindTableAt c σ rate₀ whole tagged obs v rcv t.val).Flattens r 0 := by
  have ht : t.val ≤ h.stop := by
    simp only [record, Trial.stoppedRecordObs] at hr
    split at hr
    · assumption
    · contradiction
  simp only [record, Trial.stoppedRecordObs, recordStopped, Trial.Stopped.reindexObs,
    numberedStopped, Trial.Stopped.reindexInput, if_pos ht] at hr
  injection hr with hr
  subst r
  have hmodelA (s : Fin nS) (o : Fin nO) :
      ((c.trialζ (σ.priorPrecision rate₀) F β hT).reindexObs whole).gen.model.A s o =
        (c.trialζ (σ.priorPrecision rate₀) F β hT).gen.model.A s (whole o) := rfl
  constructor
  · intro m s
    exact ⟨c.kinds.likelihood.A_nonneg m s, by
      simp [kindTableAt, c.kinds.likelihood.A_sum]⟩
  · intro m
    exact ⟨⟨fun a => (c.kinds.preference_pos m a).le, by
      simp [kindTableAt, c.kinds.preference_sum]⟩, c.kinds.preference_pos m⟩
  · intro m
    constructor
    · intro hm
      change σ.priorPrecision rate₀ m 0 = 0
      exact σ.priorPrecision_muted rate₀ (by simpa [kindTableAt] using hm) 0
    · intro hm
      have hm' : σ.muted m = false := by simpa [kindTableAt] using hm
      have hp := hRate₀ m hm'
      refine ⟨hp, ?_⟩
      simp [kindTableAt, PrecisionSettings.priorPrecision, hm', hp.ne']
  · intro m s a
    simp [kindTableAt, KindTables.tempered, KindTables.temperedAt, Modal.temper,
      Modal.partition, PrecisionSettings.priorPrecision]
  · intro s o
    unfold Trial.stoppedStepObs
    split <;> rw [abs_nonpos_iff] <;> apply sub_eq_zero.mpr
    all_goals
      change (c.kinds.likelihood.temper (σ.priorPrecision rate₀)).joint s (whole o) = _
      simp [Modal.joint, prodMass, kindTableAt, KindTables.tempered,
        KindTables.temperedAt, Modal.temper, Modal.partition,
        PrecisionSettings.priorPrecision]
  · intro τ o
    unfold Trial.stoppedStepObs
    split <;> simp [Trial.softTurnRecord, Trial.softStepRecord, Trial.softBaseRecord,
      kindTableAt, KindConcentrations.trialζ, KindCounts.trialζ,
      Trial.reindexObs, GenerativeModel.reindexObs, Preference.reindex,
      Preference.constant, prodMass]
  · intro hp
    unfold Trial.stoppedStepObs
    split <;> simp [Trial.softTurnRecord, Trial.softStepRecord, Trial.softBaseRecord,
      kindTableAt]

/-- The record-side rate is the stopped run's precision rate. -/
theorem record_rateOf_eq (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (z : Fin nK → ℝ) (m : Fin nK) :
    (trialKindTable c σ rate₀ whole tagged obs v rcv).rateOf
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη)
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) z m =
      c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv
        rate₀ h.stop (v)
        (c.stoppedStateEstimate σ rate₀ F β hT (v) h) m := by
  classical
  unfold KindTables.rateOf Modal.precisionRateKind Modal.precisionRateOn
  simp only [trialKindTable, kindTableAt, if_true, zero_add]
  congr 2 with s
  apply sum_fin_eq_range (c := c) (σ := σ) (rate₀ := rate₀) (F := F) (β := β)
    (hT := hT) (v := v) (h := h)
  · intro t ht
    simp only [kindTables, if_pos ht]
    rw [record_smoothedAt (c := c) (σ := σ) (rate₀ := rate₀) (F := F) (β := β)
      (hT := hT) (whole := whole) (tagged := tagged) (obs := obs) (v := v) (rcv := rcv) (hv := hv) (h := h)
      (pol := pol) (out := out) ρ η hη t ht s]
    simp [kindTableAt, pointVectors, KindTables.temperedAt, Modal.temper,
      Modal.partition]
  · intro t ht
    simp [kindTables, if_neg (not_le_of_gt ht)]

/-- The carried precision record is valid for the stopped kinds run. -/
theorem record_precision_valid (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (z : Fin nK → ℝ)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT (v)
      rcv h z) :
    (precisionRecord c σ rate₀ F β hT v rcv h z).Valid
      (trialKindTable c σ rate₀ whole tagged obs v rcv)
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη)
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) 0 := by
  constructor
  · exact σ.floor_pos
  · exact ⟨σ.omega_pos, σ.omega_le⟩
  · exact σ.rate₁_pos
  · intro m hm
    exact hz.muted m (by simpa [trialKindTable, kindTableAt] using hm)
  · intro m hm
    rw [abs_nonpos_iff]
    apply sub_eq_zero.mpr
    change c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv
      rate₀ h.stop (v)
      (c.stoppedStateEstimate σ rate₀ F β hT (v) h) m = _
    exact (record_rateOf_eq c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη z m).symm
  · intro m hm
    rw [abs_nonpos_iff]
    have hm' : σ.muted m = false := by simpa [trialKindTable, kindTableAt] using hm
    change z m * max σ.floor
      (c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv
        rate₀ h.stop (v)
        (c.stoppedStateEstimate σ rate₀ F β hT (v) h) m) - 1 = 0
    rw [hz.settled m hm']
    have hp : 0 < max σ.floor
        (c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv
          rate₀ h.stop (v)
          (c.stoppedStateEstimate σ rate₀ F β hT (v) h) m) :=
      lt_of_lt_of_le σ.floor_pos (le_max_left _ _)
    field_simp
    norm_num
  · intro m hm
    have hm' : σ.muted m = true := by simpa [trialKindTable, kindTableAt] using hm
    exact σ.carriedRate_muted rate₀ _ hm'
  · intro m hm
    rw [abs_nonpos_iff]
    apply sub_eq_zero.mpr
    have hm' : σ.muted m = false := by simpa [trialKindTable, kindTableAt] using hm
    simp [precisionRecord, KindConcentrations.nextRateStopped,
      PrecisionSettings.carriedRate, hm']

/-- The record, its step tables, and its precision form a trial with kinds. -/
theorem record_trialKinds (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (z : Fin nK → ℝ)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT (v)
      rcv h z) (hsome : ∀ t ≤ h.stop, ∃ m, rcv t m = true) :
    TrialKinds (trialKindTable c σ rate₀ whole tagged obs v rcv)
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h)
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη)
      (precisionRecord c σ rate₀ F β hT v rcv h z) 0 := by
  constructor
  · exact record_kinds_stored c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη
  · intro t k' r hk hr
    have ht : t.val ≤ h.stop := by
      simp only [kindTables] at hk
      split at hk
      · assumption
      · contradiction
    have hk' : k' = kindTableAt c σ rate₀ whole tagged obs v rcv t.val := by
      simp only [kindTables, if_pos ht] at hk
      exact Option.some.inj hk.symm
    subst k'
    exact record_flattens c σ rate₀ F β hT whole tagged obs v rcv hv h pol out hRate₀ ρ η hη t r hr
  · intro t k' hk m
    have ht : t.val ≤ h.stop := by
      simp only [kindTables] at hk
      split at hk
      · assumption
      · contradiction
    simp only [kindTables, if_pos ht] at hk
    injection hk with hk
    subst k'
    constructor
    · intro hfalse
      exact hv.zero_of_not_received t.val m hfalse
    · intro htrue a
      exact hv.nonneg t.val m a
  · intro t k' r hk hr _
    have ht : t.val ≤ h.stop := by
      simp only [kindTables] at hk
      split at hk
      · assumption
      · contradiction
    simp only [kindTables, if_pos ht] at hk
    injection hk with hk
    subst k'
    refine ⟨numberedKernel c σ rate₀ tagged, numberedVector tagged v t.val,
      wholeVector whole obs t.val, ?_, ?_, ?_, ?_⟩
    · simp [record, Trial.stoppedRecordObs, recordStopped, numberedStopped, ht]
      exact ⟨rfl, HEq.rfl, HEq.rfl⟩
    · intro s i
      simp [numberedKernel, rawKernel, KindConcentrations.unionKernel, kindTableAt]
    · intro i
      rfl
    · intro hp
      rfl
  · exact record_kinds_same c σ rate₀ F β hT whole tagged obs v rcv h
  · exact record_kinds_mask c σ rate₀ F β hT whole tagged obs v rcv hv h pol out
      ρ η hη hsome
  · exact record_precision_valid c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη z hz

/-- The stopped kinds run satisfies its run, kinds, and count relations. -/
theorem record_valid (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (z : Fin nK → ℝ)
    (hout : h.Agrees out) (hlive : OriginalRunLive c σ rate₀ F β hT v h pol)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT (v)
      rcv h z) (hsome : ∀ t ≤ h.stop, ∃ m, rcv t m = true) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).RunValid 0 ∧
      TrialKinds (trialKindTable c σ rate₀ whole tagged obs v rcv)
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h)
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη)
        (precisionRecord c σ rate₀ F β hT v rcv h z) 0 ∧
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).KindCountsValid
        (kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη)
        (trialKindTable c σ rate₀ whole tagged obs v rcv)
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) 0 := by
  exact ⟨record_runValid c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη hout hlive,
    record_trialKinds c σ rate₀ F β hT whole tagged obs v rcv hv h pol out
      hRate₀ ρ η hη z hz hsome,
    record_kindCountsValid c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη⟩

/-- The combined validity theorem with liveness discharged by one positive
habit weight. -/
theorem record_valid_of_habit (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (z : Fin nK → ℝ)
    (hout : h.Agrees out) (hE : ∃ π, 0 < c.e.weight π)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT v rcv h z)
    (hsome : ∀ t ≤ h.stop, ∃ m, rcv t m = true) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).RunValid 0 ∧
      TrialKinds (trialKindTable c σ rate₀ whole tagged obs v rcv)
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h)
        (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη)
        (precisionRecord c σ rate₀ F β hT v rcv h z) 0 ∧
      (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).KindCountsValid
        (kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη)
        (trialKindTable c σ rate₀ whole tagged obs v rcv)
        (kindTables c σ rate₀ F β hT whole tagged obs v rcv h) 0 := by
  apply record_valid c σ rate₀ F β hT whole tagged obs v rcv hv h pol out
    hRate₀ ρ η hη z hout
  · exact originalRunLive_of_habit c σ rate₀ F β hT v h pol hE
  · exact hz
  · exact hsome

/-- The record's three validity relations bundled over the same trial and
stored kind tables. -/
theorem record_kindsValid (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (z : Fin nK → ℝ)
    (hout : h.Agrees out) (hE : ∃ π, 0 < c.e.weight π)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT v rcv h z)
    (hsome : ∀ t ≤ h.stop, ∃ m, rcv t m = true) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).KindsValid
      (trialKindTable c σ rate₀ whole tagged obs v rcv)
      (kindTables c σ rate₀ F β hT whole tagged obs v rcv h)
      (precisionRecord c σ rate₀ F β hT v rcv h z)
      (kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη) 0 := by
  obtain ⟨hrun, hkinds, hcounts⟩ :=
    record_valid_of_habit c σ rate₀ F β hT whole tagged obs v rcv hv h pol out
      hRate₀ ρ η hη z hout hE hz hsome
  exact ⟨hrun, hkinds, hcounts⟩

/-- The former all-points theorem is the all-true-mask specialization of
`record_valid`. -/
theorem record_valid_points
    (hp : (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
      (rawKernel c σ rate₀) (KindConcentrations.unionKernel_nonneg c _)
      (rawVector (pointVectors obs)) (fun p => f p ≤ χ))
    (hRate₀ : ∀ m, σ.muted m = false → 0 < rate₀ m)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (z : Fin nK → ℝ)
    (hout : hp.Agrees out)
    (hlive : OriginalRunLive c σ rate₀ F β hT (pointVectors obs) hp pol)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT (pointVectors obs)
      (fun _ _ => true) hp z) :
    (record c σ rate₀ F β hT whole tagged obs (pointVectors obs) (fun _ _ => true)
      (pointMasked obs) hp pol out ρ η hη).RunValid 0 ∧
      TrialKinds
        (trialKindTable c σ rate₀ whole tagged obs (pointVectors obs) (fun _ _ => true))
        (kindTables c σ rate₀ F β hT whole tagged obs (pointVectors obs)
          (fun _ _ => true) hp)
        (record c σ rate₀ F β hT whole tagged obs (pointVectors obs) (fun _ _ => true)
          (pointMasked obs) hp pol out ρ η hη)
        (precisionRecord c σ rate₀ F β hT (pointVectors obs) (fun _ _ => true) hp z) 0 ∧
      (record c σ rate₀ F β hT whole tagged obs (pointVectors obs) (fun _ _ => true)
        (pointMasked obs) hp pol out ρ η hη).KindCountsValid
        (kindCountTables c σ rate₀ F β hT (pointVectors obs) (fun _ _ => true)
          (pointMasked obs) hp ρ η hη)
        (trialKindTable c σ rate₀ whole tagged obs (pointVectors obs) (fun _ _ => true))
        (kindTables c σ rate₀ F β hT whole tagged obs (pointVectors obs)
          (fun _ _ => true) hp) 0 := by
  apply record_valid c σ rate₀ F β hT whole tagged obs (pointVectors obs)
    (fun _ _ => true) (pointMasked obs) hp pol out hRate₀ ρ η hη z hout hlive hz
  intro t ht
  exact ⟨0, rfl⟩

/-- The recorded after tables and next rate are exactly the next trial's inputs. -/
theorem record_next_trial (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (z : Fin nK → ℝ) :
    let after := c.learnStoppedMasked σ rate₀ F β hT (v)
      rcv h (hv) ρ η hη
    let kc := kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη
    let R := record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη
    (kc.aAfter = after.kinds.a) ∧ (kc.cAfter = after.kinds.c) ∧
      (R.dAfter = after.d) ∧ (∀ p, R.eAfter p = after.e.weight (pol p)) ∧
      ((precisionRecord c σ rate₀ F β hT v rcv h z).next =
        c.nextRateStopped σ rate₀ F β hT (v) rcv h z) := by
  exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- Fields with which any constructed kinds record starts. -/
theorem record_start_fields (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    let R := record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη
    R.dBefore = c.d ∧ R.eBefore = (fun p => c.e.weight (pol p)) ∧
      (R.etaA = η ∧ R.etaC = η ∧ R.etaE = η) ∧
      (R.omegaA = ρ.a.val ∧ R.omegaC = ρ.c.val ∧ R.omegaD = ρ.d.val ∧
        R.omegaE = ρ.e.val) ∧ R.testBound = χ := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Fields with which any constructed per-kind count table starts. -/
theorem kindCountTables_start (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :
    let kc := kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη
    kc.aBefore = c.kinds.a ∧ kc.cBefore = c.kinds.c := by
  exact ⟨rfl, rfl⟩

/-- The record settings and trial table settings copied from `σ`. -/
theorem precision_start_fields (z : Fin nK → ℝ) :
    let P := precisionRecord c σ rate₀ F β hT v rcv h z
    let k := trialKindTable c σ rate₀ whole tagged obs v rcv
    P.rate1 = σ.rate₁ ∧ P.omega = σ.omega ∧ P.floor = σ.floor ∧
      k.rate0 = rate₀ ∧ k.muted = σ.muted := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The concentrations used by the kinds trial after this stopped run. -/
noncomputable def nextConcentrations (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) :=
  c.learnStoppedMasked σ rate₀ F β hT v rcv h hv ρ η hη

/-- The prior rate used by the kinds trial after this stopped run. -/
noncomputable def nextPriorRate (z : Fin nK → ℝ) :=
  c.nextRateStopped σ rate₀ F β hT v rcv h z

/-- The record of the next stopped kinds run carries the learned per-kind,
first-state and habit counts, record rates, and precision of this run. -/
theorem record_carries (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)
    (z : Fin nK → ℝ)
    (obs' : ℕ → Obs nK nOk)
    (v' : ℕ → ∀ m, Fin (nOk m) → ℝ) (rcv' : ℕ → Fin nK → Bool)
    (hv' : KindConcentrations.MaskedVectors v' rcv')
    (h' : ((nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη).trialζ
      (σ.priorPrecision (nextPriorRate c σ rate₀ F β hT v rcv h z)) F β hT).Stopped
      (rawKernel (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
        (nextPriorRate c σ rate₀ F β hT v rcv h z))
      (KindConcentrations.unionKernel_nonneg
        (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) _)
      (rawVector v') (fun p => f p ≤ χ))
    (out' : Fin H → TurnOutput (Fin nU)) (z' : Fin nK → ℝ) :
    (record c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη).KindsCarries
      (record (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
        (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT whole tagged obs' v' rcv' hv'
        h' pol out' ρ η hη)
      (kindCountTables c σ rate₀ F β hT v rcv hv h ρ η hη)
      (kindCountTables (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
        (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT v' rcv' hv' h' ρ η hη)
      (precisionRecord c σ rate₀ F β hT v rcv h z)
      (precisionRecord (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
        (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT v' rcv' h' z')
      (trialKindTable c σ rate₀ whole tagged obs v rcv)
      (trialKindTable (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
        (nextPriorRate c σ rate₀ F β hT v rcv h z) whole tagged obs' v' rcv') := by
  obtain ⟨ha, hc, hd, he, hn⟩ :=
    record_next_trial c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη z
  obtain ⟨ha', hc'⟩ := kindCountTables_start
    (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
    (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT v' rcv' hv' h' ρ η hη
  obtain ⟨hd', he', heta', homega', hχ'⟩ := record_start_fields
    (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
    (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT whole tagged obs' v' rcv' hv'
    h' pol out' ρ η hη
  obtain ⟨_, _, heta, homega, hχ⟩ :=
    record_start_fields c σ rate₀ F β hT whole tagged obs v rcv hv h pol out ρ η hη
  obtain ⟨hrate1, homegaP, hfloor, -, hmuted⟩ :=
    precision_start_fields c σ rate₀ F β hT whole tagged obs v rcv h z
  obtain ⟨hrate1', homegaP', hfloor', hrate0', hmuted'⟩ :=
    precision_start_fields
      (nextConcentrations c σ rate₀ F β hT v rcv hv h ρ η hη) σ
      (nextPriorRate c σ rate₀ F β hT v rcv h z) F β hT whole tagged obs' v' rcv' h' z'
  refine {
    counts_a := ha'.trans ha.symm
    counts_c := hc'.trans hc.symm
    counts_de := ⟨hd'.trans hd.symm, he'.trans (funext he).symm⟩
    rates :=
      ⟨⟨heta'.1.trans heta.1.symm,
          heta'.2.1.trans heta.2.1.symm,
          heta'.2.2.trans heta.2.2.symm⟩,
        ⟨homega'.1.trans homega.1.symm,
          homega'.2.1.trans homega.2.1.symm,
          homega'.2.2.1.trans homega.2.2.1.symm,
          homega'.2.2.2.trans homega.2.2.2.symm⟩,
        hχ'.trans hχ.symm⟩
    follows := ?_ }
  refine ⟨fun m => ?_, hrate1'.trans hrate1.symm, homegaP'.trans homegaP.symm,
    hfloor'.trans hfloor.symm, hmuted'.trans hmuted.symm⟩
  exact congrFun hrate0' m |>.trans (congrFun hn m).symm

end KindsRecordOfRun
end DarkTower.AIF
