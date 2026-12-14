import DarkTower.AIF.TrialRecordOfRun
import DarkTower.AIF.PrecisionLearning

/-!
# The carried precision of a run gives a valid precision record

Diagram queue DQ11 (`futon2 wm-defproject.clj`), criterion `r54 Q4`.
This module relates a record of a full run of a trial with kinds to the
carried precision specification.  It proves that the recorded rate is the
specification's rate and that a settled carried precision gives a
`TrialPrecision.Valid` record at tolerance zero.

`recordOfRun`, `tablesOfRun`, and `precisionOfRun` construct the fields read
by the relation, so the relation is inhabited for every such run.  Fields of
the trial record which the relation does not read are filled with zero or
`none`; that record has no policies and is not a valid trial record.  The
relation and the theorems hold for a record with any number of policies.

## Declared

* Every kind is marked received at every step.  The run's mask comes with
  the partial-kind step (packet P5).
* The trial runs to its planned length, with no stopping test, until the
  kinds specification has stopping (packet P3).
* Nothing is claimed about the counts clauses of the record.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Modalities
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open DarkTower.WarMachine.ExactBeliefTrajectory

namespace TrialKinds

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU T : ℕ}
  [NeZero nS] [∀ m, NeZero (nOk m)]

/-- A trial record reads the parts of a full run used by the carried
precision record. -/
structure Reads (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (whole : Fin nO ≃ (∀ m, Fin (nOk m)))
    (R : TrialRecord nP nS nO nU T)
    (kt : Fin (T + 1) → Option (KindTables nK nOk nS nO))
    (P : TrialPrecision nK) : Prop where
  stop : R.stop = ⟨T, Nat.lt_succ_self T⟩
  smoothed : ∀ t s, R.smoothedAt t s = r.stateEstimate t.val s
  received : ∀ t m a,
    (match kt t with | none => false | some k' => k'.rcvK m) = true ∧
    (match kt t with | none => 0 | some k' => k'.kindVec (R.vecAt t) m a) =
      (if r.obs t.val m = a then 1 else 0)
  tables : ∀ t, ∃ k', kt t = some k' ∧
    k'.Ak = k.likelihood.A ∧ k'.rate0 = rate₀ ∧ k'.muted = σ.muted ∧
    k'.zeta = (fun m => σ.priorPrecision rate₀ m (0 : Fin nS)) ∧ k'.whole = whole
  precision : P.zeta = z ∧ P.rate = (fun m =>
    k.likelihood.precisionRateKind (fun m _ => z m)
      (fun _ _ => true) rate₀ T
      (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m) ∧
    P.floor = σ.floor ∧ P.rate1 = σ.rate₁ ∧ P.omega = σ.omega ∧
    P.next = k.nextRate F E β hT σ rate₀ r z

/-- The record-side rate is the run-side precision rate when the record
reads the run. -/
theorem Reads.rateOf_eq
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (whole : Fin nO ≃ (∀ m, Fin (nOk m)))
    (R : TrialRecord nP nS nO nU T)
    (kt : Fin (T + 1) → Option (KindTables nK nOk nS nO))
    (P : TrialPrecision nK) (h : Reads k F E β hT σ rate₀ z r whole R kt P)
    (k0 : KindTables nK nOk nS nO) (hk0 : kt 0 = some k0)
    (m : Fin nK) :
    k0.rateOf R kt z m =
      k.likelihood.precisionRateKind (fun m _ => z m) (fun _ _ => true) rate₀ T
        (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m := by
  classical
  obtain ⟨q, hq, hA, hr, -, -, hw0⟩ := h.tables 0
  rw [hk0] at hq
  injection hq with hq
  subst q
  unfold KindTables.rateOf Modal.precisionRateKind Modal.precisionRateOn
  rw [hA, hr]
  simp only [if_true, zero_add]
  congr 2 with s
  let g : ℕ → ℝ := fun τ => r.stateEstimate τ s *
    ∑ a, ((k.likelihood.temper fun m _ => z m).A m s a -
      if r.obs τ m = a then 1 else 0) * Real.log (k.likelihood.A m s a)
  rw [← sum_fin_upTo (le_refl T) g]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [show t.val ≤ T from Nat.le_of_lt_succ t.isLt, if_true]
  obtain ⟨q, hqt, -, -, -, -, hwq⟩ := h.tables t
  have hrcv := (h.received t m 0).1
  rw [hqt] at hrcv
  simp only at hrcv
  rw [hqt]
  simp only [hrcv, if_true, h.smoothed]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hv := (h.received t m a).2
  rw [hqt] at hv
  simp only at hv
  unfold KindTables.kindVec at hv ⊢
  rw [hwq] at hv
  rw [hw0, hv]
  simp only [KindTables.temperedAt, Modal.temper, Modal.partition, hA]

/-- **A record which reads a full run at its carried prior precision has a
valid precision record at tolerance zero.** -/
theorem Reads.precision_valid
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (hz : k.IsTrialPrecisionKind F E β hT σ rate₀ r z)
    (whole : Fin nO ≃ (∀ m, Fin (nOk m)))
    (R : TrialRecord nP nS nO nU T)
    (kt : Fin (T + 1) → Option (KindTables nK nOk nS nO))
    (P : TrialPrecision nK) (h : Reads k F E β hT σ rate₀ z r whole R kt P) :
    ∃ k0, kt 0 = some k0 ∧ P.Valid k0 R kt 0 := by
  classical
  obtain ⟨k0, hk0, hA, hr, hm, -, -⟩ := h.tables 0
  refine ⟨k0, hk0, ?_⟩
  obtain ⟨hPz, hPr, hPf, hPr1, hPω, hPn⟩ := h.precision
  constructor
  · simpa [hPf] using σ.floor_pos
  · simpa [hPω] using And.intro σ.omega_pos σ.omega_le
  · simpa [hPr1] using σ.rate₁_pos
  · intro m hmuted
    rw [hPz]
    exact (hz m).1 (by simpa [hm] using hmuted)
  · intro m hnot
    have hnot' : σ.muted m = false := by simpa [hm] using hnot
    rw [hPr, hPz]
    have heq := h.rateOf_eq k F E β hT σ rate₀ z r whole R kt P k0 hk0 m
    rw [heq]
    simp
  · intro m hnot
    have hnot' : σ.muted m = false := by simpa [hm] using hnot
    have hset := (hz m).2 hnot'
    rw [hPz, hPr, hPf, hset]
    have hp : 0 < max σ.floor
        (k.likelihood.precisionRateKind (fun m _ => z m) (fun _ _ => true) rate₀ T
          (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m) :=
      lt_of_lt_of_le σ.floor_pos (le_max_left _ _)
    field_simp
    simp
  · intro m hmuted
    have hmuted' : σ.muted m = true := by simpa [hm] using hmuted
    rw [hPn, hr]
    unfold KindCounts.nextRate
    exact σ.carriedRate_muted rate₀ _ hmuted'
  · intro m hnot
    have hnot' : σ.muted m = false := by simpa [hm] using hnot
    rw [hPn, hPf, hPω, hPr1, hPr]
    unfold KindCounts.nextRate PrecisionSettings.carriedRate
    simp [hnot']

/-- The direct form for a chosen trial table stored at step zero. -/
theorem precision_valid_of_reads
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (hz : k.IsTrialPrecisionKind F E β hT σ rate₀ r z)
    (whole : Fin nO ≃ (∀ m, Fin (nOk m)))
    (R : TrialRecord nP nS nO nU T)
    (kt : Fin (T + 1) → Option (KindTables nK nOk nS nO))
    (P : TrialPrecision nK) (h : Reads k F E β hT σ rate₀ z r whole R kt P)
    (k0 : KindTables nK nOk nS nO) (hk0 : kt 0 = some k0) :
    P.Valid k0 R kt 0 := by
  obtain ⟨q, hq, hv⟩ := h.precision_valid k F E β hT σ rate₀ z r hz whole R kt P
  rw [hk0] at hq
  injection hq with hq
  simpa [hq] using hv

/-- A trial record containing exactly the state estimates and certain whole
observations that the precision relation reads. -/
noncomputable def recordOfRun
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (whole : Fin nO ≃ (∀ m, Fin (nOk m))) : TrialRecord 0 nS nO nU T where
  stop := ⟨T, Nat.lt_succ_self T⟩
  step := fun _ => none
  rcv := fun t => some (.said (whole.symm (r.obs t.val)))
  smoothed := fun t => some (r.stateEstimate t.val)
  etaA := 0
  etaC := 0
  etaE := 0
  omegaA := 0
  omegaC := 0
  omegaD := 0
  omegaE := 0
  testValue := fun _ => none
  testBound := 0
  aBefore := fun _ _ => 0
  aAfter := fun _ _ => 0
  cBefore := fun _ => 0
  cAfter := fun _ => 0
  dBefore := fun _ => 0
  dAfter := fun _ => 0
  eBefore := fun _ => 0
  eAfter := fun _ => 0
  dHanded := none

/-- The per-step kind tables read from the specification. -/
noncomputable def tablesOfRun
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (σ : PrecisionSettings (Fin nK)) (rate₀ : Fin nK → ℝ)
    (obs : ℕ → ∀ m, Fin (nOk m))
    (whole : Fin nO ≃ (∀ m, Fin (nOk m)))
    (t : Fin (T + 1)) : KindTables nK nOk nS nO where
  Ak := k.likelihood.A
  zeta := fun m => σ.priorPrecision rate₀ m (0 : Fin nS)
  rate0 := rate₀
  muted := σ.muted
  rcvK := fun _ => true
  Az := fun m s a => (k.likelihood.temper (fun m _ =>
    σ.priorPrecision rate₀ m (0 : Fin nS))).A m s a
  Ck := k.preference
  obsK := obs t.val
  whole := whole

/-- The precision record whose fields are the carried specification's
quantities. -/
noncomputable def precisionOfRun
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT)) : TrialPrecision nK where
  zeta := z
  rate := fun m => k.likelihood.precisionRateKind (fun m _ => z m)
    (fun _ _ => true) rate₀ T
    (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m
  floor := σ.floor
  rate1 := σ.rate₁
  omega := σ.omega
  next := k.nextRate F E β hT σ rate₀ r z

/-- The canonical record and tables satisfy `Reads`; hence the relation is
inhabited for every run. -/
theorem reads_recordOfRun
    (k : KindCounts (Fin nS) (fun m => Fin (nOk m)))
    (F : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (E : Habit (Policy (Fin nU) T)) (β : PolicyTemperature) (hT : 0 < T)
    (σ : PrecisionSettings (Fin nK)) (rate₀ z : Fin nK → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT))
    (whole : Fin nO ≃ (∀ m, Fin (nOk m))) :
    Reads k F E β hT σ rate₀ z r whole
      (recordOfRun k F E β hT σ rate₀ r whole)
      (fun t => some (tablesOfRun k σ rate₀ r.obs whole t))
      (precisionOfRun k F E β hT σ rate₀ z r) := by
  classical
  constructor
  · rfl
  · intro t s
    rfl
  · intro t m a
    constructor
    · rfl
    · simp only [tablesOfRun, recordOfRun, TrialRecord.vecAt, Rcv.vec,
        KindTables.kindVec, Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (whole.symm (r.obs t.val))]
      · simp
      · intro b hb hne
        simp [hne]
      · simp
  · intro t
    refine ⟨tablesOfRun k σ rate₀ r.obs whole t, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end TrialKinds

end DarkTower.AIF
