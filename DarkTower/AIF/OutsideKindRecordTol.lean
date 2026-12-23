import DarkTower.AIF.OutsideKindRecord

/-!
# Tolerance for outside-kind stacked records

A valid record stack is consistent with itself step by step within ε; it is not claimed to be within any bound of the ideal real-valued run.
The enclosure that would give that is named and owed, after the lock.
The selected action is certified by interval dominance on the record's rational boxes, not by the ε-most clause.
-/

namespace DarkTower.AIF.OutsideKindRecord

open scoped BigOperators
open OutsideKindEnactedB

/-- The four numeric inputs to horizon-one enacted smoothing. `B a s s'` is
source first, unlike BL-3E's `stepB a s' s`. -/
structure PairInputs (nS nU : ℕ) (α : Type) where
  prior : Fin nS → α
  B : Fin nU → Fin nS → Fin nS → α
  lik₀ : Fin nS → α
  lik₁ : Fin nS → α

namespace PairInputs

variable {nS nU : ℕ} {α : Type} [Field α] (I : PairInputs nS nU α)

def forward₀ (s : Fin nS) : α := I.lik₀ s * I.prior s

def forward₁ (a : Fin nU) (s' : Fin nS) : α :=
  I.lik₁ s' * ∑ s, I.B a s s' * I.forward₀ s

/-- BL-3E `Inputs.pair` (`LifecycleTransitionCheck.lean:56–63`), on the enacted
row only. Zero evidence gives zero mass, as in `softSmoothedMassUpTo`. -/
def pair (a : Fin nU) (s' s : Fin nS) : α :=
  let e := ∑ z, I.forward₁ a z
  (I.forward₁ a s' / e) * (I.forward₀ s * (∑ z, I.B a s z * I.lik₁ z) / e)

variable {I} in
noncomputable def toReal (I : PairInputs nS nU ℚ) : PairInputs nS nU ℝ :=
  ⟨fun s => I.prior s, fun a s s' => I.B a s s', fun s => I.lik₀ s, fun s => I.lik₁ s⟩

@[simp] theorem pair_toReal (Q : PairInputs nS nU ℚ) (a s' s) :
    Q.toReal.pair a s' s = (Q.pair a s' s : ℝ) := by
  simp [pair, forward₀, forward₁, toReal]

/-- A rational representation requires exact casts of **all** recorded inputs.
If there is none (soft likelihoods need not be rational), the sole fallback
is a residual on the enacted row. Off-action zeros are checked separately. -/
def Checks (I : PairInputs nS nU ℝ) (ε : ℝ) (a : Fin nU)
    (stored : Fin nS → Fin nS → ℝ) : Prop :=
  (∃ Q : PairInputs nS nU ℚ, Q.toReal = I ∧ ∀ s' s, stored s' s = (Q.pair a s' s : ℝ)) ∨
  ((¬ ∃ Q : PairInputs nS nU ℚ, Q.toReal = I) ∧ ∀ s' s, |stored s' s - I.pair a s' s| ≤ ε)

/-- A serialized numeric sidecar can carry the rational witness explicitly.
Omitting it is valid only if the exact inputs have no rational representation. -/
def ChecksPayload (I : PairInputs nS nU ℝ) (ε : ℝ) (a : Fin nU)
    (stored : Fin nS → Fin nS → ℝ) (payload : Option (PairInputs nS nU ℚ)) : Prop :=
  match payload with
  | some Q => Q.toReal = I ∧ ∀ s' s, stored s' s = (Q.pair a s' s : ℝ)
  | none => (¬ ∃ Q : PairInputs nS nU ℚ, Q.toReal = I) ∧
      ∀ s' s, |stored s' s - I.pair a s' s| ≤ ε

theorem checks_iff_payload (I : PairInputs nS nU ℝ) (ε : ℝ) (a : Fin nU) (stored) :
    I.Checks ε a stored ↔ ∃ payload, I.ChecksPayload ε a stored payload := by
  constructor
  · rintro (⟨Q, hQ, hp⟩ | h)
    · exact ⟨some Q, hQ, hp⟩
    · exact ⟨none, h⟩
  · rintro ⟨_ | Q, h⟩
    · exact Or.inr h
    · exact Or.inl ⟨Q, h⟩

private theorem abs_sub_zero_iff {x y : ℝ} : |x - y| ≤ 0 ↔ x = y := by
  rw [abs_nonpos_iff, sub_eq_zero]

theorem checks_zero_iff (I : PairInputs nS nU ℝ) (a : Fin nU) (stored : Fin nS → Fin nS → ℝ) :
    I.Checks 0 a stored ↔ ∀ s' s, stored s' s = I.pair a s' s := by
  constructor
  · rintro (⟨Q, rfl, h⟩ | ⟨_, h⟩)
    · simpa using h
    · simpa only [abs_sub_zero_iff] using h
  · intro h
    by_cases hc : ∃ Q : PairInputs nS nU ℚ, Q.toReal = I
    · obtain ⟨Q, rfl⟩ := hc
      exact Or.inl ⟨Q, rfl, by simpa using h⟩
    · exact Or.inr ⟨hc, by simpa only [abs_sub_zero_iff]⟩

theorem Checks.mono {I : PairInputs nS nU ℝ} {ε ε' a stored}
    (h : I.Checks ε a stored) (hle : ε ≤ ε') : I.Checks ε' a stored :=
  h.imp id fun ⟨hQ, hp⟩ => ⟨hQ, fun s' s => (hp s' s).trans hle⟩

end PairInputs

namespace Record

variable {n₁ nL nE nP nS nO nU : ℕ} {below : RecLevel n₁}
  (R : Record below nL nE nP nS nO nU)

/-- Read the effective likelihood off the actual recorded receipt, not off
`rawKernel` and `stream`. Its presence is required for both enacted steps. -/
noncomputable def recordedLikelihood (t : Fin 2) : Option (Fin nS → ℝ) := do
  let r ← R.core.step t
  let rc ← R.core.rcv t
  r.likOf rc

structure BValidWithin (ε : ℝ) : Prop where
  table : R.B.Valid
  before_eq : ∀ u s s', R.B.before u s' s = R.bBefore.b u s s'
  after_eq : ∀ u s s', R.B.after u s' s = R.bAfter.b u s s'
  rates : R.B.eta = R.etaB ∧ R.B.omega = R.omegaB.val
  action : ∀ r, R.core.step 0 = some r → r.action = R.enacted
  active : R.enacted.isSome ↔ 0 < R.core.stop.val
  model_exists : ∃ x : Trial (Fin nS) (Joint nL nE) (Fin nU) 1,
    x.gen.model.q₀ = R.initial ∧ x.gen.model.B = R.bBefore.norm
  off : ∀ u, some u ≠ R.enacted → ∀ s' s, R.B.pairMass u s' s = 0
  pair : ∀ a, R.enacted = some a →
    ∃ r l₀ l₁, R.core.step 0 = some r ∧ R.recordedLikelihood 0 = some l₀ ∧
      R.recordedLikelihood 1 = some l₁ ∧
      (PairInputs.mk r.D r.B l₀ l₁).Checks ε a (R.B.pairMass a)

variable [NeZero nL] [NeZero nE]

/-- The soft receipt shape stays exact (`RunRecord.lean:728–731`). The raw
kernel and per-kind input are checked against their record-side recomputation;
the unused whole-observation learning vector remains identically zero. -/
def ReceiptWithin (ε : ℝ) : Prop :=
  ∀ t, t ≤ R.core.stop → ∃ K ξ,
    R.core.rcv t = some (.soft _ K ξ 0) ∧
    (∀ s i, |K s i - R.rawKernel s (R.tagged i)| ≤ ε) ∧
    (∀ i, |ξ i - R.vec t (R.tagged i).1 (R.tagged i).2| ≤ ε)

structure UpperValidWithin (ε : ℝ) : Prop where
  run : R.core.RunValid ε
  no_whole_counts : R.core.wholeCounts = none
  eta_nonneg : 0 ≤ R.etaAC
  d_nonneg : ∀ s, 0 ≤ R.core.dBefore s
  d_mass : 0 < ∑ s, R.core.dBefore s
  fixed_d : R.core.dBefore = R.core.dAfter
  fixed_e : R.core.eBefore = R.core.eAfter
  b : R.BValidWithin ε
  -- Pointwise model A/C/D residuals, RunRecord.lean:469–475.
  model : ∀ t r, R.core.step t = some r →
    (∀ s o, |r.A s o - ∏ m, R.before.likelihood.A m s (R.whole o m)| ≤ ε) ∧
    (∀ τ o, |r.C τ o - ∏ m, R.before.preference m (R.whole o m)| ≤ ε) ∧
    r.B = R.bBefore.norm ∧ (∀ s, |r.D s - R.initial s| ≤ ε) ∧
    ∀ p, (r.E p).value = R.core.eBefore p
  passed_iff : ∀ t, (R.passed t).isSome ↔ t ≤ R.core.stop
  outside_active : ∀ t, R.core.stop < t → R.outside t = none
  receipt : R.ReceiptWithin ε
  terminal : ∀ r, R.core.step R.core.stop = some r → r.action = none ∧ r.handedDown = none
  -- Pointwise learned-count residuals, RunRecord.lean:479–482.
  learn_a : ∀ m s o, |R.after.a m s o - ((R.rhoAC.a m).val * R.before.a m s o +
    R.etaAC * ∑ t : Fin 2, R.aTerm t m s o)| ≤ ε
  learn_c : ∀ m o, |R.after.c m o - ((R.rhoAC.c m).val * R.before.c m o +
    R.etaAC * ∑ t : Fin 2, R.vec t m o)| ≤ ε

/-- Record-side constraints at ε. Ascent and all carries copy recorded
payloads, so these are identities rather than residual comparisons. -/
structure ValidWithin (ε : ℝ) : Prop where
  upper : R.UpperValidWithin ε
  lower_iff : ∀ t, (R.lower t).isSome ↔ t ≤ R.core.stop
  lower_valid : ∀ t L, R.lower t = some L → below.Valid L ε
  handed_some : ∀ t, t ≤ R.core.stop → (R.handedFor t).isSome
  descend : ∀ t L d, R.lower t = some L → R.handedFor t = some d →
    ∃ d₁, below.handed L = some d₁ ∧
      ∀ s, |d₁ s - ∑ o, R.link.toState (R.whole o true) s * d o| ≤ ε
  ascend : ∀ t L, R.lower t = some L → R.passed t = below.passed L
  adjacent : ∀ L L', R.lower 0 = some L → R.lower 1 = some L' → below.Carries L L'

private abbrev ExactReceipt := ∀ t, t ≤ R.core.stop →
    R.core.rcv t = some (.soft _ (fun s i => R.rawKernel s (R.tagged i))
      (fun i => R.vec t (R.tagged i).1 (R.tagged i).2) 0)

private theorem receipt_zero : R.ReceiptWithin 0 ↔ R.ExactReceipt := by
  constructor
  · intro h t ht
    obtain ⟨K, ξ, he, hK, hξ⟩ := h t ht
    rw [he, show K = _ from funext fun s => funext fun i =>
      PairInputs.abs_sub_zero_iff.mp (hK s i), show ξ = _ from funext fun i =>
      PairInputs.abs_sub_zero_iff.mp (hξ i)]
  · intro h t ht
    refine ⟨_, _, h t ht, ?_, ?_⟩ <;> simp

omit [NeZero nL] [NeZero nE] in
private theorem stream_fin (t : Fin 2) (ht : t ≤ R.core.stop) : R.stream t.val =
    fun w => R.vec t w.1 w.2 := by
  funext w
  simp [Record.stream, Fin.le_def.mp ht]

private theorem recordedLikelihood_exact (hc : R.ExactReceipt) (t : Fin 2)
    (ht : t ≤ R.core.stop) {r} (hr : R.core.step t = some r) :
    R.recordedLikelihood t = some (fun s => Trial.streamLikelihood R.rawKernel R.stream s t.val) := by
  rw [recordedLikelihood, hr, hc t ht]
  apply congrArg some
  funext s
  rw [Trial.streamLikelihood, R.stream_fin t ht]
  unfold softLikelihood
  exact (Fintype.prod_equiv R.tagged _ _ (fun _ => rfl))

private theorem soft_pair {x : Trial (Fin nS) (Joint nL nE) (Fin nU) 1}
    (a : Fin nU) (s' s : Fin nS) :
    enactedPairMass x R.rawKernel R.stream (some a) a s' s =
      (PairInputs.mk x.gen.model.q₀ x.gen.model.B
        (fun s => Trial.streamLikelihood R.rawKernel R.stream s 0)
        (fun s => Trial.streamLikelihood R.rawKernel R.stream s 1)).pair a s' s := by
  have ha (t : ℕ) : x.actionAt (fun _ => a) t = a := by
    simp [Trial.actionAt, PolicyRollout.policySeq]
  simp only [enactedPairMass, ite_true, Trial.softSmoothedMassUpTo, ha, Nat.reduceSub,
    add_zero, zero_add]
  by_cases he : Smoothing.evidence (Trial.streamLikelihood R.rawKernel R.stream)
      (fun _ => x.gen.model.B a) x.gen.model.q₀ id 1 = 0
  · have hz : ∑ z, (PairInputs.mk x.gen.model.q₀ x.gen.model.B
        (fun s => Trial.streamLikelihood R.rawKernel R.stream s 0)
        (fun s => Trial.streamLikelihood R.rawKernel R.stream s 1)).forward₁ a z = 0 := he
    simp [he, PairInputs.pair, hz]
  · rw [if_neg he, if_neg he]
    simp [PairInputs.pair, PairInputs.forward₁, PairInputs.forward₀,
      Smoothing.smoothed, Smoothing.fwd, Smoothing.bwd, Smoothing.evidence]

private theorem pair_zero (run : R.core.RunValid 0) (rcv : R.ExactReceipt)
    (model : ∀ t r, R.core.step t = some r → r.B = R.bBefore.norm ∧ r.D = R.initial) :
    R.BValidWithin 0 ↔ R.BValid := by
  have inputs (a : Fin nU) (he : R.enacted = some a)
      (ha : R.enacted.isSome ↔ 0 < R.core.stop.val) :
      ∃ r, R.core.step 0 = some r ∧ R.recordedLikelihood 0 = some
        (fun s => Trial.streamLikelihood R.rawKernel R.stream s 0) ∧
      R.recordedLikelihood 1 = some (fun s => Trial.streamLikelihood R.rawKernel R.stream s 1) := by
    have hpos := ha.mp (by simp [he])
    have h₀ : (0 : Fin 2) ≤ R.core.stop := Fin.zero_le _
    have h₁ : (1 : Fin 2) ≤ R.core.stop := by
      exact Fin.le_def.mpr (by change 1 ≤ R.core.stop.val; omega)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((run.step_iff 0).mpr h₀)
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp ((run.step_iff 1).mpr h₁)
    exact ⟨r, hr, R.recordedLikelihood_exact rcv 0 h₀ hr, R.recordedLikelihood_exact rcv 1 h₁ hr'⟩
  constructor
  · intro h
    obtain ⟨x, hxD, hxB⟩ := h.model_exists
    refine ⟨h.table, h.before_eq, h.after_eq, h.rates, h.action, h.active, ⟨x, hxD, hxB, ?_⟩⟩
    funext u s' s
    by_cases hu : some u = R.enacted
    · obtain ⟨r, hr, hl₀, hl₁⟩ := inputs u hu.symm h.active
      obtain ⟨r', l₀, l₁, hr', h₀, h₁, hp⟩ := h.pair u hu.symm
      have er := Option.some.inj (hr'.symm.trans hr)
      have e₀ := Option.some.inj (h₀.symm.trans hl₀)
      have e₁ := Option.some.inj (h₁.symm.trans hl₁)
      subst r' l₀ l₁
      obtain ⟨hb, hd⟩ := model 0 r hr
      rw [← hu, R.soft_pair, hxB, hxD, ← hb, ← hd]
      exact (PairInputs.checks_zero_iff ..).mp hp s' s
    · exact (h.off u hu s' s).trans ((enactedPairMass_off _ _ _ _ _ _ _ hu).symm)
  · intro h
    obtain ⟨x, hxD, hxB, hp⟩ := h.pair
    refine ⟨h.table, h.before_eq, h.after_eq, h.rates, h.action, h.active, ⟨x, hxD, hxB⟩,
      ?_, ?_⟩
    · intro u hu s' s
      rw [hp, enactedPairMass_off _ _ _ _ _ _ _ hu]
    · intro a ha
      obtain ⟨r, hr, h₀, h₁⟩ := inputs a ha h.active
      obtain ⟨hb, hd⟩ := model 0 r hr
      refine ⟨r, _, _, hr, h₀, h₁, (PairInputs.checks_zero_iff ..).mpr ?_⟩
      intro s' s
      rw [hp, ha, R.soft_pair, hxB, hxD, hb, hd]

open PairInputs in
theorem valid_iff_validWithin_zero : R.Valid ↔ R.ValidWithin 0 := by
  constructor
  · intro h
    have hb := (R.pair_zero h.upper.run h.upper.receipt fun t r hr =>
      ⟨(h.upper.model t r hr).2.2.1, (h.upper.model t r hr).2.2.2.1⟩).mpr h.upper.b
    exact ⟨⟨h.upper.run, h.upper.no_whole_counts, h.upper.eta_nonneg, h.upper.d_nonneg,
      h.upper.d_mass, h.upper.fixed_d, h.upper.fixed_e, hb,
      fun t r hr => by simpa only [abs_sub_zero_iff] using
        (show _ ∧ _ ∧ r.B = R.bBefore.norm ∧ (∀ s, r.D s = R.initial s) ∧ _ from
          ⟨(h.upper.model t r hr).1, (h.upper.model t r hr).2.1, (h.upper.model t r hr).2.2.1,
            congrFun (h.upper.model t r hr).2.2.2.1, (h.upper.model t r hr).2.2.2.2⟩),
      h.upper.passed_iff, h.upper.outside_active, R.receipt_zero.mpr h.upper.receipt,
      h.upper.terminal, by simpa only [abs_sub_zero_iff] using h.upper.learn_a,
      by simpa only [abs_sub_zero_iff] using h.upper.learn_c⟩,
      h.lower_iff, h.lower_valid, h.handed_some,
      by simpa only [abs_sub_zero_iff] using h.descend, h.ascend, h.adjacent⟩
  · intro h
    have hm t r hr := h.upper.model t r hr
    simp only [abs_sub_zero_iff] at hm
    have hrcv := R.receipt_zero.mp h.upper.receipt
    have hb := (R.pair_zero h.upper.run hrcv fun t r hr =>
      ⟨(hm t r hr).2.2.1, funext (hm t r hr).2.2.2.1⟩).mp h.upper.b
    exact ⟨⟨h.upper.run, h.upper.no_whole_counts, h.upper.eta_nonneg, h.upper.d_nonneg,
      h.upper.d_mass, h.upper.fixed_d, h.upper.fixed_e, hb,
      fun t r hr => ⟨(hm t r hr).1, (hm t r hr).2.1, (hm t r hr).2.2.1,
        funext (hm t r hr).2.2.2.1, (hm t r hr).2.2.2.2⟩,
      h.upper.passed_iff, h.upper.outside_active, hrcv, h.upper.terminal,
      by simpa only [abs_sub_zero_iff] using h.upper.learn_a,
      by simpa only [abs_sub_zero_iff] using h.upper.learn_c⟩,
      h.lower_iff, h.lower_valid, h.handed_some,
      by simpa only [abs_sub_zero_iff] using h.descend, h.ascend, h.adjacent⟩

private theorem model_mono {r : StepRecord nP nS nO nU 1} {ε ε' : ℝ}
    (h : r.ModelValid ε) (hle : ε ≤ ε') : r.ModelValid ε' :=
  ⟨fun s => (h.1 s).mono hle, fun u s => (h.2.1 u s).mono hle, h.2.2.1.mono hle, h.2.2.2⟩

private theorem belief_mono {r : StepRecord nP nS nO nU 1} {rc ε ε'}
    (h : r.BeliefValidRcv rc ε) (hle : ε ≤ ε') : r.BeliefValidRcv rc ε' := by
  unfold StepRecord.BeliefValidRcv at h ⊢
  split at h
  · exact { h with
      prior_dist := fun p pr hp => (h.prior_dist p pr hp).mono hle
      belief_dist := fun p b hb => (h.belief_dist p b hb).mono hle
      bayes := fun p pr b hp hb s => (h.bayes p pr b hp hb s).trans hle
      logEvidence_eq := fun p pr l hp hl =>
        ⟨(Real.exp_le_exp.mpr (sub_le_sub_left hle l)).trans (h.logEvidence_eq p pr l hp hl).1,
          (h.logEvidence_eq p pr l hp hl).2.trans (Real.exp_le_exp.mpr (add_le_add_right hle l))⟩
      F_eq := fun p f fb l hf hfb hl => (h.F_eq p f fb l hf hfb hl).trans hle }
  · exact { h with prior_dist := fun p pr hp => (h.prior_dist p pr hp).mono hle }

private theorem g_mono {r : StepRecord nP nS nO nU 1} {ε ε'} (h : r.GValid ε)
    (hle : ε ≤ ε') (hb : 0 ≤ r.beta) : r.GValid ε' :=
  have hl := mul_le_mul_of_nonneg_right hle hb
  { h with
    risk_eq := fun p b hp => (h.risk_eq p b hp).trans hl
    ambiguity_eq := fun p b hp => (h.ambiguity_eq p b hp).trans hl
    novelty_eq := fun p b hp => (h.novelty_eq p b hp).trans hl
    sum_eq := fun p hp => (h.sum_eq p hp).trans hl }

private theorem posterior_mono {r : StepRecord nP nS nO nU 1} {ε ε'}
    (h : r.PosteriorValid ε) (hle : ε ≤ ε') : r.PosteriorValid ε' :=
  { h with
    posterior_dist := h.posterior_dist.mono hle
    prior_dist := h.prior_dist.mono hle
    posterior_exp := fun p l hp =>
      ⟨(Real.exp_le_exp.mpr (sub_le_sub_left hle l)).trans (h.posterior_exp p l hp).1,
        (h.posterior_exp p l hp).2.trans (Real.exp_le_exp.mpr (add_le_add_right hle l))⟩
    prior_exp := fun p l hp =>
      ⟨(Real.exp_le_exp.mpr (sub_le_sub_left hle l)).trans (h.prior_exp p l hp).1,
        (h.prior_exp p l hp).2.trans (Real.exp_le_exp.mpr (add_le_add_right hle l))⟩
    posterior_odds := fun p q lp lq fp fq hp hq hf hg =>
      (h.posterior_odds p q lp lq fp fq hp hq hf hg).trans hle
    prior_odds := fun p q lp lq hp hq => (h.prior_odds p q lp lq hp hq).trans hle
    precision := h.precision.trans hle }

private theorem run_mono {C : TrialRecord nP nS nO nU 1} {ε ε'}
    (h : C.RunValid ε) (hle : ε ≤ ε') : C.RunValid ε' := by
  refine { h with
    before := ?_
    atStop := ?_
    chain_some := ?_
    handed_D := ?_
    smoothed_dist := ?_
    smoothed_stop := ?_ }
  · intro t r rc ht hr hc
    have hv := h.before t r rc ht hr hc
    exact { hv with
      model := model_mono hv.model hle
      preference := fun τ => ⟨(hv.preference τ).1.mono hle, (hv.preference τ).2⟩
      belief := belief_mono hv.belief hle
      g := g_mono hv.g hle hv.posterior.beta_pos.le
      posterior := posterior_mono hv.posterior hle
      action := { hv.action with
        estimate := fun s => (hv.action.estimate s).trans hle
        most := fun ht a ha u => (hv.action.most ht a ha u).trans (add_le_add_right hle _) }
      handedDown := { hv.handedDown with
        handed_eq := fun ht d hd o => (hv.handedDown.handed_eq ht d hd o).trans hle
        first_eq := fun d hd o => (hv.handedDown.first_eq d hd o).trans hle } }
  · intro r rc hr hc
    have hv := h.atStop r rc hr hc
    exact { hv with
      model := model_mono hv.model hle
      preference := fun τ => ⟨(hv.preference τ).1.mono hle, (hv.preference τ).2⟩
      belief := belief_mono hv.belief hle
      g := g_mono hv.g hle hv.posterior.beta_pos.le
      posterior := posterior_mono hv.posterior hle
      estimate := fun s => (hv.estimate s).trans hle }
  · intro t ht r r' hr hr' p b hb
    obtain ⟨pr, hp, hpr⟩ := h.chain_some t ht r r' hr hr' p b hb
    exact ⟨pr, hp, fun s => ⟨(hpr s).1.trans hle, (hpr s).2⟩⟩
  · intro d hd
    exact ⟨(h.handed_D d hd).1.mono hle, (h.handed_D d hd).2⟩
  · exact fun t x hx => (h.smoothed_dist t x hx).mono hle
  · exact fun r x hr hx s => (h.smoothed_stop r x hr hx s).trans hle

variable {R} in
theorem ValidWithin.mono {ε ε' : ℝ} (h : R.ValidWithin ε) (hle : ε ≤ ε')
    (lowerMono : ∀ L δ δ', δ ≤ δ' → below.Valid L δ → below.Valid L δ') : R.ValidWithin ε' := by
  refine { h with
    upper := ?_
    lower_valid := fun t L ht => lowerMono L ε ε' hle (h.lower_valid t L ht)
    descend := ?_ }
  · refine { h.upper with
      run := run_mono h.upper.run hle
      b := { h.upper.b with pair := ?_ }
      model := ?_
      receipt := ?_
      learn_a := fun m s o => (h.upper.learn_a m s o).trans hle
      learn_c := fun m o => (h.upper.learn_c m o).trans hle }
    · intro a ha
      obtain ⟨r, l₀, l₁, hr, h₀, h₁, hp⟩ := h.upper.b.pair a ha
      exact ⟨r, l₀, l₁, hr, h₀, h₁, hp.mono hle⟩
    · intro t r hr
      obtain ⟨hA, hC, hB, hD, hE⟩ := h.upper.model t r hr
      exact ⟨fun s o => (hA s o).trans hle, fun τ o => (hC τ o).trans hle,
        hB, fun s => (hD s).trans hle, hE⟩
    · intro t ht
      obtain ⟨K, ξ, hr, hK, hξ⟩ := h.upper.receipt t ht
      exact ⟨K, ξ, hr, fun s i => (hK s i).trans hle, fun i => (hξ i).trans hle⟩
  · intro t L d hL hd
    obtain ⟨d₁, hd₁, hs⟩ := h.descend t L d hL hd
    exact ⟨d₁, hd₁, fun s => (hs s).trans hle⟩

end Record

/-- Valid individual nodes with the same exact raw carries as `ValidStack`. -/
def ValidStackWithin {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE]
    {below : RecLevel n₁} (ε : ℝ) (rs : List (Record below nL nE nP nS nO nU)) : Prop :=
  (∀ r ∈ rs, r.ValidWithin ε) ∧ rs.IsChain Record.Carries

theorem validStack_iff_validStackWithin_zero {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE]
    {below : RecLevel n₁} (rs : List (Record below nL nE nP nS nO nU)) :
    ValidStack rs ↔ ValidStackWithin 0 rs := by
  simp only [ValidStack, ValidStackWithin, Record.valid_iff_validWithin_zero]

/-- Declared δ bound on the emitted record, not the log-certificate cap. The
smallest seeded leak is `1/256` (normalised cells about `4e-3`), over three
orders of magnitude larger. -/
def deltaMax : ℚ := 1 / 2 ^ (20 : ℕ)

def epsilonMax : ℝ := 3 * (deltaMax : ℝ)

/-- Relate the declared record tolerance to the checker tolerance:
`QTrialRecord.check_sound` uses `3 * δ`. -/
def DeclaredTol (εmax ε : ℝ) : Prop := ε ≤ εmax

namespace Record

variable {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE] {below : RecLevel n₁}
  (R : Record below nL nE nP nS nO nU)

def ValidCapped (εmax ε : ℝ) : Prop := DeclaredTol εmax ε ∧ R.ValidWithin ε

theorem validCapped_checker_iff (δ : ℚ) : R.ValidCapped epsilonMax (3 * (δ : ℝ)) ↔
    δ ≤ deltaMax ∧ R.ValidWithin (3 * (δ : ℝ)) := by
  unfold ValidCapped DeclaredTol epsilonMax
  rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 3)]
  norm_cast

theorem over_cap_refused {δ : ℚ} (h : deltaMax < δ) : ¬ R.ValidCapped epsilonMax (3 * (δ : ℝ)) := by
  intro hv
  have hc : 3 * (δ : ℝ) ≤ 3 * (deltaMax : ℝ) := hv.1
  have hh : (deltaMax : ℝ) < (δ : ℝ) := by exact_mod_cast h
  linarith

end Record

/-- Bounds from A0's action boxes. Zero weights are a distinct engine case and
force zero boxes, not a default action for unresolved intervals. -/
structure ActionBoxes (nU : ℕ) where
  lo : Fin nU → ℚ
  hi : Fin nU → ℚ
  ordered : ∀ u, lo u ≤ hi u
  allWeightsZero : Bool
  zero_boxes : allWeightsZero = true → ∀ u, lo u = 0 ∧ hi u = 0

namespace ActionBoxes

variable {nU : ℕ} (B : ActionBoxes nU)

def Dominates (a : Fin nU) : Prop := ∀ u, u ≠ a → B.hi u ≤ B.lo a

def UniqueWinner (a : Fin nU) : Prop := B.Dominates a ∧ ∀ u, B.Dominates u → u = a

def ExactTie (a : Fin nU) : Prop :=
  B.Dominates a ∧ (∃ u, u ≠ a ∧ B.Dominates u) ∧
    ∀ u, B.Dominates u → B.lo u = B.lo a ∧ B.hi u = B.lo a

/-- The tied index depends on action index order: A0 takes the first tied
index (`action.clj:110–141`, `rollout_record.clj:732–737`). Overlapping boxes
without a certificate give `none`, not the first action. -/
inductive Certified (B : ActionBoxes nU) : Option (Fin nU) → Prop where
  | selected {a} : B.allWeightsZero = false → B.UniqueWinner a → Certified B (some a)
  | tied {a} : B.allWeightsZero = false → B.ExactTie a →
      (∀ u, B.Dominates u → a ≤ u) → Certified B (some a)
  | zero {a} : B.allWeightsZero = true → (∀ u, a ≤ u) → Certified B (some a)
  | indeterminate : B.allWeightsZero = false → (∀ a, ¬ B.UniqueWinner a) →
      (∀ a, ¬ B.ExactTie a) → Certified B none

theorem indeterminate_no_index (h : B.Certified none) (a : Fin nU) :
    ¬ B.Certified (some a) := by
  intro ha
  cases h with
  | indeterminate hn hu ht =>
    cases ha with
    | selected _ hw => exact hu a hw
    | tied _ hw _ => exact ht a hw
    | zero hz _ => simp [hn] at hz

variable {B} in
theorem certified_dominates {a} (h : B.Certified (some a)) : B.Dominates a := by
  cases h with
  | selected _ hu => exact hu.1
  | tied _ ht _ => exact ht.1
  | zero hz _ => intro u _; rw [(B.zero_boxes hz u).2, (B.zero_boxes hz a).1]

/-- Exact maximality for every vector enclosed by the recorded rational boxes. -/
theorem certified_max {a} (h : B.Certified (some a)) {m : Fin nU → ℝ}
    (hm : ∀ u, (B.lo u : ℝ) ≤ m u ∧ m u ≤ (B.hi u : ℝ)) (u : Fin nU) : m u ≤ m a := by
  by_cases hu : u = a
  · simp [hu]
  · have hh : (B.hi u : ℝ) ≤ (B.lo a : ℝ) := by
      exact_mod_cast certified_dominates h u hu
    exact (hm u).2.trans (hh.trans (hm a).1)

open PolicyRollout PolicyPrecision in
theorem certified_selects {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {H : ℕ} (x : Trial S O (Fin nU) H) (o : ℕ → O) (β : PolicyTemperature)
    (t : ℕ) (ht : t < H) {a} (h : B.Certified (some a)) {m : Fin nU → ℝ}
    (hm : ∀ u, (B.lo u : ℝ) ≤ m u ∧ m u ≤ (B.hi u : ℝ))
    (hmass : ∀ u, x.actionMass o β t ht u = ENNReal.ofReal (m u)) : x.Selects o β t ht a := by
  intro u
  rw [hmass, hmass]
  exact ENNReal.ofReal_le_ofReal (B.certified_max h hm u)

end ActionBoxes

namespace Record

variable {n₁ nL nE nP nS nO nU : ℕ} {below : RecLevel n₁}
  (R : Record below nL nE nP nS nO nU)

/-- Independent record sidecar; only `some a` can certify an action for a typed
click. An indeterminate step can still have an ε-most point claim in `core`,
but that claim is not a certificate. Terminal steps have no boxes. -/
structure ActionCertified (boxes : Fin 2 → Option (ActionBoxes nU))
    (selected : Fin 2 → Option (Fin nU)) : Prop where
  before : ∀ t, t < R.core.stop → ∃ B, boxes t = some B ∧ B.Certified (selected t)
  no_boxes : ∀ t, R.core.stop ≤ t → boxes t = none ∧ selected t = none
  agrees : ∀ t a, selected t = some a → ∃ r, R.core.step t = some r ∧ r.action = some a

end Record

namespace ToleranceExamples

open Record

private def recordOfValid {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE]
    {below : RecLevel n₁} {r : Record below nL nE nP nS nO nU} (_ : r.Valid) := r

private noncomputable abbrev good := recordOfValid Examples.reference_valid

theorem exact_good : good.ValidWithin 0 :=
  (good.valid_iff_validWithin_zero).mp Examples.reference_valid

-- Replace only the lower handed vector; use the exact upper fixture unchanged.
private def shiftLower {n : ℕ} (b : RecLevel n) (gap : ℝ) : RecLevel n :=
  { b with handed := fun L => (b.handed L).map (fun d s => d s + gap) }

private def shifted {n₁ nL nE nP nS nO nU : ℕ} {b : RecLevel n₁}
    (R : Record b nL nE nP nS nO nU) (gap : ℝ) : Record (shiftLower b gap) nL nE nP nS nO nU where
  core := R.core
  whole := R.whole
  tagged := R.tagged
  before := R.before
  after := R.after
  etaAC := R.etaAC
  rhoAC := R.rhoAC
  bBefore := R.bBefore
  bAfter := R.bAfter
  etaB := R.etaB
  omegaB := R.omegaB
  B := R.B
  enacted := R.enacted
  link := R.link
  lower := R.lower
  passed := R.passed
  outside := R.outside

private noncomputable def seamGap := shifted good (1/50)

private theorem good_at_gap : good.ValidWithin (1/50) :=
  exact_good.mono (by norm_num) (fun _ _ _ _ _ => trivial)

theorem descent_at_gap : seamGap.ValidWithin (1/50) := by
  have h := good_at_gap
  have b := h.upper.b
  refine ⟨⟨h.upper.run, h.upper.no_whole_counts, h.upper.eta_nonneg, h.upper.d_nonneg,
    h.upper.d_mass, h.upper.fixed_d, h.upper.fixed_e,
    ⟨b.table, b.before_eq, b.after_eq, b.rates, b.action, b.active, b.model_exists, b.off, b.pair⟩,
    h.upper.model, h.upper.passed_iff, h.upper.outside_active, h.upper.receipt, h.upper.terminal,
    h.upper.learn_a, h.upper.learn_c⟩,
    h.lower_iff, h.lower_valid, h.handed_some, ?_, h.ascend, h.adjacent⟩
  intro t L d hL hd
  obtain ⟨v, hv, hs⟩ := Examples.reference_valid.descend t L d hL hd
  refine ⟨fun s => v s + 1/50, ?_, fun s => ?_⟩
  · simp only [shiftLower, hv, Option.map_some]
  · change |v s + 1/50 - ∑ o, good.link.toState (good.whole o true) s * d o| ≤ 1/50
    have hs' : v s = ∑ o, good.link.toState (good.whole o true) s * d o := hs s
    rw [← hs']
    norm_num [abs_of_nonneg (show (0 : ℝ) ≤ 1/50 by norm_num)]

theorem descent_just_below_gap_refused : ¬ seamGap.ValidWithin (19/1000) := by
  intro h
  obtain ⟨v, hv, hs⟩ := h.descend 0 () (fun _ => 1) rfl rfl
  have hv' : v = fun _ => (1 : ℝ) + 1/50 := Option.some.inj hv.symm
  have he := hs 0
  change |v 0 - ∑ _ : Fin 1, (1 : ℝ) * 1| ≤ 19/1000 at he
  norm_num [hv'] at he

theorem over_cap_good_refused : ¬ good.ValidCapped epsilonMax (3 * (1 / 1048575 : ℝ)) := by
  intro h
  have hc : (3 : ℝ) * (1 / 1048575) ≤ epsilonMax := h.1
  norm_num [epsilonMax, deltaMax] at hc

private noncomputable def stepTwo : StepRecord 2 1 1 2 1 where
  step := 0
  A := fun _ _ => 1
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  beta0 := 1
  policy := fun p _ => p
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun p => if p = 0 then 49/100 else 51/100
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1/2
  beta := 1
  stateEstimate := fun _ => 1
  action := some 0
  handedDown := some fun _ => 1
  handedFirst := some fun _ => 1

private def exactBoxes (p : Fin 2 → ℚ) : ActionBoxes 2 :=
  ⟨p, p, fun _ => le_rfl, false, by simp⟩

private def unequal := exactBoxes (fun u => if u = 0 then 49/100 else 51/100)

theorem most_is_not_certification : stepTwo.ActionValid (1/50) ∧ ¬ unequal.Certified (some 0) := by
  refine ⟨⟨?_, by decide, ?_⟩, ?_⟩
  · intro s
    norm_num [stepTwo, StepRecord.beliefMass, Fin.sum_univ_two]
  · intro ht a ha u
    have haa : 0 = a := Option.some.inj ha
    subst a
    fin_cases u <;> norm_num [StepRecord.actionMass, stepTwo, Fin.sum_univ_two]
  · intro h
    have hd := ActionBoxes.certified_dominates h 1 (by decide)
    norm_num [unequal, exactBoxes] at hd

private def overlap : ActionBoxes 2 := ⟨fun _ => 2/5, fun _ => 3/5, by norm_num, false, by simp⟩

private theorem overlap_no_dominator (a : Fin 2) : ¬ overlap.Dominates a := by
  intro h
  fin_cases a
  · have h' := h 1 (by decide); norm_num [overlap] at h'
  · have h' := h 0 (by decide); norm_num [overlap] at h'

theorem overlap_indeterminate : overlap.Certified none ∧ ∀ a, ¬ overlap.Certified (some a) :=
  ⟨.indeterminate rfl (fun a h => overlap_no_dominator a h.1)
    (fun a h => overlap_no_dominator a h.1),
    fun a h => overlap_no_dominator a (ActionBoxes.certified_dominates h)⟩

private def tie := exactBoxes (fun _ => 1/2)

private theorem tie_dominates (a : Fin 2) : tie.Dominates a := by
  intro u _
  rfl

theorem tie_first : tie.Certified (some 0) ∧ ¬ tie.Certified (some 1) := by
  refine ⟨.tied rfl ⟨tie_dominates 0, ⟨1, by decide, tie_dominates 1⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩ (fun u _ => Fin.zero_le u), ?_⟩
  intro h
  cases h with
  | selected _ hw => exact (by decide : (0 : Fin 2) ≠ 1) (hw.2 0 (tie_dominates 0))
  | tied _ _ hmin => exact (by decide : ¬ (1 : Fin 2) ≤ 0) (hmin 0 (tie_dominates 0))
  | zero hz _ => cases hz

private def allOne : PairInputs 1 1 ℚ := ⟨fun _ => 1, fun _ _ _ => 1, fun _ => 1, fun _ => 1⟩

private noncomputable def bPlant (stored : ℝ) :=
  { good with
    core := { good.core with
      stop := 1
      step := fun t => (good.core.step 0).map fun (r : StepRecord 1 1 1 1 1) =>
        { r with step := t, action := if t = 0 then some 0 else none }
      rcv := fun _ => some (.said 0) }
    enacted := some 0
    etaB := 0
    B := { good.B with eta := 0, pairMass := fun _ _ _ => stored } }

private theorem bPlant_inputs (stored : ℝ) {r}
    (hr : (bPlant stored).core.step 0 = some r) :
    PairInputs.mk r.D r.B (fun _ => 1) (fun _ => 1) = allOne.toReal := by
  have he : ∃ s, (bPlant stored).core.step 0 = some s ∧ s.D = (fun _ => 1) ∧ s.B = (fun _ _ _ => 1) := by
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨s, hs, hd, hb⟩ := he
  obtain rfl := Option.some.inj (hs.symm.trans hr)
  rw [hd, hb]
  simp [allOne, PairInputs.toReal]

private theorem bPlant_likelihood (stored : ℝ) (t : Fin 2) :
    (bPlant stored).recordedLikelihood t = some (fun _ => 1) := rfl

theorem b_pair_exact_accepted (ε : ℝ) : (bPlant 1).BValidWithin ε := by
  have b := Examples.reference_valid.upper.b
  obtain ⟨x, hxD, hxB, _⟩ := b.pair
  refine ⟨?_, b.before_eq, b.after_eq, ?_, ?_, by decide, ⟨x, hxD, hxB⟩, ?_, ?_⟩
  · change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧
      (∀ _ _ _ : Fin 1, (0 : ℝ) < 2) ∧ ∀ _ _ _ : Fin 1, (1 : ℝ) = 1/2 * 2 + 0 * 1
    norm_num
  · exact ⟨rfl, rfl⟩
  · intro r hr
    obtain rfl := Option.some.inj (Eq.trans (show (bPlant 1).core.step 0 = some _ from rfl).symm hr)
    rfl
  · intro u hu
    exact False.elim (hu (congrArg some (Subsingleton.elim _ _)))
  · intro a _
    refine ⟨_, _, _, rfl, bPlant_likelihood 1 0, bPlant_likelihood 1 1,
      Or.inl ⟨allOne, (bPlant_inputs 1 rfl).symm, ?_⟩⟩
    intro s' s
    norm_num [allOne, PairInputs.pair, PairInputs.forward₀, PairInputs.forward₁, bPlant, good, recordOfValid]

theorem bad_b_pair_refused (ε : ℝ) : ¬ (bPlant 0).ValidWithin ε := by
  intro h
  obtain ⟨r, l₀, l₁, hr, h₀, h₁, hp⟩ := h.upper.b.pair 0 rfl
  have e₀ := Option.some.inj (h₀.symm.trans (bPlant_likelihood 0 0))
  have e₁ := Option.some.inj (h₁.symm.trans (bPlant_likelihood 0 1))
  subst l₀ l₁
  rw [bPlant_inputs 0 hr] at hp
  rcases hp with ⟨Q, hQ, hs⟩ | ⟨hQ, _⟩
  · have hh := hs 0 0
    change (0 : ℝ) = (Q.pair 0 0 0 : ℝ) at hh
    rw [← PairInputs.pair_toReal, hQ, PairInputs.pair_toReal] at hh
    norm_num [allOne, PairInputs.pair, PairInputs.forward₀, PairInputs.forward₁] at hh
  · exact hQ ⟨allOne, rfl⟩

end ToleranceExamples

#print axioms Record.valid_iff_validWithin_zero
#print axioms validStack_iff_validStackWithin_zero
#print axioms Record.ValidWithin.mono
#print axioms ActionBoxes.certified_selects
#print axioms Record.over_cap_refused
#print axioms ToleranceExamples.descent_at_gap
#print axioms ToleranceExamples.descent_just_below_gap_refused
#print axioms ToleranceExamples.over_cap_good_refused
#print axioms ToleranceExamples.exact_good
#print axioms ToleranceExamples.most_is_not_certification
#print axioms ToleranceExamples.overlap_indeterminate
#print axioms ToleranceExamples.tie_first
#print axioms ToleranceExamples.bad_b_pair_refused

end DarkTower.AIF.OutsideKindRecord
