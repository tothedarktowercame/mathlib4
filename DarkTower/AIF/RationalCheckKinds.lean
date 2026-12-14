import DarkTower.AIF.RationalCheckTrial

/-!
# Rational checks for a trial record with kinds

Diagram queue DQ11 (`futon2 wm-defproject.clj`), criterion from claude-11's
r56 Q3.  This module mirrors the tables of a record with kinds over the
rationals and checks the per-kind count clauses.  The cast to the real
record satisfies `TrialRecord.KindCountsValid` at the same tolerance.

The evaluated example has two kinds and one state.  One kind receives a
point and the other receives nothing.  The latter kind's likelihood counts
are forgotten but not incremented.  The example is not claimed to pass the
run check; only its per-kind count clauses are exercised here.

## Declared

* `KindTables.Flattens` is not checked here.
* The precision record is not checked here.
* `TrialKinds` and the combined kinds check are not checked here.  They are
  supplied by the following rational-check modules.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- **The per-kind tables over the rationals.** Non-real fields retain their
types and every real-valued table is replaced by a rational-valued table. -/
structure QKindTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS nO : ℕ) where
  nΩ : ℕ
  tagged : Fin nΩ ≃ Σ m, Fin (nOk m)
  Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ
  zeta : Fin nK → ℚ
  rate0 : Fin nK → ℚ
  muted : Fin nK → Bool
  rcvK : Fin nK → Bool
  vecK : ∀ m, Fin (nOk m) → ℚ
  Az : ∀ m, Fin nS → Fin (nOk m) → ℚ
  Ck : ∀ m, Fin (nOk m) → ℚ
  obsK : ∀ m, Fin (nOk m)
  whole : Fin nO ≃ (∀ m, Fin (nOk m))

namespace QKindTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ}

/-- Read rational per-kind tables over the reals. -/
def toReal (k : QKindTables nK nOk nS nO) : KindTables nK nOk nS nO where
  nΩ := k.nΩ
  tagged := k.tagged
  Ak := fun m s o => k.Ak m s o
  zeta := fun m => k.zeta m
  rate0 := fun m => k.rate0 m
  muted := k.muted
  rcvK := k.rcvK
  vecK := fun m o => k.vecK m o
  Az := fun m s o => k.Az m s o
  Ck := fun m o => k.Ck m o
  obsK := k.obsK
  whole := k.whole

end QKindTables

/-- **The per-kind count tables over the rationals.** -/
structure QKindCountTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS : ℕ) where
  aBefore : ∀ m, Fin nS → Fin (nOk m) → ℚ
  aAfter : ∀ m, Fin nS → Fin (nOk m) → ℚ
  cBefore : ∀ m, Fin (nOk m) → ℚ
  cAfter : ∀ m, Fin (nOk m) → ℚ

namespace QKindCountTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}

/-- Read rational per-kind count tables over the reals. -/
def toReal (kc : QKindCountTables nK nOk nS) : KindCountTables nK nOk nS where
  aBefore := fun m s o => kc.aBefore m s o
  aAfter := fun m s o => kc.aAfter m s o
  cBefore := fun m o => kc.cBefore m o
  cAfter := fun m o => kc.cAfter m o

end QKindCountTables

/-- **The trial precision record over the rationals.** -/
structure QTrialPrecision (nK : ℕ) where
  zeta : Fin nK → ℚ
  rate : Fin nK → ℚ
  floor : ℚ
  rate1 : Fin nK → ℚ
  omega : ℚ
  next : Fin nK → ℚ

namespace QTrialPrecision

/-- Read a rational precision record over the reals. -/
def toReal {nK : ℕ} (P : QTrialPrecision nK) : TrialPrecision nK where
  zeta := fun m => P.zeta m
  rate := fun m => P.rate m
  floor := P.floor
  rate1 := fun m => P.rate1 m
  omega := P.omega
  next := fun m => P.next m

end QTrialPrecision

namespace QTrialRecord

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
  (R : QTrialRecord nP nS nO nU H)

/-- The rational vector recorded for a kind, and zero where the table is
absent or that kind received nothing. -/
def qkindVecAt (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) : ℚ :=
  match kt t with
  | none => 0
  | some k => if k.rcvK m = true then k.vecK m a else 0

/-- Casting the record and tables commutes with reading a kind's masked
vector. -/
theorem kindVecAt_cast
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) :
    R.toReal.kindVecAt (fun t => (kt t).map QKindTables.toReal) t m a =
      (qkindVecAt kt t m a : ℝ) := by
  unfold TrialRecord.kindVecAt qkindVecAt
  cases hkt : kt t with
  | none => simp only [hkt, Option.map_none]; norm_num
  | some k =>
    simp only [hkt, Option.map_some]
    change (if k.rcvK m = true then (k.vecK m a : ℝ) else 0) = _
    split_ifs <;> simp

/-- **The rational clauses corresponding exactly to
`TrialRecord.KindCountsValid`.** -/
def QKindCounts (kc : QKindCountTables nK nOk nS)
    (k : QKindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)) (δ : ℚ) : Prop :=
  0 ≤ δ ∧
  ((∀ m s o, 0 < kc.aBefore m s o) ∧
    (∀ m s o, 0 < kc.aAfter m s o) ∧
    (∀ m o, 0 < kc.cBefore m o) ∧
    (∀ m o, 0 < kc.cAfter m o) ∧
    (∀ s, 0 < R.dBefore s) ∧ (∀ p, 0 ≤ R.eBefore p)) ∧
  (∀ m s o, |k.Ak m s o - kc.aBefore m s o / ∑ a, kc.aBefore m s a| ≤ δ) ∧
  (∀ m o, |k.Ck m o - kc.cBefore m o / ∑ a, kc.cBefore m a| ≤ δ) ∧
  (R.dHanded.isNone = true → ∀ t, ∀ r ∈ R.step t, ∀ s,
    |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ δ) ∧
  (∀ t, ∀ r ∈ R.step t, ∀ p, (r.E p).value = R.eBefore p) ∧
  (0 ≤ R.etaA ∧ 0 ≤ R.etaC ∧ 0 ≤ R.etaE) ∧
  ((0 < R.omegaA ∧ R.omegaA ≤ 1) ∧ (0 < R.omegaC ∧ R.omegaC ≤ 1) ∧
    (0 < R.omegaD ∧ R.omegaD ≤ 1) ∧ (0 < R.omegaE ∧ R.omegaE ≤ 1)) ∧
  (∀ m s o, |kc.aAfter m s o -
    (R.omegaA * kc.aBefore m s o +
      R.etaA * ∑ t, qkindVecAt kt t m o * R.qsmoothedAt t s)| ≤ δ) ∧
  (∀ m o, |kc.cAfter m o -
    (R.omegaC * kc.cBefore m o + R.etaC * ∑ t, qkindVecAt kt t m o)| ≤ δ) ∧
  (∀ s, |R.dAfter s - (R.omegaD * R.dBefore s + R.qsmoothedAt 0 s)| ≤ δ) ∧
  (∀ r ∈ R.step R.stop, ∀ p,
    |R.eAfter p - (R.omegaE * R.eBefore p + R.etaE * r.posterior p)| ≤ δ)

instance (kc : QKindCountTables nK nOk nS) (k : QKindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)) (δ : ℚ) :
    Decidable (R.QKindCounts kc k kt δ) := by
  unfold QKindCounts
  infer_instance

/-- **The rational per-kind count clauses imply `KindCountsValid` at the
same tolerance.** All clauses are exact casts, so no tolerance is added. -/
theorem QKindCounts.sound {kc : QKindCountTables nK nOk nS}
    {k : QKindTables nK nOk nS nO}
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)} {δ : ℚ}
    (h : R.QKindCounts kc k kt δ) :
    R.toReal.KindCountsValid kc.toReal k.toReal
      (fun t => (kt t).map QKindTables.toReal) (δ : ℝ) := by
  obtain ⟨hδ, hpos, hAk, hCk, hD, hE, hη, hω, ha, hc, hd, he⟩ := h
  refine
    { counts_pos := ?_, model_Ak := ?_, model_Ck := ?_, model_D := ?_, model_E := ?_,
      eta_nonneg := ?_, omega_rate := ?_, learn_a := ?_, learn_c := ?_, learn_d := ?_,
      learn_e := ?_ }
  · obtain ⟨ha0, ha1, hc0, hc1, hd0, he0⟩ := hpos
    exact ⟨fun m s o => by change (0 : ℝ) < (kc.aBefore m s o : ℝ); exact_mod_cast ha0 m s o,
      fun m s o => by change (0 : ℝ) < (kc.aAfter m s o : ℝ); exact_mod_cast ha1 m s o,
      fun m o => by change (0 : ℝ) < (kc.cBefore m o : ℝ); exact_mod_cast hc0 m o,
      fun m o => by change (0 : ℝ) < (kc.cAfter m o : ℝ); exact_mod_cast hc1 m o,
      fun s => by change (0 : ℝ) < (R.dBefore s : ℝ); exact_mod_cast hd0 s,
      fun p => by change (0 : ℝ) ≤ (R.eBefore p : ℝ); exact_mod_cast he0 p⟩
  · intro m s o
    have q := hAk m s o
    change |(k.Ak m s o : ℝ) - (kc.aBefore m s o : ℝ) /
      ∑ a, (kc.aBefore m s a : ℝ)| ≤ (δ : ℝ)
    exact_mod_cast q
  · intro m o
    have q := hCk m o
    change |(k.Ck m o : ℝ) - (kc.cBefore m o : ℝ) /
      ∑ a, (kc.cBefore m a : ℝ)| ≤ (δ : ℝ)
    exact_mod_cast q
  · intro hn t r hr s
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have hn' : R.dHanded.isNone = true := by
      have hm : R.dHanded.map castV = none := hn
      cases hd' : R.dHanded with
      | none => rfl
      | some d => rw [hd'] at hm; simp at hm
    have q := hD hn' t r' hr' s
    change |(r'.D s : ℝ) - (R.dBefore s : ℝ) /
      ∑ s', (R.dBefore s' : ℝ)| ≤ (δ : ℝ)
    exact_mod_cast q
  · intro t r hr p
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    show (((r'.E p).value : ℚ) : ℝ) = (R.eBefore p : ℝ)
    rw [hE t r' hr' p]
  · exact ⟨by change (0 : ℝ) ≤ (R.etaA : ℝ); exact_mod_cast hη.1,
      by change (0 : ℝ) ≤ (R.etaC : ℝ); exact_mod_cast hη.2.1,
      by change (0 : ℝ) ≤ (R.etaE : ℝ); exact_mod_cast hη.2.2⟩
  · obtain ⟨⟨a1, a2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩ := hω
    exact ⟨⟨by change (0 : ℝ) < (R.omegaA : ℝ); exact_mod_cast a1,
        by change (R.omegaA : ℝ) ≤ 1; exact_mod_cast a2⟩,
      ⟨by change (0 : ℝ) < (R.omegaC : ℝ); exact_mod_cast c1,
        by change (R.omegaC : ℝ) ≤ 1; exact_mod_cast c2⟩,
      ⟨by change (0 : ℝ) < (R.omegaD : ℝ); exact_mod_cast d1,
        by change (R.omegaD : ℝ) ≤ 1; exact_mod_cast d2⟩,
      ⟨by change (0 : ℝ) < (R.omegaE : ℝ); exact_mod_cast e1,
        by change (R.omegaE : ℝ) ≤ 1; exact_mod_cast e2⟩⟩
  · intro m s o
    simp only [kindVecAt_cast, QTrialRecord.smoothedAt_cast]
    have q := ha m s o
    change |(kc.aAfter m s o : ℝ) -
      ((R.omegaA : ℝ) * (kc.aBefore m s o : ℝ) +
        (R.etaA : ℝ) * ∑ t, (qkindVecAt kt t m o : ℝ) * (R.qsmoothedAt t s : ℝ))| ≤
      (δ : ℝ)
    exact_mod_cast q
  · intro m o
    simp only [kindVecAt_cast]
    have q := hc m o
    change |(kc.cAfter m o : ℝ) -
      ((R.omegaC : ℝ) * (kc.cBefore m o : ℝ) +
        (R.etaC : ℝ) * ∑ t, (qkindVecAt kt t m o : ℝ))| ≤ (δ : ℝ)
    exact_mod_cast q
  · intro s
    simp only [QTrialRecord.smoothedAt_cast]
    have q := hd s
    change |(R.dAfter s : ℝ) -
      ((R.omegaD : ℝ) * (R.dBefore s : ℝ) + (R.qsmoothedAt 0 s : ℝ))| ≤ (δ : ℝ)
    exact_mod_cast q
  · intro r hr p
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have q := he r' hr' p
    change |(R.eAfter p : ℝ) -
      ((R.omegaE : ℝ) * (R.eBefore p : ℝ) + (R.etaE : ℝ) * (r'.posterior p : ℝ))| ≤
      (δ : ℝ)
    exact_mod_cast q

end QTrialRecord

end DarkTower.AIF
