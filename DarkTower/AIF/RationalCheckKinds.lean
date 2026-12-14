import DarkTower.AIF.RationalCheckTrial

/-!
# Rational checks for a trial record with kinds

Diagram queue DQ11 (`futon2 wm-defproject.clj`), criterion from claude-11's
r56 Q3.  This module mirrors the tables of a record with kinds over the
rationals, checks the per-kind count clauses, certifies tempered likelihood
tables from stored logarithms, and checks `KindTables.Flattens`.  The cast to
the real record satisfies the corresponding real clauses at stated bounds.

The evaluated example has two kinds and one state.  One kind receives a
point and the other receives nothing.  The latter kind's likelihood counts
are forgotten but not incremented.  The example is not claimed to pass the
run check; only its per-kind count clauses are exercised here.

A second evaluated example has two kinds and two states.  One kind is muted
and has exponent zero; the other has exponent two.  Its certified tempered
tables and flattening pass.  A table stored at the wrong exponent and a
muted kind with non-zero precision are each refused.

## Declared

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

/-! ## Certified tempered tables -/

/-- Stored logarithms of a likelihood table and stored unnormalised
tempered entries.  One certificate can be reused with any table of
exponents. -/
structure QTemperCert (nK : ℕ) (nOk : Fin nK → ℕ) (nS : ℕ) where
  logA : ∀ m, Fin nS → Fin (nOk m) → ℚ
  w : ∀ m, Fin nS → Fin (nOk m) → ℚ

/-- A rational table is a certified normalization of `Ak ^ expo`.
`B` bounds the absolute exponent.  The normalization check uses the
cross-multiplied residual
`|tbl * sum w - w| ≤ δ * sum w`; it therefore contains no division.  The
stored table is also required to lie in `[0,1]`, which later bounds products
of kind likelihoods. -/
def QTempered {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}
    (Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ) (expo : Fin nK → ℚ)
    (cert : QTemperCert nK nOk nS) (tbl : ∀ m, Fin nS → Fin (nOk m) → ℚ)
    (δ δl B : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ 0 ≤ δl ∧ 0 ≤ B ∧
  (∀ m, |expo m| ≤ B) ∧
  ∀ m s a,
    0 < Ak m s a ∧
    LogCert n δl (cert.logA m s a) (Ak m s a) ∧
    LogCert n δl (expo m * cert.logA m s a) (cert.w m s a) ∧
    0 ≤ tbl m s a ∧ tbl m s a ≤ 1 ∧
    |tbl m s a * ∑ b, cert.w m s b - cert.w m s a| ≤
      δ * ∑ b, cert.w m s b

instance {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}
    (Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ) (expo : Fin nK → ℚ)
    (cert : QTemperCert nK nOk nS) (tbl : ∀ m, Fin nS → Fin (nOk m) → ℚ)
    (δ δl B : ℚ) (n : ℕ) : Decidable (QTempered Ak expo cert tbl δ δl B n) := by
  unfold QTempered
  infer_instance

/-- Normalizing two positive vectors whose entries differ by a factor
`exp κ` changes each normalized entry by at most `exp (2κ) - 1`. -/
private theorem normalized_close_of_factor {ι : Type*} [Fintype ι]
    (x w : ι → ℝ) (a : ι) {κ : ℝ} (hκ : 0 ≤ κ)
    (hx : ∀ i, 0 < x i) (hw : ∀ i, 0 < w i)
    (hlo : ∀ i, x i * Real.exp (-κ) ≤ w i)
    (hhi : ∀ i, w i ≤ x i * Real.exp κ) :
    |w a / ∑ i, w i - x a / ∑ i, x i| ≤ Real.exp (2 * κ) - 1 := by
  set q := Real.exp κ with hq
  have hq0 : 0 < q := Real.exp_pos κ
  have hq1 : 1 ≤ q := Real.one_le_exp hκ
  have hqi : Real.exp (-κ) = q⁻¹ := Real.exp_neg κ
  have hq2 : Real.exp (2 * κ) = q ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hX : 0 < ∑ i, x i :=
    lt_of_lt_of_le (hx a)
      (Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ a))
  have hW : 0 < ∑ i, w i :=
    lt_of_lt_of_le (hw a)
      (Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ a))
  have hloSum : (∑ i, x i) * q⁻¹ ≤ ∑ i, w i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by simpa [hqi] using hlo i
  have hhiSum : (∑ i, w i) ≤ (∑ i, x i) * q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hhi i
  set X := ∑ i, x i
  set W := ∑ i, w i
  set p := x a / X with hp
  have hxaX : x a ≤ X := Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ a)
  have hp0 : 0 ≤ p := div_nonneg (hx a).le hX.le
  have hp1 : p ≤ 1 := (div_le_one hX).mpr hxaX
  have hpX : p * X = x a := by rw [hp]; field_simp
  have hqi0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqiq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hup : w a / W ≤ p * q ^ 2 := by
    rw [div_le_iff₀ hW]
    have hmul : p * q ^ 2 * (X * q⁻¹) ≤ p * q ^ 2 * W :=
      mul_le_mul_of_nonneg_left hloSum (by positivity)
    have heq : p * q ^ 2 * (X * q⁻¹) = x a * q := by
      calc p * q ^ 2 * (X * q⁻¹) = (p * X) * q * (q⁻¹ * q) := by ring
        _ = x a * q := by rw [hpX, hqiq, mul_one]
    linarith [hhi a]
  have hdn : p * (q⁻¹) ^ 2 ≤ w a / W := by
    rw [le_div_iff₀ hW]
    have hmul : p * (q⁻¹) ^ 2 * W ≤ p * (q⁻¹) ^ 2 * (X * q) :=
      mul_le_mul_of_nonneg_left hhiSum (by positivity)
    have heq : p * (q⁻¹) ^ 2 * (X * q) = x a * q⁻¹ := by
      calc p * (q⁻¹) ^ 2 * (X * q) = (p * X) * q⁻¹ * (q⁻¹ * q) := by ring
        _ = x a * q⁻¹ := by rw [hpX, hqiq, mul_one]
    have hloa : x a * q⁻¹ ≤ w a := by simpa [hqi] using hlo a
    linarith [hloa]
  have hqsq : 1 ≤ q ^ 2 := by nlinarith
  have hqi1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hinvsq : 2 - q ^ 2 ≤ (q⁻¹) ^ 2 := by
    have hprod : q ^ 2 * (q⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
    nlinarith [sq_nonneg (q ^ 2 - 1), sq_nonneg (q - q⁻¹), sq_nonneg (q⁻¹)]
  rw [hq2, abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hinvsq hp0
    nlinarith
  · nlinarith

/-- **A certified rational tempered table is close to the normalized real
power table.**  Its error is
`δ + (exp (2 * (B + 1) * δl) - 1)`: `δ` is the rational normalization
residual and the exponential term is the two logarithm certificates. -/
theorem QTempered.sound {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}
    {Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ} {expo : Fin nK → ℚ}
    {cert : QTemperCert nK nOk nS} {tbl : ∀ m, Fin nS → Fin (nOk m) → ℚ}
    {δ δl B : ℚ} {n : ℕ} (h : QTempered Ak expo cert tbl δ δl B n) :
    ∀ m s a,
      |(tbl m s a : ℝ) - (Ak m s a : ℝ) ^ (expo m : ℝ) /
        ∑ b, (Ak m s b : ℝ) ^ (expo m : ℝ)| ≤
      (δ : ℝ) + (Real.exp (2 * ((B : ℝ) + 1) * (δl : ℝ)) - 1) := by
  obtain ⟨hδ, hδl, hB, hexpo, hall⟩ := h
  intro m s a
  let x : Fin (nOk m) → ℝ := fun b => (Ak m s b : ℝ) ^ (expo m : ℝ)
  let w : Fin (nOk m) → ℝ := fun b => (cert.w m s b : ℝ)
  let κ : ℝ := ((B : ℝ) + 1) * (δl : ℝ)
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hδl' : (0 : ℝ) ≤ (δl : ℝ) := by exact_mod_cast hδl
  have hB' : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hκ : 0 ≤ κ := mul_nonneg (by linarith) hδl'
  have hx : ∀ b, 0 < x b := fun b => Real.rpow_pos_of_pos (by exact_mod_cast (hall m s b).1) _
  have hw : ∀ b, 0 < w b := fun b => (hall m s b).2.2.1.pos
  have hfactor : ∀ b, x b * Real.exp (-κ) ≤ w b ∧ w b ≤ x b * Real.exp κ := by
    intro b
    obtain ⟨hApos, hlogA, hlogw, -, -, -⟩ := hall m s b
    have hla := hlogA.abs_log_sub_le
    have hlw := hlogw.abs_log_sub_le
    have he : |(expo m : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hexpo m
    have hdiff : |Real.log (w b) - (expo m : ℝ) * Real.log (Ak m s b)| ≤ κ := by
      have htri := abs_add_le (Real.log (w b) - (expo m : ℝ) * (cert.logA m s b : ℝ))
        ((expo m : ℝ) * ((cert.logA m s b : ℝ) - Real.log (Ak m s b)))
      have heq : (Real.log (w b) - (expo m : ℝ) * (cert.logA m s b : ℝ)) +
          (expo m : ℝ) * ((cert.logA m s b : ℝ) - Real.log (Ak m s b)) =
          Real.log (w b) - (expo m : ℝ) * Real.log (Ak m s b) := by ring
      rw [heq] at htri
      have hmul : |(expo m : ℝ) * ((cert.logA m s b : ℝ) - Real.log (Ak m s b))| ≤
          (B : ℝ) * (δl : ℝ) := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul he hla (abs_nonneg _) hB'
      have hwlog : |Real.log (w b) - (expo m : ℝ) * (cert.logA m s b : ℝ)| ≤
          (δl : ℝ) := by simpa [w, Rat.cast_mul] using hlw
      dsimp [κ]
      linarith
    have hxlog : x b = Real.exp ((expo m : ℝ) * Real.log (Ak m s b)) := by
      dsimp [x]
      rw [Real.rpow_def_of_pos (by exact_mod_cast hApos)]
      congr 1
      ring
    have hwexp : w b = Real.exp (Real.log (w b)) := (Real.exp_log (hw b)).symm
    rw [abs_le] at hdiff
    constructor
    · rw [hxlog, hwexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [hxlog, hwexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
  have hnorm := normalized_close_of_factor x w a hκ hx hw
    (fun b => (hfactor b).1) (fun b => (hfactor b).2)
  obtain ⟨-, -, -, htbl0, htbl1, hres⟩ := hall m s a
  have hW : 0 < ∑ b, w b :=
    lt_of_lt_of_le (hw a)
      (Finset.single_le_sum (fun b _ => (hw b).le) (Finset.mem_univ a))
  have hres0 : |(tbl m s a : ℝ) * ∑ b, (cert.w m s b : ℝ) -
      (cert.w m s a : ℝ)| ≤ (δ : ℝ) * ∑ b, (cert.w m s b : ℝ) := by
    exact_mod_cast hres
  have hres' : |(tbl m s a : ℝ) * ∑ b, w b - w a| ≤
      (δ : ℝ) * ∑ b, w b := by simpa [w] using hres0
  have hrat : |(tbl m s a : ℝ) - w a / ∑ b, w b| ≤ (δ : ℝ) := by
    rw [show (tbl m s a : ℝ) - w a / ∑ b, w b =
        ((tbl m s a : ℝ) * (∑ b, w b) - w a) / (∑ b, w b) by field_simp,
      abs_div, abs_of_pos hW, div_le_iff₀ hW]
    exact hres'
  have htri := abs_sub_le (tbl m s a : ℝ) (w a / ∑ b, w b) (x a / ∑ b, x b)
  change |(tbl m s a : ℝ) - _| ≤ _
  dsimp [κ, x, w] at hnorm ⊢
  have hnorm' :
      |(cert.w m s a : ℝ) / ∑ i, (cert.w m s i : ℝ) -
          (Ak m s a : ℝ) ^ (expo m : ℝ) /
            ∑ i, (Ak m s i : ℝ) ^ (expo m : ℝ)| ≤
        Real.exp (2 * ((B : ℝ) + 1) * (δl : ℝ)) - 1 := by
    convert hnorm using 1 <;> ring
  linarith [htri, hrat, hnorm']

/-- Under rational side conditions, the generic tempered-table error is at
most `2δ`. -/
theorem QTempered.sound_two_mul {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}
    {Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ} {expo : Fin nK → ℚ}
    {cert : QTemperCert nK nOk nS} {tbl : ∀ m, Fin nS → Fin (nOk m) → ℚ}
    {δ δl B : ℚ} {n : ℕ} (h : QTempered Ak expo cert tbl δ δl B n)
    (hδ1 : δ ≤ 1) (hside : 4 * (B + 1) * δl ≤ δ) :
    ∀ m s a,
      |(tbl m s a : ℝ) - (Ak m s a : ℝ) ^ (expo m : ℝ) /
        ∑ b, (Ak m s b : ℝ) ^ (expo m : ℝ)| ≤ 2 * (δ : ℝ) := by
  have hs := QTempered.sound h
  obtain ⟨hδ, hδl, hB, -, -⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hδ1' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hside' : 4 * ((B : ℝ) + 1) * (δl : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hside
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 1) * (δl : ℝ) := by
    have : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have : (0 : ℝ) ≤ (δl : ℝ) := by exact_mod_cast hδl
    positivity
  have hx1 : 2 * ((B : ℝ) + 1) * (δl : ℝ) < 1 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hx0 hx1
  have hden : 0 < 1 - 2 * ((B : ℝ) + 1) * (δl : ℝ) := by linarith
  have hbound : Real.exp (2 * ((B : ℝ) + 1) * (δl : ℝ)) - 1 ≤ (δ : ℝ) := by
    have hfrac : 1 / (1 - 2 * ((B : ℝ) + 1) * (δl : ℝ)) ≤ 1 + (δ : ℝ) := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith
  intro m s a
  exact (hs m s a).trans (by linarith)

/-! ## The precision rate at the settled precision -/

/-- The logarithms and weights certifying tempering at the settled
precision, together with the stored normalized table at that precision. -/
structure QPrecisionCert (nK : ℕ) (nOk : Fin nK → ℕ) (nS : ℕ) where
  temper : QTemperCert nK nOk nS
  Tz : ∀ m, Fin nS → Fin (nOk m) → ℚ

/-- The rational counterpart of `KindTables.rateOf`, using the certified
settled table and its stored logarithms. -/
def qrateOf {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (k : QKindTables nK nOk nS nO) (R : QTrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (cert : QPrecisionCert nK nOk nS) (m : Fin nK) : ℚ :=
  k.rate0 m + ∑ s, ∑ t : Fin (H + 1),
    match kt t with
    | none => 0
    | some k' =>
      if k'.rcvK m = true then
        R.qsmoothedAt t s *
          ∑ a, (cert.Tz m s a - k'.vecK m a) * cert.temper.logA m s a
      else 0

/-- A record-computed bound for replacing the real settled tempered table
and real logarithms in `rateOf` by their certified rational values.
Smoothed masses are bounded with absolute values, so no extra distribution
or nonnegativity premise is needed. -/
def rateSlack {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (R : QTrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (cert : QPrecisionCert nK nOk nS) (δ δl : ℚ) (m : Fin nK) : ℚ :=
  ∑ s, ∑ t : Fin (H + 1),
    match kt t with
    | none => 0
    | some k' =>
      if k'.rcvK m = true then
        |R.qsmoothedAt t s| * ∑ a,
          (|cert.Tz m s a - k'.vecK m a| * δl +
            2 * δ * (|cert.temper.logA m s a| + δl))
      else 0

/-- **The computed rational slack bounds the precision-rate cast.**  This
holds for every kind, not only unmuted kinds. -/
theorem qrateOf_slack {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {k : QKindTables nK nOk nS nO} {R : QTrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)}
    {P : QTrialPrecision nK} {cert : QPrecisionCert nK nOk nS}
    {δ δl B : ℚ} {n : ℕ}
    (ht : QTempered k.Ak P.zeta cert.temper cert.Tz δ δl B n)
    (hδ1 : δ ≤ 1) (hside : 4 * (B + 1) * δl ≤ δ) (m : Fin nK) :
    |k.toReal.rateOf R.toReal (fun t => (kt t).map QKindTables.toReal)
        P.toReal.zeta m - (qrateOf k R kt cert m : ℝ)| ≤
      (rateSlack R kt cert δ δl m : ℝ) := by
  classical
  have htempBound := QTempered.sound_two_mul ht hδ1 hside
  obtain ⟨hδ, hδl, -, -, hall⟩ := ht
  have hδr : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hδlr : (0 : ℝ) ≤ (δl : ℝ) := by exact_mod_cast hδl
  have hentry : ∀ s a (k' : QKindTables nK nOk nS nO),
      |(k.toReal.temperedAt P.toReal.zeta m s a - k'.toReal.vecK m a) *
          Real.log (k.toReal.Ak m s a) -
        (((cert.Tz m s a - k'.vecK m a) * cert.temper.logA m s a : ℚ) : ℝ)| ≤
      ((|cert.Tz m s a - k'.vecK m a| * δl +
        2 * δ * (|cert.temper.logA m s a| + δl) : ℚ) : ℝ) := by
    intro s a k'
    have hT := htempBound m s a
    have hlog := (hall m s a).2.1.abs_log_sub_le
    have hlog' : |Real.log (k.toReal.Ak m s a) -
        (cert.temper.logA m s a : ℝ)| ≤ (δl : ℝ) := by
      simpa [QKindTables.toReal] using hlog
    have hlogabs : |Real.log (k.toReal.Ak m s a)| ≤
        |(cert.temper.logA m s a : ℝ)| + (δl : ℝ) := by
      have := abs_sub_abs_le_abs_sub (Real.log (k.toReal.Ak m s a))
        (cert.temper.logA m s a : ℝ)
      linarith
    have htri := abs_add_le
      ((k.toReal.temperedAt P.toReal.zeta m s a - (cert.Tz m s a : ℝ)) *
        Real.log (k.toReal.Ak m s a))
      (((cert.Tz m s a : ℝ) - (k'.vecK m a : ℝ)) *
        (Real.log (k.toReal.Ak m s a) - (cert.temper.logA m s a : ℝ)))
    have heq :
        (k.toReal.temperedAt P.toReal.zeta m s a - k'.toReal.vecK m a) *
            Real.log (k.toReal.Ak m s a) -
          (((cert.Tz m s a - k'.vecK m a) * cert.temper.logA m s a : ℚ) : ℝ) =
        (k.toReal.temperedAt P.toReal.zeta m s a - (cert.Tz m s a : ℝ)) *
            Real.log (k.toReal.Ak m s a) +
          (((cert.Tz m s a : ℝ) - (k'.vecK m a : ℝ)) *
            (Real.log (k.toReal.Ak m s a) - (cert.temper.logA m s a : ℝ))) := by
      simp only [QKindTables.toReal, QTrialPrecision.toReal]
      push_cast
      ring
    rw [heq]
    refine htri.trans ?_
    rw [abs_mul, abs_mul]
    have hv : |(cert.Tz m s a : ℝ) - (k'.vecK m a : ℝ)| =
        (|(cert.Tz m s a - k'.vecK m a)| : ℚ) := by norm_num
    rw [hv]
    push_cast
    have hT' : |k.toReal.temperedAt P.toReal.zeta m s a -
        (cert.Tz m s a : ℝ)| ≤ 2 * (δ : ℝ) := by
      simpa [KindTables.temperedAt, QKindTables.toReal, QTrialPrecision.toReal,
        abs_sub_comm] using hT
    nlinarith [mul_le_mul hT' hlogabs (abs_nonneg _)
        (mul_nonneg (by norm_num) hδr),
      mul_le_mul
        (le_refl |(cert.Tz m s a : ℝ) - (k'.vecK m a : ℝ)|) hlog'
        (abs_nonneg _) (abs_nonneg _)]
  unfold KindTables.rateOf qrateOf rateSlack
  simp only [QKindTables.toReal, QTrialPrecision.toReal,
    QTrialRecord.smoothedAt_cast]
  push_cast
  rw [add_sub_add_left_eq_sub]
  have hs : ∀ s,
      |(∑ t : Fin (H + 1),
          match (kt t).map QKindTables.toReal with
          | none => 0
          | some k' => if k'.rcvK m = true then
              (R.qsmoothedAt t s : ℝ) * ∑ a,
                (k.toReal.temperedAt P.toReal.zeta m s a - k'.vecK m a) *
                  Real.log (k.Ak m s a)
            else 0) -
        (∑ t : Fin (H + 1), ((match kt t with
          | none => 0
          | some k' => if k'.rcvK m = true then R.qsmoothedAt t s *
              ∑ a, (cert.Tz m s a - k'.vecK m a) * cert.temper.logA m s a
            else 0 : ℚ) : ℝ))| ≤
        (∑ t : Fin (H + 1), ((match kt t with
          | none => 0
          | some k' => if k'.rcvK m = true then |R.qsmoothedAt t s| *
              ∑ a, (|cert.Tz m s a - k'.vecK m a| * δl +
                2 * δ * (|cert.temper.logA m s a| + δl))
            else 0 : ℚ) : ℝ)) := by
    intro s
    rw [← Finset.sum_sub_distrib]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    cases hkt : kt t with
    | none => simp [hkt, QKindTables.toReal]
    | some k' =>
      by_cases hr : k'.rcvK m = true
      · simp only [hkt, Option.map_some, QKindTables.toReal, hr, if_true,
          Rat.cast_mul, Rat.cast_sum, Rat.cast_abs, Rat.cast_add]
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ => by
            simpa [QKindTables.toReal, QTrialPrecision.toReal, Rat.cast_mul,
              Rat.cast_add, Rat.cast_sub, Rat.cast_abs] using hentry s a k')
      · simp [hkt, QKindTables.toReal, hr]
  rw [← Finset.sum_sub_distrib]
  push_cast
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hs s)

/-- **The decidable rational clauses for a trial precision record.**  The
rate clause includes the record-computed approximation slack, so the real
conclusion uses exactly the supplied tolerance `ε`. -/
def QPrecision {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (P : QTrialPrecision nK) (k : QKindTables nK nOk nS nO)
    (R : QTrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (cert : QPrecisionCert nK nOk nS) (δ δl B : ℚ) (n : ℕ) (ε : ℚ) : Prop :=
  0 ≤ ε ∧ δ ≤ ε ∧ δ ≤ 1 ∧ 4 * (B + 1) * δl ≤ δ ∧
  QTempered k.Ak P.zeta cert.temper cert.Tz δ δl B n ∧
  0 < P.floor ∧
  (0 < P.omega ∧ P.omega ≤ 1) ∧
  (∀ m, 0 < P.rate1 m) ∧
  (∀ m, k.muted m = true → P.zeta m = 0) ∧
  (∀ m, k.muted m = false →
    |P.rate m - qrateOf k R kt cert m| + rateSlack R kt cert δ δl m ≤ ε) ∧
  (∀ m, k.muted m = false →
    |P.zeta m * max P.floor (P.rate m) - 1| ≤ ε) ∧
  (∀ m, k.muted m = true → P.next m = k.rate0 m) ∧
  (∀ m, k.muted m = false →
    |P.next m - max P.floor
      (P.omega * P.rate m + (1 - P.omega) * P.rate1 m)| ≤ ε)

instance {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (P : QTrialPrecision nK) (k : QKindTables nK nOk nS nO)
    (R : QTrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (cert : QPrecisionCert nK nOk nS) (δ δl B : ℚ) (n : ℕ) (ε : ℚ) :
    Decidable (QPrecision P k R kt cert δ δl B n ε) := by
  unfold QPrecision
  infer_instance

/-- **A passing rational precision check implies `TrialPrecision.Valid` at
exactly the supplied tolerance.** -/
theorem QPrecision.sound {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {P : QTrialPrecision nK} {k : QKindTables nK nOk nS nO}
    {R : QTrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)}
    {cert : QPrecisionCert nK nOk nS} {δ δl B ε : ℚ} {n : ℕ}
    (h : QPrecision P k R kt cert δ δl B n ε) :
    P.toReal.Valid k.toReal R.toReal
      (fun t => (kt t).map QKindTables.toReal) (ε : ℝ) := by
  obtain ⟨hε, hδε, hδ1, hside, ht, hfloor, homega, hrate1, hmuted,
    hrate, hsettled, hnextMuted, hnext⟩ := h
  have hslack := qrateOf_slack (R := R) (kt := kt) ht hδ1 hside
  refine {
    floor_pos := by change (0 : ℝ) < (P.floor : ℝ); exact_mod_cast hfloor
    omega_rate := ⟨by change (0 : ℝ) < (P.omega : ℝ); exact_mod_cast homega.1,
      by change (P.omega : ℝ) ≤ 1; exact_mod_cast homega.2⟩
    rate1_pos := fun m => by change (0 : ℝ) < (P.rate1 m : ℝ); exact_mod_cast hrate1 m
    muted := fun m hm => by
      simp only [QTrialPrecision.toReal]
      exact_mod_cast hmuted m hm
    rate_eq := ?_
    settled := ?_
    next_muted := ?_
    next_eq := ?_ }
  · intro m hm
    have hr := hrate m hm
    have hr' : |(P.rate m : ℝ) - (qrateOf k R kt cert m : ℝ)| +
        (rateSlack R kt cert δ δl m : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hr
    have htri := abs_sub_le (P.rate m : ℝ) (qrateOf k R kt cert m : ℝ)
      (k.toReal.rateOf R.toReal (fun t => (kt t).map QKindTables.toReal)
        P.toReal.zeta m)
    have hslack' : |(qrateOf k R kt cert m : ℝ) -
        k.toReal.rateOf R.toReal (fun t => (kt t).map QKindTables.toReal)
          P.toReal.zeta m| ≤ (rateSlack R kt cert δ δl m : ℝ) := by
      simpa [abs_sub_comm] using hslack m
    change |(P.rate m : ℝ) -
      k.toReal.rateOf R.toReal (fun t => (kt t).map QKindTables.toReal)
        P.toReal.zeta m| ≤ (ε : ℝ)
    linarith
  · intro m hm
    have hs := hsettled m hm
    simp only [QTrialPrecision.toReal]
    exact_mod_cast hs
  · intro m hm
    simp only [QTrialPrecision.toReal, QKindTables.toReal]
    exact_mod_cast hnextMuted m hm
  · intro m hm
    have hn := hnext m hm
    simp only [QTrialPrecision.toReal]
    exact_mod_cast hn

private theorem abs_prod_sub_prod_le_card_mul {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1)
    (hfg : ∀ i, |f i - g i| ≤ ε) :
    |∏ i, f i - ∏ i, g i| ≤ Fintype.card ι * ε := by
  classical
  let u : Finset ι := Finset.univ
  have aux : ∀ s : Finset ι, |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * ε := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hgf0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i _ => hg0 i
      have hgf1 : ∏ i ∈ s, g i ≤ 1 :=
        Finset.prod_le_one (fun i _ => hg0 i) (fun i _ => hg1 i)
      have hfa : |f a| ≤ 1 := by rw [abs_of_nonneg (hf0 a)]; exact hf1 a
      have hpg : |∏ i ∈ s, g i| ≤ 1 := by rw [abs_of_nonneg hgf0]; exact hgf1
      calc
        |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i| =
            |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) +
              (f a - g a) * ∏ i ∈ s, g i| := by congr 1 <;> ring
        _ ≤ |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| +
              |f a - g a| * |∏ i ∈ s, g i| := by
                simpa [abs_mul] using abs_add_le
                  (f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i))
                  ((f a - g a) * ∏ i ∈ s, g i)
        _ ≤ 1 * (s.card * ε) + ε * 1 :=
          add_le_add
            (mul_le_mul hfa ih (abs_nonneg _) (by norm_num))
            (mul_le_mul (hfg a) hpg (abs_nonneg _) hε)
        _ = (insert a s).card * ε := by simp [ha, Nat.cast_add, Nat.cast_one]; ring
  simpa [u] using aux u

/-- Rational point vectors, used by the decidable outcome clause. -/
def QKindTables.QPoints (k : QKindTables nK nOk nS nO) : Prop :=
  ∀ m a, k.vecK m a = if a = k.obsK m then 1 else 0

instance (k : QKindTables nK nOk nS nO) : Decidable k.QPoints := by
  unfold QKindTables.QPoints
  infer_instance

theorem QKindTables.qPoints_iff_points (k : QKindTables nK nOk nS nO) :
    k.QPoints ↔ k.toReal.Points := by
  constructor
  · intro h m a
    simp only [QKindTables.toReal]
    rw [h m a]
    split <;> simp_all
  · intro h m a
    simp only [QKindTables.toReal] at h
    have ha := h m a
    by_cases heq : a = k.obsK m
    · simp [heq] at ha ⊢
      exact_mod_cast ha
    · simp [heq] at ha ⊢
      exact_mod_cast ha

/-- **The rational clauses mirroring `KindTables.Flattens`.**  The stored
precise table is certified separately from the table mirror. -/
def QFlattens (k : QKindTables nK nOk nS nO) (cert : QTemperCert nK nOk nS)
    (r : QStepRecord nP nS nO nU H) (δ δl B : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ 4 * (B + 1) * δl ≤ δ ∧
  (∀ m s, QStepRecord.QDist δ (k.Ak m s)) ∧
  (∀ m, QStepRecord.QDist δ (k.Ck m) ∧ ∀ a, 0 < k.Ck m a) ∧
  (∀ m, (k.muted m = true → k.zeta m = 0) ∧
    (k.muted m = false → 0 < k.rate0 m ∧ |k.zeta m * k.rate0 m - 1| ≤ δ)) ∧
  QTempered k.Ak k.zeta cert k.Az δ δl B n ∧
  (∀ s o, |r.A s o - ∏ m, k.Az m s (k.whole o m)| ≤ δ) ∧
  (∀ τ o, |r.C τ o - ∏ m, k.Ck m (k.whole o m)| ≤ δ) ∧
  (k.QPoints → r.obs = k.whole.symm k.obsK)

instance (k : QKindTables nK nOk nS nO) (cert : QTemperCert nK nOk nS)
    (r : QStepRecord nP nS nO nU H) (δ δl B : ℚ) (n : ℕ) :
    Decidable (QFlattens k cert r δ δl B n) := by
  unfold QFlattens
  infer_instance

/-- **A passing rational flattening check implies real flattening.**  The
likelihood pays `δ` for its rational residual and `2δ` for each kind's
certified tempered entry.  The common bound `((3 + 2 nK) * δ)` also covers
the stored-table clause when there are no kinds. -/
theorem QFlattens.sound {k : QKindTables nK nOk nS nO}
    {cert : QTemperCert nK nOk nS} {r : QStepRecord nP nS nO nU H}
    {δ δl B : ℚ} {n : ℕ} (h : QFlattens k cert r δ δl B n) :
    k.toReal.Flattens r.toReal
      ((3 + 2 * (nK : ℝ)) * (δ : ℝ)) := by
  classical
  obtain ⟨hδ, hδ1, hside, hAk, hCk, hprec, htemp, hA, hC, hout⟩ := h
  have hδr : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hbase : (δ : ℝ) ≤ (3 + 2 * (nK : ℝ)) * (δ : ℝ) := by
    have : (0 : ℝ) ≤ nK := Nat.cast_nonneg _
    nlinarith
  refine {
    kind_dist := fun m s => (hAk m s).isDist.mono hbase
    pref_dist := fun m => ⟨(hCk m).1.isDist.mono hbase,
      fun a => by simp only [QKindTables.toReal]; exact_mod_cast (hCk m).2 a⟩
    precision := fun m => ⟨?_, ?_⟩
    stored := ?_
    likelihood := ?_
    preference := ?_
    outcome := ?_ }
  · intro hm
    simp only [QKindTables.toReal]
    exact_mod_cast (hprec m).1 hm
  · intro hm
    simp only [QKindTables.toReal]
    refine ⟨by exact_mod_cast (hprec m).2 hm |>.1, ?_⟩
    have hh := ((hprec m).2 hm).2
    have hh' : |(k.zeta m : ℝ) * (k.rate0 m : ℝ) - 1| ≤ (δ : ℝ) := by
      exact_mod_cast hh
    exact hh'.trans hbase
  · intro m s a
    exact (QTempered.sound_two_mul htemp hδ1 hside m s a).trans (by
      have : (0 : ℝ) ≤ nK := Nat.cast_nonneg _
      nlinarith)
  · intro s o
    let f : Fin nK → ℝ := fun m => (k.Az m s (k.whole o m) : ℝ)
    let g : Fin nK → ℝ := fun m =>
      (k.Ak m s (k.whole o m) : ℝ) ^ (k.zeta m : ℝ) /
        ∑ b, (k.Ak m s b : ℝ) ^ (k.zeta m : ℝ)
    have hf0 : ∀ m, 0 ≤ f m := fun m => by
      dsimp [f]
      exact_mod_cast (htemp.2.2.2.2 m s (k.whole o m)).2.2.2.1
    have hf1 : ∀ m, f m ≤ 1 := fun m => by
      dsimp [f]
      exact_mod_cast (htemp.2.2.2.2 m s (k.whole o m)).2.2.2.2.1
    have hg0 : ∀ m, 0 ≤ g m := fun m => by
      dsimp [g]
      exact div_nonneg (Real.rpow_nonneg (by
        have := (htemp.2.2.2.2 m s (k.whole o m)).1.le
        exact_mod_cast this) _) (Finset.sum_nonneg fun b _ =>
          Real.rpow_nonneg (by
            have := (htemp.2.2.2.2 m s b).1.le
            exact_mod_cast this) _)
    have hg1 : ∀ m, g m ≤ 1 := fun m => by
      dsimp [g]
      have hden : 0 < ∑ b, (k.Ak m s b : ℝ) ^ (k.zeta m : ℝ) :=
        lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast
          (htemp.2.2.2.2 m s (k.whole o m)).1) _)
          (Finset.single_le_sum (fun b _ => show
              0 ≤ (k.Ak m s b : ℝ) ^ (k.zeta m : ℝ) from
            Real.rpow_nonneg (by exact_mod_cast
              (htemp.2.2.2.2 m s b).1.le) (k.zeta m : ℝ))
            (Finset.mem_univ (k.whole o m)))
      apply (div_le_one hden).2
      exact Finset.single_le_sum (fun b _ => show
          0 ≤ (k.Ak m s b : ℝ) ^ (k.zeta m : ℝ) from
        Real.rpow_nonneg (by exact_mod_cast
          (htemp.2.2.2.2 m s b).1.le) (k.zeta m : ℝ))
        (Finset.mem_univ (k.whole o m))
    have hfg : ∀ m, |f m - g m| ≤ 2 * (δ : ℝ) := fun m =>
      QTempered.sound_two_mul htemp hδ1 hside m s (k.whole o m)
    have hp := abs_prod_sub_prod_le_card_mul f g (mul_nonneg (by norm_num) hδr)
      hf0 hf1 hg0 hg1 hfg
    have hAr : |(r.A s o : ℝ) - ∏ m, f m| ≤ (δ : ℝ) := by
      dsimp [f]
      exact_mod_cast hA s o
    have htri := abs_sub_le (r.A s o : ℝ) (∏ m, f m) (∏ m, g m)
    change |(r.A s o : ℝ) - ∏ m, g m| ≤ _
    rw [Fintype.card_fin] at hp
    linarith
  · intro τ o
    have hh : |(r.C τ o : ℝ) - ∏ m, (k.Ck m (k.whole o m) : ℝ)| ≤
        (δ : ℝ) := by exact_mod_cast hC τ o
    exact hh.trans hbase
  · intro hp
    exact hout ((k.qPoints_iff_points).2 hp)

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

/-! ## Two kinds, one of which received nothing -/

namespace QKindsExample

/-- Two outcome levels for each of two kinds. -/
abbrev nOk : Fin 2 → ℕ := fun _ => 2

abbrev nO : ℕ := ∏ _ : Fin 2, 2

/-- A two-entry rational vector. -/
def v2 (a b : ℚ) : Fin 2 → ℚ := fun i => if i = 0 then a else b

/-- One state, four whole outcomes, one policy and no action.  Only the
fields read by `QKindCounts` carry meaningful example values. -/
abbrev step : QStepRecord 1 1 nO 1 0 where
  step := 0
  A := fun _ _ => 1 / 4
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1 / 4
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ t => t.elim0
  obs := ⟨0, by decide⟩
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
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The trial-shaped data used by the count checker.  This example is not
claimed to pass `checkRun`. -/
abbrev record : QTrialRecord 1 1 nO 1 0 where
  stop := 0
  step := fun _ => some step
  rcv := fun _ => some (.said ⟨0, by decide⟩)
  logs := fun _ => {
    logA := fun _ _ => 0
    logC := fun _ _ => 0
    logPred := fun _ _ _ => 0 }
  smoothed := fun _ => some fun _ => 1
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := fun _ => 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

/-- Kind zero receives nothing.  Kind one receives a point at its first
outcome. -/
abbrev tables : QKindTables 2 nOk 1 nO where
  nΩ := ∑ _ : Fin 2, 2
  tagged := finSigmaFinEquiv.symm
  Ak := fun _ _ _ => 1 / 2
  zeta := fun _ => 1
  rate0 := fun _ => 1
  muted := fun _ => false
  rcvK := fun m => m ≠ 0
  vecK := fun m => if m = 0 then v2 0 0 else v2 1 0
  Az := fun _ _ _ => 1 / 2
  Ck := fun _ _ => 1 / 2
  obsK := fun _ => (0 : Fin 2)
  whole := finPiFinEquiv.symm

abbrev tableSteps : Fin 1 → Option (QKindTables 2 nOk 1 nO) := fun _ => some tables

/-- The correct learned counts: kind zero is only forgotten (at rate one),
while kind one is incremented at its received point. -/
abbrev counts : QKindCountTables 2 nOk 1 where
  aBefore := fun _ _ _ => 1
  aAfter := fun m _ o => if m = 0 then 1 else if o = (0 : Fin 2) then 2 else 1
  cBefore := fun _ _ => 1
  cAfter := fun m o => if m = 0 then 1 else if o = (0 : Fin 2) then 2 else 1

/-- Wrongly increments kind zero's first likelihood count even though that
kind received nothing. -/
abbrev wrongCounts : QKindCountTables 2 nOk 1 :=
  { counts with aAfter := fun m _ o =>
      if m = 0 ∧ o = (0 : Fin 2) then 2 else counts.aAfter m 0 o }

/-- **The correct masked per-kind count update passes.** -/
theorem check_counts : record.QKindCounts counts tables tableSteps 0 := by
  decide +kernel

/-- **A kind that received nothing may not learn from the step.** -/
theorem check_wrongCounts : ¬record.QKindCounts wrongCounts tables tableSteps 0 := by
  decide +kernel

/-- The passing example as the Boolean value evaluated by the kernel. -/
theorem check_counts_value : decide (record.QKindCounts counts tables tableSteps 0) = true := by
  decide +kernel

/-- The refused example as the Boolean value evaluated by the kernel. -/
theorem check_wrongCounts_value :
    decide (record.QKindCounts wrongCounts tables tableSteps 0) = false := by
  decide +kernel

end QKindsExample

/-! ## Tempered tables and flattening, evaluated -/

namespace QTemperedExample

abbrev nOk : Fin 2 → ℕ := fun _ => 2
abbrev nO : ℕ := ∏ _ : Fin 2, 2

def v2 (a b : ℚ) : Fin 2 → ℚ := fun i => if i = 0 then a else b

/-- Two kinds and two states.  Kind zero is muted, while kind one has
precision two and prior rate one half. -/
abbrev tables : QKindTables 2 nOk 2 nO where
  nΩ := ∑ _ : Fin 2, 2
  tagged := finSigmaFinEquiv.symm
  Ak := fun _ _ _ => 1 / 2
  zeta := fun m => if m = 0 then 0 else 2
  rate0 := fun m => if m = 0 then 1 else 1 / 2
  muted := fun m => m = 0
  rcvK := fun _ => true
  vecK := fun _ => v2 1 0
  Az := fun _ _ _ => 1 / 2
  Ck := fun _ _ => 1 / 2
  obsK := fun _ => 0
  whole := finPiFinEquiv.symm

/-- The first logarithm certifies `ln (1/2)`.  For the muted kind the
tempered weight is one; for the other it is `(1/2)^2 = 1/4`. -/
abbrev cert : QTemperCert 2 nOk 2 where
  logA := fun _ _ _ => -6931 / 10000
  w := fun m _ _ => if m = 0 then 1 else 1 / 4

abbrev step : QStepRecord 1 2 nO 1 0 where
  step := 0
  A := fun _ _ => 1 / 4
  B := fun _ _ _ => 1 / 2
  D := fun _ => 1 / 2
  W := fun _ _ => 0
  C := fun _ _ => 1 / 4
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ t => t.elim0
  obs := ⟨0, by decide⟩
  priorUnder := fun _ => some fun _ => 1 / 2
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some fun _ => 1 / 2
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1 / 2
  action := none
  handedDown := none
  handedFirst := some fun _ => 1 / 2

abbrev δ : ℚ := 1 / 10
abbrev δl : ℚ := 1 / 200
abbrev B : ℚ := 2
abbrev terms : ℕ := 256

/-- A table stored with a non-uniform row although the certified weights
are uniform: it was computed at the wrong precision. -/
abbrev wrongAz : QKindTables 2 nOk 2 nO :=
  { tables with Az := fun m _ a =>
      if m = 0 then 1 / 2 else if a = 0 then 3 / 4 else 1 / 4 }

/-- A muted kind carrying non-zero precision. -/
abbrev wrongMuted : QKindTables 2 nOk 2 nO :=
  { tables with zeta := fun m => if m = 0 then 1 else 2 }

/-- The logarithms and normalized tempered tables pass. -/
theorem check_tempered :
    QTempered tables.Ak tables.zeta cert tables.Az δ δl B terms := by
  decide +kernel

/-- The complete flattening check passes for two states and two kinds. -/
theorem check_flattens : QFlattens tables cert step δ δl B terms := by
  decide +kernel

/-- A precise table computed at the wrong exponent is refused. -/
theorem check_wrongAz : ¬QFlattens wrongAz cert step δ δl B terms := by
  decide +kernel

/-- The wrong precise table fails specifically at `QTempered`'s rational
normalization residual. -/
theorem check_wrongAz_stored :
    ¬QTempered wrongAz.Ak wrongAz.zeta cert wrongAz.Az δ δl B terms := by
  decide +kernel

/-- A muted kind with non-zero precision is refused. -/
theorem check_wrongMuted : ¬QFlattens wrongMuted cert step δ δl B terms := by
  decide +kernel

/-- The preceding refusal includes the `precision` clause itself. -/
theorem check_wrongMuted_precision :
    ¬(∀ m, (wrongMuted.muted m = true → wrongMuted.zeta m = 0) ∧
      (wrongMuted.muted m = false → 0 < wrongMuted.rate0 m ∧
        |wrongMuted.zeta m * wrongMuted.rate0 m - 1| ≤ δ)) := by
  decide +kernel

/-- Kernel-evaluated Boolean form of the passing tempered certificate. -/
theorem check_tempered_value :
    decide (QTempered tables.Ak tables.zeta cert tables.Az δ δl B terms) = true := by
  decide +kernel

/-- Kernel-evaluated Boolean form of the passing flattening check. -/
theorem check_flattens_value :
    decide (QFlattens tables cert step δ δl B terms) = true := by
  decide +kernel

/-- Kernel-evaluated Boolean form of the wrong-table refusal. -/
theorem check_wrongAz_value :
    decide (QFlattens wrongAz cert step δ δl B terms) = false := by
  decide +kernel

/-- Kernel-evaluated Boolean form of the muted-precision refusal. -/
theorem check_wrongMuted_value :
    decide (QFlattens wrongMuted cert step δ δl B terms) = false := by
  decide +kernel

end QTemperedExample

end DarkTower.AIF
