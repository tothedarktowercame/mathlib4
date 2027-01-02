import DarkTower.AIF.RationalCheckKinds
import DarkTower.AIF.RationalExpTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Taylor certificates for the logarithms in a precision settlement

The two checked inequalities give the same log-error tolerance as LogCert.
Strict rational comparisons also show that the exponential limits lie
strictly on the correct sides. This lets the precision proof use an
existing QPrecision certificate at a sufficiently large index, without
computing those powers or changing the record checker.
-/

namespace DarkTower.AIF

open Filter
open scoped Topology BigOperators

/-- The upper enclosure at the lower exponent lies below the value, and
the lower enclosure at the upper exponent lies above it. -/
def LogCertTaylor (m k p : ℕ) (δ l v : ℚ) : Prop :=
  expTaylorOk m k (l - δ) ∧ expTaylorOk m k (l + δ) ∧
  (expTaylor m k p (l - δ)).2 < v ∧ v < (expTaylor m k p (l + δ)).1

instance (m k p : ℕ) (δ l v : ℚ) : Decidable (LogCertTaylor m k p δ l v) := by
  unfold LogCertTaylor
  infer_instance

theorem LogCertTaylor.bounds {m k p : ℕ} {δ l v : ℚ} (h : LogCertTaylor m k p δ l v) :
    Real.exp ((l : ℝ) - δ) < v ∧ (v : ℝ) < Real.exp ((l : ℝ) + δ) := by
  obtain ⟨hl, hh, hvlo, hvhi⟩ := h
  have left := (expTaylor_sound (p := p) hl).2
  have right := (expTaylor_sound (p := p) hh).1
  push_cast at left right
  have upper : (v : ℝ) < ((expTaylor m k p (l + δ)).1 : ℝ) := by exact_mod_cast hvhi
  exact ⟨left.trans_lt (by exact_mod_cast hvlo), upper.trans_le right⟩

theorem LogCertTaylor.pos {m k p : ℕ} {δ l v : ℚ} (h : LogCertTaylor m k p δ l v) :
    (0 : ℝ) < v :=
  (Real.exp_pos _).trans h.bounds.1

theorem LogCertTaylor.abs_log_sub_le {m k p : ℕ} {δ l v : ℚ}
    (h : LogCertTaylor m k p δ l v) : |Real.log v - l| ≤ δ := by
  obtain ⟨hl, hh⟩ := h.bounds
  have lo : (l : ℝ) - δ < Real.log v := by
    rw [← Real.log_exp ((l : ℝ) - δ)]
    exact Real.log_lt_log (Real.exp_pos _) hl
  have hi : Real.log v < (l : ℝ) + δ := by
    rw [← Real.log_exp ((l : ℝ) + δ)]
    exact Real.log_lt_log h.pos hh
  rw [abs_le]
  constructor <;> linarith

private theorem expLo_tendsto (x : ℚ) :
    Tendsto (fun n : ℕ => (expLo n x : ℝ)) atTop (𝓝 (Real.exp x)) := by
  simpa [expLo] using Real.tendsto_one_add_div_pow_exp (x : ℝ)

private theorem expHi_tendsto (x : ℚ) :
    Tendsto (fun n : ℕ => (expHi n x : ℝ)) atTop (𝓝 (Real.exp x)) := by
  simpa [expHi, expLo, sub_eq_add_neg, neg_div, Real.exp_neg, one_div] using
    (expLo_tendsto (-x)).inv₀ (Real.exp_ne_zero _)

private theorem expLo_lt_exp {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : -(n : ℚ) ≤ x)
    (hne : x ≠ 0) : (expLo n x : ℝ) < Real.exp x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : -(n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have nonneg : 0 ≤ 1 + (x : ℝ) / n := by
    have div : -1 ≤ (x : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    linarith
  have strict : 1 + (x : ℝ) / n < Real.exp ((x : ℝ) / n) := by
    have nonzero : (x : ℝ) / n ≠ 0 := div_ne_zero (by exact_mod_cast hne) hn'.ne'
    simpa [add_comm] using Real.add_one_lt_exp nonzero
  have bound := pow_lt_pow_left₀ strict nonneg hn.ne'
  rw [← Real.exp_nat_mul, show (n : ℝ) * ((x : ℝ) / n) = x by field_simp] at bound
  simpa [expLo] using bound

private theorem exp_lt_expHi {n : ℕ} (hn : 0 < n) {x : ℚ} (hx : x < n) (hne : x ≠ 0) :
    Real.exp x < (expHi n x : ℝ) := by
  have base : (0 : ℚ) < 1 - x / n := by
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have h : x / n < 1 := (div_lt_one hn').2 hx
    linarith
  have low := expLo_lt_exp hn (x := -x) (by linarith) (neg_ne_zero.mpr hne)
  have nonneg : (0 : ℝ) < expLo n (-x) := by
    have h : (0 : ℚ) < expLo n (-x) := by
      simpa [expLo, neg_div, sub_eq_add_neg] using pow_pos base n
    exact_mod_cast h
  simpa [expHi, expLo, neg_div, sub_eq_add_neg, Real.exp_neg, inv_inv, one_div] using
    (inv_lt_inv₀ (Real.exp_pos (-((x : ℚ) : ℝ))) nonneg).2 (by simpa using low)

private theorem eventually_logCert_of_bounds {δ l v : ℚ}
    (left : (l - δ = 0 ∧ v = 1) ∨ Real.exp ((l : ℝ) - δ) < v)
    (right : (l + δ = 0 ∧ v = 1) ∨ (v : ℝ) < Real.exp ((l : ℝ) + δ)) :
    ∀ᶠ n in atTop, LogCert n δ l v := by
  have leftEventually : ∀ᶠ n in atTop, expHi n (l - δ) ≤ v := by
    rcases left with ⟨hx, rfl⟩ | h
    · simp [hx, expHi]
    · have h' : Real.exp ((l - δ : ℚ) : ℝ) < v := by simpa using h
      exact ((expHi_tendsto (l - δ)).eventually_lt_const h').mono
        (fun n hn => by exact_mod_cast hn.le)
  have rightEventually : ∀ᶠ n in atTop, v ≤ expLo n (l + δ) := by
    rcases right with ⟨hx, rfl⟩ | h
    · simp [hx, expLo]
    · have h' : (v : ℝ) < Real.exp ((l + δ : ℚ) : ℝ) := by simpa using h
      exact ((expLo_tendsto (l + δ)).eventually_const_lt h').mono
        (fun n hn => by exact_mod_cast hn.le)
  have grows : Tendsto (fun n : ℕ => (n : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_atTop.1 grows (-(l + δ)),
    grows.eventually_gt_atTop (l - δ), leftEventually, rightEventually] with n hn lo hi hl hh
  exact ⟨hn, by linarith, hi, hl, hh⟩

theorem LogCertTaylor.eventually_logCert {m k p : ℕ} {δ l v : ℚ}
    (h : LogCertTaylor m k p δ l v) : ∀ᶠ n in atTop, LogCert n δ l v :=
  eventually_logCert_of_bounds (Or.inr h.bounds.1) (Or.inr h.bounds.2)

private theorem eventually_logCert_of_logCert {n : ℕ} {δ l v : ℚ} (h : LogCert n δ l v) :
    ∀ᶠ j in atTop, LogCert j δ l v := by
  apply eventually_logCert_of_bounds
  · by_cases hx : l - δ = 0
    · have hl := h.bounds.1
      have e : (l : ℝ) - δ = 0 := by exact_mod_cast hx
      rw [e, Real.exp_zero] at hl
      rcases lt_or_eq_of_le hl with strict | eq
      · exact Or.inr (by simpa [e] using strict)
      · exact Or.inl ⟨hx, by exact_mod_cast eq.symm⟩
    · have lower := exp_lt_expHi h.1 h.2.2.1 hx
      have upper : (expHi n (l - δ) : ℝ) ≤ v := by exact_mod_cast h.2.2.2.1
      exact Or.inr (by simpa using lower.trans_le upper)
  · by_cases hx : l + δ = 0
    · have hh := h.bounds.2
      have e : (l : ℝ) + δ = 0 := by exact_mod_cast hx
      rw [e, Real.exp_zero] at hh
      rcases lt_or_eq_of_le hh with strict | eq
      · exact Or.inr (by simpa [e] using strict)
      · exact Or.inl ⟨hx, by exact_mod_cast eq⟩
    · have upper := expLo_lt_exp h.1 h.2.1 hx
      have lower : (v : ℝ) ≤ (expLo n (l + δ) : ℝ) := by exact_mod_cast h.2.2.2.2
      exact Or.inr (by simpa using lower.trans_lt upper)

/-- The two log slots in each cell may independently use either method.
Only the supplied legacy index is used for the decidable legacy check. -/
def LogCertEither (n m k p : ℕ) (δ l v : ℚ) : Prop :=
  LogCert n δ l v ∨ LogCertTaylor m k p δ l v

instance (n m k p : ℕ) (δ l v : ℚ) : Decidable (LogCertEither n m k p δ l v) := by
  unfold LogCertEither
  infer_instance

theorem LogCertEither.eventually_logCert {n m k p : ℕ} {δ l v : ℚ}
    (h : LogCertEither n m k p δ l v) : ∀ᶠ j in atTop, LogCert j δ l v :=
  h.elim eventually_logCert_of_logCert LogCertTaylor.eventually_logCert

/-- The two log slots per cell can use either certificate in the existing
precision soundness theorem, at its original tolerance. The premise
`rest` packages the unchanged precision clauses, supplying the original
decidable check whenever given its logarithm proofs. The common index
exists only in the proof. -/
theorem QPrecision.sound_of_logCertEither {nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ}
    {P : QTrialPrecision nK} {k : QKindTables nK nOk nS nO}
    {R : QTrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)}
    {cert : QPrecisionCert nK nOk nS} {δ δl B ε : ℚ} {n m halves bits : ℕ}
    (logs : ∀ i s a,
      LogCertEither n m halves bits δl (cert.temper.logA i s a) (k.Ak i s a) ∧
      LogCertEither n m halves bits δl (P.zeta i * cert.temper.logA i s a) (cert.temper.w i s a))
    (rest : ∀ j, (∀ i s a,
      LogCert j δl (cert.temper.logA i s a) (k.Ak i s a) ∧
      LogCert j δl (P.zeta i * cert.temper.logA i s a) (cert.temper.w i s a)) →
      QPrecision P k R kt cert δ δl B j ε) :
    P.toReal.Valid k.toReal R.toReal (fun t => (kt t).map QKindTables.toReal) (ε : ℝ) := by
  have all : ∀ᶠ j in atTop, ∀ i s a,
      LogCert j δl (cert.temper.logA i s a) (k.Ak i s a) ∧
      LogCert j δl (P.zeta i * cert.temper.logA i s a) (cert.temper.w i s a) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun a => ?_
    exact (logs i s a).1.eventually_logCert.and (logs i s a).2.eventually_logCert
  obtain ⟨j, hj⟩ := all.exists
  exact (rest j hj).sound

/-- Both rational checks accept the unit likelihood at this tolerance. -/
theorem unit_log_both : LogCertTaylor 8 1 16 (1/16) 0 1 ∧ LogCert 8 (1/16) 0 1 := by
  decide +kernel

/-- The Taylor check accepts a log of the reviewer's seed likelihood. -/
theorem reviewer_log_taylor : LogCertTaylor 16 2 32 (1/8388608) (-1053605/10000000) (9/10) := by
  decide +kernel

end DarkTower.AIF
