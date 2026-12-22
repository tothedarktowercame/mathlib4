import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Floor

/-! # Computable rational enclosures for the real exponential

The argument is range-reduced by `2^k`, bounded with `Real.exp_bound`, then
squared `k` times. Every rational operation that can enlarge numerators is
rounded outward to denominator `2^p`.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Finset

set_option maxHeartbeats 800000

/-- Round a rational downward to a multiple of `2⁻ᵖ`. -/
def roundDown (p : ℕ) (q : ℚ) : ℚ :=
  (⌊q * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p

/-- Round a rational upward to a multiple of `2⁻ᵖ`. -/
def roundUp (p : ℕ) (q : ℚ) : ℚ :=
  (⌈q * (2 : ℚ) ^ p⌉ : ℚ) / (2 : ℚ) ^ p

/-- The first `m` terms of the exponential series. -/
def taylorSum (m : ℕ) (y : ℚ) : ℚ :=
  ∑ j ∈ range m, y ^ j / j.factorial

/-- The remainder radius in `Real.exp_bound`. -/
def taylorRad (m : ℕ) (y : ℚ) : ℚ :=
  |y| ^ m * m.succ / (m.factorial * m)

/-- One outward-rounded squaring step. -/
def squareRound (p : ℕ) (z : ℚ × ℚ) : ℚ × ℚ :=
  (roundDown p (z.1 ^ 2), roundUp p (z.2 ^ 2))

/-- Repeat outward-rounded squaring. -/
def squareRounds (p : ℕ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, z => z
  | k + 1, z => squareRounds p k (squareRound p z)

/-- Range-reduced Taylor enclosure `(lo, hi)` for `exp x`. -/
def expTaylor (m k p : ℕ) (x : ℚ) : ℚ × ℚ :=
  let y := x / (2 : ℚ) ^ k
  let S := taylorSum m y
  let r := taylorRad m y
  squareRounds p k
    (roundDown p (max (S - r) 0), roundUp p (S + r))

/-- The hypotheses required by `Real.exp_bound` after range reduction. -/
def expTaylorOk (m k : ℕ) (x : ℚ) : Prop :=
  0 < m ∧ |x / (2 : ℚ) ^ k| ≤ 1

instance (m k : ℕ) (x : ℚ) : Decidable (expTaylorOk m k x) := by
  unfold expTaylorOk; infer_instance

theorem roundDown_le (p : ℕ) (q : ℚ) : roundDown p q ≤ q := by
  unfold roundDown
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ p)]
  exact_mod_cast Int.floor_le (q * (2 : ℚ) ^ p)

theorem le_roundUp (p : ℕ) (q : ℚ) : q ≤ roundUp p q := by
  unfold roundUp
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ p)]
  exact_mod_cast Int.le_ceil (q * (2 : ℚ) ^ p)

theorem roundDown_nonneg (p : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ roundDown p q := by
  unfold roundDown
  positivity

private theorem cast_taylorSum (m : ℕ) (y : ℚ) :
    ((taylorSum m y : ℚ) : ℝ) =
      ∑ j ∈ range m, (y : ℝ) ^ j / j.factorial := by
  unfold taylorSum
  calc
    ((∑ j ∈ range m, y ^ j / j.factorial : ℚ) : ℝ) =
        ∑ j ∈ range m, ((y ^ j / j.factorial : ℚ) : ℝ) := by
      change (Rat.castHom ℝ) (∑ j ∈ range m, y ^ j / j.factorial) = _
      rw [map_sum]
      simp
    _ = ∑ j ∈ range m, (y : ℝ) ^ j / j.factorial := by
      apply sum_congr rfl
      intro j hj
      norm_cast

private theorem cast_taylorRad (m : ℕ) (y : ℚ) :
    ((taylorRad m y : ℚ) : ℝ) =
      |(y : ℝ)| ^ m * (m.succ / (m.factorial * m)) := by
  simp [taylorRad]
  ring

private theorem squareRounds_sound (p k : ℕ) (z : ℚ × ℚ) (v : ℝ)
    (hlo : 0 ≤ (z.1 : ℝ)) (hv : (z.1 : ℝ) ≤ v) (hv' : v ≤ (z.2 : ℝ)) :
    ((squareRounds p k z).1 : ℝ) ≤ v ^ (2 ^ k) ∧
      v ^ (2 ^ k) ≤ ((squareRounds p k z).2 : ℝ) := by
  induction k generalizing z v with
  | zero => simpa [squareRounds] using And.intro hv hv'
  | succ k ih =>
      have hv0 : 0 ≤ v := hlo.trans hv
      have hlo2 : 0 ≤ ((squareRound p z).1 : ℝ) := by
        change (0 : ℝ) ≤ (roundDown p (z.1 ^ 2) : ℚ)
        exact_mod_cast roundDown_nonneg p (sq_nonneg z.1)
      have hlow : ((squareRound p z).1 : ℝ) ≤ v ^ 2 := by
        calc
          ((squareRound p z).1 : ℝ) ≤ ((z.1 ^ 2 : ℚ) : ℝ) := by
            change ((roundDown p (z.1 ^ (2 : ℕ)) : ℚ) : ℝ) ≤
              ((z.1 ^ (2 : ℕ) : ℚ) : ℝ)
            exact_mod_cast roundDown_le p (z.1 ^ (2 : ℕ))
          _ = (z.1 : ℝ) ^ 2 := by norm_num
          _ ≤ v ^ 2 := (sq_le_sq₀ hlo hv0).2 hv
      have hhigh : v ^ 2 ≤ ((squareRound p z).2 : ℝ) := by
        have hz2 : 0 ≤ (z.2 : ℝ) := hv0.trans hv'
        calc
          v ^ 2 ≤ (z.2 : ℝ) ^ 2 := (sq_le_sq₀ hv0 hz2).2 hv'
          _ = ((z.2 ^ 2 : ℚ) : ℝ) := by norm_num
          _ ≤ ((squareRound p z).2 : ℝ) := by
            change ((z.2 ^ (2 : ℕ) : ℚ) : ℝ) ≤
              ((roundUp p (z.2 ^ (2 : ℕ)) : ℚ) : ℝ)
            exact_mod_cast le_roundUp p (z.2 ^ (2 : ℕ))
      have h := ih (squareRound p z) (v ^ 2) hlo2 hlow hhigh
      have hp : (v ^ 2) ^ (2 ^ k) = v ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, Nat.pow_succ]
        congr 1
        omega
      rw [hp] at h
      simpa only [squareRounds] using h

private theorem squareRounds_lo_nonneg (p k : ℕ) (z : ℚ × ℚ)
    (h : 0 ≤ z.1) : 0 ≤ (squareRounds p k z).1 := by
  induction k generalizing z with
  | zero => simpa [squareRounds]
  | succ k ih =>
      simp only [squareRounds]
      apply ih
      exact roundDown_nonneg p (sq_nonneg z.1)

/-- The lower endpoint remains nonnegative. -/
theorem expTaylor_lo_nonneg (m k p : ℕ) (x : ℚ) :
    0 ≤ (expTaylor m k p x).1 := by
  simp only [expTaylor]
  exact squareRounds_lo_nonneg p k _ (roundDown_nonneg _ (le_max_right _ _))

/-- **The computable rational pair encloses `exp x`.** -/
theorem expTaylor_sound {m k p : ℕ} {x : ℚ} (h : expTaylorOk m k x) :
    ((expTaylor m k p x).1 : ℝ) ≤ Real.exp x ∧
      Real.exp x ≤ ((expTaylor m k p x).2 : ℝ) := by
  let y : ℚ := x / (2 : ℚ) ^ k
  let S : ℚ := taylorSum m y
  let r : ℚ := taylorRad m y
  have hy : |(y : ℝ)| ≤ 1 := by
    dsimp [y]
    exact_mod_cast h.2
  have hb := Real.exp_bound (x := (y : ℝ)) hy h.1
  rw [← cast_taylorSum, ← cast_taylorRad] at hb
  have hbaseLo : ((roundDown p (max (S - r) 0) : ℚ) : ℝ) ≤ Real.exp y := by
    have hsr : ((S - r : ℚ) : ℝ) ≤ Real.exp y := by
      rw [abs_le] at hb
      dsimp [S, r]
      push_cast
      linarith [hb.1]
    have hz : (0 : ℝ) ≤ Real.exp y := (Real.exp_pos _).le
    calc
      ((roundDown p (max (S - r) 0) : ℚ) : ℝ) ≤ ((max (S - r) 0 : ℚ) : ℝ) := by
        exact_mod_cast roundDown_le p (max (S - r) 0)
      _ = max (((S - r : ℚ) : ℝ)) 0 := by norm_num
      _ ≤ Real.exp y := max_le hsr hz
  have hbaseHi : Real.exp y ≤ ((roundUp p (S + r) : ℚ) : ℝ) := by
    have hsr : Real.exp y ≤ ((S + r : ℚ) : ℝ) := by
      rw [abs_le] at hb
      dsimp [S, r]
      push_cast
      linarith [hb.2]
    exact hsr.trans (by exact_mod_cast le_roundUp p (S + r))
  have hsq := squareRounds_sound p k
    (roundDown p (max (S - r) 0), roundUp p (S + r)) (Real.exp y)
    (by exact_mod_cast roundDown_nonneg p (le_max_right (S - r) 0)) hbaseLo hbaseHi
  have hexp : (Real.exp (y : ℝ)) ^ (2 ^ k) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    push_cast
    field_simp
  rw [hexp] at hsq
  simpa [expTaylor, y, S, r] using hsq

/-! ## Computed fixtures -/

theorem fixture_one_lower :
    (2718281 / 1000000 : ℚ) < (expTaylor 20 0 64 1).1 := by decide +kernel

theorem fixture_one_width :
    (expTaylor 20 0 64 1).2 - (expTaylor 20 0 64 1).1 <
      (1 / 1000000 : ℚ) := by decide +kernel

theorem fixture_neg20_lo_pos : 0 < (expTaylor 30 5 128 (-20)).1 := by decide +kernel

theorem fixture_neg20_hi :
    (expTaylor 30 5 128 (-20)).2 < (3 / 100000000 : ℚ) := by decide +kernel

theorem fixture_not_ok : ¬ expTaylorOk 20 0 2 := by decide +kernel

end DarkTower.AIF
