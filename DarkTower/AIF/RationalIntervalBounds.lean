import DarkTower.AIF.RationalExpTaylor

/-! # Rational interval operations for precision-cell certificates -/

namespace DarkTower.AIF

open scoped BigOperators
open Finset

abbrev QBox := ℚ × ℚ

private theorem cast_sum_rat {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ℚ) :
    (((∑ i ∈ s, v i) : ℚ) : ℝ) = ∑ i ∈ s, (v i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

/-- Exponents `-(γG+F)` over `γ ∈ [1/b,1/a]`. -/
def expoBox (a b g f : ℚ) : QBox :=
  if 0 ≤ g then (-(g / a + f), -(g / b + f))
  else (-(g / b + f), -(g / a + f))

/-- A shifted exponential weight box. -/
def weightBox (m k p : ℕ) (E xl xh s : ℚ) : QBox :=
  (E * (expTaylor m k p (xl - s)).1,
    E * (expTaylor m k p (xh - s)).2)

/-- Sum every component other than `i`. -/
def otherSum {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j ∈ univ.erase i, v j

/-- The `normalize-one` interval used by the generic engine. -/
def normOne {n : ℕ} (lo hi : Fin n → ℚ) (i : Fin n) : QBox :=
  if hi i = 0 then (0, 0)
  else
    let dlo := lo i + otherSum hi i
    let dhi := hi i + otherSum lo i
    (if dlo = 0 then 0 else lo i / dlo, hi i / dhi)

/-- Sign-sensitive scalar multiplication. -/
def scaleBox (g : ℚ) (x : QBox) : QBox :=
  if 0 ≤ g then (g * x.1, g * x.2) else (g * x.2, g * x.1)

/-- Interval subtraction. -/
def subBox (x y : QBox) : QBox := (x.1 - y.2, x.2 - y.1)

/-- Componentwise sum of finitely many boxes. -/
def sumBox {n : ℕ} (x : Fin n → QBox) : QBox :=
  (∑ i, (x i).1, ∑ i, (x i).2)

theorem mem_expoBox {a b g f : ℚ} (ha : 0 < a) (hab : a ≤ b)
    {γ : ℝ} (hγlo : ((1 / b : ℚ) : ℝ) ≤ γ)
    (hγhi : γ ≤ ((1 / a : ℚ) : ℝ)) :
    ((expoBox a b g f).1 : ℝ) ≤ -(γ * (g : ℝ) + (f : ℝ)) ∧
      -(γ * (g : ℝ) + (f : ℝ)) ≤ ((expoBox a b g f).2 : ℝ) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hg : 0 ≤ g
  · have hg' : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have h1 := mul_le_mul_of_nonneg_right hγlo hg'
    have h2 := mul_le_mul_of_nonneg_right hγhi hg'
    simp only [expoBox, if_pos hg]
    push_cast
    norm_num [div_eq_mul_inv] at h1 h2 ⊢
    constructor <;> linarith
  · have hgq : g < 0 := lt_of_not_ge hg
    have hg' : (g : ℝ) < 0 := by exact_mod_cast hgq
    have h1 := mul_le_mul_of_nonpos_right hγhi hg'.le
    have h2 := mul_le_mul_of_nonpos_right hγlo hg'.le
    simp only [expoBox, if_neg hg]
    push_cast
    norm_num [div_eq_mul_inv] at h1 h2 ⊢
    constructor <;> linarith

theorem mem_weightBox {m k p : ℕ} {E xl xh s : ℚ} {X : ℝ}
    (hE : 0 < E) (hX : (xl : ℝ) ≤ X ∧ X ≤ (xh : ℝ))
    (hl : expTaylorOk m k (xl - s)) (hh : expTaylorOk m k (xh - s)) :
    ((weightBox m k p E xl xh s).1 : ℝ) ≤
        (E : ℝ) * Real.exp (X - s) ∧
      (E : ℝ) * Real.exp (X - s) ≤
        ((weightBox m k p E xl xh s).2 : ℝ) := by
  have hE' : (0 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE.le
  have hl' := expTaylor_sound (p := p) hl
  have hh' := expTaylor_sound (p := p) hh
  have hexpl : Real.exp ((xl - s : ℚ) : ℝ) ≤ Real.exp (X - s) :=
    Real.exp_le_exp.mpr (by push_cast; linarith [hX.1])
  have hexph : Real.exp (X - s) ≤ Real.exp ((xh - s : ℚ) : ℝ) :=
    Real.exp_le_exp.mpr (by push_cast; linarith [hX.2])
  constructor
  · simpa [weightBox] using mul_le_mul_of_nonneg_left (hl'.1.trans hexpl) hE'
  · simpa [weightBox] using mul_le_mul_of_nonneg_left (hexph.trans hh'.2) hE'

/-- A common exponential shift cancels during normalization. -/
theorem normalize_shift {n : ℕ} (E X : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    (E i * Real.exp (X i - s)) / (∑ j, E j * Real.exp (X j - s)) =
      (E i * Real.exp (X i)) / (∑ j, E j * Real.exp (X j)) := by
  simp_rw [Real.exp_sub]
  have hden : (∑ j, E j * (Real.exp (X j) / Real.exp s)) =
      (∑ j, E j * Real.exp (X j)) * (Real.exp s)⁻¹ := by
    calc
      _ = ∑ j, (E j * Real.exp (X j)) * (Real.exp s)⁻¹ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [div_eq_mul_inv, mul_assoc]
      _ = _ := (Finset.sum_mul univ (fun j => E j * Real.exp (X j))
        (Real.exp s)⁻¹).symm
  rw [hden]
  field_simp [Real.exp_ne_zero]

private theorem sum_eq_self_add_other {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    ∑ j, w j = w i + ∑ j ∈ univ.erase i, w j := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  ring

theorem mem_normOne {n : ℕ} (lo hi : Fin n → ℚ) (w : Fin n → ℝ) (i : Fin n)
    (hlo : ∀ j, 0 ≤ lo j) (hlw : ∀ j, (lo j : ℝ) ≤ w j)
    (hwh : ∀ j, w j ≤ (hi j : ℝ)) :
    ((normOne lo hi i).1 : ℝ) ≤ w i / ∑ j, w j ∧
      w i / ∑ j, w j ≤ ((normOne lo hi i).2 : ℝ) := by
  have hw0 : ∀ j, 0 ≤ w j := fun j =>
    (show (0 : ℝ) ≤ (lo j : ℝ) by exact_mod_cast hlo j).trans (hlw j)
  have hhi0 : ∀ j, 0 ≤ hi j := fun j => by
    exact_mod_cast (hw0 j).trans (hwh j)
  by_cases hhi : hi i = 0
  · have hwi : w i = 0 := le_antisymm (by simpa [hhi] using hwh i) (hw0 i)
    simp [normOne, hhi, hwi]
  · have hhip : (0 : ℝ) < (hi i : ℝ) := lt_of_le_of_ne
        (by exact_mod_cast hhi0 i) (by exact_mod_cast Ne.symm hhi)
    have hotherLo : (otherSum lo i : ℝ) ≤ ∑ j ∈ univ.erase i, w j := by
      have h' : ∑ j ∈ univ.erase i, (lo j : ℝ) ≤
          ∑ j ∈ univ.erase i, w j := sum_le_sum fun j hj => hlw j
      rw [otherSum, cast_sum_rat]
      exact h'
    have hotherHi : ∑ j ∈ univ.erase i, w j ≤ (otherSum hi i : ℝ) := by
      have h' : ∑ j ∈ univ.erase i, w j ≤
          ∑ j ∈ univ.erase i, (hi j : ℝ) := sum_le_sum fun j hj => hwh j
      rw [otherSum, cast_sum_rat]
      exact h'
    rw [sum_eq_self_add_other w i]
    by_cases hsum : w i + ∑ j ∈ univ.erase i, w j = 0
    · have hwi : w i = 0 := by
        exact le_antisymm (by
          have := sum_nonneg (s := univ.erase i) fun j hj => hw0 j
          linarith) (hw0 i)
      have hli : lo i = 0 := by
        apply le_antisymm
        · exact_mod_cast (hlw i).trans_eq hwi
        · exact hlo i
      have hotherLoZero : otherSum lo i = 0 := by
        apply le_antisymm
        · have : (otherSum lo i : ℝ) ≤ 0 := by
            apply hotherLo.trans
            linarith
          exact_mod_cast this
        · exact sum_nonneg (fun j hj => hlo j)
      simp [normOne, hhi, hwi, hli, hotherLoZero]
    · have hsump : 0 < w i + ∑ j ∈ univ.erase i, w j :=
        lt_of_le_of_ne (add_nonneg (hw0 i)
          (sum_nonneg fun j hj => hw0 j)) (Ne.symm hsum)
      have hdhi : 0 < ((hi i + otherSum lo i : ℚ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ (otherSum lo i : ℚ) := by
          exact_mod_cast sum_nonneg (fun j hj => hlo j)
        linarith
      have hu : w i / (w i + ∑ j ∈ univ.erase i, w j) ≤
          (hi i : ℝ) / ((hi i + otherSum lo i : ℚ) : ℝ) := by
        rw [div_le_div_iff₀ hsump hdhi]
        have hm := mul_le_mul_of_nonneg_left hotherLo (hw0 i)
        have hm' := mul_le_mul_of_nonneg_right (hwh i)
          (sum_nonneg (s := univ.erase i) fun j hj => hw0 j)
        push_cast at hm ⊢
        calc
          w i * ((hi i : ℝ) + (otherSum lo i : ℝ)) =
              w i * (hi i : ℝ) + w i * (otherSum lo i : ℝ) := by ring
          _ ≤ (hi i : ℝ) * w i + (hi i : ℝ) * ∑ j ∈ univ.erase i, w j := by
            nlinarith
          _ = (hi i : ℝ) * (w i + ∑ j ∈ univ.erase i, w j) := by ring
      by_cases hli : lo i = 0
      · have hz : (0 : ℝ) ≤ w i /
            (w i + ∑ j ∈ univ.erase i, w j) := div_nonneg (hw0 i) hsump.le
        rw [normOne, if_neg hhi]
        dsimp
        simp [hli]
        constructor
        · simpa [sum_eq_self_add_other] using hz
        · simpa [sum_eq_self_add_other] using hu
      · have hlip : (0 : ℝ) < (lo i : ℝ) := lt_of_le_of_ne
          (by exact_mod_cast hlo i) (by exact_mod_cast Ne.symm hli)
        have hdlo : 0 < ((lo i + otherSum hi i : ℚ) : ℝ) := by
          push_cast
          have : (0 : ℝ) ≤ (otherSum hi i : ℚ) := by
            exact_mod_cast sum_nonneg (fun j hj => hhi0 j)
          linarith
        have hl : ((lo i : ℚ) : ℝ) /
            ((lo i + otherSum hi i : ℚ) : ℝ) ≤
            w i / (w i + ∑ j ∈ univ.erase i, w j) := by
          rw [div_le_div_iff₀ hdlo hsump]
          have hm₁ := mul_le_mul_of_nonneg_right (hlw i)
            (sum_nonneg (s := univ.erase i) fun j hj => hw0 j)
          have hm₂ := mul_le_mul_of_nonneg_left hotherHi (hw0 i)
          push_cast at hm₁ hm₂ ⊢
          nlinarith
        have hdloq : lo i + otherSum hi i ≠ 0 := by
          intro h
          have : (((lo i + otherSum hi i : ℚ) : ℝ)) = 0 := by simp [h]
          linarith
        rw [normOne, if_neg hhi]
        dsimp
        rw [if_neg hdloq]
        push_cast
        constructor
        · simpa [sum_eq_self_add_other] using hl
        · simpa [sum_eq_self_add_other] using hu

theorem mem_scaleBox {g : ℚ} {x : QBox} {v : ℝ}
    (hv : (x.1 : ℝ) ≤ v ∧ v ≤ (x.2 : ℝ)) :
    ((scaleBox g x).1 : ℝ) ≤ (g : ℝ) * v ∧
      (g : ℝ) * v ≤ ((scaleBox g x).2 : ℝ) := by
  by_cases hg : 0 ≤ g
  · simp [scaleBox, hg]
    exact ⟨mul_le_mul_of_nonneg_left hv.1 (by exact_mod_cast hg),
      mul_le_mul_of_nonneg_left hv.2 (by exact_mod_cast hg)⟩
  · have hg' : (g : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hg))
    simp [scaleBox, hg]
    exact ⟨mul_le_mul_of_nonpos_left hv.2 hg', mul_le_mul_of_nonpos_left hv.1 hg'⟩

theorem mem_subBox {x y : QBox} {vx vy : ℝ}
    (hx : (x.1 : ℝ) ≤ vx ∧ vx ≤ (x.2 : ℝ))
    (hy : (y.1 : ℝ) ≤ vy ∧ vy ≤ (y.2 : ℝ)) :
    ((subBox x y).1 : ℝ) ≤ vx - vy ∧ vx - vy ≤ ((subBox x y).2 : ℝ) := by
  simp only [subBox]; push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sumBox {n : ℕ} (x : Fin n → QBox) (v : Fin n → ℝ)
    (h : ∀ i, ((x i).1 : ℝ) ≤ v i ∧ v i ≤ ((x i).2 : ℝ)) :
    ((sumBox x).1 : ℝ) ≤ ∑ i, v i ∧ ∑ i, v i ≤ ((sumBox x).2 : ℝ) := by
  constructor
  · change ((∑ i, (x i).1 : ℚ) : ℝ) ≤ ∑ i, v i
    have h' : ∑ i, ((x i).1 : ℝ) ≤ ∑ i, v i :=
      sum_le_sum fun i hi => (h i).1
    rw [show ((∑ i, (x i).1 : ℚ) : ℝ) = ∑ i, ((x i).1 : ℝ) by
      simpa using cast_sum_rat univ (fun i => (x i).1)]
    exact h'
  · change ∑ i, v i ≤ ((∑ i, (x i).2 : ℚ) : ℝ)
    have h' : ∑ i, v i ≤ ∑ i, ((x i).2 : ℝ) :=
      sum_le_sum fun i hi => (h i).2
    rw [show ((∑ i, (x i).2 : ℚ) : ℝ) = ∑ i, ((x i).2 : ℝ) by
      simpa using cast_sum_rat univ (fun i => (x i).2)]
    exact h'

theorem mem_affineEnd {β₀ a b : ℚ} {β : ℝ}
    (hβ : (a : ℝ) ≤ β ∧ β ≤ (b : ℝ)) :
    ((β₀ - b : ℚ) : ℝ) ≤ (β₀ : ℝ) - β ∧
      (β₀ : ℝ) - β ≤ ((β₀ - a : ℚ) : ℝ) := by
  push_cast
  constructor <;> linarith [hβ.1, hβ.2]

/-! ## Computed fixtures -/

def fixtureLo : Fin 2 → ℚ := ![1, 2]
def fixtureHi : Fin 2 → ℚ := ![2, 3]

theorem fixture_normOne : normOne fixtureLo fixtureHi 0 = (1 / 4, 1 / 2) := by
  decide +kernel

def fixtureZeroHi : Fin 2 → ℚ := ![0, 3]

theorem fixture_normOne_zero : normOne fixtureLo fixtureZeroHi 0 = (0, 0) := by
  decide +kernel

theorem fixture_scale_negative : scaleBox (-2) (1, 3) = (-6, -2) := by
  decide +kernel

end DarkTower.AIF
