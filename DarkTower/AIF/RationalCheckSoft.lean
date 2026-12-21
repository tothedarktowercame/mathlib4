import DarkTower.AIF.RationalCheckRollout
import DarkTower.AIF.RunRecord

/-!
# The check of a step that read a soft vector

Diagram queue DQ11 (`futon2 wm-defproject.clj`). A level above the lowest
reads a vector `ξ` through a kernel `K`; the likelihood of what it read is
`Π_ω K(s, ω)^ξ(ω)` (`softLikelihood`), which is not a rational number. The
record stores the likelihood `lik` it used and the logarithms `logK` of the
kernel's entries. This module checks the stored likelihood by rational
arithmetic and proves what the belief clauses for the stored likelihood then
say about the specification's.

* `StepRecord.BeliefValidWith.transfer`: **the belief clauses move from a
  likelihood to one within a factor of it.** If `lik'` is within the factor
  `e^κ` of `lik` in every state, the clauses for `lik` at `ε` give the
  clauses for `lik'` at any tolerance at least `ε + (e^{2κ} − 1)` and
  `ε + κ`. A belief is a ratio of two sums of the likelihood, so it moves by
  at most the factor `e^{2κ}`; it is at most 1, so that is at most
  `e^{2κ} − 1` in absolute terms. The zero pattern is the same.
* `QStepRecord.QBeliefLik`, `.sound`: the belief clauses over the rationals
  for a stored likelihood. `RationalCheck.QBelief` is the case
  `lik s = A s obs`; it is not re-derived from this.
* `QSoftLik`, `.bounds`: **the stored likelihood is certified state by
  state.** Either some value the vector weights has kernel entry 0 and the
  stored likelihood is 0, or the stored logarithms of the weighted kernel
  entries are certified (`LogCert`) and the stored likelihood is certified
  against their weighted sum. Then the stored likelihood is the
  specification's to within `e^{3δ}`, and is 0 exactly where that is.
* `QStepRecord.QBeliefSoft`, `.sound`: **a step that passes at `δ` has the
  belief clauses for the specification's soft likelihood at `2δ`.** The
  likelihood is certified at `δ/12`, so `κ = δ/4`, and `e^{δ/2} − 1 ≤ δ` for
  `δ ≤ 1`.

## Declared

* The vector must be nonnegative with total at most 2, and the tolerance at
  most 1. A vector passed up from below is a distribution to within the
  tolerance, so the bound 2 leaves room.
* A kernel entry the vector gives weight 0 is not read: its logarithm is not
  certified.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-! ## A likelihood known to a factor -/

namespace StepRecord

variable {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H)

/-- **The belief clauses move from a likelihood to one within a factor of
it.** If `lik'` is `lik` to within the factor `e^κ` in every state, the belief
clauses for `lik` at tolerance `ε` give those for `lik'` at any tolerance
that is at least `ε + (e^{2κ} − 1)` and `ε + κ`. -/
theorem BeliefValidWith.transfer {lik lik' : Fin nS → ℝ} {ε ε' κ : ℝ}
    (h : r.BeliefValidWith lik ε) (hκ : 0 ≤ κ) (hnn : ∀ s, 0 ≤ lik s)
    (hlo : ∀ s, lik s * Real.exp (-κ) ≤ lik' s) (hhi : ∀ s, lik' s ≤ lik s * Real.exp κ)
    (h1 : ε + (Real.exp (2 * κ) - 1) ≤ ε') (h2 : ε + κ ≤ ε') :
    r.BeliefValidWith lik' ε' := by
  have hεε' : ε ≤ ε' := by linarith
  set w := Real.exp κ with hw
  have hw1 : 1 ≤ w := Real.one_le_exp hκ
  have hw0 : 0 < w := Real.exp_pos κ
  have hwinv : Real.exp (-κ) = w⁻¹ := Real.exp_neg κ
  have hw2 : Real.exp (2 * κ) = w ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hnn' : ∀ s, 0 ≤ lik' s := fun s =>
    le_trans (mul_nonneg (hnn s) (Real.exp_pos _).le) (hlo s)
  have hz : ∀ s, lik' s = 0 ↔ lik s = 0 := fun s => by
    constructor
    · intro h0
      have := hlo s
      rw [h0] at this
      have hp : 0 < Real.exp (-κ) := Real.exp_pos _
      nlinarith [hnn s]
    · intro h0
      have := hhi s
      rw [h0, zero_mul] at this
      exact le_antisymm this (hnn' s)
  have hev : ∀ pr : Fin nS → ℝ, (∀ s, 0 ≤ pr s) →
      evidenceWith lik pr * w⁻¹ ≤ evidenceWith lik' pr ∧
        evidenceWith lik' pr ≤ evidenceWith lik pr * w := fun pr hpr => by
    unfold evidenceWith
    rw [Finset.sum_mul, Finset.sum_mul]
    constructor
    · refine Finset.sum_le_sum fun s _ => ?_
      have := mul_le_mul_of_nonneg_right (hlo s) (hpr s)
      rw [hwinv] at this
      linarith
    · refine Finset.sum_le_sum fun s _ => ?_
      have := mul_le_mul_of_nonneg_right (hhi s) (hpr s)
      linarith
  have hevpos : ∀ pr : Fin nS → ℝ, (∀ s, 0 ≤ pr s) →
      (0 < evidenceWith lik' pr ↔ 0 < evidenceWith lik pr) := fun pr hpr => by
    obtain ⟨a, b⟩ := hev pr hpr
    have hwi : 0 < w⁻¹ := inv_pos.mpr hw0
    constructor
    · intro hp
      by_contra hne
      have hle : evidenceWith lik pr ≤ 0 := not_lt.mp hne
      have : evidenceWith lik pr * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hw0.le
      linarith
    · intro hp
      exact lt_of_lt_of_le (mul_pos hp hwi) a
  refine
    { first := h.first, prior_iff := h.prior_iff
      prior_dist := fun p pr hpr => (h.prior_dist p pr hpr).mono hεε'
      belief_iff := fun p => ?_
      belief_dist := fun p b hb => (h.belief_dist p b hb).mono hεε'
      bayes := fun p pr b hpr hb s => ?_
      zero_iff := fun p pr b hpr hb s => ?_
      F_iff := h.F_iff, logEvidence_iff := h.logEvidence_iff
      logEvidence_eq := fun p pr l hpr hl => ?_
      F_eq := fun p f fb l hf hfb hl => (h.F_eq p f fb l hf hfb hl).trans hεε' }
  · rw [h.belief_iff p]
    constructor
    · rintro ⟨pr, hpr, hpos⟩
      exact ⟨pr, hpr, (hevpos pr (h.prior_dist p pr hpr).1).mpr hpos⟩
    · rintro ⟨pr, hpr, hpos⟩
      exact ⟨pr, hpr, (hevpos pr (h.prior_dist p pr hpr).1).mp hpos⟩
  · have hprnn := (h.prior_dist p pr hpr).1
    obtain ⟨pr0, e0, hE⟩ := (h.belief_iff p).mp (by rw [hb]; rfl)
    obtain rfl : pr0 = pr := Option.some.inj (e0.symm.trans hpr)
    obtain ⟨hEa, hEb⟩ := hev pr0 hprnn
    have hE' : 0 < evidenceWith lik' pr0 := (hevpos pr0 hprnn).mpr hE
    set E := evidenceWith lik pr0
    set E' := evidenceWith lik' pr0
    set a := lik s * pr0 s
    set a' := lik' s * pr0 s
    have ha0 : 0 ≤ a := mul_nonneg (hnn s) (hprnn s)
    have haE : a ≤ E := by
      show lik s * pr0 s ≤ ∑ z, lik z * pr0 z
      exact Finset.single_le_sum (f := fun z => lik z * pr0 z)
        (fun z _ => mul_nonneg (hnn z) (hprnn z)) (Finset.mem_univ s)
    have ha'lo : a * w⁻¹ ≤ a' := by
      have := mul_le_mul_of_nonneg_right (hlo s) (hprnn s)
      rw [hwinv] at this
      show lik s * pr0 s * w⁻¹ ≤ lik' s * pr0 s
      linarith
    have ha'hi : a' ≤ a * w := by
      have := mul_le_mul_of_nonneg_right (hhi s) (hprnn s)
      show lik' s * pr0 s ≤ lik s * pr0 s * w
      linarith
    set x := a / E with hx
    have hx0 : 0 ≤ x := div_nonneg ha0 hE.le
    have hx1 : x ≤ 1 := (div_le_one hE).mpr haE
    have hxE : x * E = a := by rw [hx]; field_simp
    have hwi : w⁻¹ * w = 1 := inv_mul_cancel₀ hw0.ne'
    have hup : a' / E' ≤ x * w ^ 2 := by
      rw [div_le_iff₀ hE']
      have : x * w ^ 2 * (E * w⁻¹) ≤ x * w ^ 2 * E' :=
        mul_le_mul_of_nonneg_left hEa (by positivity)
      have e : x * w ^ 2 * (E * w⁻¹) = a * w := by
        calc x * w ^ 2 * (E * w⁻¹) = (x * E) * w * (w⁻¹ * w) := by ring
          _ = a * w := by rw [hxE, hwi, mul_one]
      linarith
    have hdn : x * (w⁻¹) ^ 2 ≤ a' / E' := by
      rw [le_div_iff₀ hE']
      have : x * (w⁻¹) ^ 2 * E' ≤ x * (w⁻¹) ^ 2 * (E * w) :=
        mul_le_mul_of_nonneg_left hEb (by positivity)
      have e : x * (w⁻¹) ^ 2 * (E * w) = a * w⁻¹ := by
        calc x * (w⁻¹) ^ 2 * (E * w) = (x * E) * w⁻¹ * (w⁻¹ * w) := by ring
          _ = a * w⁻¹ := by rw [hxE, hwi, mul_one]
      linarith
    have hwsq : 1 ≤ w ^ 2 := by nlinarith
    have hwi1 : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
    have hwi0 : 0 < w⁻¹ := inv_pos.mpr hw0
    have hinvsq : 2 - w ^ 2 ≤ (w⁻¹) ^ 2 := by
      have hprod : w ^ 2 * (w⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hw0.ne', one_pow]
      nlinarith [sq_nonneg (w ^ 2 - 1), sq_nonneg (w - w⁻¹), sq_nonneg (w⁻¹)]
    have hdiff : |a' / E' - x| ≤ w ^ 2 - 1 := by
      rw [abs_le]
      constructor
      · have : x * (w⁻¹) ^ 2 ≥ x * (2 - w ^ 2) := mul_le_mul_of_nonneg_left hinvsq hx0
        nlinarith
      · nlinarith
    have hb0 := h.bayes p pr0 b hpr hb s
    have hb0' : |b s - x| ≤ ε := hb0
    have htri : |b s - a' / E'| ≤ |b s - x| + |a' / E' - x| := by
      have := abs_sub_le (b s) x (a' / E')
      rw [abs_sub_comm x (a' / E')] at this
      exact this
    rw [hw2] at h1
    linarith
  · rw [h.zero_iff p pr b hpr hb s]
    constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rw [(hz s).mpr h0, zero_mul]
      · rw [h0, mul_zero]
    · intro h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rw [(hz s).mp h0, zero_mul]
      · rw [h0, mul_zero]
  · obtain ⟨b1, b2⟩ := h.logEvidence_eq p pr l hpr hl
    obtain ⟨hEa, hEb⟩ := hev pr (h.prior_dist p pr hpr).1
    constructor
    · calc Real.exp (l - ε') ≤ Real.exp (l - ε) * Real.exp (-κ) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ evidenceWith lik pr * w⁻¹ := by
            rw [hwinv]; exact mul_le_mul_of_nonneg_right b1 (inv_pos.mpr hw0).le
        _ ≤ evidenceWith lik' pr := hEa
    · calc evidenceWith lik' pr ≤ evidenceWith lik pr * w := hEb
        _ ≤ Real.exp (l + ε) * Real.exp κ := mul_le_mul_of_nonneg_right b2 hw0.le
        _ ≤ Real.exp (l + ε') := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

end StepRecord

/-! ## The belief clauses for a stored likelihood -/

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- The probability a prior gives what was received, from a stored
likelihood. -/
def qevWith (lik pr : Fin nS → ℚ) : ℚ := ∑ s, lik s * pr s

theorem evidenceWith_cast (lik pr : Fin nS → ℚ) :
    StepRecord.evidenceWith (castV lik) (castV pr) = (qevWith lik pr : ℝ) := by
  simp only [StepRecord.evidenceWith, qevWith, castV]
  push_cast
  rfl

/-- The belief clauses over the rationals, for a likelihood `lik` of what was
received given as rationals. `QBelief` is the case `lik s = A s obs`. -/
def QBeliefLik (lik : Fin nS → ℚ) (δ : ℚ) (n : ℕ) : Prop :=
  (r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0) ∧
  (∀ p, (r.priorUnder p).isSome = (r.FBefore p).isSome) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, QDist δ pr) ∧
  (∀ p, (r.belief p).isSome = true ↔ ∃ pr ∈ r.priorUnder p, 0 < qevWith lik pr) ∧
  (∀ p, ∀ b ∈ r.belief p, QDist δ b) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ b ∈ r.belief p, ∀ s,
    |b s - lik s * pr s / qevWith lik pr| ≤ δ) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ b ∈ r.belief p, ∀ s,
    b s = 0 ↔ lik s * pr s = 0) ∧
  (∀ p, ((r.F p).value).isSome = (r.belief p).isSome) ∧
  (∀ p, (r.logEvidence p).isSome = (r.belief p).isSome) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ l ∈ r.logEvidence p, LogCert n δ l (qevWith lik pr)) ∧
  (∀ p, ∀ f ∈ (r.F p).value, ∀ fb ∈ r.FBefore p, ∀ l ∈ r.logEvidence p,
    |f - (fb - l)| ≤ δ)

instance (lik : Fin nS → ℚ) (δ : ℚ) (n : ℕ) : Decidable (r.QBeliefLik lik δ n) := by
  unfold QBeliefLik; infer_instance

theorem QBeliefLik.sound {lik : Fin nS → ℚ} {δ : ℚ} {n : ℕ} (h : r.QBeliefLik lik δ n)
    {ε : ℝ} (hε : (δ : ℝ) ≤ ε) : r.toReal.BeliefValidWith (castV lik) ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine
    { first := ?_, prior_iff := ?_, prior_dist := ?_, belief_iff := ?_, belief_dist := ?_,
      bayes := ?_, zero_iff := ?_, F_iff := ?_, logEvidence_iff := ?_, logEvidence_eq := ?_,
      F_eq := ?_ }
  · intro h0 p
    obtain ⟨a, b⟩ := h1 h0 p
    constructor
    · show (r.priorUnder p).map castV = some (fun s => (r.D s : ℝ))
      rw [a]; rfl
    · show (r.FBefore p).map castQ = some 0
      rw [b]; simp [castQ]
  · intro p
    show ((r.priorUnder p).map castV).isSome ↔
      ((r.FBefore p).map castQ).isSome
    rw [Option.isSome_map, Option.isSome_map, h2 p]
  · intro p pr hpr
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    exact (h3 p pr' hp').isDist.mono hε
  · intro p
    show ((r.belief p).map castV).isSome ↔
      ∃ pr, (r.priorUnder p).map castV = some pr ∧
        0 < StepRecord.evidenceWith (castV lik) pr
    rw [Option.isSome_map]
    constructor
    · intro hb
      obtain ⟨pr', hp', hpos⟩ := (h4 p).mp hb
      refine ⟨castV pr', by rw [Option.mem_def.mp hp']; rfl, ?_⟩
      rw [evidenceWith_cast]; exact_mod_cast hpos
    · rintro ⟨pr, hpr, hpos⟩
      obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
      rw [evidenceWith_cast] at hpos
      exact (h4 p).mpr ⟨pr', hp', by exact_mod_cast hpos⟩
  · intro p b hb
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    exact (h5 p b' hb').isDist.mono hε
  · intro p pr b hpr hb s
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    rw [evidenceWith_cast]
    have := h6 p pr' hp' b' hb' s
    have hc : |((b' s : ℚ) : ℝ) - (lik s : ℝ) * (pr' s : ℝ) / (qevWith lik pr' : ℝ)| ≤
        (δ : ℝ) := by exact_mod_cast this
    exact hc.trans hε
  · intro p pr b hpr hb s
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    have := h7 p pr' hp' b' hb' s
    show ((b' s : ℚ) : ℝ) = 0 ↔ (lik s : ℝ) * (pr' s : ℝ) = 0
    exact_mod_cast this
  · intro p
    show (((r.F p).value).map castQ).isSome ↔ ((r.belief p).map castV).isSome
    rw [Option.isSome_map, Option.isSome_map, h8 p]
  · intro p
    show ((r.logEvidence p).map castQ).isSome ↔
      ((r.belief p).map castV).isSome
    rw [Option.isSome_map, Option.isSome_map, h9 p]
  · intro p pr l hpr hl
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    obtain ⟨b1, b2⟩ := (h10 p pr' hp' l' hl').bounds
    rw [evidenceWith_cast]
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans b1,
      b2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  · intro p f fb l hf hfb hl
    obtain ⟨f', hf', rfl⟩ := map_cast_eq_some hf
    obtain ⟨fb', hfb', rfl⟩ := map_cast_eq_some hfb
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    have := h11 p f' hf' fb' hfb' l' hl'
    have hc : |((f' : ℚ) : ℝ) - ((fb' : ℝ) - (l' : ℝ))| ≤ (δ : ℝ) := by exact_mod_cast this
    exact hc.trans hε

end QStepRecord

/-! ## The stored likelihood of a soft vector -/

/-- **The stored likelihood of a soft vector is certified, state by state.**
The vector is nonnegative with total at most 2. In each state, either some
value the vector weights has kernel entry 0, and the stored likelihood is 0;
or the stored logarithm of every kernel entry the vector weights is certified,
and the stored likelihood is certified against the weighted sum of those
logarithms. -/
def QSoftLik {nS m : ℕ} (K logK : Fin nS → Fin m → ℚ) (ξ : Fin m → ℚ) (lik : Fin nS → ℚ)
    (δ : ℚ) (n : ℕ) : Prop :=
  (∀ ω, 0 ≤ ξ ω) ∧ ∑ ω, ξ ω ≤ 2 ∧
    ∀ s, ((∃ ω, ξ ω ≠ 0 ∧ K s ω = 0) ∧ lik s = 0) ∨
      ((∀ ω, ξ ω ≠ 0 → LogCert n δ (logK s ω) (K s ω)) ∧
        LogCert n δ (∑ ω, ξ ω * logK s ω) (lik s))

instance {nS m : ℕ} (K logK : Fin nS → Fin m → ℚ) (ξ : Fin m → ℚ) (lik : Fin nS → ℚ)
    (δ : ℚ) (n : ℕ) : Decidable (QSoftLik K logK ξ lik δ n) := by
  unfold QSoftLik; infer_instance

/-- **A certified stored likelihood is the specification's soft likelihood to
within the factor `e^{3δ}`**, and is 0 exactly where that is. -/
theorem QSoftLik.bounds {nS m : ℕ} {K logK : Fin nS → Fin m → ℚ} {ξ : Fin m → ℚ}
    {lik : Fin nS → ℚ} {δ : ℚ} {n : ℕ} (h : QSoftLik K logK ξ lik δ n) (hδ : 0 ≤ δ)
    (s : Fin nS) :
    (0 : ℝ) ≤ lik s ∧
      (lik s : ℝ) * Real.exp (-(3 * (δ : ℝ))) ≤
        softLikelihood (fun s ω => (K s ω : ℝ)) (castV ξ) s ∧
      softLikelihood (fun s ω => (K s ω : ℝ)) (castV ξ) s ≤
        (lik s : ℝ) * Real.exp (3 * (δ : ℝ)) := by
  obtain ⟨hξ, hsum, hs⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  rcases hs s with ⟨⟨ω, hω, hK⟩, hl⟩ | ⟨hK, hl⟩
  · have hz : softLikelihood (fun s ω => (K s ω : ℝ)) (castV ξ) s = 0 := by
      unfold softLikelihood
      refine Finset.prod_eq_zero (Finset.mem_univ ω) ?_
      show ((K s ω : ℚ) : ℝ) ^ ((ξ ω : ℚ) : ℝ) = 0
      rw [hK]
      simp only [Rat.cast_zero]
      exact Real.zero_rpow (by exact_mod_cast hω)
    rw [hz, hl]
    simp
  · set Λ : ℝ := ∑ ω, (ξ ω : ℝ) * Real.log (K s ω) with hΛ
    set Lq : ℚ := ∑ ω, ξ ω * logK s ω with hLq
    have hprod : softLikelihood (fun s ω => (K s ω : ℝ)) (castV ξ) s = Real.exp Λ := by
      unfold softLikelihood
      rw [hΛ, Real.exp_sum]
      refine Finset.prod_congr rfl fun ω _ => ?_
      show ((K s ω : ℚ) : ℝ) ^ ((ξ ω : ℚ) : ℝ) = _
      by_cases h0 : ξ ω = 0
      · rw [h0]; simp
      · rw [Real.rpow_def_of_pos (hK ω h0).pos, mul_comm]
    have hΛL : |Λ - (Lq : ℝ)| ≤ 2 * (δ : ℝ) := by
      have e : Λ - (Lq : ℝ) = ∑ ω, (ξ ω : ℝ) * (Real.log (K s ω) - (logK s ω : ℝ)) := by
        rw [hΛ, hLq]
        push_cast
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e]
      calc |∑ ω, (ξ ω : ℝ) * (Real.log (K s ω) - (logK s ω : ℝ))|
          ≤ ∑ ω, |(ξ ω : ℝ) * (Real.log (K s ω) - (logK s ω : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω, (ξ ω : ℝ) * (δ : ℝ) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            have hξω : (0 : ℝ) ≤ (ξ ω : ℝ) := by exact_mod_cast hξ ω
            rw [abs_mul, abs_of_nonneg hξω]
            by_cases h0 : ξ ω = 0
            · rw [h0]; simp
            · exact mul_le_mul_of_nonneg_left (hK ω h0).abs_log_sub_le hξω
        _ = (∑ ω, (ξ ω : ℝ)) * (δ : ℝ) := by rw [Finset.sum_mul]
        _ ≤ 2 * (δ : ℝ) := by
            have : (∑ ω, (ξ ω : ℝ)) ≤ 2 := by exact_mod_cast hsum
            exact mul_le_mul_of_nonneg_right this hδ'
    have hlL := hl.abs_log_sub_le
    have hpos := hl.pos
    have hexp : (lik s : ℝ) = Real.exp (Real.log (lik s)) := (Real.exp_log hpos).symm
    rw [abs_le] at hΛL hlL
    refine ⟨hpos.le, ?_, ?_⟩
    · rw [hprod]
      conv_lhs => rw [hexp]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hΛL.1, hlL.2])
    · rw [hprod]
      conv_rhs => rw [hexp]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hΛL.2, hlL.1])

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- **The belief clauses of a step that read a soft vector, over the
rationals.** The belief clauses hold for the stored likelihood at tolerance
`δ`, and the stored likelihood is certified at `δ/12`. The tolerance is at
most 1. -/
def QBeliefSoft {m : ℕ} (K logK : Fin nS → Fin m → ℚ) (ξ : Fin m → ℚ) (lik : Fin nS → ℚ)
    (δ : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ r.QBeliefLik lik δ n ∧ QSoftLik K logK ξ lik (δ / 12) n

instance {m : ℕ} (K logK : Fin nS → Fin m → ℚ) (ξ : Fin m → ℚ) (lik : Fin nS → ℚ)
    (δ : ℚ) (n : ℕ) : Decidable (r.QBeliefSoft K logK ξ lik δ n) := by
  unfold QBeliefSoft; infer_instance

/-- **A step that passes the soft belief clauses at `δ` has the belief
clauses for the specification's soft likelihood at `2δ`.** -/
theorem QBeliefSoft.sound {m : ℕ} {K logK : Fin nS → Fin m → ℚ} {ξ : Fin m → ℚ}
    {lik : Fin nS → ℚ} {δ : ℚ} {n : ℕ} (h : r.QBeliefSoft K logK ξ lik δ n) {ε : ℝ}
    (hε : 2 * (δ : ℝ) ≤ ε) :
    r.toReal.BeliefValidWith (softLikelihood (fun s ω => (K s ω : ℝ)) (castV ξ)) ε := by
  obtain ⟨hδ0, hδ1, hb, hl⟩ := h
  have hδ0' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have h12 : (0 : ℚ) ≤ δ / 12 := by positivity
  have hκ : 3 * (((δ / 12 : ℚ)) : ℝ) = (δ : ℝ) / 4 := by push_cast; ring
  have hbd := fun s => hl.bounds h12 s
  rw [hκ] at hbd
  have hbase : r.toReal.BeliefValidWith (castV lik) (δ : ℝ) := hb.sound r le_rfl
  refine StepRecord.BeliefValidWith.transfer r.toReal (ε := (δ : ℝ)) (κ := (δ : ℝ) / 4) hbase
    (by positivity) (fun s => (hbd s).1) (fun s => (hbd s).2.1) (fun s => (hbd s).2.2) ?_
    (by linarith)
  have hx0 : (0 : ℝ) ≤ 2 * ((δ : ℝ) / 4) := by positivity
  have hx1 : 2 * ((δ : ℝ) / 4) < 1 := by linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval hx0 hx1
  have hden : (0 : ℝ) < 1 - 2 * ((δ : ℝ) / 4) := by linarith
  have : 1 / (1 - 2 * ((δ : ℝ) / 4)) ≤ 1 + (δ : ℝ) := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

end QStepRecord

end DarkTower.AIF
