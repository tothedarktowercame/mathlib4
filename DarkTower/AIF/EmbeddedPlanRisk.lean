import DarkTower.AIF.EmbeddedPointEvidence

/-!
# Plan risk under an embedding

Copied initial, transition and reading rows preserve predictions and ambiguity.
Scaling the preference on the image by k > 0 shifts each step by −log k,
including the infinite-risk case. Trial-level G, the posterior and the
situated comparison belong to units 7 and 8.
-/

namespace DarkTower.AIF.EmbeddedPlanRisk
open PolicyRollout PolicyHorizon EmbeddedPointEvidence
open scoped Classical
noncomputable section

variable {S R O P U : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P]

structure Rows (i : S ↪ R) (j : O ↪ P) (M : ForwardModel S O U) (N : ForwardModel R P U) : Prop where
  initial : Copies i M.q₀ N.q₀
  step : ∀ u s, Copies i (M.B u s) (N.B u (i s))
  read : ∀ s, Copies j (M.A s) (N.A (i s))

variable {i : S ↪ R} {j : O ↪ P} {M : ForwardModel S O U} {N : ForwardModel R P U}
  (h : Rows i j M N) (σ : ℕ → U) (n : ℕ)
include h

theorem rollout : Copies i (rolloutState M σ n) (rolloutState N σ n) := by
  induction n with
  | zero => exact h.initial
  | succ n ih => exact predicted (h.step (σ n)) ih

theorem outcomes : Copies j (predictedOutcome M σ n) (predictedOutcome N σ n) := by
  have r := rollout h σ n
  have eq (z : P) : predictedOutcome N σ n z = ∑ s, N.A (i s) z * rolloutState M σ n s := by
    rw [predictedOutcome, sumImage i _ (fun t ht => by rw [r.2 t ht, mul_zero])]
    simp only [r.1]
  exact ⟨fun o => by rw [eq, predictedOutcome]; simp only [fun s => (h.read s).1],
    fun z hz => by simp [eq, fun s => (h.read s).2 z hz]⟩

theorem entropy (s : S) : rowEntropy N (i s) = rowEntropy M s := by
  unfold rowEntropy
  rw [sumImage j _ (fun z hz => by rw [(h.read s).2 z hz, zero_mul])]
  simp only [(h.read s).1]

theorem ambiguity : stepAmbiguity N σ n = stepAmbiguity M σ n := by
  have r := rollout h σ n
  unfold stepAmbiguity
  rw [sumImage i _ (fun t ht => by rw [r.2 t ht, zero_mul])]
  simp only [r.1, entropy h]

theorem risk (C : O → ℝ) (D : P → ℝ) (k : ℝ) (hk : 0 < k) (scale : ∀ o, D (j o) = k * C o) :
    stepRisk N σ n D = stepRisk M σ n C + ↑(-Real.log k) := by
  have q := outcomes h σ n
  have bad : (∃ z, 0 < predictedOutcome N σ n z ∧ D z = 0) ↔
      ∃ o, 0 < predictedOutcome M σ n o ∧ C o = 0 := by
    constructor
    · rintro ⟨z, hz, hd⟩
      obtain ⟨o, rfl⟩ : z ∈ Set.range j := by
        by_contra no
        exact hz.ne' (q.2 z no)
      exact ⟨o, by simpa [q.1] using hz, (mul_eq_zero.mp ((scale o).symm.trans hd)).resolve_left hk.ne'⟩
    · rintro ⟨o, ho, hc⟩
      exact ⟨j o, by rw [q.1]; exact ho, by rw [scale, hc, mul_zero]⟩
  unfold stepRisk
  rw [if_congr bad rfl rfl]
  split_ifs with b
  · simp
  rw [sumImage j _ (fun z hz => by simp [q.2 z hz]), ← EReal.coe_add]
  congr 1
  rw [← mul_one (-Real.log k), ← predictedOutcome_sum M σ n, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  rw [q.1, scale]
  split_ifs with pos
  · have ne : C o ≠ 0 := fun zero => b ⟨o, pos, zero⟩
    rw [Real.log_div pos.ne' (mul_ne_zero hk.ne' ne), Real.log_mul hk.ne' ne, Real.log_div pos.ne' ne]
    ring
  · rw [le_antisymm (le_of_not_gt pos) (predictedOutcome_nonneg M σ n o)]
    simp

theorem term (C : ℕ → O → ℝ) (D : ℕ → P → ℝ) (k : ℝ) (hk : 0 < k)
    (scale : ∀ t o, D t (j o) = k * C t o) :
    stepTerm N σ n D = stepTerm M σ n C + ↑(-Real.log k) := by
  rw [stepTerm, stepTerm, risk h σ n _ _ k hk (scale n), ambiguity h, add_right_comm]

theorem horizon {T : ℕ} (ht : 0 < T) (π : Fin T → U) (C : ℕ → O → ℝ) (D : ℕ → P → ℝ)
    (k : ℝ) (hk : 0 < k) (scale : ∀ t o, D t (j o) = k * C t o) :
    horizonEFE N ht π D = horizonEFE M ht π C + ↑((T : ℝ) * -Real.log k) := by
  simp only [horizonEFE, term h _ _ C D k hk scale, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← EReal.coe_nsmul, nsmul_eq_mul]

omit h
namespace Example
open EmbeddedPointEvidence.Example (toy inc small large embedded)

def C (_ : Bool) : ℝ := 1/2
def D (z : Option Bool) : ℝ := if z = none then 1/2 else 1/4
def skew (z : Option Bool) : ℝ := if z = some false then 1/2 else 1/4
def act (_ : ℕ) := ()

theorem values :
    stepRisk small.gen.model act 0 C = 0 ∧
    stepRisk large.gen.model act 0 D = ↑(Real.log 2) := by
  have pair : Rows inc inc small.gen.model large.gen.model :=
    ⟨embedded.initial, embedded.step, embedded.read⟩
  have base : stepRisk small.gen.model act 0 C = 0 := by
    norm_num [stepRisk, predictedOutcome, rolloutState_zero, small, toy, C, noTransition]
  rw [risk pair act 0 C D (1/2) (by norm_num) (by intro o; simp [D, C, inc]; norm_num), base]
  simp

def point (b : Bool) := (toy b b).gen.model
def full (b : Bool) := (toy (some b) (some b)).gen.model

theorem pointRows (b : Bool) : Rows inc inc (point b) (full b) := by
  refine ⟨⟨?_, ?_⟩, embedded.step, embedded.read⟩ <;>
    simp [toy, point, full, inc, noTransition, Set.range]; aesop

theorem control :
    stepRisk (full false) act 0 skew = stepRisk (point false) act 0 C ∧
    stepRisk (full true) act 0 skew = stepRisk (point true) act 0 C + ↑(Real.log 2) := by
  have nz (z : Option Bool) : skew z ≠ 0 := by unfold skew; split_ifs <;> norm_num
  simp only [stepRisk, nz, and_false, exists_false, if_false]
  simp [predictedOutcome, rolloutState_zero, full, point, toy, C, skew, noTransition,
    Fintype.sum_option]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), EReal.coe_add]

theorem notMultiple : ¬ ∃ k : ℝ, ∀ o, skew (inc o) = k * C o := by
  rintro ⟨k, h⟩
  have a := h false
  have b := h true
  norm_num [skew, inc, C] at a b
  linarith

theorem noShift : ¬ ∃ d : ℝ, ∀ b, stepRisk (full b) act 0 skew = stepRisk (point b) act 0 C + ↑d := by
  rintro ⟨d, h⟩
  have base (b : Bool) : stepRisk (point b) act 0 C = ↑(Real.log 2) := by
    cases b <;> simp [stepRisk, point, toy, C, noTransition, predictedOutcome, rolloutState_zero]
  have a := (control.1.symm.trans (h false))
  have b := (control.2.symm.trans (h true))
  rw [base, ← EReal.coe_add] at a
  rw [base, ← EReal.coe_add, ← EReal.coe_add] at b
  have pos := Real.log_pos (by norm_num : (1:ℝ) < 2)
  norm_cast at a b
  linarith

end Example
end
end DarkTower.AIF.EmbeddedPlanRisk
