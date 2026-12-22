import DarkTower.AIF.FiniteKernel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace DarkTower.AIF.WantTerm
open DarkTower.AIF.Carriers
open DarkTower.AIF.FiniteKernel
open scoped BigOperators

noncomputable section

/-- Wants as an effect on outcomes: each value in `[0, 1]`. -/
structure WantEffect (O : Type*) where
  c : O → ℝ
  nonneg : ∀ o, 0 ≤ c o
  le_one : ∀ o, c o ≤ 1

variable {X : Type*} {O : Type} [Fintype X] [Fintype O]

/-- The (soft) chance that the wants are met under prediction `q`. -/
def chance (q : ProbabilityKernel Unit O) (w : WantEffect O) : ℝ := ∑ o, q.mass () o * w.c o

/-- The chance is positive as soon as one outcome has positive predicted mass and a positive
want value. -/
theorem chance_pos (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : ∃ o, 0 < q.mass () o ∧ 0 < w.c o) : 0 < chance q w := by
  obtain ⟨o, ho, hw⟩ := h
  calc 0 < q.mass () o * w.c o := mul_pos ho hw
    _ ≤ chance q w := by
      unfold chance
      exact Finset.single_le_sum (fun i _ => mul_nonneg (q.nonnegative () i) (w.nonneg i))
        (Finset.mem_univ o)

theorem chance_le_one (q : ProbabilityKernel Unit O) (w : WantEffect O) : chance q w ≤ 1 := by
  unfold chance
  calc ∑ o, q.mass () o * w.c o ≤ ∑ o, q.mass () o :=
        Finset.sum_le_sum fun o _ =>
          mul_le_of_le_one_right (q.nonnegative () o) (w.le_one o)
    _ = 1 := kernel_sum q ()

/-- The pragmatic term of G′. -/
def wantTerm (q : ProbabilityKernel Unit O) (w : WantEffect O) : ℝ := - Real.log (chance q w)

theorem wantTerm_nonneg (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : 0 < chance q w) : 0 ≤ wantTerm q w := by
  unfold wantTerm
  have := Real.log_nonpos h.le (chance_le_one q w)
  linarith

/-- If every outcome the plan can produce meets every want, the pragmatic term is 0. -/
theorem wantTerm_zero_of_certain (q : ProbabilityKernel Unit O) (w : WantEffect O)
    (h : ∀ o, q.mass () o ≠ 0 → w.c o = 1) : wantTerm q w = 0 := by
  unfold wantTerm chance
  have : ∑ o, q.mass () o * w.c o = ∑ o, q.mass () o := by
    apply Finset.sum_congr rfl; intro o _
    by_cases hq : q.mass () o = 0
    · simp [hq]
    · rw [h o hq, mul_one]
  rw [this, kernel_sum q (), Real.log_one, neg_zero]

/-- Two independent want parts as one want: values multiply. -/
def WantEffect.prod {A B : Type*} (w₁ : WantEffect A) (w₂ : WantEffect B) : WantEffect (A × B) where
  c := fun ab => w₁.c ab.1 * w₂.c ab.2
  nonneg := fun ab => mul_nonneg (w₁.nonneg ab.1) (w₂.nonneg ab.2)
  le_one := fun ab => by
    have := w₁.le_one ab.1; have := w₂.le_one ab.2
    have := w₂.nonneg ab.2
    nlinarith [w₁.nonneg ab.1]

end
end DarkTower.AIF.WantTerm
