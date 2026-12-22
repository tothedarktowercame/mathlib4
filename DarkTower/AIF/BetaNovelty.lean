import Mathlib.Probability.Distributions.Beta
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DarkTower.AIF.BetaNovelty

open scoped ENNReal

noncomputable section

/-- Equation 57 averaged using the Beta posterior predictive mean. -/
def novelty (a b : ℝ) : ℝ :=
  (a / (a + b)) * (1 / (2 * a) - 1 / (2 * (a + b))) +
  (b / (a + b)) * (1 / (2 * b) - 1 / (2 * (a + b)))

/-- Exact expected posterior KL, distinct from the asymptotic approximation.
Its Beta/Bernoulli interpretation requires positive a and b. -/
def expectedInfoGain (a b : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a / (a + b)) *
    InformationTheory.klDiv (ProbabilityTheory.betaMeasure (a + 1) b)
      (ProbabilityTheory.betaMeasure a b) +
  ENNReal.ofReal (b / (a + b)) *
    InformationTheory.klDiv (ProbabilityTheory.betaMeasure a (b + 1))
      (ProbabilityTheory.betaMeasure a b)

/-- For two outcomes the approximation depends only on total concentration.
The War Machine's click computes this closed form in `beta-novelty`
(futon2, namespace `futon2.aif.cascade-coapply-g`); futon2's
`scripts/wm_alignment_novelty.clj` compares the two on exact inputs. -/
theorem novelty_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    novelty a b = 1 / (2 * (a + b)) := by
  unfold novelty
  field_simp
  nlinarith

theorem novelty_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ novelty a b := by
  rw [novelty_eq a b ha hb]
  positivity

/-- Any increase in total positive concentration strictly reduces novelty. -/
theorem novelty_lt_of_total_lt (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a + b < c + d) : novelty c d < novelty a b := by
  rw [novelty_eq a b ha hb, novelty_eq c d hc hd]
  apply one_div_lt_one_div_of_lt
  · positivity
  · linarith

theorem success_decreases (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    novelty (a + 1) b < novelty a b := by
  apply novelty_lt_of_total_lt <;> linarith

theorem failure_decreases (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    novelty a (b + 1) < novelty a b := by
  apply novelty_lt_of_total_lt <;> linarith

/-- Explicit inverse-concentration bound, with C = 1/2. -/
theorem novelty_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    novelty a b ≤ (1 / 2 : ℝ) / (a + b) := by
  rw [novelty_eq a b ha hb]
  apply le_of_eq
  field_simp

end
end DarkTower.AIF.BetaNovelty
