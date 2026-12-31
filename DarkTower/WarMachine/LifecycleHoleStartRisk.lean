import DarkTower.WarMachine.LifecycleHoleStartCounts

namespace DarkTower.WarMachine.LifecycleHoleStartRisk
open DarkTower.AIF
open LifecycleTurn (CostBucket HoleId)
open LifecycleHoleAttemptModel (AttemptModel Claim provisionalPreference passWeight failedWeight expensiveFactor)
open LifecycleHoleAttemptCost (attemptWith returningWith uniform CostMass)
open LifecycleHoleStartCounts (floored floorPositive floorForecast)
open LifecycleHoleChoice (O U high low pref_eq risk)
open LifecycleHoleNovelty (A B)
noncomputable section
local instance : Nonempty O := ⟨(none, .low)⟩

/-- Provisional strength 10 and floor 1/8. The floor gives prior weight to
a missing verdict after an attempt or a verdict after a return. -/
def source (a b : Claim) : U → AttemptModel
  | some true => attemptWith "A4" a uniform
  | some false => attemptWith "A9" b uniform
  | none => returningWith uniform

def counts (a b : Claim) : Concentrations U O U 1 :=
  { LifecycleHoleNovelty.counts false 10 (by norm_num) with
    a := ⟨fun o u => floored 10 (1/8) (source a b u) o,
      fun o u => floorPositive 10 (1/8) (by norm_num) (by norm_num) (source a b u) o⟩ }

theorem law (a b : Claim) (u : U) (o : O) :
    (counts a b).model.A u o = (10 * (source a b u).predicted.p o + 1/8) / (10 + 12 * (1/8)) := by
  rw [Concentrations.model_A]
  exact floorForecast 10 (1/8) (source a b u) o

def forecast (u : U) : AttemptModel where
  hole := (source high low u).hole
  predicted := ⟨(counts high low).model.A u, (counts high low).model.A_nonneg u,
    (counts high low).model.A_colsum u⟩

theorem cells (k : CostBucket) :
    let p u := (forecast u).predicted.p
    (p A (some .passingWitness, k) = 4/23 ∧ p A (some .recordedMismatch, k) = 3/46 ∧ p A (none, k) = 1/92) ∧
    (p B (some .passingWitness, k) = 3/46 ∧ p B (some .recordedMismatch, k) = 4/23 ∧ p B (none, k) = 1/92) ∧
    (p none (some .passingWitness, k) = 1/92 ∧ p none (some .recordedMismatch, k) = 1/92 ∧
      p none (none, k) = 21/92) := by
  simp [forecast, law, A, B, source, attemptWith, returningWith, uniform, high, low]
  norm_num

theorem noVerdict (s ε : ℝ) (hs : 0 < s) (he : 0 < ε) (h : HoleId) (q : Claim) (c : CostMass) :
    let f o := floored s ε (attemptWith h q c) o / ∑ x, floored s ε (attemptWith h q c) x
    (∀ k, f (none, k) = ε / (s + 12 * ε) ∧ 0 < f (none, k)) ∧
      (∑ k, f (none, k)) = 4 * ε / (s + 12 * ε) := by
  have cell (k : CostBucket) : floored s ε (attemptWith h q c) (none, k) /
      ∑ x, floored s ε (attemptWith h q c) x = ε / (s + 12 * ε) := by
    rw [floorForecast]
    change (s * 0 + ε) / _ = _
    simp
  dsimp only
  refine ⟨fun k => ⟨cell k, (cell k).symm ▸ (by positivity : 0 < ε / (s + 12 * ε))⟩, ?_⟩
  simp [cell, show Fintype.card CostBucket = 4 by decide, mul_div_assoc]

private theorem sumCells (f : O → ℝ) :
    ∑ o, f o = (∑ k, f (some .passingWitness, k)) +
      (∑ k, f (some .recordedMismatch, k)) + ∑ k, f (none, k) := by
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Option LifecycleTurn.ObservationValue)) =
    {some .passingWitness, some .recordedMismatch, none} by decide]
  simp [Finset.sum_insert, add_assoc]

private theorem costs (f : CostBucket → ℝ) :
    ∑ k, f k = f .low + f .medium + f .high + f .overBudget := by
  rw [show (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} by decide]
  simp [Finset.sum_insert, add_assoc]

theorem values :
    risk (forecast A) = 8/23 * (Real.log (33/46) + Real.log (33/23)) +
      3/23 * (Real.log (99/46) + Real.log (99/23)) + 1/46 * (Real.log (33/184) + Real.log (33/92)) ∧
    risk (forecast B) = 3/23 * (Real.log (99/368) + Real.log (99/184)) +
      8/23 * (Real.log (132/23) + Real.log (264/23)) + 1/46 * (Real.log (33/184) + Real.log (33/92)) ∧
    risk (forecast none) = 1/46 * (Real.log (33/736) + Real.log (33/368) + Real.log (33/92) + Real.log (33/46)) +
      21/46 * (Real.log (693/184) + Real.log (693/92)) := by
  simp [LifecycleHoleChoice.risk, sumCells, costs, fun k => (cells k).1.1,
    fun k => (cells k).1.2.1, fun k => (cells k).1.2.2, fun k => (cells k).2.1.1,
    fun k => (cells k).2.1.2.1, fun k => (cells k).2.1.2.2, fun k => (cells k).2.2.1,
    fun k => (cells k).2.2.2.1, fun k => (cells k).2.2.2.2, pref_eq, provisionalPreference, passWeight, failedWeight, expensiveFactor]
  norm_num [show Fintype.card CostBucket = 4 by decide]
  ring_nf
  simp

private theorem pair (x y : ℝ) (hx : 0 < x) (h : y = x * 2) :
    Real.log x + Real.log y = 2 * Real.log x + Real.log 2 := by
  rw [h, Real.log_mul hx.ne' (by norm_num)]
  ring

theorem gap : risk (forecast B) - risk (forecast A) = 10/23 * Real.log 8 := by
  rw [values.1, values.2.1, pair (33/46) _ (by norm_num) (by norm_num), pair (99/46) _ (by norm_num) (by norm_num),
    pair (99/368) _ (by norm_num) (by norm_num), pair (132/23) _ (by norm_num) (by norm_num),
    show (132:ℝ)/23 = (33/46)*8 by norm_num, show (99:ℝ)/368 = (99/46)/8 by norm_num,
    Real.log_mul (by norm_num : (33:ℝ)/46 ≠ 0) (by norm_num), Real.log_div (by norm_num : (99:ℝ)/46 ≠ 0) (by norm_num)]
  ring

theorem ordered :
    risk (forecast A) < risk (forecast B) ∧ risk (forecast B) < risk (forecast none) := by
  refine ⟨sub_pos.mp (gap.symm ▸ mul_pos (by norm_num : (0:ℝ) < 10/23)
    (Real.log_pos (by norm_num : (1:ℝ) < 8))), ?_⟩
  rw [values.2.1, values.2.2, pair _ _ (by norm_num) (by norm_num), pair _ _ (by norm_num) (by norm_num),
    pair _ _ (by norm_num) (by norm_num), add_assoc (Real.log (33/736) + Real.log (33/368)), pair _ _ (by norm_num) (by norm_num),
    pair _ _ (by norm_num) (by norm_num), pair _ _ (by norm_num) (by norm_num)]
  have a := Real.log_lt_log (by norm_num : (0:ℝ) < (99/368)^6 * (132/23)^16 * (33/184))
    (by norm_num : ((99:ℝ)/368)^6 * (132/23)^16 * (33/184) < (33/736) * (33/92) * (693/184)^21)
  rw [Real.log_mul (by norm_num : (0:ℝ) < (99/368)^6 * (132/23)^16).ne' (by norm_num),
    Real.log_mul (by norm_num : (0:ℝ) < (99/368)^6).ne' (by norm_num),
    Real.log_mul (by norm_num : (0:ℝ) < (33/736)*(33/92)).ne' (by norm_num),
    Real.log_mul (by norm_num : (0:ℝ) < (33/736)).ne' (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow] at a
  norm_num at a
  linarith

end
end DarkTower.WarMachine.LifecycleHoleStartRisk
