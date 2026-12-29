import DarkTower.WarMachine.LifecycleHoleStartCounts

namespace DarkTower.WarMachine.LifecycleHoleStartRisk
open DarkTower.AIF
open LifecycleTurn (CostBucket HoleId)
open LifecycleHoleAttemptModel (AttemptModel Claim provisionalPreference)
open LifecycleHoleAttemptCost (attemptWith returningWith uniform CostMass)
open LifecycleHoleStartCounts (floored floorPositive floorForecast)
open LifecycleHoleChoice (O U high low pref risk)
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
    risk (forecast A) = 4/23 * (Real.log (15/23) + 3 * Real.log (60/23)) +
      6/23 * Real.log (45/46) + 1/23 * Real.log (15/92) ∧
    risk (forecast B) = 3/46 * (Real.log (45/184) + 3 * Real.log (45/46)) +
      16/23 * Real.log (60/23) + 1/23 * Real.log (15/92) ∧
    risk (forecast none) = 1/92 * (Real.log (15/368) + 7 * Real.log (15/92)) +
      21/23 * Real.log (315/92) := by
  simp [LifecycleHoleChoice.risk, sumCells, costs, fun k => (cells k).1.1,
    fun k => (cells k).1.2.1, fun k => (cells k).1.2.2, fun k => (cells k).2.1.1,
    fun k => (cells k).2.1.2.1, fun k => (cells k).2.1.2.2, fun k => (cells k).2.2.1,
    fun k => (cells k).2.2.2.1, fun k => (cells k).2.2.2.2, pref, provisionalPreference]
  norm_num [show Fintype.card CostBucket = 4 by decide]
  ring_nf
  simp

theorem gap : risk (forecast B) - risk (forecast A) = 5/46 * Real.log 4 := by
  rw [values.1, values.2.1, show (15:ℝ)/23 = (60/23)/4 by norm_num,
    show (45:ℝ)/184 = (45/46)/4 by norm_num,
    Real.log_div (by norm_num : (60:ℝ)/23 ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (45:ℝ)/46 ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
  ring

theorem ordered :
    risk (forecast A) < risk (forecast B) ∧ risk (forecast B) < risk (forecast none) := by
  have a := Real.log_pos (by norm_num : (1:ℝ) < 4)
  refine ⟨sub_pos.mp (gap.symm ▸ mul_pos (by norm_num : (0:ℝ) < 5/46) a), ?_⟩
  rw [values.2.1, values.2.2]
  rw [show (45:ℝ)/184 = (45/46)/4 by norm_num, show (15:ℝ)/368 = (15/92)/4 by norm_num,
    Real.log_div (by norm_num : (45:ℝ)/46 ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
    Real.log_div (by norm_num : (15:ℝ)/92 ≠ 0) (by norm_num : (4:ℝ) ≠ 0)]
  have b := Real.log_lt_log (by norm_num : (0:ℝ) < 60/23) (by norm_num : (60:ℝ)/23 < 315/92)
  have c := Real.log_lt_log (by norm_num : (0:ℝ) < 15/92) (by norm_num : (15:ℝ)/92 < 315/92)
  have d := Real.log_neg (by norm_num : (0:ℝ) < 45/46) (by norm_num : (45:ℝ)/46 < 1)
  have e := Real.log_pos (by norm_num : (1:ℝ) < (15/92) * (315/92)^2)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at e
  norm_num at e
  have g := Real.log_pos (by norm_num : (1:ℝ) < 315/92)
  linarith only [a, b, c, d, e, g]

end
end DarkTower.WarMachine.LifecycleHoleStartRisk
