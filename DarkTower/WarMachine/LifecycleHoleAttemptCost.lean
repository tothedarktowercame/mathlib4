import DarkTower.WarMachine.LifecycleHoleChoice

namespace DarkTower.WarMachine.LifecycleHoleAttemptCost
open LifecycleTurn (CostBucket ObservationValue HoleId)
open LifecycleTurnModel (SliceObservation)
open LifecycleHoleAttemptModel LifecycleHoleChoice
noncomputable section

structure CostMass where
  mass : CostBucket → ℚ
  nonneg : ∀ k, 0 ≤ mass k
  sum_one : ∑ k, mass k = 1

theorem costSum (c : CostMass) : ∑ k, (c.mass k : ℝ) = 1 := by
  exact_mod_cast c.sum_one

private theorem cells (f : SliceObservation → ℝ) :
    ∑ o, f o = (∑ k, f (some .passingWitness, k)) +
      (∑ k, f (some .recordedMismatch, k)) + ∑ k, f (none, k) := by
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Option ObservationValue)) =
    {some .passingWitness, some .recordedMismatch, none} by decide]
  simp [Finset.sum_insert, add_assoc]

/-- A common cost distribution cannot reproduce the old attempt for an
interior claim: it fixes low on passage and high on mismatch. The passing
marginal agrees for every claim. -/
def attemptWith (h : HoleId) (q : Claim) (c : CostMass) : AttemptModel where
  hole := some h
  predicted :=
    { p := fun o => match o.1 with
        | some .passingWitness => (q.val : ℝ) * c.mass o.2
        | some .recordedMismatch => (1 - (q.val : ℝ)) * c.mass o.2
        | none => 0
      nonneg := by
        rintro ⟨v, k⟩
        have hc : 0 ≤ (c.mass k : ℝ) := by exact_mod_cast c.nonneg k
        cases v with
        | none => exact le_rfl
        | some v =>
          cases v
          · exact mul_nonneg (by exact_mod_cast q.property.1) hc
          · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast q.property.2)) hc
      sum_one := by rw [cells]; simp [← Finset.mul_sum, costSum] }

def returningWith (c : CostMass) : AttemptModel where
  hole := none
  predicted :=
    { p := fun o => if o.1 = none then (c.mass o.2 : ℝ) else 0
      nonneg := fun o => ite_nonneg (by exact_mod_cast c.nonneg o.2) le_rfl
      sum_one := by rw [cells]; simp [costSum] }

theorem passing (h : HoleId) (q : Claim) (c : CostMass) :
    (∑ k, (attemptWith h q c).predicted.p (some .passingWitness, k)) = q.val ∧
    (∑ k, (attempt h q).predicted.p (some .passingWitness, k)) = q.val := by
  simp [attemptWith, attempt, ← Finset.mul_sum, costSum]

theorem cannotExpress (h : HoleId) (q : Claim) (c : CostMass)
    (lo : 0 < q.val) (hi : q.val < 1) : attemptWith h q c ≠ attempt h q := by
  intro eq
  have a := congrArg (fun m : AttemptModel => m.predicted.p (some .passingWitness, .low)) eq
  have b := congrArg (fun m : AttemptModel => m.predicted.p (some .recordedMismatch, .low)) eq
  simp [attemptWith, attempt] at a b
  have hq : 0 < (q.val : ℝ) := by exact_mod_cast lo
  have hq' : 0 < 1 - (q.val : ℝ) := sub_pos.mpr (by exact_mod_cast hi)
  have hc : c.mass .low = 0 := b.resolve_left hq'.ne'
  simp [hc] at a
  exact hq.ne' a.symm

def lowPoint : CostMass :=
  ⟨fun k => if k = .low then 1 else 0, fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩

theorem returnLow : returningWith lowPoint = returning := by
  unfold returningWith returning
  congr 1
  congr 1
  funext o
  rcases o with ⟨v, k⟩
  simp [lowPoint, ite_and]
  split_ifs <;> norm_num

theorem attemptSupport (h : HoleId) (q : Claim) (c : CostMass)
    (lo : 0 < q.val) (hi : q.val < 1) (pos : ∀ k, 0 < c.mass k)
    (v : ObservationValue) (k : CostBucket) : 0 < (attemptWith h q c).predicted.p (some v, k) := by
  have hc : 0 < (c.mass k : ℝ) := by exact_mod_cast pos k
  cases v
  · exact mul_pos (by exact_mod_cast lo) hc
  · exact mul_pos (sub_pos.mpr (by exact_mod_cast hi)) hc

theorem returnSupport (c : CostMass) (pos : ∀ k, 0 < c.mass k) (k : CostBucket) :
    0 < (returningWith c).predicted.p (none, k) := by
  simp [returningWith, pos]

def uniform : CostMass :=
  ⟨fun _ => 1/4, fun _ => by norm_num, by simp [show Fintype.card CostBucket = 4 by decide]⟩

private theorem costs (f : CostBucket → ℝ) :
    ∑ k, f k = f .low + f .medium + f .high + f .overBudget := by
  rw [show (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} by decide]
  simp [Finset.sum_insert, add_assoc]

theorem values :
    risk (attemptWith "A4" high uniform) =
      3/8 * (Real.log (99/128) + Real.log (99/64)) + 1/8 * (Real.log (33/16) + Real.log (33/8)) ∧
    risk (attemptWith "A9" low uniform) =
      1/8 * (Real.log (33/128) + Real.log (33/64)) + 3/8 * (Real.log (99/16) + Real.log (99/8)) ∧
    risk (returningWith uniform) = 1/2 * (Real.log (33/8) + Real.log (33/4)) := by
  simp [risk, cells, costs, attemptWith, returningWith, uniform, high, low, pref_eq,
    provisionalPreference, passWeight, failedWeight, expensiveFactor]
  norm_num [show Fintype.card CostBucket = 4 by decide]
  ring_nf
  simp

theorem ordered :
    risk (attemptWith "A4" high uniform) < risk (attemptWith "A9" low uniform) ∧
    risk (attemptWith "A9" low uniform) < risk (returningWith uniform) := by
  rw [values.1, values.2.1, values.2.2]
  have pair (x y : ℝ) (hx : 0 < x) (h : y = x * 2) :
      Real.log x + Real.log y = 2 * Real.log x + Real.log 2 := by
    rw [h, Real.log_mul hx.ne' (by norm_num)]
    ring
  rw [pair _ _ (by norm_num) (by norm_num), pair _ _ (by norm_num) (by norm_num),
    pair _ _ (by norm_num) (by norm_num), pair _ _ (by norm_num) (by norm_num),
    pair _ _ (by norm_num) (by norm_num),
    show (99:ℝ)/128 = (99/16)/8 by norm_num, show (33:ℝ)/128 = (33/16)/8 by norm_num,
    Real.log_div (by norm_num : (99:ℝ)/16 ≠ 0) (by norm_num),
    Real.log_div (by norm_num : (33:ℝ)/16 ≠ 0) (by norm_num)]
  constructor
  · linarith [Real.log_pos (by norm_num : (1:ℝ) < 8)]
  · rw [show (33:ℝ)/16 = (33/8)/2 by norm_num, show (99:ℝ)/16 = (33/8)*(3/2) by norm_num,
      Real.log_div (by norm_num : (33:ℝ)/8 ≠ 0) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2), Real.log_lt_log (by norm_num : (0:ℝ) < 3/2) (by norm_num : (3:ℝ)/2 < 2)]

theorem uniformPositive (k : CostBucket) : 0 < uniform.mass k := by norm_num [uniform]

theorem mediumPassing (h : HoleId) : 0 < (attemptWith h high uniform).predicted.p
    (some .passingWitness, .medium) :=
  attemptSupport h high uniform (by norm_num [high]) (by norm_num [high]) uniformPositive _ _

end
end DarkTower.WarMachine.LifecycleHoleAttemptCost
