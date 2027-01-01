import DarkTower.WarMachine.LifecycleClick

namespace DarkTower.WarMachine.LifecycleCostLearning
open DarkTower.AIF
open LifecycleTurn (CostBucket ObservationValue)
open LifecycleHoleAttemptCost (CostMass lowPoint costSum)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurnModel (SliceAction SliceObservation)
open LifecycleTurnEFE
noncomputable section

def column : LifecycleClick.Action → Option Kind
  | .fitRow _ => some .fitRow
  | .typeHole .. => some .typeHole
  | .writePattern _ => some .writePattern
  | .askSplit _ => some .askSplit
  | .splitBy .. => some .splitBy
  | .attemptFill _ => some .attemptFill
  | .stop => some .stop
  | .done => none

/-- A bare missing level supplies no job ids. A frame with job ids
passes its mark directly to WholeClick.measure. -/
def receiptFor (a : LifecycleClick.Action) (id : String) (level : Option CostBucket) :=
  (column a).map fun kind => Receipt.mk id kind (level.elim (.unknown []) .whole)

/-- LifecycleClick.channel selects the reading, not the column. On the
return channel a split still uses its own cost. Done enacts no move. -/
def scoreFor (c : Counts) (a : LifecycleClick.Action) (b : ℚ)
    (C : LifecycleTurnModel.DeclaredPreference := provisional.preference) :=
  (column a).map fun k => score c k b (LifecycleClick.channel a) C

/-- LifecycleClick.retryScore and the same stop column. -/
theorem retryLoses (c : Counts) (h : forecast c .stop = forecast seed .stop)
    (bound : extra (forecast seed .stop) ≤ extra (forecast c .attemptFill)) :
    ¬ wins c (1/10) := by
  unfold wins score
  simp only [ite_self]
  change ¬ (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ <
    (direct _ _ _).expectedFreeEnergy _ returnPolicy _
  rw [attemptShift _ _ (positive _ _ _), returnShift _ _ (positive _ _ _),
    show fixedDirect (1/10) = LifecycleClick.direct (1/10) from rfl, LifecycleClick.retryScore, ← EReal.coe_add, EReal.coe_lt_coe_iff, h]
  linarith [LifecycleClick.retryOrder]

theorem retryMargin : LifecycleFirstStep.stopG + Real.log 2 / 42 < LifecycleClick.retryG := by
  unfold LifecycleClick.retryG LifecycleFirstStep.stopG
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25/41)
  have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [show (25:ℝ)/41 = (41/25)⁻¹ by norm_num, Real.log_inv] at b
  rw [show (5:ℝ)/4 = 10 / 2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at d
  rw [show (297:ℝ)/400 = (33/2)*(9/10)*(1/10)/2 by norm_num,
    show (1353:ℝ)/50 = (33/2)*(41/25) by norm_num,
    Real.log_div (by norm_num : (33:ℝ)/2*(9/10)*(1/10) ≠ 0) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_div one_ne_zero (by norm_num), Real.log_one]
  norm_num at d
  linarith [Real.log_two_lt_d9]

namespace Example

/-- Distinct, measured attempts on one row. The same receipt added again
changes neither the table nor the forecast. -/
def high (id : String) : Receipt := ⟨id, .attemptFill, .whole .high⟩
def after (ids : List String) := carry initial (ids.map high)

theorem mixed :
    let t := carry initial [high "one", ⟨"two",.attemptFill,.incomplete .low ["judge"]⟩]
    t.counts.conc .high .attemptFill = seed.conc .high .attemptFill + 1 ∧
    t.counts.conc .low .attemptFill = seed.conc .low .attemptFill ∧ t.partialCount = 1 ∧ t.unknown = 0 := by
  dsimp only
  rw [countsAfter,countsAfter,partialAfter,unknownAfter]
  simp [initial,fresh,high,Receipt.level]

theorem scores (t : Table) :
    score t.counts .attemptFill (1/2) .attempt =
        ↑(LifecycleFirstStep.typeG + extra (forecast t.counts .attemptFill)) ∧
    score t.counts .attemptFill (1/10) .attempt =
        ↑(LifecycleClick.retryG + extra (forecast t.counts .attemptFill)) ∧
    score t.counts .stop provisional.adequacy .returnToOperator =
        ↑(LifecycleFirstStep.stopG + extra (forecast t.counts .stop)) := by
  have h := LifecycleFirstStep.scores LifecycleStart.Example.single
  rw [LifecycleFirstStep.projection] at h
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy LifecycleFirstStep.obs
    attemptPolicy 0 = _ ∧ _ at h
  unfold score
  simp only [ite_self]
  change (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ = _ ∧
    (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ = _ ∧
    (direct _ _ _).expectedFreeEnergy _ returnPolicy _ = _
  rw [attemptShift _ _ (positive _ _ _), attemptShift _ _ (positive _ _ _),
    returnShift _ _ (positive _ _ _), fixedHalf, h.1, show fixedDirect (1/10) = LifecycleClick.direct (1/10) from rfl, LifecycleClick.retryScore,
    EReal.coe_add, EReal.coe_add]
  exact ⟨rfl, rfl, rfl⟩

theorem retryBelow (t : Table) (h : forecast t.counts .stop = forecast seed .stop) :
    score t.counts .stop provisional.adequacy .returnToOperator <
      score t.counts .attemptFill (1/10) .attempt := by
  rw [(scores t).2.1,(scores t).2.2,EReal.coe_lt_coe_iff,h,startExtra]
  exact retryMargin.trans_le (le_add_of_nonneg_right (extraBound _).1)

theorem highMass (ids : List String) (n : ℕ)
    (h : ∀ k : CostBucket, (fresh initial.seen (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    (forecast (after ids).counts .attemptFill).mass .high =
      (5/42 + n) / (10 + n) := by
  change (carry initial (ids.map high)).counts.conc .high .attemptFill /
    (∑ k, (carry initial (ids.map high)).counts.conc k .attemptFill) = _
  simp only [countsAfter, h, Finset.sum_add_distrib]
  simp only [initial, seedTotal]
  simp [settings, seed, provisional, lowPoint, show Fintype.card CostBucket = 4 by decide]
  all_goals norm_num

theorem one : (forecast (after ["1"]).counts .attemptFill).mass .high = 47/462 := by
  rw [highMass _ 1 (by intro k; cases k <;> decide)]
  norm_num

def ten := ["1","2","3","4","5","6","7","8","9","10"]

theorem many : (forecast (after ten).counts .attemptFill).mass .high = 85/168 := by
  rw [highMass _ 10 (by intro k; cases k <;> decide +kernel)]
  norm_num

theorem charged (ids : List String) (n : ℕ)
    (h : ∀ k : CostBucket, (fresh initial.seen (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    extra (forecast (after ids).counts .attemptFill) =
      (((5/21 : ℝ) + n) / (10+n)) * Real.log 2 ∧
    extra (forecast (after ids).counts .stop) = Real.log 2 / 42 := by
  have stop : forecast (after ids).counts .stop = forecast seed .stop := by
    have e (k : CostBucket) : (after ids).counts.conc k .stop = seed.conc k .stop := by
      unfold after
      rw [countsAfter]
      have z (xs : List String) (seen : Finset String) :
          (fresh seen (xs.map high)).countP (fun r => r.kind == .stop && r.level == some k) = 0 := by
        induction xs generalizing seen with
        | nil => rfl
        | cons a xs ih => by_cases m : a ∈ seen <;> simp [fresh,high,m,ih]
      rw [z]
      simp [initial]
    unfold forecast
    simp only [e]
  rw [stop,startExtra]
  refine ⟨?_,rfl⟩
  have other : (forecast (after ids).counts .attemptFill).mass .overBudget =
      (5/42) / (10 + n) := by
    change (carry initial (ids.map high)).counts.conc .overBudget .attemptFill /
      (∑ k, (carry initial (ids.map high)).counts.conc k .attemptFill) = _
    simp only [countsAfter, h, Finset.sum_add_distrib]
    simp only [initial,seedTotal]
    simp [settings,seed,provisional,lowPoint,show Fintype.card CostBucket = 4 by decide]
    all_goals norm_num
  rw [extra,highMass _ _ h,other]
  push_cast
  ring

end Example

end
end DarkTower.WarMachine.LifecycleCostLearning
