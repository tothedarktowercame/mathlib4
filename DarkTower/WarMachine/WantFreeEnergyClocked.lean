import DarkTower.WarMachine.WantFreeEnergyIndexed

/-!
# A step-indexed likelihood as one fixed likelihood on a clocked state

The clock is `Fin (T+1)`: zero is the unscored initial instant, and clock
`t+1` carries the likelihood `a t`.  This makes the changing observation
family a single fixed likelihood on an enlarged hidden state, as required by
the fixed-A presentation in `refs/dacosta2020.txt:316-318,419-423` and
`refs/parr2019gfe.txt:114-116`.

The construction assumes `0 < T`.  At horizon zero the indexed family is
empty, so it cannot by itself supply any probability law on outcomes.  At
clock zero the fixed likelihood uses `a 0`; the prediction theorem below
shows that every scored law is concentrated at clock `t+1`, so this row is
never read by either scorer.
-/

namespace DarkTower.WarMachine.WantFreeEnergyClocked

open scoped BigOperators
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.WantFreeEnergyIndexed

noncomputable section

variable {X O : Type} [Fintype X] [Fintype O]

def clockAt (T n : ℕ) (h : n ≤ T) : Fin (T + 1) :=
  ⟨n, Nat.lt_succ_iff.mpr h⟩

def clockSucc (T : ℕ) (c : Fin (T + 1)) : Fin (T + 1) :=
  if h : c.val < T then ⟨c.val + 1, Nat.succ_lt_succ h⟩ else ⟨T, Nat.lt_succ_self T⟩

theorem clockSucc_clockAt (T n : ℕ) (h : n < T) :
    clockSucc T (clockAt T n (Nat.le_of_lt h)) = clockAt T (n + 1) h := by
  apply Fin.ext
  simp [clockSucc, clockAt, h]

/-- Put `q` at clock zero. -/
def clockedInitial (T : ℕ) (q : ProbabilityKernel Unit X) :
    ProbabilityKernel Unit (X × Fin (T + 1)) :=
  finiteKernel
    (fun _ z => q.mass () z.1 * if z.2 = clockAt T 0 (Nat.zero_le T) then 1 else 0)
    (by
      intro _ z
      exact mul_nonneg (q.nonnegative () z.1) (by split <;> positivity))
    (by
      intro _
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp [kernel_sum])

/-- Advance the state by `b` and advance the clock, saturating at `T`. -/
def clockedTransition (T : ℕ) (b : ProbabilityKernel X X) :
    ProbabilityKernel (X × Fin (T + 1)) (X × Fin (T + 1)) :=
  finiteKernel
    (fun z z' => b.mass z.1 z'.1 * if z'.2 = clockSucc T z.2 then 1 else 0)
    (by
      intro z z'
      exact mul_nonneg (b.nonnegative z.1 z'.1) (by split <;> positivity))
    (by
      intro z
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp [kernel_sum])

def clockReadIndex (T : ℕ) (hT : 0 < T) (c : Fin (T + 1)) : Fin T :=
  if h : c.val = 0 then ⟨0, hT⟩ else
    ⟨c.val - 1, by omega⟩

theorem clockReadIndex_scored (T : ℕ) (hT : 0 < T) (t : Fin T) :
    clockReadIndex T hT (clockAt T (t.val + 1) (Nat.succ_le_iff.mpr t.isLt)) = t := by
  apply Fin.ext
  simp [clockReadIndex, clockAt]

/-- One fixed likelihood on the enlarged state.  Its clock-zero row is `a 0`. -/
def clockedLikelihood (T : ℕ) (hT : 0 < T)
    (a : Fin T → ProbabilityKernel X O) :
    ProbabilityKernel (X × Fin (T + 1)) O :=
  finiteKernel (fun z o => (a (clockReadIndex T hT z.2)).mass z.1 o)
    (by intro z o; exact (a _).nonnegative _ _)
    (by intro z; exact kernel_sum (a _) _)

theorem clockedLikelihood_scored (T : ℕ) (hT : 0 < T)
    (a : Fin T → ProbabilityKernel X O) (t : Fin T) (x : X) (o : O) :
    (clockedLikelihood T hT a).mass
        (x, clockAt T (t.val + 1) (Nat.succ_le_iff.mpr t.isLt)) o =
      (a t).mass x o := by
  simp [clockedLikelihood, finiteKernel, clockReadIndex_scored]

/-- At every depth through the horizon, the clocked prediction is the base
prediction concentrated at that depth's unique clock value. -/
theorem clocked_prediction_mass (T n : ℕ) (hn : n ≤ T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (x : X) (c : Fin (T + 1)) :
    (prediction (clockedInitial T q) (clockedTransition T b) n).mass () (x, c) =
      (prediction q b n).mass () x * if c = clockAt T n hn then 1 else 0 := by
  revert x c
  induction n with
  | zero =>
      intro x c
      simp [prediction, clockedInitial, finiteKernel, clockAt]
  | succ n ih =>
      intro x c
      have hnt : n < T := Nat.lt_of_succ_le hn
      simp only [prediction, push, finiteKernel]
      rw [Fintype.sum_prod_type]
      simp_rw [ih (Nat.le_of_lt hnt)]
      calc
        _ = ∑ x' : X, (prediction q b n).mass () x' * b.mass x' x *
              (if c = clockAt T (n + 1) hn then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x' _
          rw [Finset.sum_eq_single (clockAt T n (Nat.le_of_lt hnt))]
          · simp [clockedTransition, finiteKernel, clockSucc_clockAt T n hnt]
          · intro c' _ hne; simp [hne]
          · simp
        _ = (∑ x' : X, (prediction q b n).mass () x' * b.mass x' x) *
              (if c = clockAt T (n + 1) hn then 1 else 0) := by
          rw [Finset.sum_mul]

/-- The clock-zero likelihood row is never used at a scored step. -/
theorem scored_clock_ne_zero (T : ℕ) (t : Fin T) :
    clockAt T (t.val + 1) (Nat.succ_le_iff.mpr t.isLt) ≠ clockAt T 0 (Nat.zero_le T) := by
  intro h
  have := congrArg Fin.val h
  simp [clockAt] at this

/-- Pushing the clocked prediction through its one fixed likelihood gives
the same outcome mass as the indexed likelihood at that step. -/
theorem clocked_push_mass (T : ℕ) (hT : 0 < T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : Fin T → ProbabilityKernel X O) (t : Fin T) (o : O) :
    (push (prediction (clockedInitial T q) (clockedTransition T b) (t.val + 1))
        (clockedLikelihood T hT a)).mass () o =
      (push (prediction q b (t.val + 1)) (a t)).mass () o := by
  simp only [push, finiteKernel]
  rw [Fintype.sum_prod_type]
  simp_rw [clocked_prediction_mass T (t.val + 1)
    (Nat.succ_le_iff.mpr t.isLt) q b]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (clockAt T (t.val + 1) (Nat.succ_le_iff.mpr t.isLt))]
  · simp only [if_pos, mul_one]
    rw [clockedLikelihood_scored]
  · intro c _ hne; simp [hne]
  · simp

/-- Expected row entropy is unchanged by adjoining the deterministic clock. -/
theorem clocked_ambiguity (T : ℕ) (hT : 0 < T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : Fin T → ProbabilityKernel X O) (t : Fin T) :
    CascadeEFE.ambiguity
        (prediction (clockedInitial T q) (clockedTransition T b) (t.val + 1))
        (clockedLikelihood T hT a) =
      CascadeEFE.ambiguity (prediction q b (t.val + 1)) (a t) := by
  unfold CascadeEFE.ambiguity
  rw [Fintype.sum_prod_type]
  simp_rw [clocked_prediction_mass T (t.val + 1)
    (Nat.succ_le_iff.mpr t.isLt) q b]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (clockAt T (t.val + 1) (Nat.succ_le_iff.mpr t.isLt))]
  · simp only [if_pos, mul_one]
    congr 1
  · intro c _ hne; simp [hne]
  · simp

theorem clocked_chance (T : ℕ) (hT : 0 < T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : Fin T → ProbabilityKernel X O) (w : Fin T → WantEffect O) (t : Fin T) :
    chance
        (push (prediction (clockedInitial T q) (clockedTransition T b) (t.val + 1))
          (clockedLikelihood T hT a)) (w t) =
      chance (push (prediction q b (t.val + 1)) (a t)) (w t) := by
  unfold chance
  apply Finset.sum_congr rfl
  intro o _
  rw [clocked_push_mass]

theorem clocked_wantTerm (T : ℕ) (hT : 0 < T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : Fin T → ProbabilityKernel X O) (w : Fin T → WantEffect O) (t : Fin T) :
    wantTerm
        (push (prediction (clockedInitial T q) (clockedTransition T b) (t.val + 1))
          (clockedLikelihood T hT a)) (w t) =
      wantTerm (push (prediction q b (t.val + 1)) (a t)) (w t) := by
  unfold wantTerm
  rw [clocked_chance]

/-- The literature's fixed-likelihood horizon score on the clocked state is
exactly the step-indexed score on the original state. -/
theorem totalG_clocked_eq_indexed (T : ℕ) (hT : 0 < T)
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : Fin T → ProbabilityKernel X O) (w : Fin T → WantEffect O) :
    totalG' (clockedInitial T q) (clockedTransition T b)
        (clockedLikelihood T hT a) T w =
      totalGIndexed' q b T a w := by
  unfold totalG' totalGIndexed' stepG'
  apply Finset.sum_congr rfl
  intro t _
  rw [clocked_wantTerm, clocked_ambiguity]

end
end DarkTower.WarMachine.WantFreeEnergyClocked
