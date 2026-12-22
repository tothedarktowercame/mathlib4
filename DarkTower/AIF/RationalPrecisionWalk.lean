import DarkTower.AIF.RationalPrecisionCell
import DarkTower.AIF.RationalPrecisionContinuity
import DarkTower.AIF.PrecisionFirstRoot

/-! # Decidable first-root precision walks -/

namespace DarkTower.AIF

open DarkTower.WarMachine

structure PrecisionWalk where
  up : Bool
  cells : List PrecisionCell
  far : PrecisionCell

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

def chainUp : ℚ → List PrecisionCell → Prop
  | _, [] => True
  | x, c :: cs => c.a = x ∧ chainUp c.b cs

def chainDown : ℚ → List PrecisionCell → Prop
  | _, [] => True
  | x, c :: cs => c.b = x ∧ chainDown c.a cs

instance (x : ℚ) (cs : List PrecisionCell) : Decidable (chainUp x cs) := by
  induction cs generalizing x with
  | nil => change Decidable True; exact inferInstance
  | cons c cs ih => simp only [chainUp]; infer_instance

instance (x : ℚ) (cs : List PrecisionCell) : Decidable (chainDown x cs) := by
  induction cs generalizing x with
  | nil => change Decidable True; exact inferInstance
  | cons c cs ih => simp only [chainDown]; infer_instance

def walkEndFrom : Bool → ℚ → List PrecisionCell → ℚ
  | _, x, [] => x
  | true, _, c :: cs => walkEndFrom true c.b cs
  | false, _, c :: cs => walkEndFrom false c.a cs

def walkEnd (w : PrecisionWalk) : ℚ := walkEndFrom w.up r.beta0 w.cells

def bracketLo (w : PrecisionWalk) : ℚ :=
  if w.up then r.walkEnd w else w.far.b

def bracketHi (w : PrecisionWalk) : ℚ :=
  if w.up then w.far.a else r.walkEnd w

def walkOk (w : PrecisionWalk) : Prop :=
  w.cells ≠ [] ∧
  (∀ c ∈ w.cells, r.cellClear c w.up) ∧
  r.cellClear w.far (!w.up) ∧
  (if w.up then chainUp r.beta0 w.cells else chainDown r.beta0 w.cells) ∧
  r.bracketLo w ≤ r.bracketHi w ∧
  r.bracketLo w ≤ r.beta ∧ r.beta ≤ r.bracketHi w

instance (w : PrecisionWalk) : Decidable (r.walkOk w) := by
  unfold walkOk
  infer_instance

theorem walkOk_beta0_pos {w : PrecisionWalk} (hw : r.walkOk w) : 0 < r.beta0 := by
  rcases hw with ⟨hne, hclear, hfar, hchain, hbracket, hrecord⟩
  cases hcs : w.cells with
  | nil => exact absurd hcs hne
  | cons c cs =>
    have hc := (hclear c (by simp [hcs])).1
    cases hup : w.up
    · simp [hup, hcs, chainDown] at hchain
      rw [← hchain.1]
      exact lt_of_lt_of_le hc.1 hc.2.1
    · simp [hup, hcs, chainUp] at hchain
      rw [← hchain.1]
      exact hc.1

end QStepRecord

end DarkTower.AIF
