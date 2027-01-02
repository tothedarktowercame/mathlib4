import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The shared provisional precision of the chances read by a click. -/
namespace DarkTower.WarMachine.ChanceReading

def denominator : ℕ := 1000

def down {α : Type*} [Ring α] [LinearOrder α] [FloorRing α] (p : α) : ℚ :=
  (⌊p * (denominator : α)⌋ : ℚ) / denominator

theorem monotone {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] :
    Monotone (down : α → ℚ) := by
  intro p q h
  apply div_le_div_of_nonneg_right _ (by norm_num [denominator])
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

theorem error (p : ℚ) : down p ≤ p ∧ p - down p < 1 / denominator := by
  have lower := Int.floor_le (p * (denominator : ℚ))
  have upper := Int.lt_floor_add_one (p * (denominator : ℚ))
  have d : 0 < (denominator : ℚ) := by norm_num [denominator]
  unfold down
  constructor
  · exact (div_le_iff₀ d).mpr lower
  · apply (lt_div_iff₀ d).2
    rw [sub_mul,div_mul_cancel₀ _ d.ne']
    linarith only [upper]

theorem zero : down (0 : ℚ) = 0 := by decide +kernel
theorem one : down (1 : ℚ) = 1 := by decide +kernel
theorem half : down (1/2 : ℚ) = 1/2 := by decide +kernel
theorem fifth : down (1/5 : ℚ) = 1/5 := by decide +kernel
theorem quarter : down (1/4 : ℚ) = 1/4 := by decide +kernel

end DarkTower.WarMachine.ChanceReading
