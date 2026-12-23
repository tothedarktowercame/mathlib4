import DarkTower.AIF.RationalCheckLevels

/-!
# A carry between trial records that rounds the learned counts to a grid

`QTrialRecord.QCarries` (`RationalCheckLevels`) asks that the next trial's
"before" counts equal this trial's "after" counts exactly. Over a long chain
the exact rationals grow without bound in size. This module states a second
carry, beside the first and not replacing it: the next trial's "before"
counts are this trial's "after" counts rounded, entry by entry, to a grid of
step `g` (Joe, 2026-12-23: rounding at the seam is accepted).

* `roundGrid g x`: the multiple of `g` nearest to `x`; a positive `x` never
  goes below `g`, so a positive count stays positive, and `0` stays `0`.
* `abs_roundGrid_sub_le`: the result is within `g` of `x`.
* `abs_roundGrid_sub_le_half`: within `g / 2` where `x ≤ 0` or `g / 2 ≤ x`.
  For `0 < x < g / 2` the result is `g`, and the error is more than `g / 2`
  (`roundGrid_one_quarter` is such a case).
* `QTrialRecord.QCarriesRounded g`: the rounded carry, decidable. The A, C,
  D and E counts are rounded. The learning rates, the forgetting rates and
  the test bound are equal, as in `QCarries`.
* `QCarriesRounded.close`, `.pos`: every carried count is within `g` of the
  count it was rounded from, and positive counts stay positive.

## What is not claimed

* A rounded seam is not `TrialRecord.Carries`: the two records do not hold
  the same counts. No statement here bounds how the differences add up over
  many seams.
* The first-state belief of the next trial is not rounded separately. Each
  trial's own check ties its belief to its own "before" counts normalised, so
  rounding the counts is enough.
* The carry between stacked records (`QStackRecord.QCarries`) and the carry
  field of `QRecLevel` are unchanged and stay exact.
-/

namespace DarkTower.AIF

/-- The multiple of `g` nearest to `x`. A positive `x` is never sent below
`g`. -/
def roundGrid (g x : ℚ) : ℚ :=
  if 0 < x then max g ((round (x / g) : ℚ) * g) else (round (x / g) : ℚ) * g

theorem abs_nearest_sub_le {g : ℚ} (hg : 0 < g) (x : ℚ) :
    |(round (x / g) : ℚ) * g - x| ≤ g / 2 := by
  have hx : x / g * g = x := div_mul_cancel₀ x hg.ne'
  have h := abs_sub_round (x / g)
  have e : (round (x / g) : ℚ) * g - x = -((x / g - round (x / g)) * g) := by
    linear_combination hx
  rw [e, abs_neg, abs_mul, abs_of_pos hg]
  nlinarith [mul_le_mul_of_nonneg_right h hg.le]

theorem roundGrid_pos {g x : ℚ} (hg : 0 < g) (hx : 0 < x) : 0 < roundGrid g x := by
  rw [roundGrid, if_pos hx]
  exact lt_max_of_lt_left hg

theorem roundGrid_zero (g : ℚ) : roundGrid g 0 = 0 := by
  simp [roundGrid]

/-- The rounded value is within one grid step. -/
theorem abs_roundGrid_sub_le {g : ℚ} (hg : 0 < g) (x : ℚ) :
    |roundGrid g x - x| ≤ g := by
  have h := abs_le.mp (abs_nearest_sub_le hg x)
  unfold roundGrid
  split_ifs with hx
  · rcases le_total g ((round (x / g) : ℚ) * g) with hle | hle
    · rw [max_eq_right hle, abs_le]
      constructor <;> linarith [h.1, h.2]
    · rw [max_eq_left hle, abs_le]
      constructor <;> linarith [h.1, h.2]
  · rw [abs_le]
    constructor <;> linarith [h.1, h.2]

/-- Within half a grid step, away from the small positive values. -/
theorem abs_roundGrid_sub_le_half {g : ℚ} (hg : 0 < g) {x : ℚ}
    (hx : x ≤ 0 ∨ g / 2 ≤ x) : |roundGrid g x - x| ≤ g / 2 := by
  unfold roundGrid
  split_ifs with hpos
  · rcases hx with hx | hx
    · exact absurd hpos (not_lt.mpr hx)
    · have h1 : (1 : ℤ) ≤ round (x / g) := by
        rw [round_eq, Int.le_floor]
        have : 1 / 2 ≤ x / g := by
          rw [le_div_iff₀ hg]
          linarith
        push_cast
        linarith
      have h2 : g ≤ (round (x / g) : ℚ) * g := by
        have : (1 : ℚ) ≤ (round (x / g) : ℚ) := by exact_mod_cast h1
        nlinarith
      rw [max_eq_right h2]
      exact abs_nearest_sub_le hg x
  · exact abs_nearest_sub_le hg x

/-- A small positive count: `1/4` on a grid of step `1` goes to `1`, an error
of `3/4`, more than half a step. So the half-step bound cannot hold for every
entry once positive counts must stay positive. -/
theorem roundGrid_one_quarter : roundGrid 1 (1 / 4) = 1 := by
  have h : round ((1 : ℚ) / 4 / 1) = 0 := by
    rw [round_eq]
    norm_num
  rw [roundGrid, if_pos (by norm_num), h]
  norm_num

namespace QTrialRecord

variable {nP nS nO nU H : ℕ}

/-- **The carry between two trial records, rounding the learned counts to a
grid of step `g`.** Beside `QCarries`, which is unchanged. -/
def QCarriesRounded (g : ℚ) (L L' : QTrialRecord nP nS nO nU H) : Prop :=
  0 < g ∧
  (match L.wholeCounts, L'.wholeCounts with
    | some w, some w' =>
        (∀ s o, w'.aBefore s o = roundGrid g (w.aAfter s o)) ∧
        (∀ o, w'.cBefore o = roundGrid g (w.cAfter o))
    | _, _ => False) ∧
  ((∀ s, L'.dBefore s = roundGrid g (L.dAfter s)) ∧
    (∀ p, L'.eBefore p = roundGrid g (L.eAfter p))) ∧
  (L'.etaA = L.etaA ∧ L'.etaC = L.etaC ∧ L'.etaE = L.etaE) ∧
  (L'.omegaA = L.omegaA ∧ L'.omegaC = L.omegaC ∧ L'.omegaD = L.omegaD ∧
    L'.omegaE = L.omegaE) ∧
  L'.testBound = L.testBound

instance (g : ℚ) (L L' : QTrialRecord nP nS nO nU H) :
    Decidable (L.QCarriesRounded g L') := by
  unfold QCarriesRounded
  cases L.wholeCounts <;> cases L'.wholeCounts <;> simp only <;> infer_instance

/-- Every carried count is within one grid step of the count it was rounded
from. -/
theorem QCarriesRounded.close {g : ℚ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded g L') :
    (∀ w ∈ L.wholeCounts, ∀ w' ∈ L'.wholeCounts,
      (∀ s o, |w'.aBefore s o - w.aAfter s o| ≤ g) ∧
      (∀ o, |w'.cBefore o - w.cAfter o| ≤ g)) ∧
    (∀ s, |L'.dBefore s - L.dAfter s| ≤ g) ∧
    (∀ p, |L'.eBefore p - L.eAfter p| ≤ g) := by
  obtain ⟨hg, hw, ⟨hd, he⟩, -⟩ := h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · intro w hwL w' hwL'
    rw [Option.mem_def] at hwL hwL'
    rw [hwL, hwL'] at hw
    exact ⟨fun s o => by rw [hw.1 s o]; exact abs_roundGrid_sub_le hg _,
      fun o => by rw [hw.2 o]; exact abs_roundGrid_sub_le hg _⟩
  · rw [hd s]; exact abs_roundGrid_sub_le hg _
  · rw [he p]; exact abs_roundGrid_sub_le hg _

/-- Positive counts stay positive across a rounded seam. -/
theorem QCarriesRounded.pos {g : ℚ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded g L') :
    (∀ w ∈ L.wholeCounts, ∀ w' ∈ L'.wholeCounts,
      (∀ s o, 0 < w.aAfter s o → 0 < w'.aBefore s o) ∧
      (∀ o, 0 < w.cAfter o → 0 < w'.cBefore o)) ∧
    (∀ s, 0 < L.dAfter s → 0 < L'.dBefore s) ∧
    (∀ p, 0 < L.eAfter p → 0 < L'.eBefore p) := by
  obtain ⟨hg, hw, ⟨hd, he⟩, -⟩ := h
  refine ⟨?_, fun s hs => ?_, fun p hp => ?_⟩
  · intro w hwL w' hwL'
    rw [Option.mem_def] at hwL hwL'
    rw [hwL, hwL'] at hw
    exact ⟨fun s o hs => by rw [hw.1 s o]; exact roundGrid_pos hg hs,
      fun o ho => by rw [hw.2 o]; exact roundGrid_pos hg ho⟩
  · rw [hd s]; exact roundGrid_pos hg hs
  · rw [he p]; exact roundGrid_pos hg hp

/-- A habit count of zero stays zero across a rounded seam. -/
theorem QCarriesRounded.e_zero {g : ℚ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded g L') (p : Fin nP) (hp : L.eAfter p = 0) :
    L'.eBefore p = 0 := by
  obtain ⟨-, -, ⟨-, he⟩, -⟩ := h
  rw [he p, hp, roundGrid_zero]

end QTrialRecord

end DarkTower.AIF

#print axioms DarkTower.AIF.abs_roundGrid_sub_le
#print axioms DarkTower.AIF.abs_roundGrid_sub_le_half
#print axioms DarkTower.AIF.roundGrid_one_quarter
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.close
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.pos
