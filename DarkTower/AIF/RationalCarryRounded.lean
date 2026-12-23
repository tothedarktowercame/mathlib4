import DarkTower.AIF.RationalCheckLevels
import DarkTower.AIF.RationalExpTaylor

/-!
# A carry between trial records that rounds the learned counts up to a grid

`QTrialRecord.QCarries` (`RationalCheckLevels`) asks that the next trial's
"before" counts equal this trial's "after" counts exactly. Over a long chain
the exact rationals grow without bound in size. This module states a second
carry, beside the first and not replacing it: the next trial's "before"
counts are this trial's "after" counts rounded up, entry by entry, to a
multiple of `2⁻ᵖ` (Joe, 2026-12-23: rounding at the seam is accepted).

Rounding is `roundUp p` of `RationalExpTaylor`. Rounding up keeps a positive
count positive and keeps `0` at `0`, so no clamp and no condition on small
counts is needed.

* `roundUp_sub_lt`: `roundUp p q - q < 2⁻ᵖ`; with `le_roundUp` the error is
  one-sided, `0 ≤ roundUp p q - q < 2⁻ᵖ`.
* `QTrialRecord.QCarriesRounded p`: the rounded carry, decidable. The A, C,
  D and E counts are rounded. The learning rates, the forgetting rates and
  the test bound are equal, as in `QCarries`.
* `QCarriesRounded.close`, `.pos`, `.e_zero`: every carried count is at or
  above the count it was rounded from and less than `2⁻ᵖ` above it; positive
  counts stay positive; a habit count of zero stays zero.

## What is not claimed

* A rounded seam is not `TrialRecord.Carries`: the two records do not hold
  the same counts. No statement here bounds how the differences add up over
  many seams. Every difference has the same sign, so counts drift upward.
* The first-state belief of the next trial is not rounded separately. Each
  trial's own check ties its belief to its own "before" counts normalised, so
  rounding the counts is enough.
* The carry between stacked records (`QStackRecord.QCarries`) and the carry
  field of `QRecLevel` are unchanged and stay exact.
-/

namespace DarkTower.AIF

theorem roundUp_sub_lt (p : ℕ) (q : ℚ) : roundUp p q - q < 1 / (2 : ℚ) ^ p := by
  have h2 : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  have h := Int.ceil_lt_add_one (q * (2 : ℚ) ^ p)
  unfold roundUp
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h2]
  have e : (1 / (2 : ℚ) ^ p + q) * (2 : ℚ) ^ p = q * (2 : ℚ) ^ p + 1 := by
    field_simp
    ring
  rw [e]
  exact h

theorem roundUp_zero (p : ℕ) : roundUp p 0 = 0 := by
  simp [roundUp]

theorem roundUp_pos (p : ℕ) {q : ℚ} (hq : 0 < q) : 0 < roundUp p q :=
  hq.trans_le (le_roundUp p q)

namespace QTrialRecord

variable {nP nS nO nU H : ℕ}

/-- **The carry between two trial records, rounding the learned counts to a
multiple of `2⁻ᵖ`.** Beside `QCarries`, which is unchanged. -/
def QCarriesRounded (p : ℕ) (L L' : QTrialRecord nP nS nO nU H) : Prop :=
  (match L.wholeCounts, L'.wholeCounts with
    | some w, some w' =>
        (∀ s o, w'.aBefore s o = roundUp p (w.aAfter s o)) ∧
        (∀ o, w'.cBefore o = roundUp p (w.cAfter o))
    | _, _ => False) ∧
  ((∀ s, L'.dBefore s = roundUp p (L.dAfter s)) ∧
    (∀ k, L'.eBefore k = roundUp p (L.eAfter k))) ∧
  (L'.etaA = L.etaA ∧ L'.etaC = L.etaC ∧ L'.etaE = L.etaE) ∧
  (L'.omegaA = L.omegaA ∧ L'.omegaC = L.omegaC ∧ L'.omegaD = L.omegaD ∧
    L'.omegaE = L.omegaE) ∧
  L'.testBound = L.testBound

instance (p : ℕ) (L L' : QTrialRecord nP nS nO nU H) :
    Decidable (L.QCarriesRounded p L') := by
  unfold QCarriesRounded
  cases L.wholeCounts <;> cases L'.wholeCounts <;> simp only <;> infer_instance

/-- Every carried count is at or above the count it was rounded from, and
less than `2⁻ᵖ` above it. -/
theorem QCarriesRounded.close {p : ℕ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded p L') :
    (∀ w ∈ L.wholeCounts, ∀ w' ∈ L'.wholeCounts,
      (∀ s o, 0 ≤ w'.aBefore s o - w.aAfter s o ∧
        w'.aBefore s o - w.aAfter s o < 1 / (2 : ℚ) ^ p) ∧
      (∀ o, 0 ≤ w'.cBefore o - w.cAfter o ∧
        w'.cBefore o - w.cAfter o < 1 / (2 : ℚ) ^ p)) ∧
    (∀ s, 0 ≤ L'.dBefore s - L.dAfter s ∧ L'.dBefore s - L.dAfter s < 1 / (2 : ℚ) ^ p) ∧
    (∀ k, 0 ≤ L'.eBefore k - L.eAfter k ∧ L'.eBefore k - L.eAfter k < 1 / (2 : ℚ) ^ p) := by
  have key : ∀ q : ℚ, 0 ≤ roundUp p q - q ∧ roundUp p q - q < 1 / (2 : ℚ) ^ p :=
    fun q => ⟨sub_nonneg.mpr (le_roundUp p q), roundUp_sub_lt p q⟩
  obtain ⟨hw, ⟨hd, he⟩, -⟩ := h
  refine ⟨?_, fun s => ?_, fun k => ?_⟩
  · intro w hwL w' hwL'
    rw [Option.mem_def] at hwL hwL'
    rw [hwL, hwL'] at hw
    exact ⟨fun s o => by rw [hw.1 s o]; exact key _,
      fun o => by rw [hw.2 o]; exact key _⟩
  · rw [hd s]; exact key _
  · rw [he k]; exact key _

/-- Positive counts stay positive across a rounded seam. -/
theorem QCarriesRounded.pos {p : ℕ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded p L') :
    (∀ w ∈ L.wholeCounts, ∀ w' ∈ L'.wholeCounts,
      (∀ s o, 0 < w.aAfter s o → 0 < w'.aBefore s o) ∧
      (∀ o, 0 < w.cAfter o → 0 < w'.cBefore o)) ∧
    (∀ s, 0 < L.dAfter s → 0 < L'.dBefore s) ∧
    (∀ k, 0 < L.eAfter k → 0 < L'.eBefore k) := by
  obtain ⟨hw, ⟨hd, he⟩, -⟩ := h
  refine ⟨?_, fun s hs => ?_, fun k hk => ?_⟩
  · intro w hwL w' hwL'
    rw [Option.mem_def] at hwL hwL'
    rw [hwL, hwL'] at hw
    exact ⟨fun s o hs => by rw [hw.1 s o]; exact roundUp_pos p hs,
      fun o ho => by rw [hw.2 o]; exact roundUp_pos p ho⟩
  · rw [hd s]; exact roundUp_pos p hs
  · rw [he k]; exact roundUp_pos p hk

/-- A habit count of zero stays zero across a rounded seam. -/
theorem QCarriesRounded.e_zero {p : ℕ} {L L' : QTrialRecord nP nS nO nU H}
    (h : L.QCarriesRounded p L') (k : Fin nP) (hk : L.eAfter k = 0) :
    L'.eBefore k = 0 := by
  obtain ⟨-, ⟨-, he⟩, -⟩ := h
  rw [he k, hk, roundUp_zero]

/-- A seam whose "after" counts are already on the grid is an exact carry in
the count fields: rounding up leaves a multiple of `2⁻ᵖ` where it is. -/
theorem roundUp_of_grid (p : ℕ) (z : ℤ) : roundUp p ((z : ℚ) / (2 : ℚ) ^ p) = (z : ℚ) / (2 : ℚ) ^ p := by
  have h2 : (2 : ℚ) ^ p ≠ 0 := by positivity
  unfold roundUp
  rw [div_mul_cancel₀ _ h2, Int.ceil_intCast]

end QTrialRecord

end DarkTower.AIF

#print axioms DarkTower.AIF.roundUp_sub_lt
#print axioms DarkTower.AIF.QTrialRecord.roundUp_of_grid
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.close
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.pos
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.e_zero
