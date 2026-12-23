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
* `QStackRecord.QCarries` and `QRecLevel.ofTrial` are unchanged and stay
  exact. The rounded levels below are separate values beside them.

## Stacked levels

The stacked check (`QStackRecord.QValid`, `QRecLevel.stack`, `check`,
`checkTop` and their soundness theorems) is written over any `QRecLevel`, and
reads the carry between lower records from the level's `QCarries` field. So
no stacked statement is restated here. Instead:

* `RecLevel.withCarry rl C`: the level `rl` with its carry relation replaced
  by `C`; records, validity, handed and passed are the same.
* `QRecLevel.withCarry q QC`: the rational level `q` with its carry replaced
  by a decidable `QC`. On the real side the carry is `q.imageCarry QC`: two
  real records carry when they are the readings of two rational records that
  `QC` relates. Nothing more is claimed of the real side.
* `QRecLevel.ofTrialRounded p`: a trial level whose carry is
  `QCarriesRounded p`. Stacking on it with the existing `QRecLevel.stack`
  gives a stacked check whose lower records carry by rounding.
* `QStackRecord.QCarriesRounded p`, `QRecLevel.stackRounded q p`: a stacked
  level whose own carry to the next stacked record rounds the upper counts.

Not covered: the stack of several outside kinds (`RecLevel.stackKinds`), and
the theorems that every run has a valid record (`LevelRecordOfRun`), which
are about runs that carry exactly.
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

/-! ## Levels whose carry is replaced -/

/-- The level `rl` with its carry relation replaced by `C`. -/
def RecLevel.withCarry {nS : ℕ} (rl : RecLevel nS) (C : rl.Rec → rl.Rec → Prop) :
    RecLevel nS where
  Rec := rl.Rec
  Valid := rl.Valid
  handed := rl.handed
  passed := rl.passed
  dCounts := rl.dCounts
  Carries := C

namespace QRecLevel

variable {nS : ℕ} {rl : RecLevel nS} (q : QRecLevel rl)

/-- Two real records carry when they are the readings of two rational
records that `QC` relates. -/
def imageCarry (QC : q.QRec → q.QRec → Prop) : rl.Rec → rl.Rec → Prop :=
  fun R R' => ∃ L L', q.toReal L = R ∧ q.toReal L' = R' ∧ QC L L'

/-- With the level's own rational carry, the image carry is the level's
carry. -/
theorem imageCarry_exact {R R' : rl.Rec} (h : q.imageCarry q.QCarries R R') :
    rl.Carries R R' := by
  obtain ⟨L, L', rfl, rfl, h⟩ := h
  exact q.carries_sound L L' h

/-- **The rational level `q` with its carry replaced by `QC`.** The check of
a record is unchanged; only the carry between records differs. -/
def withCarry (QC : q.QRec → q.QRec → Prop) (d : ∀ L L', Decidable (QC L L')) :
    QRecLevel (rl.withCarry (q.imageCarry QC)) where
  QRec := q.QRec
  toReal := q.toReal
  QValid := q.QValid
  dec := q.dec
  sound := q.sound
  nonneg := q.nonneg
  handed := q.handed
  handed_cast := q.handed_cast
  passed := q.passed
  passed_cast := q.passed_cast
  dCounts := q.dCounts
  dCounts_cast := q.dCounts_cast
  QCarries := QC
  decCarries := d
  carries_sound := fun L L' h => ⟨L, L', rfl, rfl, h⟩

/-- **A trial level whose carry rounds the learned counts up to a multiple
of `2⁻ᵖ`.** -/
def ofTrialRounded (p nP nS nO nU H : ℕ) :=
  (QRecLevel.ofTrial nP nS nO nU H).withCarry
    (fun L L' : QTrialRecord nP nS nO nU H => L.QCarriesRounded p L')
    (fun _ _ => inferInstance)

end QRecLevel

namespace QStackRecord

variable {nS₁ : ℕ} {below : RecLevel nS₁} {q : QRecLevel below} {nP nS nO nU H : ℕ}

/-- The carry between two stacked records, rounding the upper counts. The
lower record at the upper stop carries to the next first lower record by the
level's own carry. -/
def QCarriesRounded (p : ℕ) (S S' : QStackRecord q nP nS nO nU H) : Prop :=
  S.upper.QCarriesRounded p S'.upper ∧ S'.link = S.link ∧
    ∀ L ∈ S.lower S.upper.stop, ∀ L' ∈ S'.lower 0, q.QCarries L L'

instance (p : ℕ) (S S' : QStackRecord q nP nS nO nU H) :
    Decidable (S.QCarriesRounded p S') := by
  unfold QCarriesRounded; infer_instance

end QStackRecord

/-- **A stacked level whose carry to the next stacked record rounds the
upper counts.** -/
def QRecLevel.stackRounded {nS₁ : ℕ} {below : RecLevel nS₁} (q : QRecLevel below)
    (p nP nS nO nU H : ℕ) :=
  (q.stack nP nS nO nU H).withCarry
    (fun S S' : QStackRecord q nP nS nO nU H => S.QCarriesRounded p S')
    (fun _ _ => inferInstance)

/-- The stacked check over a rounded trial level asks the rounded carry
between consecutive lower records. -/
theorem QStackRecord.QValid.lower_rounded {p nP₁ nS₁ nO₁ nU₁ H₁ nP nS nO nU H : ℕ}
    {S : QStackRecord (QRecLevel.ofTrialRounded p nP₁ nS₁ nO₁ nU₁ H₁) nP nS nO nU H}
    {δ δl : ℚ} {n : ℕ} (h : S.QValid δ δl n)
    (t : Fin (H + 1)) (ht : t.val < H) (L L' : QTrialRecord nP₁ nS₁ nO₁ nU₁ H₁)
    (hL : S.lower t = some L) (hL' : S.lower ⟨t.val + 1, by omega⟩ = some L') :
    L.QCarriesRounded p L' :=
  h.2.2.2.2.2.2.2.2.2 t ht L hL L' hL'

end DarkTower.AIF

#print axioms DarkTower.AIF.roundUp_sub_lt
#print axioms DarkTower.AIF.QTrialRecord.roundUp_of_grid
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.close
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.pos
#print axioms DarkTower.AIF.QTrialRecord.QCarriesRounded.e_zero
#print axioms DarkTower.AIF.QRecLevel.imageCarry_exact
#print axioms DarkTower.AIF.QRecLevel.ofTrialRounded
#print axioms DarkTower.AIF.QRecLevel.stackRounded
#print axioms DarkTower.AIF.QStackRecord.QValid.lower_rounded
