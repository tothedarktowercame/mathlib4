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

open PrecisionExists in
private theorem pos_of_clear {c : PrecisionCell} (hc : r.cellClear c true) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) : 0 < r.ehatReal β := by
  have h := (r.cellClear_sign hc hβ).1 rfl
  rw [r.precisionErrorAt_eq_ehatReal] at h
  simpa using h

private theorem neg_of_clear {c : PrecisionCell} (hc : r.cellClear c false) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) : r.ehatReal β < 0 := by
  have h := (r.cellClear_sign hc hβ).2 rfl
  rw [r.precisionErrorAt_eq_ehatReal] at h
  simpa using h

theorem le_walkEndFrom_up (x : ℚ) (cs : List PrecisionCell) (hch : chainUp x cs)
    (hcl : ∀ c ∈ cs, r.cellOk c) : x ≤ walkEndFrom true x cs := by
  induction cs generalizing x with
  | nil => exact le_refl _
  | cons c cs ih =>
    obtain ⟨hca, hch'⟩ := hch
    have hok := hcl c (by simp)
    have := ih c.b hch' (fun d hd => hcl d (by simp [hd]))
    simp only [walkEndFrom]
    rw [← hca]; exact hok.2.1.trans this

theorem walkEndFrom_down_le (x : ℚ) (cs : List PrecisionCell) (hch : chainDown x cs)
    (hcl : ∀ c ∈ cs, r.cellOk c) : walkEndFrom false x cs ≤ x := by
  induction cs generalizing x with
  | nil => exact le_refl _
  | cons c cs ih =>
    obtain ⟨hcb, hch'⟩ := hch
    have hok := hcl c (by simp)
    have := ih c.a hch' (fun d hd => hcl d (by simp [hd]))
    simp only [walkEndFrom]
    rw [← hcb]; exact this.trans hok.2.1

theorem covered_up (x : ℚ) (cs : List PrecisionCell) (hne : cs ≠ []) (hch : chainUp x cs)
    (hcl : ∀ c ∈ cs, r.cellClear c true) (β : ℝ) (hxβ : (x : ℝ) ≤ β)
    (hβe : β ≤ (walkEndFrom true x cs : ℝ)) : 0 < r.ehatReal β := by
  induction cs generalizing x with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    obtain ⟨hca, hch'⟩ := hch
    have hc := hcl c (by simp)
    by_cases hb : β ≤ (c.b : ℝ)
    · exact r.pos_of_clear hc ⟨by rw [hca]; exact hxβ, hb⟩
    · push Not at hb
      cases cs with
      | nil => simp [walkEndFrom] at hβe; exact absurd hβe (not_le.mpr hb)
      | cons d ds =>
        exact ih c.b (by simp) hch' (fun e he => hcl e (by simp [he])) hb.le
          (by simpa [walkEndFrom] using hβe)

theorem covered_down (x : ℚ) (cs : List PrecisionCell) (hne : cs ≠ []) (hch : chainDown x cs)
    (hcl : ∀ c ∈ cs, r.cellClear c false) (β : ℝ)
    (hβe : (walkEndFrom false x cs : ℝ) ≤ β) (hxβ : β ≤ (x : ℝ)) : r.ehatReal β < 0 := by
  induction cs generalizing x with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    obtain ⟨hcb, hch'⟩ := hch
    have hc := hcl c (by simp)
    by_cases ha : (c.a : ℝ) ≤ β
    · exact r.neg_of_clear hc ⟨ha, by rw [hcb]; exact hxβ⟩
    · push Not at ha
      cases cs with
      | nil => simp [walkEndFrom] at hβe; exact absurd hβe (not_le.mpr ha)
      | cons d ds =>
        exact ih c.a (by simp) hch' (fun e he => hcl e (by simp [he]))
          (by simpa [walkEndFrom] using hβe) ha.le

open PrecisionExists in
theorem walk_sound {w : PrecisionWalk} (hw : r.walkOk w) :
    ∃ β' : PolicyPrecision.PolicyTemperature,
      IsFirstRoot (r.toReal).precisionErrorAt ⟨r.beta0, by exact_mod_cast r.walkOk_beta0_pos hw⟩ β' ∧
      (r.bracketLo w : ℝ) ≤ β'.beta ∧ β'.beta ≤ (r.bracketHi w : ℝ) := by
  have h0 : (0 : ℝ) < r.beta0 := by exact_mod_cast r.walkOk_beta0_pos hw
  suffices H : ∃ β' : PolicyPrecision.PolicyTemperature,
      IsFirstRoot (r.toReal).precisionErrorAt ⟨r.beta0, h0⟩ β' ∧
      (r.bracketLo w : ℝ) ≤ β'.beta ∧ β'.beta ≤ (r.bracketHi w : ℝ) from H
  obtain ⟨hne, hclear, hfar, hchain, hbr, -⟩ := hw
  have hok : ∀ c ∈ w.cells, r.cellOk c := fun c hc => (hclear c hc).1
  have hfarOk := hfar.1
  have hfab : (w.far.a : ℝ) ≤ w.far.b := by exact_mod_cast hfarOk.2.1
  have hef : ∀ b : PolicyPrecision.PolicyTemperature,
      (r.toReal).precisionErrorAt b = r.ehatReal b.beta := r.precisionErrorAt_eq_ehatReal
  cases hup : w.up
  · -- downward: ê(β₀) < 0, far clear positive at far.b
    simp only [hup] at hchain
    simp only [bracketLo, bracketHi, walkEnd, hup] at hbr ⊢
    have hfar' : r.cellClear w.far true := by simpa [hup] using hfar
    have hcl : ∀ c ∈ w.cells, r.cellClear c false := by simpa [hup] using hclear
    have hend := r.walkEndFrom_down_le _ _ hchain hok
    have hendR : (walkEndFrom false r.beta0 w.cells : ℝ) ≤ r.beta0 := by exact_mod_cast hend
    have hbrR : (w.far.b : ℝ) ≤ walkEndFrom false r.beta0 w.cells := by exact_mod_cast hbr
    have hneg0 : r.ehatReal r.beta0 < 0 :=
      r.covered_down _ _ hne hchain hcl _ hendR (le_refl _)
    have hposF : 0 < r.ehatReal w.far.b := r.pos_of_clear hfar' ⟨hfab, le_refl _⟩
    have hfbpos : (0 : ℝ) < w.far.b := by
      have : (0 : ℝ) < w.far.a := by exact_mod_cast hfarOk.1
      linarith
    obtain ⟨β', hroot⟩ := exists_isFirstRoot (r.toReal).precisionErrorAt r.ehatReal hef
      ⟨r.beta0, h0⟩ w.far.b r.beta0 hfbpos (hbrR.trans hendR) (le_refl _)
      (r.continuousOn_ehatReal_Icc hfbpos) hposF.le hneg0.le
    have hβ'0 : β'.beta ≤ r.beta0 := hroot.2.2.1 (by rw [hef]; exact hneg0)
    refine ⟨β', hroot, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (hbrR.trans hendR)
        (r.continuousOn_ehatReal_Icc hfbpos) ⟨hneg0.le, hposF.le⟩
      have hcpos : 0 < c := hfbpos.trans_le hc.1
      exact hroot.2.2.2 ⟨c, hcpos⟩ (Or.inr ⟨hlt.trans_le hc.1, hc.2⟩)
        (by rw [hef]; exact hfc)
    · by_contra hlt
      push Not at hlt
      have := r.covered_down _ _ hne hchain hcl β'.beta hlt.le hβ'0
      have h1 := hroot.1
      rw [hef] at h1
      linarith
  · -- upward: ê(β₀) > 0, far clear negative at far.a
    simp only [hup, if_true] at hchain
    simp only [bracketLo, bracketHi, walkEnd, hup, if_true] at hbr ⊢
    have hfar' : r.cellClear w.far false := by simpa [hup] using hfar
    have hcl : ∀ c ∈ w.cells, r.cellClear c true := by simpa [hup] using hclear
    have hend := r.le_walkEndFrom_up _ _ hchain hok
    have hendR : (r.beta0 : ℝ) ≤ walkEndFrom true r.beta0 w.cells := by exact_mod_cast hend
    have hbrR : (walkEndFrom true r.beta0 w.cells : ℝ) ≤ w.far.a := by exact_mod_cast hbr
    have hpos0 : 0 < r.ehatReal r.beta0 :=
      r.covered_up _ _ hne hchain hcl _ (le_refl _) hendR
    have hnegF : r.ehatReal w.far.a < 0 := r.neg_of_clear hfar' ⟨le_refl _, hfab⟩
    obtain ⟨β', hroot⟩ := exists_isFirstRoot (r.toReal).precisionErrorAt r.ehatReal hef
      ⟨r.beta0, h0⟩ r.beta0 w.far.a h0 (le_refl _) (hendR.trans hbrR)
      (r.continuousOn_ehatReal_Icc h0) hpos0.le hnegF.le
    have hβ'0 : r.beta0 ≤ β'.beta := hroot.2.1 (by rw [hef]; exact hpos0)
    refine ⟨β', hroot, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have := r.covered_up _ _ hne hchain hcl β'.beta hβ'0 hlt.le
      have h1 := hroot.1
      rw [hef] at h1
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (hendR.trans hbrR)
        (r.continuousOn_ehatReal_Icc h0) ⟨hnegF.le, hpos0.le⟩
      have hcpos : 0 < c := h0.trans_le hc.1
      exact hroot.2.2.2 ⟨c, hcpos⟩ (Or.inl ⟨hc.1, hc.2.trans_lt hlt⟩)
        (by rw [hef]; exact hfc)

theorem walk_sound_dist {w : PrecisionWalk} (hw : r.walkOk w) :
    ∃ β' : PolicyPrecision.PolicyTemperature,
      PrecisionExists.IsFirstRoot (r.toReal).precisionErrorAt
        ⟨r.beta0, by exact_mod_cast r.walkOk_beta0_pos hw⟩ β' ∧
      |(r.beta : ℝ) - β'.beta| ≤ (r.bracketHi w : ℝ) - r.bracketLo w := by
  obtain ⟨β', hroot, hlo, hhi⟩ := r.walk_sound hw
  have hb := hw.2.2.2.2.2
  have hlo' : (r.bracketLo w : ℝ) ≤ r.beta := by exact_mod_cast hb.1
  have hhi' : (r.beta : ℝ) ≤ r.bracketHi w := by exact_mod_cast hb.2
  exact ⟨β', hroot, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- A valid walk whose final bracket is no wider than `δ`. -/
def walkWithin (w : PrecisionWalk) (δ : ℚ) : Prop :=
  r.walkOk w ∧ r.bracketHi w - r.bracketLo w ≤ δ

instance (w : PrecisionWalk) (δ : ℚ) : Decidable (r.walkWithin w δ) := by
  unfold walkWithin
  infer_instance

theorem walkWithin_sound {w : PrecisionWalk} {δ : ℚ} (hw : r.walkWithin w δ) :
    ∃ β' : PolicyPrecision.PolicyTemperature,
      PrecisionExists.IsFirstRoot (r.toReal).precisionErrorAt
        ⟨r.beta0, by exact_mod_cast r.walkOk_beta0_pos hw.1⟩ β' ∧
      |(r.beta : ℝ) - β'.beta| ≤ (δ : ℝ) := by
  obtain ⟨β', hroot, hd⟩ := r.walk_sound_dist hw.1
  refine ⟨β', hroot, hd.trans ?_⟩
  exact_mod_cast hw.2

end QStepRecord

/-! ## Fixtures on the three-root example (cells probed against `cellClear`) -/

namespace RationalPrecisionWalkFixtures

open QStepRecord RationalPrecisionCellFixtures

/-- `threeRoot` with the recorded temperature near the first root ≈ 0.20190. -/
def settled : QStepRecord 2 1 1 1 1 := { threeRoot with beta := 2019 / 10000 }

/-- A cell with the `firstCell` enclosure parameters on `[a, b]`. -/
def cell (a b : ℚ) : PrecisionCell := { firstCell with a := a, b := b }

/-- Upward from β₀ = 1/5 to 0.20185; far witness at 0.2020 with ê < 0. -/
def passWalk : PrecisionWalk where
  up := true
  cells := [cell (1 / 5) (201 / 1000), cell (201 / 1000) (2015 / 10000),
    cell (2015 / 10000) (2018 / 10000), cell (2018 / 10000) (20185 / 100000)]
  far := cell (2020 / 10000) (2020 / 10000)

theorem pass_ok : settled.walkOk passWalk := by decide +kernel

/-- Claims the third root ≈ 1.4668 by walking across the first. -/
def thirdRootWalk : PrecisionWalk where
  up := true
  cells := [cell (1 / 5) (201 / 1000), cell (201 / 1000) 1]
  far := cell (3 / 2) (3 / 2)

theorem thirdRoot_refused :
    ¬ ({ threeRoot with beta := 1467 / 1000 } : QStepRecord 2 1 1 1 1).walkOk thirdRootWalk := by
  decide +kernel

/-- A gap between 201/1000 and 2015/10000. -/
def gapWalk : PrecisionWalk where
  up := true
  cells := [cell (1 / 5) (201 / 1000), cell (2015 / 10000) (2018 / 10000),
    cell (2018 / 10000) (20185 / 100000)]
  far := cell (2020 / 10000) (2020 / 10000)

theorem gap_refused : ¬ settled.walkOk gapWalk := by decide +kernel

/-- The far witness has the same sign as β₀ (ê > 0 at β = 1). -/
def farSameSignWalk : PrecisionWalk := { passWalk with far := cell 1 1 }

theorem farSameSign_refused : ¬ settled.walkOk farSameSignWalk := by decide +kernel

/-- A wide bracket which still satisfies the original walk rule. -/
def wideWalk : PrecisionWalk where
  up := true
  cells := [cell (1 / 5) (201 / 1000)]
  far := cell (3 / 10) (3 / 10)

def wideRecord : QStepRecord 2 1 1 1 1 := { threeRoot with beta := 29 / 100 }

theorem wide_walkOk : wideRecord.walkOk wideWalk := by decide +kernel

theorem wide_refused : ¬ wideRecord.walkWithin wideWalk (1 / 100) := by decide +kernel

theorem pass_within : settled.walkWithin passWalk (1 / 1000) := by decide +kernel

end RationalPrecisionWalkFixtures

end DarkTower.AIF
