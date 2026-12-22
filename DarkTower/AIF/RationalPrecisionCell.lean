import DarkTower.AIF.RationalPrecisionBridge

/-! # Rational precision-cell enclosures -/

namespace DarkTower.AIF

open scoped BigOperators
open Finset
open DarkTower.WarMachine

structure PrecisionCell where
  a : ℚ
  b : ℚ
  m : ℕ
  k : ℕ
  p : ℕ
  sPost : ℚ
  sPrior : ℚ

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

def postX (c : PrecisionCell) (i : Fin nP) : QBox :=
  expoBox c.a c.b (r.G i) (r.fval i)

def priorX (c : PrecisionCell) (i : Fin nP) : QBox :=
  expoBox c.a c.b (r.G i) 0

def postW (c : PrecisionCell) (i : Fin nP) : QBox :=
  if r.qLive i then
    weightBox c.m c.k c.p (r.Eeff i) (r.postX c i).1 (r.postX c i).2 c.sPost
  else (0, 0)

def priorW (c : PrecisionCell) (i : Fin nP) : QBox :=
  if r.qLive i then
    weightBox c.m c.k c.p (r.Eeff i) (r.priorX c i).1 (r.priorX c i).2 c.sPrior
  else (0, 0)

def postN (c : PrecisionCell) (i : Fin nP) : QBox :=
  normOne (fun j => (r.postW c j).1) (fun j => (r.postW c j).2) i

def priorN (c : PrecisionCell) (i : Fin nP) : QBox :=
  normOne (fun j => (r.priorW c j).1) (fun j => (r.priorW c j).2) i

def cellTerm (c : PrecisionCell) (i : Fin nP) : QBox :=
  scaleBox (r.G i) (subBox (r.postN c i) (r.priorN c i))

def cellBox (c : PrecisionCell) : QBox :=
  ((r.beta0 - c.b) + (sumBox (r.cellTerm c)).1,
    (r.beta0 - c.a) + (sumBox (r.cellTerm c)).2)

def cellOk (c : PrecisionCell) : Prop :=
  0 < c.a ∧ c.a ≤ c.b ∧ ∀ i, r.qLive i →
    expTaylorOk c.m c.k ((r.postX c i).1 - c.sPost) ∧
    expTaylorOk c.m c.k ((r.postX c i).2 - c.sPost) ∧
    expTaylorOk c.m c.k ((r.priorX c i).1 - c.sPrior) ∧
    expTaylorOk c.m c.k ((r.priorX c i).2 - c.sPrior)

instance (c : PrecisionCell) : Decidable (r.cellOk c) := by
  unfold cellOk postX priorX qLive expoBox expTaylorOk
  infer_instance

def cellClear (c : PrecisionCell) (σ : Bool) : Prop :=
  r.cellOk c ∧ if σ then 0 < (r.cellBox c).1 else (r.cellBox c).2 < 0

instance (c : PrecisionCell) (σ : Bool) : Decidable (r.cellClear c σ) := by
  unfold cellClear
  infer_instance

private theorem reciprocal_bounds {c : PrecisionCell} (hc : r.cellOk c)
    {β : ℝ} (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) :
    (0 : ℝ) < β ∧ ((1 / c.b : ℚ) : ℝ) ≤ 1 / β ∧
      1 / β ≤ ((1 / c.a : ℚ) : ℝ) := by
  have ha : (0 : ℝ) < (c.a : ℝ) := by exact_mod_cast hc.1
  have hβpos : (0 : ℝ) < β := ha.trans_le hβ.1
  have hb : (0 : ℝ) < (c.b : ℝ) := hβpos.trans_le hβ.2
  refine ⟨hβpos, ?_, ?_⟩
  · push_cast
    exact one_div_le_one_div_of_le hβpos hβ.2
  · push_cast
    exact one_div_le_one_div_of_le ha hβ.1

theorem postW_mem {c : PrecisionCell} (hc : r.cellOk c) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) (i : Fin nP) :
    ((r.postW c i).1 : ℝ) ≤
        (r.Eeff i : ℝ) * Real.exp (r.Xpost β i - (c.sPost : ℝ)) ∧
      (r.Eeff i : ℝ) * Real.exp (r.Xpost β i - (c.sPost : ℝ)) ≤
        ((r.postW c i).2 : ℝ) := by
  obtain ⟨hβ0, hγlo, hγhi⟩ := r.reciprocal_bounds hc hβ
  by_cases hlive : r.qLive i
  · have hE : 0 < r.Eeff i := by simp [Eeff, hlive, hlive.2]
    have hx : ((r.postX c i).1 : ℝ) ≤ r.Xpost β i ∧
        r.Xpost β i ≤ ((r.postX c i).2 : ℝ) := by
      have h := mem_expoBox hc.1 hc.2.1 hγlo hγhi
        (g := r.G i) (f := r.fval i)
      simpa [postX, Xpost, div_eq_mul_inv, mul_comm] using h
    have hok := hc.2.2 i hlive
    have hw := mem_weightBox (p := c.p) hE hx hok.1 hok.2.1
    simpa [postW, hlive] using hw
  · simp [postW, Eeff, hlive]

theorem priorW_mem {c : PrecisionCell} (hc : r.cellOk c) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) (i : Fin nP) :
    ((r.priorW c i).1 : ℝ) ≤
        (r.Eeff i : ℝ) * Real.exp (r.Xprior β i - (c.sPrior : ℝ)) ∧
      (r.Eeff i : ℝ) * Real.exp (r.Xprior β i - (c.sPrior : ℝ)) ≤
        ((r.priorW c i).2 : ℝ) := by
  obtain ⟨hβ0, hγlo, hγhi⟩ := r.reciprocal_bounds hc hβ
  by_cases hlive : r.qLive i
  · have hE : 0 < r.Eeff i := by simp [Eeff, hlive, hlive.2]
    have hx : ((r.priorX c i).1 : ℝ) ≤ r.Xprior β i ∧
        r.Xprior β i ≤ ((r.priorX c i).2 : ℝ) := by
      have h := mem_expoBox hc.1 hc.2.1 hγlo hγhi
        (g := r.G i) (f := 0)
      simpa [priorX, Xprior, div_eq_mul_inv, mul_comm] using h
    have hok := hc.2.2 i hlive
    have hw := mem_weightBox (p := c.p) hE hx hok.2.2.1 hok.2.2.2
    simpa [priorW, hlive] using hw
  · simp [priorW, Eeff, hlive]

theorem postW_lo_nonneg (c : PrecisionCell) (i : Fin nP) :
    0 ≤ (r.postW c i).1 := by
  by_cases hlive : r.qLive i
  · simp only [postW, if_pos hlive, weightBox]
    exact mul_nonneg (by simp [Eeff, hlive]; exact hlive.2.le)
      (expTaylor_lo_nonneg _ _ _ _)
  · simp [postW, hlive]

theorem priorW_lo_nonneg (c : PrecisionCell) (i : Fin nP) :
    0 ≤ (r.priorW c i).1 := by
  by_cases hlive : r.qLive i
  · simp only [priorW, if_pos hlive, weightBox]
    exact mul_nonneg (by simp [Eeff, hlive]; exact hlive.2.le)
      (expTaylor_lo_nonneg _ _ _ _)
  · simp [priorW, hlive]

theorem postN_mem {c : PrecisionCell} (hc : r.cellOk c) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) (i : Fin nP) :
    let h0 := (r.reciprocal_bounds hc hβ).1
    ((r.postN c i).1 : ℝ) ≤ (r.toReal).postAt ⟨β, h0⟩ i ∧
      (r.toReal).postAt ⟨β, h0⟩ i ≤ ((r.postN c i).2 : ℝ) := by
  dsimp
  rw [r.postAt_toReal_shift _ (c.sPost : ℝ) i]
  exact mem_normOne _ _ _ i (r.postW_lo_nonneg c)
    (fun j => (r.postW_mem hc hβ j).1) (fun j => (r.postW_mem hc hβ j).2)

theorem priorN_mem {c : PrecisionCell} (hc : r.cellOk c) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) (i : Fin nP) :
    let h0 := (r.reciprocal_bounds hc hβ).1
    ((r.priorN c i).1 : ℝ) ≤ (r.toReal).priorAt ⟨β, h0⟩ i ∧
      (r.toReal).priorAt ⟨β, h0⟩ i ≤ ((r.priorN c i).2 : ℝ) := by
  dsimp
  rw [r.priorAt_toReal_shift _ (c.sPrior : ℝ) i]
  exact mem_normOne _ _ _ i (r.priorW_lo_nonneg c)
    (fun j => (r.priorW_mem hc hβ j).1) (fun j => (r.priorW_mem hc hβ j).2)

theorem mem_cellBox {c : PrecisionCell} (hc : r.cellOk c) {β : ℝ}
    (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) :
    let h0 := (r.reciprocal_bounds hc hβ).1
    ((r.cellBox c).1 : ℝ) ≤ (r.toReal).precisionErrorAt ⟨β, h0⟩ ∧
      (r.toReal).precisionErrorAt ⟨β, h0⟩ ≤ ((r.cellBox c).2 : ℝ) := by
  dsimp only
  set h0 := (r.reciprocal_bounds hc hβ).1
  have hterm : ∀ i, ((r.cellTerm c i).1 : ℝ) ≤
      ((r.toReal).postAt ⟨β, h0⟩ i - (r.toReal).priorAt ⟨β, h0⟩ i) * (r.G i : ℝ) ∧
      ((r.toReal).postAt ⟨β, h0⟩ i - (r.toReal).priorAt ⟨β, h0⟩ i) * (r.G i : ℝ) ≤
        ((r.cellTerm c i).2 : ℝ) := by
    intro i
    have h := mem_scaleBox (g := r.G i)
      (mem_subBox (r.postN_mem hc hβ i) (r.priorN_mem hc hβ i))
    rw [mul_comm] at h
    exact h
  have hs := mem_sumBox (r.cellTerm c) _ hterm
  have ha := mem_affineEnd (β₀ := r.beta0) hβ
  unfold StepRecord.precisionErrorAt
  have hG : ∀ p, (r.toReal).G p = (r.G p : ℝ) := fun _ => rfl
  simp only [cellBox, hG]
  push_cast at ha ⊢
  change _ ≤ (r.beta0 : ℝ) - β + _ ∧ (r.beta0 : ℝ) - β + _ ≤ _
  constructor <;> linarith [hs.1, hs.2, ha.1, ha.2]

theorem cellClear_sign {c : PrecisionCell} {σ : Bool} (h : r.cellClear c σ)
    {β : ℝ} (hβ : (c.a : ℝ) ≤ β ∧ β ≤ (c.b : ℝ)) :
    let h0 := (r.reciprocal_bounds h.1 hβ).1
    (σ = true → 0 < (r.toReal).precisionErrorAt ⟨β, h0⟩) ∧
      (σ = false → (r.toReal).precisionErrorAt ⟨β, h0⟩ < 0) := by
  dsimp only
  have hm := r.mem_cellBox h.1 hβ
  dsimp only at hm
  obtain ⟨_, hs⟩ := h
  cases σ
  · simp only [Bool.false_eq_true, if_false] at hs
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    exact lt_of_le_of_lt hm.2 (by exact_mod_cast hs)
  · simp only [if_true] at hs
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    exact lt_of_lt_of_le (by exact_mod_cast hs) hm.1

end QStepRecord

/-! ## Fixtures on the three-root example (precision_test.clj:218) -/

namespace RationalPrecisionCellFixtures
open QStepRecord

/-- Two policies, E = [1, 1], F = [3, 0], G = [0, 2], β₀ = 1/5.
Roots of ê: about 0.20190, 0.38151, 1.46677. -/
def threeRoot : QStepRecord 2 1 1 1 1 where
  step := 0
  A := ![![1]]
  B := ![![![1]]]
  D := ![1]
  W := ![![0]]
  C := ![![1], ![1]]
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1 / 5
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some ![1]
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some ![1]
  F := ![⟨some 3, .computed⟩, ⟨some 0, .computed⟩]
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := ![0, 2]
  logPosterior := fun _ => some 0
  posterior := fun _ => 1 / 2
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1 / 2
  beta := 1 / 5
  stateEstimate := ![1]
  action := none
  handedDown := none
  handedFirst := none

/-- First cell from β₀: ê > 0 throughout [1/5, 201/1000]. -/
def firstCell : PrecisionCell :=
  { a := 1 / 5, b := 201 / 1000, m := 12, k := 4, p := 40, sPost := -3, sPrior := 0 }

/-- A cell containing the first root ≈ 0.20190. -/
def rootCell : PrecisionCell :=
  { firstCell with a := 201 / 1000, b := 203 / 1000 }

/-- Taylor order 0 is not a valid enclosure. -/
def badOrderCell : PrecisionCell := { firstCell with m := 0 }

theorem clear_first : threeRoot.cellClear firstCell true := by decide +kernel

theorem not_clear_root_pos : ¬ threeRoot.cellClear rootCell true := by decide +kernel

theorem not_clear_root_neg : ¬ threeRoot.cellClear rootCell false := by decide +kernel

theorem not_ok : ¬ threeRoot.cellOk badOrderCell := by decide +kernel

end RationalPrecisionCellFixtures

end DarkTower.AIF
