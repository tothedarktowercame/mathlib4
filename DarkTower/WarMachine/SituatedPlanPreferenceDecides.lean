import DarkTower.WarMachine.SituatedPlanChoice

namespace DarkTower.WarMachine.SituatedPlanPreferenceDecides
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open SituatedPlanSeparation SituatedPlanChoice
open scoped Classical
noncomputable section
local instance : DecidableEq S := Classical.decEq _

theorem values (C : Preference O) (hc : ∀ n o, 0 < C.mass n o)
    (h₁ : C.mass 1 X = C.mass 1 U₁) (h₂ : C.mass 2 Y = C.mass 2 U₂) :
    let a := Real.log (1 / C.mass 1 X)
    let y := C.mass 2 Y
    let z := C.mass 2 Z
    G (withC C) π = ↑(a + (Real.log (1 / 2 / y) / 2 + Real.log (1 / 2 / z) / 2)) ∧
    G (withC C) ρ = ↑(a + Real.log (1 / y)) := by
  obtain ⟨b, hb, h⟩ := belief π
  obtain ⟨c, hc', k⟩ := belief ρ
  rw [score C π b hb, score C ρ c hc']
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, (risks b h _ hc).1,
    (risks b h _ hc).2.2.2, (risks c k _ hc).2.1, (risks c k _ hc).2.2.1, h₁, h₂, EReal.coe_add, and_self]

theorem difference (C : Preference O) (hc : ∀ n o, 0 < C.mass n o)
    (h₁ : C.mass 1 X = C.mass 1 U₁) (h₂ : C.mass 2 Y = C.mass 2 U₂) :
    G (withC C) ρ - G (withC C) π = ↑(Real.log 2 + Real.log (C.mass 2 Z / C.mass 2 Y) / 2) := by
  obtain ⟨hp, hr⟩ := values C hc h₁ h₂
  rw [hp, hr, ← EReal.coe_sub]
  congr 1
  have hy := (hc 2 Y).ne'
  have hz := (hc 2 Z).ne'
  rw [Real.log_div (by norm_num) hy, Real.log_div (by norm_num) hy,
    Real.log_div (by norm_num) hz, Real.log_div hz hy, Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

theorem threshold (C : Preference O) (hc : ∀ n o, 0 < C.mass n o)
    (h₁ : C.mass 1 X = C.mass 1 U₁) (h₂ : C.mass 2 Y = C.mass 2 U₂) :
    (G (withC C) π < G (withC C) ρ ↔ C.mass 2 Y < 4 * C.mass 2 Z) ∧
    (G (withC C) ρ < G (withC C) π ↔ 4 * C.mass 2 Z < C.mass 2 Y) ∧
    (G (withC C) π = G (withC C) ρ ↔ 4 * C.mass 2 Z = C.mass 2 Y) := by
  obtain ⟨hp, hr⟩ := values C hc h₁ h₂
  rw [hp, hr]
  let y := C.mass 2 Y
  let z := C.mass 2 Z
  have hy : 0 < y := hc 2 Y
  have hz : 0 < z := hc 2 Z
  have hd := difference C hc h₁ h₂
  rw [hp, hr, ← EReal.coe_sub, EReal.coe_eq_coe_iff, Real.log_div hz.ne' hy.ne'] at hd
  have h4 : 0 < 4 * z := mul_pos (by norm_num) hz
  simp only [EReal.coe_lt_coe_iff, EReal.coe_eq_coe_iff, add_lt_add_iff_left, add_right_inj]
  dsimp only [y, z] at hy hz h4
  have logFour : Real.log (4 * C.mass 2 Z) = 2 * Real.log 2 + Real.log (C.mass 2 Z) := by
    rw [Real.log_mul (by norm_num) hz.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have he : Real.log (4 * C.mass 2 Z) = Real.log (C.mass 2 Y) ↔ 4 * C.mass 2 Z = C.mass 2 Y :=
    ⟨Real.log_injOn_pos h4 hy, congrArg Real.log⟩
  simp only [← Real.log_lt_log_iff hy h4, ← Real.log_lt_log_iff h4 hy, ← he]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith only [hd, h, logFour]

/-- Example weights only. All starts containing W get one, the others get a. -/
def examplePref (a : ℝ) (ha : 0 < a) : Preference O where
  mass _ o := if W ⊆ o.1.1 then 1 else a
  nonneg _ _ := by split_ifs; exact zero_le_one; exact ha.le

theorem positive (a : ℝ) (ha : 0 < a) (n : ℕ) (o : O) : 0 < (examplePref a ha).mass n o := by
  simp only [examplePref]
  split_ifs; exact zero_lt_one; exact ha

def reverseC := examplePref 8 (by norm_num)
def tieC := examplePref 4 (by norm_num)

theorem favored : G (withC (examplePref 1 zero_lt_one)) π < G (withC (examplePref 1 zero_lt_one)) ρ := by
  apply (threshold _ (positive _ _) rfl rfl).1.mpr
  change (1 : ℝ) < 4 * 1
  norm_num

theorem reversed : G (withC reverseC) ρ < G (withC reverseC) π := by
  apply (threshold reverseC (positive _ _) rfl rfl).2.1.mpr
  change 4 * (1 : ℝ) < 8
  norm_num

theorem tie : G (withC tieC) π = G (withC tieC) ρ := by
  apply (threshold tieC (positive _ _) rfl rfl).2.2.mpr
  change 4 * (1 : ℝ) = 4
  norm_num

theorem posterior (C : Preference O) (β : PolicyTemperature)
    (h : G (withC C) ρ < G (withC C) π) :
    let t := withC C
    let post := t.posteriorFrom (t.softBeliefUnder K hK evidence) (t.softFreeEnergy K hK evidence) β 0
    post π < post ρ := by
  let w := extendedPolicyWeight β trial.gen.E F (G (withC C))
  have he (p : P) : w p = ENNReal.ofReal (trial.gen.E.weight p) *
      EReal.exp (-(↑(policyPrecision β) * G (withC C) p)) := by
    unfold w extendedPolicyWeight
    rw [free, sub_zero]
  have hw (p : P) (ha : Allowable good p) : w p = EReal.exp (-(↑(policyPrecision β) * G (withC C) p)) := by
    rw [he, show trial.gen.E.weight p = 1 from buildHabit_of_allowable _ _ _ ha, ENNReal.ofReal_one, one_mul]
  have hwlt : w π < w ρ := by
    rw [hw π allowed.1, hw ρ allowed.2]
    apply EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr _)
    have hp := policyPrecision_pos β
    generalize G (withC C) ρ = x, G (withC C) π = y at h ⊢
    cases x <;> cases y <;> simp_all [EReal.coe_mul_bot_of_pos hp, EReal.coe_mul_top_of_pos hp, ← EReal.coe_mul]
  change w π / (∑ p, w p) < w ρ / (∑ p, w p)
  apply ENNReal.div_lt_div_right _ _ hwlt
  · exact ((zero_le.trans_lt hwlt).trans_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ ρ))).ne'
  · apply ENNReal.sum_ne_top.mpr
    intro p _
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [← EReal.exp_top, ne_eq, EReal.exp_strictMono.injective.eq_iff]
      have hb : G (withC C) p ≠ ⊥ := by
        obtain ⟨b, hb, _⟩ := belief p
        rw [score C p b hb, Fin.sum_univ_two]
        unfold PolicyHorizon.stepRisk
        split_ifs <;> simp [← EReal.coe_add]
      simp [EReal.mul_ne_bot, hb, (policyPrecision_pos β).le])

theorem reversedPosterior (β : PolicyTemperature) :
    let t := withC reverseC
    let post := t.posteriorFrom (t.softBeliefUnder K hK evidence) (t.softFreeEnergy K hK evidence) β 0
    post π < post ρ := posterior reverseC β reversed

end
end DarkTower.WarMachine.SituatedPlanPreferenceDecides
