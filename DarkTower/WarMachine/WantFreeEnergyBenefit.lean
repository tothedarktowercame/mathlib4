import DarkTower.WarMachine.WantFreeEnergy
import DarkTower.WarMachine.BenefitFactoredG

/-!
# G′ on the benefit modality: delivering work lowers G′ when the wants prefer higher rungs

Joins three pieces: R1's belief over a benefit's rung (`BenefitBelief`, `R1DeepTemporal`), the
benefit factor of the hidden state (`BenefitFactoredG.one_step_rung`: the predicted rung after a
step is `pD · predictRung + (1 − pD) · belief`), and G′'s pragmatic term (`WantFreeEnergy`).

* `chance_mix`: the chance the wants are met is linear in a mixture of predictions.
* `climb_raises_chance`: if the wants never prefer a lower rung to a higher one (`c(k) ≤ c(up k)`),
  climbing does not lower the chance the wants are met.
* `delivery_lowers_wantTerm`: with such wants, and a climb that strictly helps, a plan more likely to
  deliver has a strictly smaller pragmatic term. This is the AIF statement of "pick the work that is
  likely to make the want sentences true", with the likelihood from the causal model (pD) and the
  reliability from R1-cause (θ).
-/

namespace DarkTower.WarMachine.WantFreeEnergyBenefit

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.WantFreeEnergy

noncomputable section

/-- A mixture of two predictions over rungs. -/
def mixK (pD : ℝ) (h0 : 0 ≤ pD) (h1 : pD ≤ 1) (p₁ p₀ : ProbabilityKernel Unit Rung) :
    ProbabilityKernel Unit Rung :=
  finiteKernel (fun _ k => pD * p₁.mass () k + (1 - pD) * p₀.mass () k)
    (fun _ k => add_nonneg (mul_nonneg h0 (p₁.nonnegative () k))
      (mul_nonneg (by linarith) (p₀.nonnegative () k)))
    (fun _ => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, kernel_sum p₁ (),
        kernel_sum p₀ ()]; ring)

theorem chance_mix (pD : ℝ) (h0 : 0 ≤ pD) (h1 : pD ≤ 1) (p₁ p₀ : ProbabilityKernel Unit Rung)
    (w : WantEffect Rung) :
    chance (mixK pD h0 h1 p₁ p₀) w = pD * chance p₁ w + (1 - pD) * chance p₀ w := by
  unfold chance mixK
  simp only [finiteKernel]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

/-- Wants that never prefer a lower rung to the next one up. -/
def Monotone (w : WantEffect Rung) : Prop := ∀ k, w.c k ≤ w.c k.up

theorem climb_raises_chance (q : ProbabilityKernel Unit Rung) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (w : WantEffect Rung) (hm : Monotone w) :
    chance q w ≤ chance (push q (climb θ h0 h1)) w := by
  unfold chance push climb
  simp only [finiteKernel]
  rw [sum_rung, sum_rung]
  simp only [sum_rung, Rung.up]
  have hn := q.nonnegative (); have hm' := hm
  simp only [Monotone, Rung.up] at hm'
  have e0 := hm' .none; have e1 := hm' .available; have e2 := hm' .used
  have e3 := hm' .witnessed
  simp
  nlinarith [mul_nonneg (hn .none) (mul_nonneg h0 (sub_nonneg.mpr e0)),
    mul_nonneg (hn .available) (mul_nonneg h0 (sub_nonneg.mpr e1)),
    mul_nonneg (hn .used) (mul_nonneg h0 (sub_nonneg.mpr e2)),
    mul_nonneg (hn .witnessed) (mul_nonneg h0 (sub_nonneg.mpr e3))]

/-- **Delivering work lowers G′.** If climbing strictly raises the chance the wants are met, a plan
more likely to deliver has a strictly smaller pragmatic term. -/
theorem delivery_lowers_wantTerm (q : ProbabilityKernel Unit Rung) (θ : ℝ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) (w : WantEffect Rung)
    (hchance : 0 < chance q w)
    (hstrict : chance q w < chance (push q (climb θ h0 h1)) w)
    (pD₁ pD₂ : ℝ) (a0 : 0 ≤ pD₁) (a12 : pD₁ < pD₂) (a2 : pD₂ ≤ 1) :
    wantTerm (mixK pD₂ (by linarith) a2 (push q (climb θ h0 h1)) q) w <
      wantTerm (mixK pD₁ a0 (by linarith) (push q (climb θ h0 h1)) q) w := by
  unfold wantTerm
  rw [chance_mix, chance_mix]
  have hp := hchance
  have hlt : pD₁ * chance (push q (climb θ h0 h1)) w + (1 - pD₁) * chance q w <
      pD₂ * chance (push q (climb θ h0 h1)) w + (1 - pD₂) * chance q w := by nlinarith
  have hpos : 0 < pD₁ * chance (push q (climb θ h0 h1)) w + (1 - pD₁) * chance q w := by
    have : 0 < chance (push q (climb θ h0 h1)) w := lt_trans hchance hstrict
    nlinarith
  have := Real.log_lt_log hpos hlt
  linarith

end
end DarkTower.WarMachine.WantFreeEnergyBenefit
