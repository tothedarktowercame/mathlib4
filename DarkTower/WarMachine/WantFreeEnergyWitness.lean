import DarkTower.WarMachine.WantFreeEnergyBenefit
import DarkTower.WarMachine.R1DeepTemporalB17

/-!
# Witness values for the G′ readback

Each theorem is a numeral a Clojure readback transcribes (the F8 certificate form,
futon2 `holes/labs/wm-contract/C521-F8-policy-free-energy-lean.md` §2: "every `-expected` in the
readback is transcribed from a named Lean theorem", so that a delta of 0 measures the runtime against
Lean, not Clojure against itself). G′'s want term is `−log chance`; `log` is transcendental, so, as in
C521, Lean states the chance exactly (a rational) and keeps `log` symbolic; the readback evaluates
only the `log` and reports the delta.

Normalisation (Joe, 2026-11-25: "the normalization approach sounds sensible"): the per-step G′ is
the horizon total divided by the horizon `H` (`perStep`), matching `Requirements.GNormalization`'s
per-step rates; the want term is already on a log-chance scale.

Cases:
* `chance_nine_in_ten` = 41/50 and `chance_certain` = 9/10 (the uncertain-case pair).
* `chance_mix_half` = 11/20 (a half-likely delivery between REALISED and NONE).
* `chance_uniform` = 12/25 and `chance_uniform_climb` = 57/100 (R1 uniform over rungs, θ = 1/2,
  monotone wants 1/10, 1/5, 2/5, 7/10, 1).
* `b17_noTrace_realised` = 3/34 re-exported from `R1DeepTemporalB17`.
-/

namespace DarkTower.WarMachine.WantFreeEnergyWitness

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.WantFreeEnergyBenefit
open DarkTower.WarMachine.PreferenceSurpriseUncertain

noncomputable section

/-- Per-step G′: the horizon total divided by the horizon. -/
def perStep (total : ℝ) (H : ℕ) : ℝ := total / H

/-- The uncertain-case want: 9/10 on met, 1/10 on not met. -/
def metWant : WantEffect Bool where
  c := fun b => if b then 9 / 10 else 1 / 10
  nonneg := by intro b; cases b <;> norm_num
  le_one := by intro b; cases b <;> norm_num

theorem chance_nine_in_ten : chance (bern (9 / 10) (by norm_num) (by norm_num)) metWant = 41 / 50 := by
  simp [chance, bern, finiteKernel, metWant]; norm_num

theorem chance_certain : chance (point true) metWant = 9 / 10 := by
  simp [chance, point, finiteKernel, metWant]

/-- Rung wants, monotone. -/
def rungWant : WantEffect Rung where
  c := fun k => match k with
    | .none => 1 / 10 | .available => 1 / 5 | .used => 2 / 5 | .witnessed => 7 / 10 | .realised => 1
  nonneg := by intro k; cases k <;> norm_num
  le_one := by intro k; cases k <;> norm_num

theorem rungWant_monotone : WantFreeEnergyBenefit.Monotone rungWant := by
  intro k; cases k <;> simp [rungWant, Rung.up] <;> norm_num

theorem chance_mix_half :
    chance (mixK (1 / 2) (by norm_num) (by norm_num) (point Rung.realised) (point Rung.none))
      rungWant = 11 / 20 := by
  rw [chance_mix]
  simp [chance, point, finiteKernel, rungWant]
  norm_num

/-- R1 uniform over the five rungs. -/
def uniformR : ProbabilityKernel Unit Rung :=
  finiteKernel (fun _ _ => 1 / 5) (by intros; norm_num) (by intro _; rw [sum_rung]; norm_num)

theorem chance_uniform : chance uniformR rungWant = 12 / 25 := by
  simp [chance, uniformR, finiteKernel, rungWant, sum_rung]; norm_num

theorem chance_uniform_climb :
    chance (push uniformR (climb (1 / 2) (by norm_num) (by norm_num))) rungWant = 57 / 100 := by
  simp [chance, push, uniformR, climb, finiteKernel, rungWant, sum_rung, Rung.up]; norm_num

theorem b17_noTrace_realised :
    (R1DeepTemporal.update R1DeepTemporalB17.uniform R1DeepTemporalB17.traceChannel [false]
      (by rw [R1DeepTemporalB17.evid_noTrace]; norm_num)).p .realised = 3 / 34 :=
  R1DeepTemporalB17.noTrace_realised

end
end DarkTower.WarMachine.WantFreeEnergyWitness
