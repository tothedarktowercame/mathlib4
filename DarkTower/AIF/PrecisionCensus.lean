import DarkTower.AIF.PrecisionExists
import DarkTower.WarMachine.PrecisionFromObservation

/-!
# The settled temperature and the older `PrecisionFromObservation`

Diagram queue DQ9, criterion 4 (`futon2 wm-defproject.clj`).
`WarMachine.PrecisionFromObservation` (September 2026) states the precision
equation for real-valued `F` and `G` and a positive habit: both beliefs are
softmaxes of `ln E − F − G/β` and `ln E − G/β`, and a posterior temperature
is a positive root of `β_prior − β + (π − π₀)·G`. `Turn` states the same
equation with `F` and `G` valued in the extended reals, so that a policy
ruled out by an observation (`F = ⊤`) or by the preferences (`G = ⊤`) has
mass 0, and with a habit that may be 0.

**Where `F` and `G` are finite on every policy and the habit is positive on
every policy, the two are the same.**

* `toReal_posterior_eq_census`: `Turn`'s posterior, as a real number, is the
  older module's `posteriorPolicy`.
* `toReal_prior_eq_census`: the same for the prior over policies.
* `Trial.precisionError_eq_census`: the two precision errors are equal.
* `Trial.precisionSettled_iff_census`: a temperature settles a turn exactly
  when it is a posterior temperature in the older module's sense.

So the older module's sign laws (`posterior_temperature_direction_lt`,
`posterior_precision_direction`) hold of a turn in that case, and
`PrecisionExists` supplies the existence the older module did not claim.

## Declared

* Outside that case there is no relation: the older module has no policy with
  infinite `F` or `G` and none with habit 0. At the last step `Turn`'s `G` is
  0 on every policy with a belief, so the case applies there whenever no
  policy has been ruled out and the habit is positive on every policy.
* The older module's `TickRecord` and `Conforms` are about a record of a
  tick; nothing here relates them to `StepRecord`.
-/

namespace DarkTower.AIF.PrecisionCensus

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.AIF DarkTower.AIF.PrecisionExists

variable {P : Type*} [Fintype P] [Nonempty P]

/-- `Turn`'s posterior over policies is the older module's, where `F` and `G`
are finite and the habit is positive. -/
theorem toReal_posterior_eq_census (t : PolicyTemperature) (E : Habit P)
    (hE : ∀ π, 0 < E.weight π) (f g : P → ℝ) (π : P) :
    (extendedPolicyPosterior t E (fun p => (f p : EReal)) (fun p => (g p : EReal)) π).toReal =
      PrecisionFromObservation.posteriorPolicy t.beta E.weight g f π := by
  rw [toReal_posterior t E _ _ (fun p => EReal.coe_ne_bot _) (fun p => EReal.coe_ne_bot _)]
  have hw : ∀ j, weightOf (E.weight j) (f j : EReal) (g j : EReal) =
      E.weight j * Real.exp (-(f j)) := by
    intro j; simp [weightOf]
  have key : ∀ j, Real.exp (Real.log (E.weight j) - f j - g j / t.beta) =
      E.weight j * Real.exp (-(f j)) * Real.exp (-(policyPrecision t) * g j) := by
    intro j
    have : Real.log (E.weight j) - f j - g j / t.beta =
        Real.log (E.weight j) + -(f j) + -(policyPrecision t) * g j := by
      unfold policyPrecision; ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_log (hE j)]
  unfold PrecisionFromObservation.posteriorPolicy PrecisionFromObservation.softmax Z
  simp only [hw, key, EReal.toReal_coe]

/-- The same for the prior over policies. -/
theorem toReal_prior_eq_census (t : PolicyTemperature) (E : Habit P)
    (hE : ∀ π, 0 < E.weight π) (g : P → ℝ) (π : P) :
    (extendedPolicyPosterior t E (fun _ => 0) (fun p => (g p : EReal)) π).toReal =
      PrecisionFromObservation.priorPolicy t.beta E.weight g π := by
  have h0 : (fun _ : P => (0 : EReal)) = fun p => (((fun _ : P => (0 : ℝ)) p : ℝ) : EReal) := by
    funext p; simp
  rw [h0, toReal_posterior_eq_census t E hE (fun _ => 0) g π]
  unfold PrecisionFromObservation.posteriorPolicy PrecisionFromObservation.priorPolicy
  simp only [sub_zero]

end DarkTower.AIF.PrecisionCensus

namespace DarkTower.AIF.Trial

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.AIF.PrecisionCensus

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} [Nonempty (Policy U T)]

/-- **The two precision errors are equal** at a turn where `F` and `G` are
finite on every policy and the habit is positive on every policy. -/
theorem precisionError_eq_census (x : Trial S O U T) (o : ℕ → O) (β : PolicyTemperature)
    (t : ℕ) (f g : Policy U T → ℝ) (hF : ∀ π, x.freeEnergy o π t = (f π : EReal))
    (hG : ∀ π, x.expectedFreeEnergy o π t = (g π : EReal))
    (hE : ∀ π, 0 < x.gen.E.weight π) :
    x.precisionError o β t =
      PrecisionFromObservation.precisionError x.betaPrior.beta β.beta x.gen.E.weight g f := by
  have hFf : (fun p => x.freeEnergy o p t) = fun p => (f p : EReal) := funext hF
  have hGg : (fun p => x.expectedFreeEnergy o p t) = fun p => (g p : EReal) := funext hG
  unfold precisionError policyPosterior policyPrior
    PrecisionFromObservation.precisionError PrecisionFromObservation.expectedGChange
  rw [hFf, hGg]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [toReal_posterior_eq_census β x.gen.E hE f g π, toReal_prior_eq_census β x.gen.E hE g π,
    hG π, EReal.toReal_coe]

/-- **A temperature settles the turn exactly when it is a posterior
temperature in the older module's sense**, in the same case. -/
theorem precisionSettled_iff_census (x : Trial S O U T) (o : ℕ → O) (β : PolicyTemperature)
    (t : ℕ) (f g : Policy U T → ℝ) (hF : ∀ π, x.freeEnergy o π t = (f π : EReal))
    (hG : ∀ π, x.expectedFreeEnergy o π t = (g π : EReal))
    (hE : ∀ π, 0 < x.gen.E.weight π) :
    x.PrecisionSettled o β t ↔
      PrecisionFromObservation.IsPosteriorTemperature x.betaPrior.beta β.beta
        x.gen.E.weight g f := by
  unfold PrecisionSettled PrecisionFromObservation.IsPosteriorTemperature
  rw [precisionError_eq_census x o β t f g hF hG hE]
  exact ⟨fun h => ⟨β.beta_pos, h⟩, fun h => h.2⟩

end DarkTower.AIF.Trial
