import DarkTower.AIF.Terms

/-!
# Ambiguity: the census entry

Da Costa et al. 2020, eq. (42), first term and the text after it
(`refs/dacosta2020.txt:1403`, `:1428`): "The ambiguity term of (42) is
`E_{Q(s_τ|π)} [H[P(o_τ|s_τ)]]`": the expected entropy of the likelihood under
the predicted state.

The census entry is `PolicyHorizon.stepAmbiguity`, the term the census's
`expectedFreeEnergy` sums (decision: futon2
`holes/labs/wm-contract/CENSUS-decisions.md`).
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-- Ambiguity at step `n` of an action sequence: the census entry. -/
noncomputable def ambiguity (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) : ℝ :=
  stepAmbiguity M σ n

theorem ambiguity_def (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    ambiguity M σ n = stepAmbiguity M σ n := rfl

/-- Written out: the expected entropy of the likelihood under the predicted state. -/
theorem ambiguity_eq (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    ambiguity M σ n =
      ∑ s, rolloutState M σ n s * -(∑ o, M.A s o * Real.log (M.A s o)) := rfl

end DarkTower.AIF
