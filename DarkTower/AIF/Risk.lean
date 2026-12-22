import DarkTower.AIF.Terms

/-!
# Risk: the census entry

Da Costa et al. 2020, eq. (42), second term, and the text after it
(`refs/dacosta2020.txt:1403`, `:1474`): "The risk term of (42) is the KL
divergence between predicted states following a particular policy and preferred
states"; the outcome form the modules use is eq. (44)
(`refs/dacosta2020.txt:1418–1423`, as cited by `PolicyHorizon.stepRisk`).

The census entry is `PolicyHorizon.stepRisk`, the term the census's
`expectedFreeEnergy` sums (decision: futon2
`holes/labs/wm-contract/CENSUS-decisions.md`).
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.AIF.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open scoped Classical

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-- Risk at step `n` of an action sequence against preference `C`: the census entry. -/
noncomputable def risk (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) (C : O → ℝ) : EReal :=
  stepRisk M σ n C

theorem risk_def (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) (C : O → ℝ) :
    risk M σ n C = stepRisk M σ n C := rfl

end DarkTower.AIF
