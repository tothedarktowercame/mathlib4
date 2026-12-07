import DarkTower.AIF.Terms
import DarkTower.WarMachine.PolicyExpectedFreeEnergy
import DarkTower.WarMachine.CascadeEFE

/-!
# Risk: the census entry and how the other definitions relate to it

Da Costa et al. 2020, eq. (42), second term, and the text after it
(`refs/dacosta2020.txt:1403`, `:1474`): "The risk term of (42) is the KL
divergence between predicted states following a particular policy and preferred
states"; the outcome form the modules use is eq. (44)
(`refs/dacosta2020.txt:1418–1423`, as cited by `PolicyHorizon.stepRisk`).

The census entry is `PolicyHorizon.stepRisk`, the term the census's
`expectedFreeEnergy` sums (decision: futon2
`holes/labs/wm-contract/CENSUS-decisions.md`). Two other modules define a
quantity called `risk`:

* `PolicyExpectedFreeEnergy.risk`, on a bare outcome vector, with
  `log p − log c` where the census writes `log (p / c)`;
* `CascadeEFE.risk`, on finite-support kernels, real-valued, defined only
  when the preference is admissible (positive wherever the prediction is).

This module proves the first equals the census entry on the predicted outcome,
and the second equals the first whenever it is defined.

The click's ranking does not use risk: it uses the want term
(`DarkTower.AIF.wantTerm`). Nothing here relates the want term to risk.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open scoped Classical

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-- Risk at step `n` of an action sequence against preference `C`: the census entry. -/
noncomputable def risk (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) (C : O → ℝ) : EReal :=
  stepRisk M σ n C

theorem risk_def (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) (C : O → ℝ) :
    risk M σ n C = stepRisk M σ n C := rfl

/-- `PolicyExpectedFreeEnergy.risk`, applied to the predicted outcome, is the
census risk. -/
theorem policyEFE_risk_eq (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) (C : O → ℝ) :
    PolicyExpectedFreeEnergy.risk (predictedOutcome M σ n) C = risk M σ n C := by
  unfold risk stepRisk PolicyExpectedFreeEnergy.risk
  by_cases h : ∃ o, 0 < predictedOutcome M σ n o ∧ C o = 0
  · have h' : PolicyExpectedFreeEnergy.Unsupported (predictedOutcome M σ n) C := h
    rw [if_pos h', if_pos h]
  · have h' : ¬ PolicyExpectedFreeEnergy.Unsupported (predictedOutcome M σ n) C := h
    rw [if_neg h', if_neg h]
    congr 1
    unfold PolicyExpectedFreeEnergy.finiteRisk
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hp : 0 < predictedOutcome M σ n o
    · have hC : C o ≠ 0 := fun hc => h ⟨o, hp, hc⟩
      rw [if_pos hp, if_pos hp, Real.log_div hp.ne' hC]
    · rw [if_neg hp, if_neg hp]

/-- An admissible preference is never unsupported. -/
theorem not_unsupported_of_admissible {Y : Type*} [Fintype Y]
    (q c : ProbabilityKernel Unit Y)
    (h : PreferenceRiskSeparation.riskAdmissible q c) :
    ¬ PolicyExpectedFreeEnergy.Unsupported (q.mass ()) (c.mass ()) := by
  rintro ⟨o, hpos, hzero⟩
  have hmem : o ∈ q.support () := by
    by_contra hnot
    exact hpos.ne' (q.mass_eq_zero_of_not_mem () o hnot)
  exact (h () o hmem hpos.ne').ne' hzero

/-- `CascadeEFE.risk`, where it is defined, is `PolicyExpectedFreeEnergy.risk`
on the kernels' masses. -/
theorem cascadeEFE_risk_eq {Y : Type*} [Fintype Y] (q c : ProbabilityKernel Unit Y)
    (h : PreferenceRiskSeparation.riskAdmissible q c) :
    ((CascadeEFE.risk q c h : ℝ) : EReal) =
      PolicyExpectedFreeEnergy.risk (q.mass ()) (c.mass ()) := by
  have hns := not_unsupported_of_admissible q c h
  unfold PolicyExpectedFreeEnergy.risk
  rw [if_neg hns]
  congr 1
  unfold CascadeEFE.risk PolicyExpectedFreeEnergy.finiteRisk
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold CascadeEFE.klTerm
  by_cases hp : 0 < q.mass () o
  · have hC : c.mass () o ≠ 0 := fun hc => hns ⟨o, hp, hc⟩
    rw [if_neg hp.ne', if_pos hp, Real.log_div hp.ne' hC]
  · have hz : q.mass () o = 0 := le_antisymm (not_lt.mp hp) (q.nonnegative () o)
    rw [if_pos hz, if_neg hp]

end DarkTower.AIF
