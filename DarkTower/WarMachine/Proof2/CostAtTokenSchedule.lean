import DarkTower.WarMachine.Proof2.CostAtSchedule
import DarkTower.WarMachine.TokenPreferenceSchedule

/-!
# Outcome risk at the token preference schedule

Friston et al. 2017 indexes preferences by future time: `U_τ = ln P(o_τ)`
(`refs/friston2017.txt:288-290`), and equation 2.5 writes `G(π) = Σ_τ G(π,τ)`
with the per-step risk `D[Q(o_τ|π) ‖ P(o_τ)]` (`refs/friston2017.txt:483-500`).
Da Costa et al. 2020 equation 44 gives the outcome-form risk
`(A s^π_τ) · (log (A s^π_τ) − log C)` (`refs/dacosta2020.txt:1418-1423`).

This module instantiates the scheduled outcome risk
(`Proof2/CostAtSchedule.machineOutcomeRiskAtSchedule`, which takes the
schedule `C` as a parameter and constructs none) at the token preference
schedule `TokenPreferenceSchedule.tokenPreferenceSchedule` — the consumer
bound to the carrier built in that module.  It proves the two placement
collapse facts: under `everyStep` the schedule is constant, and under
`terminal` the value at the horizon equals the every-step value.  A
placement-difference bad case at the level of risks would need a fixture
machine model with outcome type `Finset V`; none exists in the tree, so no
such bad case is delivered here.

This module is a mathematical model, not a correspondence claim about the
live machine.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.CostAtTokenSchedule

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.OutcomeRiskKL
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open DarkTower.WarMachine.Proof2.OutcomeRiskAtMachine
open DarkTower.WarMachine.Proof2.CostAtSchedule

noncomputable section

variable {S U PolicyIndex V : Type*} [Fintype S] [DecidableEq S]
  [LinearOrder U] [DecidableEq PolicyIndex] [Fintype V] [DecidableEq V]

/-- Two probability kernels with equal supports and equal masses are equal;
the proof fields are equal by proof irrelevance. -/
private theorem kernel_congr {X : Type*}
    (k₁ k₂ : ProbabilityKernel Unit X)
    (hs : k₁.support = k₂.support) (hm : k₁.mass = k₂.mass) : k₁ = k₂ := by
  obtain ⟨sup₁, mass₁, _, _, _, _⟩ := k₁
  obtain ⟨sup₂, mass₂, _, _, _, _⟩ := k₂
  cases hs
  cases hm
  rfl

/-- Equal members give equal carrier distributions: the carrier depends on
the schedule and the step only through the member. -/
theorem tokenPreferenceDistribution_congr (s₁ s₂ : PreferenceSchedule V)
    (v : Vertex) {τ₁ τ₂ : ℕ}
    (h : ∀ o, tokenPreferenceMember s₁ τ₁ o = tokenPreferenceMember s₂ τ₂ o) :
    tokenPreferenceDistribution s₁ v τ₁ = tokenPreferenceDistribution s₂ v τ₂ := by
  apply kernel_congr
  · rfl
  · funext u x
    show massAt s₁ v τ₁ x = massAt s₂ v τ₂ x
    by_cases hx : x.1 = v
    · simp only [massAt, if_pos hx, h x.2]
    · simp only [massAt, if_neg hx]

/-- Equal members give equal schedule carriers at the two steps. -/
theorem tokenPreferenceSchedule_congr (s₁ s₂ : PreferenceSchedule V)
    (v : Vertex) (τ₁ τ₂ : ℕ)
    (h : ∀ o, tokenPreferenceMember s₁ τ₁ o = tokenPreferenceMember s₂ τ₂ o) :
    tokenPreferenceSchedule s₁ v τ₁ = tokenPreferenceSchedule s₂ v τ₂ :=
  tokenPreferenceDistribution_congr s₁ s₂ v h

/-- Under `everyStep`, the member is the weighted preference at every step,
so it is the same at any two steps. -/
theorem tokenPreferenceMember_congr_of_everyStep (s : PreferenceSchedule V)
    (h : s.placement = .everyStep) (τ₁ τ₂ : ℕ) (o : Finset V) :
    tokenPreferenceMember s τ₁ o = tokenPreferenceMember s τ₂ o := by
  rw [tokenPreferenceMember_eq, tokenPreferenceMember_eq,
    if_pos (Or.inl h), if_pos (Or.inl h)]

/-- At the horizon, terminal placement reads the weighted preference, exactly
as every-step placement of the same spec does. -/
theorem tokenPreferenceMember_congr_of_terminal_at_horizon
    (s : PreferenceSchedule V) (_h : s.placement = .terminal)
    {τ : ℕ} (hτ : τ = s.horizon) (o : Finset V) :
    tokenPreferenceMember s τ o =
      tokenPreferenceMember ⟨s.spec, s.horizon, .everyStep⟩ τ o := by
  rw [tokenPreferenceMember_eq, tokenPreferenceMember_eq,
    if_pos (Or.inr hτ), if_pos (Or.inl rfl)]

/-- The scheduled outcome risk at the token preference schedule: the general
consumer of `CostAtSchedule` at the carrier of `TokenPreferenceSchedule`. -/
def machineOutcomeRiskAtTokenSchedule
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (s : PreferenceSchedule V) :
    Except (OutcomeRiskAbsence PolicyIndex) EReal :=
  machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ
    (tokenPreferenceSchedule s v)

/-- The token-scheduled risk is definitionally the scheduled risk at the
token preference schedule. -/
theorem machineOutcomeRiskAtTokenSchedule_eq
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (s : PreferenceSchedule V) :
    machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ s =
      machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ
        (tokenPreferenceSchedule s v) := rfl

/-- Every-step collapse: under `everyStep` the schedule is the constant
distribution, so the token-scheduled risk is the risk against the single
distribution `tokenPreferenceDistribution s v 0` at every `τ`.  Stated
through `machineOutcomeRiskAtSchedule` at the constant schedule;
`machineOutcomeRiskAtSchedule_constant` does not apply because no `Reading`
fixture produces this distribution. -/
theorem machineOutcomeRiskAtTokenSchedule_everyStep
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (s : PreferenceSchedule V) (h : s.placement = .everyStep) :
    machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ s =
      machineOutcomeRiskAtSchedule M inputsAt world obs t T π plan v τ
        (fun _ => tokenPreferenceDistribution s v 0) := by
  have hd : tokenPreferenceSchedule s v τ.val =
      tokenPreferenceDistribution s v 0 :=
    tokenPreferenceSchedule_congr s s v τ.val 0
      (fun o => tokenPreferenceMember_congr_of_everyStep s h τ.val 0 o)
  unfold machineOutcomeRiskAtTokenSchedule machineOutcomeRiskAtSchedule
  rw [hd]

/-- Terminal placement at the horizon: the token-scheduled risk equals the
every-step value for the same spec at that `τ`. -/
theorem machineOutcomeRiskAtTokenSchedule_terminal_at_horizon
    (M : ForwardModel S (Finset V) U)
    (inputsAt : ℕ → (S → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (v : Vertex) (τ : Fin (T + 1))
    (s : PreferenceSchedule V) (h : s.placement = .terminal)
    (hτ : τ.val = s.horizon) :
    machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ s =
      machineOutcomeRiskAtTokenSchedule M inputsAt world obs t T π plan v τ
        ⟨s.spec, s.horizon, .everyStep⟩ := by
  have hd : tokenPreferenceSchedule s v τ.val =
      tokenPreferenceSchedule ⟨s.spec, s.horizon, .everyStep⟩ v τ.val :=
    tokenPreferenceSchedule_congr s ⟨s.spec, s.horizon, .everyStep⟩ v τ.val τ.val
      (fun o => tokenPreferenceMember_congr_of_terminal_at_horizon s h hτ o)
  unfold machineOutcomeRiskAtTokenSchedule machineOutcomeRiskAtSchedule
  rw [hd]

#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.kernel_congr
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.tokenPreferenceDistribution_congr
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.tokenPreferenceSchedule_congr
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.tokenPreferenceMember_congr_of_everyStep
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.tokenPreferenceMember_congr_of_terminal_at_horizon
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.machineOutcomeRiskAtTokenSchedule
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.machineOutcomeRiskAtTokenSchedule_eq
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.machineOutcomeRiskAtTokenSchedule_everyStep
#print axioms DarkTower.WarMachine.Proof2.CostAtTokenSchedule.machineOutcomeRiskAtTokenSchedule_terminal_at_horizon

end
end DarkTower.WarMachine.Proof2.CostAtTokenSchedule
