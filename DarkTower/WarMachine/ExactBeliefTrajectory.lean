import DarkTower.AIF.ExactBeliefTrajectory
import DarkTower.WarMachine.BeliefTrajectory
import DarkTower.WarMachine.PolicyVariationalFreeEnergy
import DarkTower.WarMachine.TokenState
import DarkTower.WarMachine.CascadeTransition
import DarkTower.WarMachine.TokenObservation

/-! The generic exact-belief development is in `DarkTower.AIF.ExactBeliefTrajectory`.
This module exports its generic names and retains the WarMachine token adapter. -/

namespace DarkTower.WarMachine.ExactBeliefTrajectory

export DarkTower.AIF.ExactBeliefTrajectory (predictedState observationProbability exactUpdate
  predictedState_nonneg predictedState_sum exactUpdate_dist exactUpdate_eq_none_iff
  exactUpdate_minimises_vfe exactUpdate_vfe_le exactUpdate_eq_meanField_observed exactBeliefAt
  exactBeliefAt_succ exactBeliefAt_dist exactBeliefAt_congr fixture_exact_accepts)

/-! ## Over the approved carriers (P2–P5)

The same trajectory with the approved carriers: states are token sets (`TokenState`),
`q₀` is the observed token set (P4, `observedBelief`), transitions are cascade kernels
indexed by precedence list (P3, `CascadeTransition.cascadeKernel`), and observation is
per-token adjudication (P5, `TokenObservation.tokenLikelihood`). -/

section TokenCarriers

open DarkTower.WarMachine.TokenState DarkTower.WarMachine.CascadeTransition
  DarkTower.WarMachine.TokenObservation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The stored belief over token states: `μ_0` is the observed token set `s₀`, and the
cascade `plans t` with observation `o (t+1)` produces `μ_{t+1}`. -/
noncomputable def tokenBeliefAt (r : AdjudicationRates V) (s₀ : TokenState V)
    (plans : ℕ → List (InterpretedPattern V)) (o : ℕ → Finset V) :
    ℕ → Option (TokenState V → ℝ) :=
  exactBeliefAt (fun s ob => tokenLikelihood r s ob) (fun p s s' => cascadeKernel p s s')
    (observedBelief s₀) plans o

/-- Every stored token-state belief is a distribution; the hypotheses are discharged by
the carriers' own theorems. -/
theorem tokenBeliefAt_dist (r : AdjudicationRates V) (s₀ : TokenState V)
    (plans : ℕ → List (InterpretedPattern V)) (o : ℕ → Finset V) (t : ℕ)
    {s : TokenState V → ℝ} (h : tokenBeliefAt r s₀ plans o t = some s) :
    (∀ x, 0 ≤ s x) ∧ ∑ x, s x = 1 :=
  exactBeliefAt_dist _ _ _ _ _ (fun x ob => tokenLikelihood_nonneg r x ob)
    (fun p x y => cascadeKernel_nonneg p x y) (observedBelief_nonneg s₀) (observedBelief_sum s₀)
    t h

/-- From the observed token set, the first stored belief is the same under exact Bayes
and under eq. 4.13's mean-field update. -/
theorem tokenBeliefAt_one_eq_meanField (r : AdjudicationRates V) (s₀ : TokenState V)
    (plans : ℕ → List (InterpretedPattern V)) (o : ℕ → Finset V) :
    tokenBeliefAt r s₀ plans o 1
      = BeliefTrajectory.beliefUpdate (fun s ob => tokenLikelihood r s ob)
          (fun s s' => cascadeKernel (plans 0) s s') (o 1) (observedBelief s₀) := by
  simp only [tokenBeliefAt, exactBeliefAt_succ, exactBeliefAt, Option.bind_some]
  exact exactUpdate_eq_meanField_observed _ _ _ s₀

end TokenCarriers

end DarkTower.WarMachine.ExactBeliefTrajectory
