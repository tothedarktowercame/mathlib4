import DarkTower.WarMachine.Proof2.RolloutAtCandidate
import DarkTower.WarMachine.Proof2.StateRolloutAtCandidate
import DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate

/-!
# Candidate rollout rows at the policy horizon

Friston et al. 2017 states `G(π) = Σ_τ G(π,τ)` and defines each future-time
term using `Q(s_τ|π)` (`refs/friston2017.txt:481-501`).  Parr et al. 2022 says
that policies influence trajectories of states which influence outcomes
(`refs/parr2022.txt:12494-12502`) and factorises the policy-conditioned state
trajectory over `τ` (`refs/parr2022.txt:12518-12529`).

Here the horizon `T` is exactly the length of that predicted sequence.  This
module does not define another rollout: it proves that the rows returned by
the candidate rollout are the rows read by `PolicyHorizon.horizonEFE` for the
same depth-`T` policy, and that extending the depth preserves the old prefix.
-/

namespace DarkTower.WarMachine.Proof2.RolloutAtHorizonCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.RolloutAtCandidate
open DarkTower.WarMachine.Proof2.StateRolloutAtCandidate
open DarkTower.WarMachine.Proof2.HorizonEFEAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- A successful candidate outcome rollout has exactly the future rows read
by the depth-`T` horizon policy. -/
theorem machineRolloutAtCandidate_eq_horizonRows
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) {T : ℕ} (hT : 0 < T)
    (policy : Fin T → U) (π : PolicyIndex) (plan : PolicyIndex → ℕ → U)
    (hplan : ∀ n (hn : n < T), plan π n = policy ⟨n, hn⟩)
    (f : Fin (T + 1) → Finset V → ℝ)
    (hrun : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f) :
    ∃ k μ, ∃ hd : (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1,
      machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ ∧
      ∀ (i : Fin T) o, f i.succ o = predictedOutcome
        (withBelief (machineModel M k patternsOf) μ hd.1 hd.2)
        (policySeq hT policy) (i.val + 1) o := by
  obtain ⟨k, μ, hd, hk, hμ, hf⟩ := machineRolloutAtCandidate_fromTrajectory
    records classOf kindOf M patternsOf inputsAt world obs t T π plan f hrun
  refine ⟨k, μ, hd, hk, hμ, fun i o => ?_⟩
  rw [hf]
  unfold predictedOutcome
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply congrFun (rolloutState_congr _ (i.val + 1) ?_) s
  intro n hn
  have hnT : n < T := lt_of_lt_of_le hn (Nat.succ_le_iff.mp i.isLt)
  rw [hplan n hnT, policySeq_lt hT policy n hnT]

/-- On simultaneous successful arms, trajectory-bound horizon EFE is the sum
of risk and ambiguity computed from the very state and outcome rows returned
by the candidate rollouts. -/
theorem machineHorizonEFEAtTrajectory_eq_rolloutRows
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) {T : ℕ} (hT : 0 < T)
    (policy : Fin T → U) (C : ℕ → Finset V → ℝ)
    (π : PolicyIndex) (plan : PolicyIndex → ℕ → U)
    (hplan : ∀ n (hn : n < T), plan π n = policy ⟨n, hn⟩)
    (states outcomes : Fin (T + 1) → Finset V → ℝ) (x : EReal)
    (hstate : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok states)
    (houtcome : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok outcomes)
    (horizon : machineHorizonEFEAtTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t hT policy C = .ok x) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      x = ∑ i : Fin T,
        ((if ∃ o, 0 < outcomes i.succ o ∧ C (i.val + 1) o = 0 then (⊤ : EReal)
          else (↑(∑ o, if 0 < outcomes i.succ o then
            outcomes i.succ o * Real.log (outcomes i.succ o / C (i.val + 1) o)
            else 0) : EReal)) +
         (↑(∑ s, states i.succ s *
           (-∑ o, tokenLikelihood k.rates s o * Real.log (tokenLikelihood k.rates s o))) : EReal)) := by
  obtain ⟨k, μ, hd, hk, hμ, hout⟩ :=
    machineRolloutAtCandidate_eq_horizonRows records classOf kindOf M patternsOf
      inputsAt world obs t hT policy π plan hplan outcomes houtcome
  obtain ⟨ks, μs, hds, hks, hμs, hstates⟩ :=
    machineStateRolloutAtCandidate_fromTrajectory records classOf kindOf M patternsOf
      inputsAt world obs t T π plan states hstate
  rw [hk] at hks
  cases hks
  rw [hμ] at hμs
  cases hμs
  have hhd : hds = hd := Subsingleton.elim _ _
  subst hds
  have hsrow : ∀ (i : Fin T) s, states i.succ s =
      rolloutState (withBelief (machineModel M k patternsOf) μ hd.1 hd.2)
        (policySeq hT policy) (i.val + 1) s := by
    intro i s
    rw [hstates]
    apply congrFun (rolloutState_congr _ (i.val + 1) ?_) s
    intro n hn
    have hnT : n < T := lt_of_lt_of_le hn (Nat.succ_le_iff.mp i.isLt)
    rw [hplan n hnT, policySeq_lt hT policy n hnT]
  have hrel := machineHorizonEFEAtTrajectory_eq records classOf kindOf M patternsOf
    inputsAt world obs t hT policy C k μ hk hμ
  have hx : x = PolicyHorizon.horizonEFE
      (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) hT policy C := by
    rw [horizon] at hrel
    simpa [machineHorizonEFEAtCandidate, hk, machineHorizonEFE, Except.mapError] using hrel
  refine ⟨k, hk, ?_⟩
  calc
    x = PolicyHorizon.horizonEFE
        (withBelief (machineModel M k patternsOf) μ hd.1 hd.2) hT policy C := hx
    _ = _ := by
      unfold PolicyHorizon.horizonEFE PolicyHorizon.stepTerm
        PolicyHorizon.stepRisk PolicyHorizon.stepAmbiguity PolicyHorizon.rowEntropy
      apply Finset.sum_congr rfl
      intro i _
      simp only [← hout i, ← hsrow i]
      rfl

/-- Increasing the requested depth by one does not alter any outcome row in
the old `0..T` prefix. -/
theorem machineRolloutAtCandidate_prefix_stable
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U)
    (f : Fin (T + 1) → Finset V → ℝ)
    (g : Fin (T + 2) → Finset V → ℝ)
    (hf : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T π plan = .ok f)
    (hg : machineRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t (T + 1) π plan = .ok g) :
    ∀ τ : Fin (T + 1), f τ = g τ.castSucc := by
  obtain ⟨k, μ, hd, hk, hμ, hfr⟩ := machineRolloutAtCandidate_fromTrajectory
    records classOf kindOf M patternsOf inputsAt world obs t T π plan f hf
  obtain ⟨k', μ', hd', hk', hμ', hgr⟩ := machineRolloutAtCandidate_fromTrajectory
    records classOf kindOf M patternsOf inputsAt world obs t (T + 1) π plan g hg
  rw [hk] at hk'
  cases hk'
  rw [hμ] at hμ'
  cases hμ'
  have hhd : hd' = hd := Subsingleton.elim _ _
  subst hd'
  intro τ
  funext o
  rw [hfr, hgr]
  change predictedOutcome _ _ τ.val o = predictedOutcome _ _ τ.val o
  rfl

end

#print axioms machineRolloutAtCandidate_eq_horizonRows
#print axioms machineHorizonEFEAtTrajectory_eq_rolloutRows
#print axioms machineRolloutAtCandidate_prefix_stable

end DarkTower.WarMachine.Proof2.RolloutAtHorizonCandidate
