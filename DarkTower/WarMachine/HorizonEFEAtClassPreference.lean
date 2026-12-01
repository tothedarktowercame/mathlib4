import DarkTower.WarMachine.PolicyHorizon
import DarkTower.WarMachine.CTauClassPreference

/-!
# Horizon expected free energy at the class preference schedule

Friston et al. 2017 index preferences by future time,
`U_tau = ln P(o_tau)` (`refs/friston2017.txt:288-289`), and define policy
expected free energy as `G(pi) = sum_tau G(pi,tau)`
(`refs/friston2017.txt:478-499`).  The last line is outcome risk plus expected
ambiguity at that same `tau` (`refs/friston2017.txt:495-501`).  Da Costa et al.
2020 write the outcome-risk term as
`(A s^pi_tau) . (log (A s^pi_tau) - log C)` (eq. 44,
`refs/dacosta2020.txt:1418-1423`).

This module uses one `T` both as the length of `PolicyHorizon.horizonEFE` and
as the terminal index of `CTauClassPreference.classPreference`.  It works at
the class carrier `ForwardModel S EndingClass U`.  Lean currently has no
general classifier from `Finset V` to `EndingClass`, so this result is not yet
joined to the token-outcome rollout in `Proof2`.
-/

namespace DarkTower.WarMachine.HorizonEFEAtClassPreference

open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.CTauClassPreference
open scoped Classical

noncomputable section

variable {S U : Type*} [Fintype S] [DecidableEq S]

/-- The class preference schedule, cast from exact rational mass to real
mass for `PolicyHorizon.horizonEFE`. -/
def classSchedule (T : ℕ) : ℕ → EndingClass → ℝ :=
  fun τ c => (classPreference T τ c : ℝ)

/-- Horizon expected free energy whose preference changes from the waiting
point mass to the terminal class preference at the same depth `T`. -/
def horizonEFEAtClassPreference (M : ForwardModel S EndingClass U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) : EReal :=
  PolicyHorizon.horizonEFE M hT π (classSchedule T)

/-- The wrapper is definitionally the class schedule supplied to horizon EFE. -/
theorem horizonEFEAtClassPreference_eq (M : ForwardModel S EndingClass U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) :
    horizonEFEAtClassPreference M hT π =
      PolicyHorizon.horizonEFE M hT π (classSchedule T) := rfl

/-- At the shared depth `T`, the schedule is exactly the terminal preference. -/
theorem classSchedule_terminal (T : ℕ) (c : EndingClass) :
    classSchedule T T c = (terminalPreference c : ℝ) := by
  simp [classSchedule, classPreference]

/-- Every earlier step uses exactly the waiting point mass. -/
theorem classSchedule_before (T n : ℕ) (h : n < T) (c : EndingClass) :
    classSchedule T n c = (waitingPreference c : ℝ) := by
  rw [classSchedule, before_horizon_all_mass_waiting T n h]

/-- Risk is zero when both the predicted class row and the scheduled
preference are the waiting point mass. -/
theorem stepRisk_waiting_zero (M : ForwardModel S EndingClass U)
    (σ : ℕ → U) (n T : ℕ) (hn : n < T)
    (hpred : ∀ c, predictedOutcome M σ n c = (waitingPreference c : ℝ)) :
    stepRisk M σ n (classSchedule T n) = 0 := by
  unfold stepRisk
  have hsched : classSchedule T n = fun c => (waitingPreference c : ℝ) := by
    funext c
    exact classSchedule_before T n hn c
  rw [hsched]
  rw [if_neg]
  · simp [hpred, waitingPreference]
  · push Not
    intro c hc
    cases c <;> simp_all [waitingPreference]

/-- If every predicted class row before `T` is the waiting point mass, all
pre-terminal risks vanish.  The horizon value is therefore the step-`T` risk
against the terminal preference plus ambiguity at every step `1..T`. -/
theorem horizonEFEAtClassPreference_collapse
    (M : ForwardModel S EndingClass U) {T : ℕ} (hT : 0 < T)
    (π : Fin T → U)
    (hwaiting : ∀ (i : Fin T), i.val + 1 < T → ∀ c,
      predictedOutcome M (policySeq hT π) (i.val + 1) c =
        (waitingPreference c : ℝ)) :
    horizonEFEAtClassPreference M hT π =
      stepRisk M (policySeq hT π) T (fun c => (terminalPreference c : ℝ)) +
        ∑ i : Fin T,
          (stepAmbiguity M (policySeq hT π) (i.val + 1) : EReal) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  unfold horizonEFEAtClassPreference PolicyHorizon.horizonEFE stepTerm
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hprefix : (∑ i : Fin n,
      stepRisk M (policySeq (Nat.succ_pos n) π) (i.castSucc.val + 1)
        (classSchedule (n + 1) (i.castSucc.val + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply stepRisk_waiting_zero
    · simp
    · exact hwaiting i.castSucc (by simp) 
  rw [hprefix, zero_add]
  simp only [Fin.val_last]
  apply congrArg (stepRisk M (policySeq hT π) (n + 1))
  funext c
  exact classSchedule_terminal (n + 1) c

/-- A one-state model whose observation is certainly `focused` at every
step.  At a pre-terminal step this conflicts with the waiting preference. -/
def offWaitingModel : ForwardModel Unit EndingClass Unit where
  B _ _ _ := 1
  B_nonneg := by intros; norm_num
  B_rowsum := by intros; simp
  A _ c := if c = .focused then 1 else 0
  A_nonneg := by intros; split_ifs <;> norm_num
  A_colsum := by intro; simp
  q₀ _ := 1
  q₀_nonneg := by intros; norm_num
  q₀_sum := by simp

/-- The pre-terminal risk need not be zero: in `offWaitingModel`, step one of
a depth-two horizon predicts `focused`, where the waiting preference has zero
mass, so its risk is infinite. -/
theorem offWaitingModel_preterminal_risk_top :
    stepRisk offWaitingModel (fun _ => ()) 1 (classSchedule 2 1) = ⊤ := by
  unfold stepRisk
  rw [if_pos]
  exact ⟨.focused, by norm_num [predictedOutcome, rolloutState, offWaitingModel],
    by norm_num [classSchedule, classPreference, waitingPreference]⟩

#print axioms classSchedule
#print axioms horizonEFEAtClassPreference
#print axioms horizonEFEAtClassPreference_eq
#print axioms classSchedule_terminal
#print axioms classSchedule_before
#print axioms stepRisk_waiting_zero
#print axioms horizonEFEAtClassPreference_collapse
#print axioms offWaitingModel
#print axioms offWaitingModel_preterminal_risk_top

end

end DarkTower.WarMachine.HorizonEFEAtClassPreference
