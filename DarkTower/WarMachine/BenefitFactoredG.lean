import DarkTower.WarMachine.BenefitBelief

/-!
# The benefit rung as a factor of the hidden state

`BenefitBelief` stated R1 at outcome level, under a factorisation assumption. Here the
rung is part of the hidden state: a lane's hidden state `X` (token states, for the
cascade lanes) is paired with the rung of one benefit, so G is computed over
`X × Rung` by the same `CascadeEFE.totalG` both lanes already use.

* The joint initial belief is the lane's initial belief times R1's belief about the
  benefit (`jointInitial`); its rung marginal *is* R1 (`initial_rung_marginal`). This is
  the link the Lean lacked: G's starting belief over benefits is R1, for any lane.
* The joint transition moves the lane's state by the lane's own kernel and moves the
  rung by `climb θ` exactly when the lane's next state delivers (`delivers`), otherwise
  leaves it (`climb 0`). This is the one causal edge "deliverable produced → benefit
  climbs" in the transition B; the reliability θ is what the mission's causal models
  supply.
* `one_step_rung`: after one step the predicted rung is a mixture,
  `pD · predictRung + (1 − pD) · belief`, where `pD` is the predicted probability that
  the lane's next state delivers. The benefit moves in proportion to how likely the work
  is to deliver; work that cannot deliver leaves R1's prediction unchanged
  (`no_delivery_keeps_belief`).

One implementation: `jointInitial`, `jointTransition` and `jointObservation` take any
lane's kernels, so selection and execution differ only in what they pass in.
-/

namespace DarkTower.WarMachine.BenefitFactoredG

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.BenefitBelief

noncomputable section

variable {B X O : Type*} [Fintype X] [Fintype O]

/-- With reliability zero, `climb` is the identity on beliefs. -/
theorem push_climb_zero (q : ProbabilityKernel Unit Rung) (k : Rung) :
    (push q (climb 0 le_rfl zero_le_one)).mass () k = q.mass () k := by
  cases k <;> simp [push, climb, finiteKernel, sum_rung, Rung.up]

/-- The rung step: climb with reliability θ if the state delivers, else stay. -/
def rungStep (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (d : Bool) : ProbabilityKernel Rung Rung :=
  if d then climb θ h0 h1 else climb 0 le_rfl zero_le_one

/-- G's initial belief: the lane's belief about its own state, times R1's belief about
the benefit. -/
def jointInitial (q : ProbabilityKernel Unit X) (r : R1 B) (b : B) :
    ProbabilityKernel Unit (X × Rung) :=
  prodKernel q (belief r b)

/-- **G starts from R1.** The rung marginal of the joint initial belief is R1's belief. -/
theorem initial_rung_marginal (q : ProbabilityKernel Unit X) (r : R1 B) (b : B) (k : Rung) :
    ∑ x, (jointInitial q r b).mass () (x, k) = (belief r b).mass () k := by
  simp [jointInitial, ← Finset.sum_mul, kernel_sum q ()]

variable (delivers : X → Bool)

/-- The joint transition: the lane's kernel on its state; the rung climbs when the
next state delivers. -/
def jointTransition (bT : ProbabilityKernel X X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ProbabilityKernel (X × Rung) (X × Rung) :=
  finiteKernel
    (fun xk xk' => bT.mass xk.1 xk'.1 * (rungStep θ h0 h1 (delivers xk'.1)).mass xk.2 xk'.2)
    (fun _ _ => mul_nonneg (bT.nonnegative _ _) ((rungStep θ h0 h1 _).nonnegative _ _))
    (by
      intro xk
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, kernel_sum (rungStep θ h0 h1 _) xk.2, mul_one]
      exact kernel_sum bT xk.1)

/-- The joint observation: the lane's outcome, and the rung, observed as it is. -/
def jointObservation [DecidableEq Rung] (a : ProbabilityKernel X O) :
    ProbabilityKernel (X × Rung) (O × Rung) :=
  finiteKernel (fun xk ok => a.mass xk.1 ok.1 * (if ok.2 = xk.2 then 1 else 0))
    (fun _ _ => mul_nonneg (a.nonnegative _ _) (by split_ifs <;> norm_num))
    (by
      intro xk
      rw [Fintype.sum_prod_type]
      simp [kernel_sum a xk.1])

/-- G over the joint hidden state: the shared `CascadeEFE.totalG`. -/
def jointG (q : ProbabilityKernel Unit X) (r : R1 B) (b : B) (bT : ProbabilityKernel X X)
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a : ProbabilityKernel X O) (T : ℕ)
    (c : Fin T → ProbabilityKernel Unit (O × Rung))
    (h : ∀ t : Fin T, PreferenceRiskSeparation.riskAdmissible
      (push (prediction (jointInitial q r b) (jointTransition delivers bT θ h0 h1) (t.val + 1))
        (jointObservation a)) (c t)) : ℝ :=
  totalG (jointInitial q r b) (jointTransition delivers bT θ h0 h1) (jointObservation a) T c h

/-- The predicted probability that the lane's next state delivers. -/
def deliverProb (q : ProbabilityKernel Unit X) (bT : ProbabilityKernel X X) : ℝ :=
  ∑ x', if delivers x' then (push q bT).mass () x' else 0

/-- **The benefit moves in proportion to delivery.** After one step, the predicted rung
is `pD · predictRung + (1 − pD) · belief`. -/
theorem one_step_rung (q : ProbabilityKernel Unit X) (r : R1 B) (b : B)
    (bT : ProbabilityKernel X X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k' : Rung) :
    ∑ x', (push (jointInitial q r b) (jointTransition delivers bT θ h0 h1)).mass () (x', k') =
      deliverProb delivers q bT * (predictRung r b θ h0 h1).mass () k' +
        (1 - deliverProb delivers q bT) * (belief r b).mass () k' := by
  -- the joint step factorises: token prediction times the rung step on R1's belief
  have hfac : ∀ x', (push (jointInitial q r b) (jointTransition delivers bT θ h0 h1)).mass ()
      (x', k') = (push q bT).mass () x' *
        (push (belief r b) (rungStep θ h0 h1 (delivers x'))).mass () k' := by
    intro x'
    simp only [push, jointInitial, jointTransition, finiteKernel, prodKernel_mass,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro k _
    ring
  simp_rw [hfac]
  have hsplit : ∀ x', (push q bT).mass () x' *
      (push (belief r b) (rungStep θ h0 h1 (delivers x'))).mass () k' =
      (if delivers x' then (push q bT).mass () x' else 0) *
          (predictRung r b θ h0 h1).mass () k' +
        (if delivers x' then 0 else (push q bT).mass () x') * (belief r b).mass () k' := by
    intro x'
    by_cases hd : delivers x' = true
    · simp [hd, rungStep, predictRung]
    · simp only [Bool.not_eq_true] at hd
      simp [hd, rungStep, push_climb_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have htot : ∑ x', (if delivers x' then (0 : ℝ) else (push q bT).mass () x') =
      1 - deliverProb delivers q bT := by
    have h1' : ∑ x', (push q bT).mass () x' = 1 := kernel_sum _ ()
    unfold deliverProb
    rw [← h1', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x' _
    split_ifs <;> ring
  rw [htot]
  rfl

/-- Work that cannot deliver leaves R1's prediction for the benefit unchanged. -/
theorem no_delivery_keeps_belief (q : ProbabilityKernel Unit X) (r : R1 B) (b : B)
    (bT : ProbabilityKernel X X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hnone : deliverProb delivers q bT = 0) (k' : Rung) :
    ∑ x', (push (jointInitial q r b) (jointTransition delivers bT θ h0 h1)).mass () (x', k') =
      (belief r b).mass () k' := by
  rw [one_step_rung, hnone]; ring

/-- Work that surely delivers moves the benefit exactly as `predictRung` says. -/
theorem sure_delivery_climbs (q : ProbabilityKernel Unit X) (r : R1 B) (b : B)
    (bT : ProbabilityKernel X X) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hall : deliverProb delivers q bT = 1) (k' : Rung) :
    ∑ x', (push (jointInitial q r b) (jointTransition delivers bT θ h0 h1)).mass () (x', k') =
      (predictRung r b θ h0 h1).mass () k' := by
  rw [one_step_rung, hall]; ring

end
end DarkTower.WarMachine.BenefitFactoredG
