import DarkTower.AIF.Turn
import DarkTower.AIF.Received

/-!
# Perception and free energy along a run in which some steps receive nothing

`Trial.beliefUnder` and `Trial.stepFreeEnergy` (`Turn.lean`) take an outcome at
every step. Here the run is a stream of `Received O` (`Received.lean`), over a
model whose outcome type is `Option O` (`none` is "could not say").

## The convention

A step at which nothing was received is a **missing observation that does not
depend on the state**. It is not a modelled null outcome.

* Friston et al. 2017 eq. 2.4 (`refs/friston2017.txt:440-462`) and Da Costa et
  al. 2020 eqs. 5-6 (`refs/dacosta2020.txt:536-568`): the likelihood (accuracy)
  terms of `F` run over the observed steps only; the state and transition
  terms run over every step.
* So at such a step the likelihood is 1 in every state
  (`softLikelihood_nothing`), the belief is the predicted one
  (`softUpdate_nothing`), and the step's free energy is
  `variationalFreeEnergy (fun _ => 1) prior prior = 0`: accuracy 0 because the
  likelihood is 1, complexity 0 because the belief equals the prior
  (`stepFreeEnergyReceived_nothing`).
* A policy that already has no belief stays at `⊤`
  (`stepFreeEnergyReceived_of_none`), as in `Turn.lean`.
* Policies still differ after such a step, through the priors their own
  transitions give at later observed steps.
* What a policy is expected to bring stays in `G`. `G` is not put in this
  slot; that would count it twice.
* A modelled null outcome is a different thing: it has its own row of `A` and
  in general a nonzero `F` (Smith et al. 2022). Here that is
  `Received.couldNotSay`, which `outcome` sends to the model outcome `none`.

`beliefUnderReceived_said`, `stepFreeEnergyReceived_said`: on a run in which
every step received an outcome these are `beliefUnder` and `stepFreeEnergy`.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.PolicyVariationalFreeEnergy (qsupport)

/-- The model outcome a receipt carries, `none` when nothing was received. -/
def Received.outcome {O : Type*} : Received O → Option (Option O)
  | .said o => some (some o)
  | .couldNotSay => some none
  | .nothing => none

theorem Received.outcome_eq_none_iff {O : Type*} (r : Received O) :
    r.outcome = none ↔ r = .nothing := by
  cases r <;> simp [Received.outcome]

/-- **With likelihood 1 and the belief equal to the prior, free energy is 0.** -/
theorem variationalFreeEnergy_one_self {S : Type*} [Fintype S] (p : S → ℝ) :
    variationalFreeEnergy (fun _ => 1) p p = 0 := by
  unfold variationalFreeEnergy PolicyVariationalFreeEnergy.variationalFreeEnergy
  have h : ¬ ∃ s, 0 < p s ∧ (1 : ℝ) * p s = 0 := by
    rintro ⟨s, hs, h0⟩
    rw [one_mul] at h0
    exact hs.ne' h0
  rw [if_neg h]
  simp

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-- The belief a transition predicts from a belief. -/
noncomputable def predictedBelief (M : ForwardModel S (Option O) U) (u : U) (s : Belief S) :
    Belief S :=
  ⟨predictedState (M.B u) s.p,
    predictedState_nonneg (M.B u) s.p (M.B_nonneg u) s.nonneg,
    predictedState_sum (M.B u) s.p (M.B_rowsum u) s.sum_one⟩

namespace Trial

variable {T : ℕ} (x : Trial S (Option O) U T) (r : ℕ → Received O)

/-- The likelihood a step is read through: the outcome's row of `A`, and 1 in
every state when nothing was received. -/
def likelihoodReceived (t : ℕ) : S → ℝ :=
  match (r t).outcome with
  | some o => fun z => x.gen.model.A z o
  | none => fun _ => 1

/-- **Perception over receipts**: as `beliefUnder`, except that a step at
which nothing was received leaves the belief at the predicted one. -/
noncomputable def beliefUnderReceived (π : Policy U T) : ℕ → Option (Belief S)
  | 0 =>
    match (r 0).outcome with
    | some o => bayesUpdate x.gen.model noTransition noTransition_nonneg o
        (initialBeliefAsBelief x.gen.model)
    | none => some (initialBeliefAsBelief x.gen.model)
  | t + 1 => (beliefUnderReceived π t).bind fun s =>
    match (r (t + 1)).outcome with
    | some o => bayesUpdate x.gen.model (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) o s
    | none => some (predictedBelief x.gen.model (x.actionAt π t) s)

/-- One summand of `F(π)` over receipts. `⊤` where `π` has no belief. -/
noncomputable def stepFreeEnergyReceived (π : Policy U T) : ℕ → EReal
  | 0 =>
    match x.beliefUnderReceived r π 0 with
    | some s' => variationalFreeEnergy (x.likelihoodReceived r 0)
        (predictedState noTransition x.gen.model.q₀) s'.p
    | none => ⊤
  | t + 1 =>
    match x.beliefUnderReceived r π t, x.beliefUnderReceived r π (t + 1) with
    | some s, some s' => variationalFreeEnergy (x.likelihoodReceived r (t + 1))
        (predictedState (x.gen.model.B (x.actionAt π t)) s.p) s'.p
    | _, _ => ⊤

/-- **F(π)** over the receipts `r 0 … r t`. -/
noncomputable def freeEnergyReceived (π : Policy U T) : ℕ → EReal
  | 0 => x.stepFreeEnergyReceived r π 0
  | t + 1 => freeEnergyReceived π t + x.stepFreeEnergyReceived r π (t + 1)

/-! ## A step at which nothing was received -/

theorem beliefUnderReceived_nothing_zero (π : Policy U T) (h : r 0 = .nothing) :
    x.beliefUnderReceived r π 0 = some (initialBeliefAsBelief x.gen.model) := by
  simp [beliefUnderReceived, h, Received.outcome]

/-- **Nothing received: the belief is the one the policy's transition
predicts.** -/
theorem beliefUnderReceived_nothing_succ (π : Policy U T) (t : ℕ) {s : Belief S}
    (h : r (t + 1) = .nothing) (hs : x.beliefUnderReceived r π t = some s) :
    x.beliefUnderReceived r π (t + 1) =
      some (predictedBelief x.gen.model (x.actionAt π t) s) := by
  simp [beliefUnderReceived, h, hs, Received.outcome]

theorem stepFreeEnergyReceived_nothing_zero (π : Policy U T) (h : r 0 = .nothing) :
    x.stepFreeEnergyReceived r π 0 = 0 := by
  simp only [stepFreeEnergyReceived, x.beliefUnderReceived_nothing_zero r π h,
    likelihoodReceived, h, Received.outcome, predictedState_noTransition]
  exact variationalFreeEnergy_one_self _

/-- **Nothing received: the step adds 0 to `F(π)`**, for every policy that
has a belief at the step before. -/
theorem stepFreeEnergyReceived_nothing_succ (π : Policy U T) (t : ℕ) {s : Belief S}
    (h : r (t + 1) = .nothing) (hs : x.beliefUnderReceived r π t = some s) :
    x.stepFreeEnergyReceived r π (t + 1) = 0 := by
  simp only [stepFreeEnergyReceived, hs, x.beliefUnderReceived_nothing_succ r π t h hs,
    likelihoodReceived, h, Received.outcome]
  exact variationalFreeEnergy_one_self _

theorem freeEnergyReceived_nothing_succ (π : Policy U T) (t : ℕ) {s : Belief S}
    (h : r (t + 1) = .nothing) (hs : x.beliefUnderReceived r π t = some s) :
    x.freeEnergyReceived r π (t + 1) = x.freeEnergyReceived r π t := by
  simp [freeEnergyReceived, x.stepFreeEnergyReceived_nothing_succ r π t h hs]

/-! ## A policy with no belief -/

theorem beliefUnderReceived_none_succ (π : Policy U T) (t : ℕ)
    (h : x.beliefUnderReceived r π t = none) : x.beliefUnderReceived r π (t + 1) = none := by
  simp [beliefUnderReceived, h]

/-- A policy with no belief at a step has `⊤` there, whatever was received. -/
theorem stepFreeEnergyReceived_of_none (π : Policy U T) (t : ℕ)
    (h : x.beliefUnderReceived r π t = none) : x.stepFreeEnergyReceived r π t = ⊤ := by
  cases t with
  | zero => simp [stepFreeEnergyReceived, h]
  | succ t => simp [stepFreeEnergyReceived, h]

/-- A policy with no belief before a step has `⊤` at it, also when nothing
is received at it. -/
theorem stepFreeEnergyReceived_of_none_before (π : Policy U T) (t : ℕ)
    (h : x.beliefUnderReceived r π t = none) : x.stepFreeEnergyReceived r π (t + 1) = ⊤ := by
  simp [stepFreeEnergyReceived, h]

/-! ## Agreement with `Turn.lean` when every step received an outcome -/

theorem beliefUnderReceived_said (o : ℕ → Option O) (π : Policy U T)
    (h : ∀ t, (r t).outcome = some (o t)) (t : ℕ) :
    x.beliefUnderReceived r π t = x.beliefUnder o π t := by
  induction t with
  | zero => simp [beliefUnderReceived, beliefUnder, h 0]
  | succ t ih => simp [beliefUnderReceived, beliefUnder, ih, h (t + 1)]

theorem stepFreeEnergyReceived_said (o : ℕ → Option O) (π : Policy U T)
    (h : ∀ t, (r t).outcome = some (o t)) (t : ℕ) :
    x.stepFreeEnergyReceived r π t = x.stepFreeEnergy o π t := by
  cases t with
  | zero =>
    cases hb : x.beliefUnder o π 0 <;>
      simp [stepFreeEnergyReceived, stepFreeEnergy, x.beliefUnderReceived_said r o π h, hb,
        likelihoodReceived, h 0]
  | succ t =>
    cases hb : x.beliefUnder o π t <;> cases hb' : x.beliefUnder o π (t + 1) <;>
      simp [stepFreeEnergyReceived, stepFreeEnergy, x.beliefUnderReceived_said r o π h, hb, hb',
        likelihoodReceived, h (t + 1)]

theorem freeEnergyReceived_said (o : ℕ → Option O) (π : Policy U T)
    (h : ∀ t, (r t).outcome = some (o t)) (t : ℕ) :
    x.freeEnergyReceived r π t = x.freeEnergy o π t := by
  induction t with
  | zero => exact x.stepFreeEnergyReceived_said r o π h 0
  | succ t ih =>
    simp [freeEnergyReceived, freeEnergy, ih, x.stepFreeEnergyReceived_said r o π h (t + 1)]

end Trial

end DarkTower.AIF
