import DarkTower.AIF.Turn

/-!
# Beliefs revised by later observations, and why `F` does not need them

`Turn.beliefUnder` is a *filtered* belief: at step `τ` it has read the
observations up to `τ` and is not revised afterwards. The reference
implementation revises: its belief about step `τ` at the end of a trial has
read every observation of the trial (`spm_MDP_VB_X.m:853–857`, the backward
message `ln B_{πτ+1}·s_{πτ+1}` of Friston et al. 2017 eq. 2.7). It uses the
revised belief in three places: what a lower level passes up (`:655`),
learning `a` (`:1124–1126`) and learning `d` (`:1167`); read by claude-11,
2026-12-13.

This module states the revised (smoothed) belief for one policy by exact
inference, and proves that `F(π)` is the same whichever is used.

## What is stated

* For one policy: the forward quantity `fwd τ s = P(s_τ = s, o_0 … o_τ)`,
  the backward quantity `bwd k τ s = P(o_{τ+1} … o_{τ+k} | s_τ = s)`, and the
  evidence `P(o_0 … o_t) = Σ_s fwd t s`.
* **The evidence can be read at any step** (`fwd_bwd_evidence`):
  `Σ_s fwd τ s · bwd k τ s = evidence (τ + k)`.
* **The smoothed belief** (`smoothed`): `fwd τ s · bwd k τ s / evidence (τ + k)`,
  the belief about step `τ` after `k` further observations. It is a
  distribution (`smoothed_nonneg`, `smoothed_sum`), and with no further
  observation it is the filtered belief (`smoothed_zero`).
* **The filtered belief of `Turn` is the normalised forward quantity**
  (`Trial.beliefUnder_eq_fwd`), and **`F(π)` is the surprise of all the
  observations so far** (`Trial.freeEnergy_eq_neg_log_evidence`):
  `F(π, t) = −ln P(o_0 … o_t | π)`.
* **`F` is the same at filtered and smoothed exact beliefs**
  (`Trial.freeEnergy_eq_at_any_step`): the normaliser of the smoothed belief
  about any step `τ ≤ t` is `exp(−F(π, t))`. So revising beliefs changes no
  policy's `F` and no policy's posterior mass.
* The smoothed belief of a trial (`Trial.smoothedBelief`).
* **`beliefUnder` against the census trajectory**
  (`Trial.beliefUnder_eq_exactBeliefAt`): the census `exactBeliefAt` never
  reads the first observation; `beliefUnder` is that trajectory started from
  the prior updated on the first observation.

## What this module does not claim

* This is exact inference. `bwd` is the exact backward message. The
  reference does not compute it: its backward message is
  `ln(rB·x_{τ+1})` with `rB` the column-normalised transpose of `B`
  (`:307–310`, `:856`), applied to the current marginal inside a mean-field
  iteration of 16 steps (`:244`, `:863–865`). That approximates the exact
  message and is not equal to it, so the reference's beliefs and `F` can
  differ from the exact values stated here (claude-11, 2026-12-13).
* "`F` at the smoothed belief" is not itself a theorem here. The free
  energy of a whole trajectory, `E_Q[ln Q(s_0…s_t) − ln P(o, s)]`, is not
  defined; what is proved is that the evidence, which is `exp(−F)` at the
  exact posterior (book eq. B.2 at its minimum), is the same read at any
  step. Instantiating the census `variationalFreeEnergy` over trajectories
  would close this; not done.
* Learning (`TrialLearning`) and what a lower level passes up
  (`DeepTrial`) use the smoothed quantities of this module, written for a
  stream of likelihoods; they are not routed through `Trial.smoothedBelief`
  itself.
* Smoothing under a policy that an observation has ruled out is not
  defined: `Trial.smoothedBelief` is `none` there.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

namespace Smoothing

variable {S O : Type*} [Fintype S] (A : S → O → ℝ) (B : ℕ → S → S → ℝ) (q₀ : S → ℝ)
  (o : ℕ → O)

/-- `P(s_τ = s, o_0 … o_τ)`: the forward quantity. `B τ` is the transition
from step `τ` to step `τ + 1`. -/
def fwd : ℕ → S → ℝ
  | 0 => fun s => A s (o 0) * q₀ s
  | τ + 1 => fun s' => A s' (o (τ + 1)) * ∑ s, B τ s s' * fwd τ s

/-- `P(o_0 … o_t)`: the evidence. -/
def evidence (t : ℕ) : ℝ := ∑ s, fwd A B q₀ o t s

/-- `P(o_{τ+1} … o_{τ+k} | s_τ = s)`: the backward quantity, `k` observations
beyond step `τ`. -/
def bwd : ℕ → ℕ → S → ℝ
  | 0, _ => fun _ => 1
  | k + 1, τ => fun s => ∑ s', B τ s s' * (A s' (o (τ + 1)) * bwd k (τ + 1) s')

theorem fwd_nonneg (hA : ∀ s o', 0 ≤ A s o') (hB : ∀ τ s s', 0 ≤ B τ s s')
    (hq : ∀ s, 0 ≤ q₀ s) : ∀ τ s, 0 ≤ fwd A B q₀ o τ s
  | 0, s => mul_nonneg (hA s _) (hq s)
  | τ + 1, s' => mul_nonneg (hA s' _)
      (Finset.sum_nonneg fun s _ => mul_nonneg (hB τ s s') (fwd_nonneg hA hB hq τ s))

theorem bwd_nonneg (hA : ∀ s o', 0 ≤ A s o') (hB : ∀ τ s s', 0 ≤ B τ s s') :
    ∀ k τ s, 0 ≤ bwd A B o k τ s
  | 0, _, _ => zero_le_one
  | k + 1, τ, s => Finset.sum_nonneg fun s' _ =>
      mul_nonneg (hB τ s s') (mul_nonneg (hA s' _) (bwd_nonneg hA hB k (τ + 1) s'))

theorem evidence_nonneg (hA : ∀ s o', 0 ≤ A s o') (hB : ∀ τ s s', 0 ≤ B τ s s')
    (hq : ∀ s, 0 ≤ q₀ s) (t : ℕ) : 0 ≤ evidence A B q₀ o t :=
  Finset.sum_nonneg fun s _ => fwd_nonneg A B q₀ o hA hB hq t s

/-- One step of the forward–backward identity. -/
theorem fwd_bwd_step (τ k : ℕ) :
    ∑ s, fwd A B q₀ o τ s * bwd A B o (k + 1) τ s =
      ∑ s', fwd A B q₀ o (τ + 1) s' * bwd A B o k (τ + 1) s' := by
  simp only [fwd, bwd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **The evidence can be read at any step**:
`Σ_s P(s_τ = s, o_0…o_τ) · P(o_{τ+1}…o_{τ+k} | s_τ = s) = P(o_0…o_{τ+k})`. -/
theorem fwd_bwd_evidence (k : ℕ) : ∀ τ : ℕ,
    ∑ s, fwd A B q₀ o τ s * bwd A B o k τ s = evidence A B q₀ o (τ + k) := by
  induction k with
  | zero => intro τ; simp [bwd, evidence]
  | succ k ih =>
    intro τ
    rw [fwd_bwd_step, ih (τ + 1)]
    congr 1
    omega

/-- **The smoothed belief** about step `τ` after `k` further observations. -/
noncomputable def smoothed (τ k : ℕ) (s : S) : ℝ :=
  fwd A B q₀ o τ s * bwd A B o k τ s / evidence A B q₀ o (τ + k)

theorem smoothed_nonneg (hA : ∀ s o', 0 ≤ A s o') (hB : ∀ τ s s', 0 ≤ B τ s s')
    (hq : ∀ s, 0 ≤ q₀ s) (τ k : ℕ) (s : S) : 0 ≤ smoothed A B q₀ o τ k s :=
  div_nonneg (mul_nonneg (fwd_nonneg A B q₀ o hA hB hq τ s) (bwd_nonneg A B o hA hB k τ s))
    (evidence_nonneg A B q₀ o hA hB hq _)

/-- The smoothed belief is a distribution wherever the evidence is not zero. -/
theorem smoothed_sum (τ k : ℕ) (h : evidence A B q₀ o (τ + k) ≠ 0) :
    ∑ s, smoothed A B q₀ o τ k s = 1 := by
  unfold smoothed
  rw [← Finset.sum_div, fwd_bwd_evidence]
  exact div_self h

/-- With no further observation the smoothed belief is the filtered one. -/
theorem smoothed_zero (τ : ℕ) (s : S) :
    smoothed A B q₀ o τ 0 s = fwd A B q₀ o τ s / evidence A B q₀ o τ := by
  simp [smoothed, bwd]

/-- The exact update of a normalised forward quantity: the predictive
probability of the next observation is the ratio of evidences, and the
unnormalised posterior is the next forward quantity over the old evidence. -/
theorem step_of_normalised (τ : ℕ) (Z : ℝ) (x : S) :
    A x (o (τ + 1)) * predictedState (B τ) (fun s => fwd A B q₀ o τ s / Z) x =
      fwd A B q₀ o (τ + 1) x / Z := by
  simp only [fwd, predictedState]
  rw [mul_div_assoc, Finset.sum_div]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  ring

theorem observationProbability_of_normalised (τ : ℕ) (Z : ℝ) :
    observationProbability A (B τ) (o (τ + 1)) (fun s => fwd A B q₀ o τ s / Z) =
      evidence A B q₀ o (τ + 1) / Z := by
  unfold observationProbability evidence
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => step_of_normalised A B q₀ o τ Z x

end Smoothing

/-! ## The trial's beliefs and `F` in these terms -/

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) (o : ℕ → O)

/-- The forward quantity of a trial under policy `π`. -/
def fwd (π : Policy U T) : ℕ → S → ℝ :=
  Smoothing.fwd x.gen.model.A (fun τ => x.gen.model.B (x.actionAt π τ)) x.gen.model.q₀ o

/-- `P(o_0 … o_t | π)`. -/
def evidence (π : Policy U T) (t : ℕ) : ℝ :=
  Smoothing.evidence x.gen.model.A (fun τ => x.gen.model.B (x.actionAt π τ))
    x.gen.model.q₀ o t

theorem evidence_nonneg (π : Policy U T) (t : ℕ) : 0 ≤ x.evidence o π t :=
  Smoothing.evidence_nonneg _ _ _ _ x.gen.model.A_nonneg
    (fun _ => x.gen.model.B_nonneg _) x.gen.model.q₀_nonneg t

/-- **The filtered belief is the normalised forward quantity**, and where it
exists the evidence is positive. -/
theorem beliefUnder_eq_fwd (π : Policy U T) : ∀ (t : ℕ) (s : Belief S),
    x.beliefUnder o π t = some s →
      0 < x.evidence o π t ∧ s.p = fun z => x.fwd o π t z / x.evidence o π t := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have h := bayesUpdate_eq_some _ _ _ _ _ _ hs
    rw [exactBeliefUpdate_def] at h
    unfold exactUpdate at h
    split_ifs at h with hz
    have hE : observationProbability x.gen.model.A noTransition (o 0)
        (initialBeliefAsBelief x.gen.model).p = x.evidence o π 0 := by
      simp [observationProbability, predictedState_noTransition, evidence,
        Smoothing.evidence, Smoothing.fwd, initialBeliefAsBelief]
    rw [hE] at hz
    refine ⟨lt_of_le_of_ne (x.evidence_nonneg o π 0) (Ne.symm hz), ?_⟩
    have h' := (Option.some.inj h).symm
    rw [h']
    funext z
    rw [hE]
    simp [predictedState_noTransition, fwd, Smoothing.fwd, initialBeliefAsBelief]
  | succ t ih =>
    intro s' hs'
    obtain ⟨s, hs⟩ := x.beliefUnder_some_of_succ o π t hs'
    obtain ⟨hpos, hp⟩ := ih s hs
    have hb : bayesUpdate x.gen.model (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) (o (t + 1)) s = some s' := by
      rw [← x.beliefUnder_succ o π t hs]; exact hs'
    have h := bayesUpdate_eq_some _ _ _ _ _ _ hb
    rw [exactBeliefUpdate_def, hp] at h
    unfold exactUpdate at h
    have hE := Smoothing.observationProbability_of_normalised x.gen.model.A
      (fun τ => x.gen.model.B (x.actionAt π τ)) x.gen.model.q₀ o t (x.evidence o π t)
    change observationProbability x.gen.model.A (x.gen.model.B (x.actionAt π t)) (o (t + 1))
      (fun z => x.fwd o π t z / x.evidence o π t) = x.evidence o π (t + 1) / x.evidence o π t
      at hE
    rw [hE] at h
    split_ifs at h with hz
    have hne : x.evidence o π (t + 1) ≠ 0 := fun h0 => hz (by rw [h0, zero_div])
    refine ⟨lt_of_le_of_ne (x.evidence_nonneg o π (t + 1)) (Ne.symm hne), ?_⟩
    rw [← Option.some.inj h]
    funext z
    have hstep := Smoothing.step_of_normalised x.gen.model.A
      (fun τ => x.gen.model.B (x.actionAt π τ)) x.gen.model.q₀ o t (x.evidence o π t) z
    change x.gen.model.A z (o (t + 1)) *
      predictedState (x.gen.model.B (x.actionAt π t))
        (fun s => x.fwd o π t s / x.evidence o π t) z =
      x.fwd o π (t + 1) z / x.evidence o π t at hstep
    rw [hstep]
    field_simp

/-- **`F(π)` is the surprise of all the observations so far**:
`F(π, t) = −ln P(o_0 … o_t | π)`, for a policy not ruled out. -/
theorem freeEnergy_eq_neg_log_evidence (π : Policy U T) : ∀ (t : ℕ) (s : Belief S),
    x.beliefUnder o π t = some s →
      x.freeEnergy o π t = ↑(-Real.log (x.evidence o π t)) := by
  intro t
  induction t with
  | zero =>
    intro s hs
    change x.stepFreeEnergy o π 0 = _
    rw [x.stepFreeEnergy_zero o π hs]
    congr 3
    simp [observationProbability, predictedState_noTransition, evidence,
      Smoothing.evidence, Smoothing.fwd]
  | succ t ih =>
    intro s' hs'
    obtain ⟨s, hs⟩ := x.beliefUnder_some_of_succ o π t hs'
    obtain ⟨hpos, hp⟩ := x.beliefUnder_eq_fwd o π t s hs
    obtain ⟨hpos', -⟩ := x.beliefUnder_eq_fwd o π (t + 1) s' hs'
    unfold freeEnergy
    rw [ih s hs, x.stepFreeEnergy_succ o π t hs hs', hp]
    have hE := Smoothing.observationProbability_of_normalised x.gen.model.A
      (fun τ => x.gen.model.B (x.actionAt π τ)) x.gen.model.q₀ o t (x.evidence o π t)
    change observationProbability x.gen.model.A (x.gen.model.B (x.actionAt π t)) (o (t + 1))
      (fun z => x.fwd o π t z / x.evidence o π t) = x.evidence o π (t + 1) / x.evidence o π t
      at hE
    rw [hE, ← EReal.coe_add, Real.log_div hpos'.ne' hpos.ne']
    congr 1
    ring

/-- The backward quantity of a trial under policy `π`. -/
def bwd (π : Policy U T) : ℕ → ℕ → S → ℝ :=
  Smoothing.bwd x.gen.model.A (fun τ => x.gen.model.B (x.actionAt π τ)) o

/-- **`F` is the same at filtered and smoothed exact beliefs.** For a policy
not ruled out at `τ + k`, the normaliser of its smoothed belief about step
`τ` is `exp(−F)`: `F(π, τ + k) = −ln Σ_s fwd τ s · bwd k τ s`. The right side
does not depend on which step `τ` is read. -/
theorem freeEnergy_eq_at_any_step (π : Policy U T) (τ k : ℕ) (s : Belief S)
    (hs : x.beliefUnder o π (τ + k) = some s) :
    x.freeEnergy o π (τ + k) =
      ↑(-Real.log (∑ z, x.fwd o π τ z * x.bwd o π k τ z)) := by
  rw [x.freeEnergy_eq_neg_log_evidence o π (τ + k) s hs]
  unfold fwd bwd evidence
  rw [Smoothing.fwd_bwd_evidence]

/-- **The smoothed belief of a trial**: the belief under `π` about step `τ`
after the observations up to `τ + k`. `none` if `π` has been ruled out by
then. -/
noncomputable def smoothedBelief (π : Policy U T) (τ k : ℕ) : Option (Belief S) :=
  (x.beliefUnder o π (τ + k)).pmap
    (fun _ h => (⟨Smoothing.smoothed x.gen.model.A
        (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ o τ k,
      Smoothing.smoothed_nonneg _ _ _ _ x.gen.model.A_nonneg
        (fun _ => x.gen.model.B_nonneg _) x.gen.model.q₀_nonneg τ k,
      Smoothing.smoothed_sum _ _ _ _ τ k h⟩ : Belief S))
    (fun s hs => (x.beliefUnder_eq_fwd o π (τ + k) s hs).1.ne')

/-! ## Relation to the census trajectory -/

/-- **`beliefUnder` is the census trajectory started after the first
observation.** `ExactBeliefTrajectory.exactBeliefAt` starts from the prior and
never reads `o 0`; `beliefUnder` reads it, as the reference does at its first
step (`spm_MDP_VB_X.m:844–846`). If `q₀'` is the prior updated on `o 0`, then
the beliefs under `π` are the census trajectory from `q₀'` along `π`'s
actions. -/
theorem beliefUnder_eq_exactBeliefAt (π : Policy U T) {q₀' : S → ℝ}
    (h0 : exactUpdate x.gen.model.A noTransition (o 0) x.gen.model.q₀ = some q₀') (t : ℕ) :
    (x.beliefUnder o π t).map (·.p) =
      exactBeliefAt x.gen.model.A x.gen.model.B q₀' (x.actionAt π) o t := by
  induction t with
  | zero =>
    change (bayesUpdate x.gen.model noTransition noTransition_nonneg (o 0)
      (initialBeliefAsBelief x.gen.model)).map (·.p) = some q₀'
    rw [bayesUpdate_p, exactBeliefUpdate_def]
    exact h0
  | succ t ih =>
    rw [exactBeliefAt_succ, ← ih]
    cases hs : x.beliefUnder o π t with
    | none => simp [beliefUnder, hs]
    | some s =>
      rw [x.beliefUnder_succ o π t hs, bayesUpdate_p, exactBeliefUpdate_def]
      rfl

/-- If the first observation is impossible under the prior, no policy has a
belief at any step. -/
theorem beliefUnder_eq_none_of_first (π : Policy U T)
    (h0 : exactUpdate x.gen.model.A noTransition (o 0) x.gen.model.q₀ = none) (t : ℕ) :
    x.beliefUnder o π t = none := by
  induction t with
  | zero =>
    have h : (x.beliefUnder o π 0).map (·.p) = none := by
      change (bayesUpdate x.gen.model noTransition noTransition_nonneg (o 0)
        (initialBeliefAsBelief x.gen.model)).map (·.p) = none
      rw [bayesUpdate_p, exactBeliefUpdate_def]
      exact h0
    simpa using h
  | succ t ih => exact x.beliefUnder_none_succ o π t ih

end Trial

end DarkTower.AIF
