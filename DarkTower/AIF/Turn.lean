import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.TermsIdentified
import DarkTower.AIF.Selection

/-!
# One turn of active inference, stated over the census terms

The census (`DarkTower.AIF.Terms` and its continuations) defines each term of
finite discrete active inference separately. This module states how they are
used together in one turn of a trial. Da Costa et al. 2020 gives the order
(`refs/dacosta2020.txt:366–368`): "At each time-step the agent observes an
outcome, from which it infers the past, present and future (hidden) states
through perception. This underwrites a plan into the future, by evaluating
(the expected free energy of) possible policies. The inferred (best) policies
specify the most likely action, which is executed."

## The setting: a trial

A trial (`Trial`) has a generative model (A, B, D, C and the habit E, as
`GenerativeModel`), a prior policy temperature β, and a length `T`. A policy
is a sequence of `T` actions covering the whole trial, past and future
(Friston et al. 2017, section 2.4, eq. 2.7, `refs/friston2017.txt:660–685`:
the beliefs `s^π_τ` are indexed by policy). The world supplies the
observations `o 0, o 1, …, o T`: one before each of the `T` actions and one
after the last. Step `t` reads `o 0 … o t`. Steps `0 … T − 1` are turns, each
ending in an action. Step `T` is the last: beliefs, `F` and the posterior are
updated on `o T`, and no action follows.

## What one turn is

At turn `t`, for each policy `π`:

1. **Perception.** The belief under `π` is updated by exact Bayes
   (`exactBeliefUpdate`; Parr, Pezzulo & Friston 2022,
   `refs/parr2022.txt:938–944`) along `π`'s *own* actions:
   `s^π_0 ∝ A(o_0|·) D`, and `s^π_{τ+1} ∝ A(o_{τ+1}|·) · B(π_τ) s^π_τ`
   (`Trial.beliefUnder`). A policy that gives an observation probability zero
   has no belief from then on.
2. **F.** `F(π)` is the free energy of `π` on the observations so far, book
   eq. B.4 (`refs/parr2022.txt:12560`):
   `F_π = s_π1·(ln s_π1 − ln A·o_1 − ln D) + Σ_τ s_πτ·(ln s_πτ − ln A·o_τ − ln B_πτ s_πτ−1)`.
   Each summand is the census term `variationalFreeEnergy`
   (`Trial.stepFreeEnergy`, `Trial.freeEnergy`). Every policy is scored on the
   same observations; policies differ through their transitions. A policy with
   no belief has `F = ⊤`.
3. **G.** `G(π)` is the census term `expectedFreeEnergy` of the actions `π`
   still has to take, rolled forward from the belief under `π` at `t`, against
   C at the remaining steps (`Trial.expectedFreeEnergy`; Da Costa et al. 2020
   eq. (10), `refs/dacosta2020.txt:664–668`), less the novelty of those
   steps where the likelihood is being learned (Parr et al. 2022 eq. 7.11,
   `refs/parr2022.txt:7303–7325`; Da Costa et al. 2020 eqs (42), (58)):
   `Trial.novelty`, `Trial.noveltyFrom`.
4. **The policy posterior** is `σ(ln E − F − γG)`, `γ = 1/β` (Friston et al.
   2017 eq. 2.7; book eq. B.9 with habit, `refs/parr2022.txt:12663`). It is
   the census law `temperedPolicyPosterior` with `F` allowed to be `⊤`
   (`extendedPolicyPosterior`, `Trial.policyPosterior`): a policy ruled out by
   an observation has posterior mass exactly 0.
5. **Precision.** The temperature used is the one at which
   `β = β_prior + (π − π₀)·G` holds, with `π₀ = σ(ln E − γG)` (Friston et al.
   2017 eq. 2.7; habit in `π₀` as in book eq. B.7,
   `refs/parr2022.txt:12636–12646`) (`Trial.precisionError`,
   `Trial.PrecisionSettled`).
6. **Action.** The executed action is one that carries the most posterior
   mass, summed over the policies whose action at `t` it is: Da Costa et al.
   2020 eq. (11), `u_t = arg max_u Σ_π δ_{u,π_t} Q(π)`
   (`refs/dacosta2020.txt:685–695`) (`Trial.actionMass`, `Trial.Selects`).

`Trial.Yields` says that a temperature and an action are a result of turn
`t`. The following turn is turn `t + 1` of the same trial: the model, C, E and
the prior β are unchanged, and the world supplies `o (t + 1)`. The executed
action reaches the agent only through that observation.

## What is proved

* An update returns a distribution (carried in the type `Belief`), and its
  free energy is `−ln P(o)` (`variationalFreeEnergy_of_update`), so each
  later summand of `F(π)` is the surprise of one observation under `π`
  (`stepFreeEnergy_succ`).
* A policy with no belief at `t` has `F = ⊤` and posterior mass 0
  (`freeEnergy_of_beliefUnder_none`, `policyPosterior_of_ruledOut`), and has
  no belief at `t + 1` either (`beliefUnder_none_succ`).
* Where `F` is finite the posterior is the census law
  (`extendedPolicyPosterior_coe`).
* At the first turn of a trial no policy has acted, so the belief and `F` are
  the same for every policy (`beliefUnder_zero`, `freeEnergy_zero`), and a
  finite common `F` cancels (`extendedPolicyPosterior_const`). This is a fact
  about turn 0 only. From turn 1 on `F` differs between policies whose
  actions predict the observation differently: in the worked case at the end
  of the module one of two policies is ruled out by the second observation
  (`TurnExample.freeEnergy_ne`).
* `F(π) = ⊤` exactly when `π` has been ruled out (`freeEnergy_eq_top_iff`).
* Some action is always selected (`exists_selects`), and the action masses
  add up to the total posterior mass (`sum_actionMass`).
* At the last step `G` contributes nothing and the precision condition holds
  exactly at the prior temperature (`expectedFreeEnergy_final_toReal`,
  `precisionSettled_final`).

## What this module does not claim

* Nothing here is about the War Machine's code or records. Whether the task
  choice or the want choice is an instance of this turn is to be checked run
  by run against this statement; this file is not edited to match either.
* **Exact inference in place of the process theory's scheme.** The
  literature computes beliefs by a gradient descent on prediction errors
  with mean-field marginals (Friston et al. 2017 eq. 2.7; deep temporal
  models Fig. 2 eqs 1.a, 2.a, 2.b; Parr et al. 2022 ch. 4). These modules
  state the exact posteriors those schemes approximate. `beliefUnder` here
  is filtered: it is not revised by later observations. The revised
  (smoothed) belief is in `Smoothing`, which also proves that `F(π)` is the
  same at either.
* The full free energy with its policy and precision terms (book eqs
  B.16–B.17) is not stated; the posterior over policies and the precision
  equation are its fixed-point consequences, and those are what is stated.
* `ExactBeliefTrajectory.exactBeliefAt` starts from `D` without reading the
  first observation. `beliefUnder` reads it, as B.4 does;
  `Smoothing.Trial.beliefUnder_eq_exactBeliefAt` relates the two.
* **Novelty is stated for the likelihood only**, as the expectation of Da
  Costa et al. 2020 eq. 42 with the divergence in the asymptotic form of
  eq. 57, `W = ½(a⁻¹ − a₀⁻¹)`. Eq. 58 and the reference code (`:913`) write
  `(A·s)·(W·s)`, which equals this only when the state is certain; that
  form is not stated. Neither is the exact form with the digamma function
  (eq. 56), nor the corresponding terms for learned transitions and initial
  states (the reference's `wD`, `spm_MDP_VB_X.m:901–903`). The weight is
  read from the counts at the start of the trial and is fixed within it,
  as the model is.
* One state factor and one outcome modality in this module. Several of each
  are in `Modalities`, `ModalLearning`, `FactorLink` and `AddKind`.
* A precision on the likelihood (`ζ`; book eqs B.13–B.20) is stated in
  `LikelihoodPrecision` as a way of making a likelihood; a trial here is
  given its likelihood and does not learn the precision. A precision on
  transitions (`ω`), Occam's window and
  the pruning of policies (`refs/dacosta2020.txt:739–743`), and sampling of
  the action at an action precision (the reference's `alpha`; `Selects` is
  the most-mass rule of Da Costa eq. 11) are not stated.
* `PrecisionSettled` is this module's strengthening of the reference. The
  reference implementation does not solve `β = β_prior + (π − π₀)·G`: it
  takes 16 half-steps towards it, `β ← β + precisionError/2`
  (`spm_MDP_VB_X.m:244`, `:963–974`; `β` starts at the prior once per trial
  and carries between steps, `:433–434`, `:957`; read by claude-11,
  2026-12-13). The iterated form is not stated here.
* That a temperature satisfying `PrecisionSettled` exists, and so that a
  turn has a result, is proved in `PrecisionExists`
  (`Trial.exists_precisionSettled`, `Trial.exists_yields`), where some policy
  has positive habit and finite `F` and `G`.
  Uniqueness is not shown, and none is required: `Yields` holds of every
  temperature that satisfies the precision equation, so any root is
  admissible and a turn may have several results (DQ9, criterion 2).
  `precisionError` is the older
  `PrecisionFromObservation.precisionError` where `F` and `G` are finite on
  every policy and the habit is positive on every policy
  (`PrecisionCensus`, `Trial.precisionError_eq_census`; DQ9, criterion 4);
  outside that case the older module has nothing to compare.
* No generative process is stated: a run takes the observations as given.
  This is the boundary the literature draws. "The hidden states of the
  generative model and the generative process are not the same", and the
  process "is inaccessible to the organism" (Parr et al. 2022,
  `refs/parr2022.txt:1250–1261`), and "action is part of the
  generative process, not the generative model" (`:7747–7748`). Claims
  about what acting brings about in a world need a process and are outside
  these modules.
* `G` at step `t` covers the steps after `t`: the literature's "future time
  point τ > t" (Da Costa et al. 2020, `refs/dacosta2020.txt:661`,
  `:1316`), so it is 0 at the last step. The reference code sums
  `for j = t:S` (`spm_MDP_VB_X.m:906`), which includes the current step, so
  its posterior at the last step differs from the one here. The literature
  is followed; the code's form is not stated.
* Which action is taken among several of equal mass is not fixed: `Selects`
  holds of each of them.
* Learning of A, C, D and E at the end of a trial, and the nesting of two
  levels, are not in this module.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

/-! ## The posterior with `F` allowed to be `⊤` -/

section Extended

variable {P : Type*}

/-- The weight `E(π)·exp(−γG(π) − F(π))` with `F` valued in `EReal`: a policy
ruled out by an observation has `F = ⊤` (book eq. B.4 at an observation of
probability zero). -/
noncomputable def extendedPolicyWeight (t : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (π : P) : ENNReal :=
  ENNReal.ofReal (E.weight π) * EReal.exp (-((policyPrecision t : EReal) * G π) - F π)

/-- The posterior `σ(ln E − F − γG)` with `F` valued in `EReal`. -/
noncomputable def extendedPolicyPosterior [Fintype P] (t : PolicyTemperature)
    (E : Habit P) (F G : P → EReal) (π : P) : ENNReal :=
  extendedPolicyWeight t E F G π / ∑ π', extendedPolicyWeight t E F G π'

/-- Where `F` is finite the weight is the census weight. -/
theorem extendedPolicyWeight_coe (t : PolicyTemperature) (E : Habit P) (f : P → ℝ)
    (G : P → EReal) (π : P) :
    extendedPolicyWeight t E (fun p => (f p : EReal)) G π =
      temperedPolicyWeight t E f G π := rfl

/-- Where `F` is finite on every policy the posterior is the census posterior. -/
theorem extendedPolicyPosterior_coe [Fintype P] (t : PolicyTemperature) (E : Habit P)
    (f : P → ℝ) (G : P → EReal) (π : P) :
    extendedPolicyPosterior t E (fun p => (f p : EReal)) G π =
      temperedPolicyPosterior t E f G π := rfl

/-- A policy with `F = ⊤` has weight 0. -/
theorem extendedPolicyWeight_top (t : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (π : P) (h : F π = ⊤) : extendedPolicyWeight t E F G π = 0 := by
  simp [extendedPolicyWeight, h]

/-- A policy with `F = ⊤` has posterior mass 0. -/
theorem extendedPolicyPosterior_top [Fintype P] (t : PolicyTemperature) (E : Habit P)
    (F G : P → EReal) (π : P) (h : F π = ⊤) : extendedPolicyPosterior t E F G π = 0 := by
  simp [extendedPolicyPosterior, extendedPolicyWeight_top t E F G π h]

theorem temperedPolicyWeight_const_F (t : PolicyTemperature) (E : Habit P) (c : ℝ)
    (G : P → EReal) (π : P) :
    temperedPolicyWeight t E (fun _ => c) G π =
      temperedPolicyWeight t E (fun _ => 0) G π * ENNReal.ofReal (Real.exp (-c)) := by
  simp only [temperedPolicyWeight, selectionWeight]
  rw [EReal.coe_zero, sub_zero, sub_eq_add_neg, EReal.exp_add, ← EReal.coe_neg, EReal.exp_coe,
    mul_assoc]

/-- If `F` takes the same finite value `c` on every policy, the posterior is
the one with `F = 0`: `σ(ln E − c − γG) = σ(ln E − γG)`. -/
theorem temperedPolicyPosterior_const_F [Fintype P] (t : PolicyTemperature)
    (E : Habit P) (c : ℝ) (G : P → EReal) (π : P) :
    temperedPolicyPosterior t E (fun _ => c) G π =
      temperedPolicyPosterior t E (fun _ => 0) G π := by
  have hw := temperedPolicyWeight_const_F t E c G
  simp only [temperedPolicyWeight] at hw
  simp only [temperedPolicyPosterior, selectionPosterior]
  rw [hw π, Finset.sum_congr rfl fun π' _ => hw π', ← Finset.sum_mul]
  exact ENNReal.mul_div_mul_right _ _
    (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top

/-- The same, for the extended posterior. -/
theorem extendedPolicyPosterior_const [Fintype P] (t : PolicyTemperature) (E : Habit P)
    (c : ℝ) (G : P → EReal) (π : P) :
    extendedPolicyPosterior t E (fun _ => (c : EReal)) G π =
      extendedPolicyPosterior t E (fun _ => 0) G π := by
  have h0 : (fun _ : P => (0 : EReal)) = fun _ => ((0 : ℝ) : EReal) := by
    funext; exact EReal.coe_zero.symm
  rw [h0, extendedPolicyPosterior_coe, extendedPolicyPosterior_coe,
    temperedPolicyPosterior_const_F]

end Extended

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-! ## Pieces the turn is built from -/

/-- The forward model with its starting belief replaced by `q`. `G` at a turn
is rolled forward from the belief held at that turn, not from `D`. -/
def planningModel (M : ForwardModel S O U) (q : Belief S) : ForwardModel S O U :=
  { M with q₀ := q.p, q₀_nonneg := q.nonneg, q₀_sum := q.sum_one }

@[simp] theorem planningModel_A (M : ForwardModel S O U) (q : Belief S) :
    (planningModel M q).A = M.A := rfl

@[simp] theorem planningModel_B (M : ForwardModel S O U) (q : Belief S) :
    (planningModel M q).B = M.B := rfl

@[simp] theorem planningModel_q₀ (M : ForwardModel S O U) (q : Belief S) :
    (planningModel M q).q₀ = q.p := rfl

/-- Planning from `D` is planning with the model as given. -/
theorem planningModel_initial (M : ForwardModel S O U) :
    planningModel M (initialBeliefAsBelief M) = M := rfl

/-- No transition: the state stays where it is. Used for the first
observation of a trial, before any action. -/
def noTransition : S → S → ℝ := fun s s' => if s = s' then 1 else 0

omit [Fintype S] in
theorem noTransition_nonneg (s s' : S) : 0 ≤ noTransition s s' := by
  unfold noTransition; split_ifs <;> norm_num

theorem noTransition_rowsum (s : S) : ∑ s' : S, noTransition s s' = 1 := by
  simp [noTransition]

theorem predictedState_noTransition (p : S → ℝ) :
    predictedState noTransition p = p := by
  funext s
  simp [predictedState, noTransition]

/-- The preferences from step `t` on: `C_{t+n}` at step `n`. -/
def Preference.shift {O : Type*} (C : Preference O) (t : ℕ) : Preference O :=
  ⟨fun n => C.mass (t + n), fun n o => C.nonneg (t + n) o⟩

/-- The actions a policy still has to take from step `t` on. -/
def restOfPolicy {U : Type*} {T : ℕ} (π : Policy U T) (t : ℕ) : Policy U (T - t) :=
  fun i => π ⟨t + i.val, by have := i.isLt; omega⟩

/-- The census belief update, returning a `Belief`. -/
noncomputable def bayesUpdate (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : O) (s : Belief S) : Option (Belief S) :=
  (exactBeliefUpdate M.A B o s.p).pmap
    (fun q hq => ⟨q,
      (exactUpdate_dist M.A B o s.p (fun z => M.A_nonneg z o) hB s.nonneg hq).1,
      (exactUpdate_dist M.A B o s.p (fun z => M.A_nonneg z o) hB s.nonneg hq).2⟩)
    (fun _ hq => hq)

/-- `bayesUpdate` is the census update with the distribution facts attached. -/
theorem bayesUpdate_p (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : O) (s : Belief S) :
    (bayesUpdate M B hB o s).map (·.p) = exactBeliefUpdate M.A B o s.p := by
  unfold bayesUpdate
  rw [Option.map_pmap]
  simp

theorem bayesUpdate_eq_some (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : O) (s q : Belief S)
    (h : bayesUpdate M B hB o s = some q) :
    exactBeliefUpdate M.A B o s.p = some q.p := by
  rw [← bayesUpdate_p M B hB o s, h]; rfl

/-- The update refuses exactly an observation of predictive probability zero. -/
theorem bayesUpdate_eq_none_iff (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : O) (s : Belief S) :
    bayesUpdate M B hB o s = none ↔ observationProbability M.A B o s.p = 0 := by
  rw [← exactUpdate_eq_none_iff M.A B o s.p, ← exactBeliefUpdate_def,
    ← bayesUpdate_p M B hB o s, Option.map_eq_none_iff]

/-- The free energy of an update is the surprise of the observation:
`F = −ln P(o)` (book eq. B.2 at its minimum). -/
theorem variationalFreeEnergy_of_update (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (hB1 : ∀ s, ∑ s', B s s' = 1) (o : O) (s : Belief S)
    {q : S → ℝ} (h : exactBeliefUpdate M.A B o s.p = some q) :
    variationalFreeEnergy (fun z => M.A z o) (predictedState B s.p) q =
      ↑(-Real.log (observationProbability M.A B o s.p)) := by
  have hd := exactUpdate_dist M.A B o s.p (fun z => M.A_nonneg z o) hB s.nonneg h
  have hne : observationProbability M.A B o s.p ≠ 0 := fun h0 => by
    rw [exactBeliefUpdate, (exactUpdate_eq_none_iff M.A B o s.p).mpr h0] at h
    exact absurd h (by simp)
  have hnn : 0 ≤ observationProbability M.A B o s.p :=
    Finset.sum_nonneg fun z _ => mul_nonneg (M.A_nonneg z o)
      (predictedState_nonneg B s.p hB s.nonneg z)
  exact (exactUpdate_minimises_vfe M.A B o s.p (fun z => M.A_nonneg z o) hB hB1
    s.nonneg s.sum_one (lt_of_le_of_ne hnn (Ne.symm hne)) q hd.1 hd.2).mpr h

/-! ## The trial and its turns -/

/-- A trial: the generative model, the prior policy temperature, and `T > 0`
steps. A policy is a sequence of `T` actions covering the whole trial. -/
structure Trial (S O U : Type*) [Fintype S] [DecidableEq S] [Fintype O]
    [DecidableEq O] (T : ℕ) where
  /-- A, B, D, C and the habit E. -/
  gen : GenerativeModel S O U T
  /-- The prior policy temperature β. -/
  betaPrior : PolicyTemperature
  horizon_pos : 0 < T
  /-- The novelty weight `W(o, s)`: how much one more count of outcome `o` in
  state `s` would change the beliefs about the likelihood. 0 for a model
  whose likelihood is not being learned; `½(a⁻¹ − a₀⁻¹)` when it is read from
  counts (Da Costa et al. 2020 eq. 58; `Concentrations.trial`). -/
  novelty : O → S → ℝ := fun _ _ => 0
  novelty_nonneg : ∀ o s, 0 ≤ novelty o s := by intro o s; simp

/-- What one turn produces: the temperature it settles at and the action. -/
structure TurnOutput (U : Type*) where
  temperature : PolicyTemperature
  action : U

namespace Trial

variable {T : ℕ} (x : Trial S O U T) (o : ℕ → O)

/-- The action policy `π` takes at step `τ`. -/
def actionAt (π : Policy U T) (τ : ℕ) : U := policySeq x.horizon_pos π τ

/-- **Perception**: the belief under policy `π` after the observations
`o 0 … o t`, by exact Bayes along `π`'s own actions. `none` once `π` has given
an observation probability zero. -/
noncomputable def beliefUnder (π : Policy U T) : ℕ → Option (Belief S)
  | 0 => bayesUpdate x.gen.model noTransition noTransition_nonneg (o 0)
      (initialBeliefAsBelief x.gen.model)
  | t + 1 => (beliefUnder π t).bind fun s =>
      bayesUpdate x.gen.model (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) (o (t + 1)) s

/-- One summand of book eq. B.4: the census free energy of the belief under
`π` at step `τ`, against the observation at `τ` and the prior that `π`'s
transition gives. `⊤` where `π` has no belief. -/
noncomputable def stepFreeEnergy (π : Policy U T) : ℕ → EReal
  | 0 =>
    match x.beliefUnder o π 0 with
    | some s' => variationalFreeEnergy (fun z => x.gen.model.A z (o 0))
        (predictedState noTransition x.gen.model.q₀) s'.p
    | none => ⊤
  | t + 1 =>
    match x.beliefUnder o π t, x.beliefUnder o π (t + 1) with
    | some s, some s' => variationalFreeEnergy (fun z => x.gen.model.A z (o (t + 1)))
        (predictedState (x.gen.model.B (x.actionAt π t)) s.p) s'.p
    | _, _ => ⊤

/-- **F(π)** at turn `t`: book eq. B.4 over the observations `o 0 … o t`. -/
noncomputable def freeEnergy (π : Policy U T) : ℕ → EReal
  | 0 => x.stepFreeEnergy o π 0
  | t + 1 => freeEnergy π t + x.stepFreeEnergy o π (t + 1)

/-- The novelty expected at step `n` of a rollout under the action sequence
`σ`: `Σ_s Q(s_n = s) Σ_o A(o|s)·W(o, s)`, the expectation of Da Costa et al.
2020 eq. 42 (`refs/dacosta2020.txt:1401–1411`) with the divergence in its
asymptotic form of eq. 57. Eq. 58 and the reference code
(`spm_MDP_VB_X.m:913`) write `(A·s_n)·(W·s_n)`, with two sums over states;
that equals this only when the state is certain. -/
noncomputable def noveltyStep (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) : ℝ :=
  ∑ s, rolloutState M σ n s * ∑ o', M.A s o' * x.novelty o' s

theorem noveltyStep_nonneg (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    0 ≤ x.noveltyStep M σ n :=
  Finset.sum_nonneg fun s _ => mul_nonneg (rolloutState_nonneg M σ n s)
    (Finset.sum_nonneg fun o' _ => mul_nonneg (M.A_nonneg s o') (x.novelty_nonneg o' s))

/-- The novelty of the actions `π` still has to take from step `t`, starting
from the belief `s`: one term per remaining step, as in the census `G`. -/
noncomputable def noveltyFrom (s : Belief S) (π : Policy U T) (t : ℕ) (ht : t < T) : ℝ :=
  ∑ τ : Fin (T - t),
    x.noveltyStep (planningModel x.gen.model s)
      (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1)

theorem noveltyFrom_nonneg (s : Belief S) (π : Policy U T) (t : ℕ) (ht : t < T) :
    0 ≤ x.noveltyFrom s π t ht :=
  Finset.sum_nonneg fun _ _ => x.noveltyStep_nonneg _ _ _

/-- **G(π)** at step `t`: the census expected free energy (risk plus
ambiguity) of the actions `π` still has to take, from the belief under `π` at
`t`, against C from `t` on, less the novelty of those steps (Parr et al. 2022
eq. 7.11, `refs/parr2022.txt:7303–7325`; Da Costa et al. 2020 eq. 42,
`refs/dacosta2020.txt:1401–1411`). At the last step, `t = T`, no action
remains and `G = 0`. -/
noncomputable def expectedFreeEnergy (π : Policy U T) (t : ℕ) : EReal :=
  match x.beliefUnder o π t with
  | some s =>
    if ht : t < T then
      DarkTower.AIF.expectedFreeEnergy (planningModel x.gen.model s)
        (Nat.sub_pos_of_lt ht) (restOfPolicy π t) (x.gen.C.shift t) -
        ↑(x.noveltyFrom s π t ht)
    else 0
  | none => ⊤

variable [Fintype U]

/-- **The policy posterior** at turn `t` and temperature `β`:
`σ(ln E − F − γG)`. -/
noncomputable def policyPosterior (β : PolicyTemperature) (t : ℕ)
    (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun p => x.freeEnergy o p t)
    (fun p => x.expectedFreeEnergy o p t) π

/-- The prior over policies `π₀ = σ(ln E − γG)`: the posterior without `F`. -/
noncomputable def policyPrior (β : PolicyTemperature) (t : ℕ)
    (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun _ => 0)
    (fun p => x.expectedFreeEnergy o p t) π

/-- The precision error `(β_prior − β) + (π − π₀)·G` (Friston et al. 2017
eq. 2.8). A policy with infinite `G` has mass 0 in both beliefs and
contributes nothing. -/
noncomputable def precisionError (β : PolicyTemperature) (t : ℕ) : ℝ :=
  x.betaPrior.beta - β.beta +
    ∑ π : Policy U T, ((x.policyPosterior o β t π).toReal -
      (x.policyPrior o β t π).toReal) * (x.expectedFreeEnergy o π t).toReal

/-- **Precision**: `β = β_prior + (π − π₀)·G` (Friston et al. 2017 eq. 2.7). -/
def PrecisionSettled (β : PolicyTemperature) (t : ℕ) : Prop :=
  x.precisionError o β t = 0

variable [DecidableEq U]

/-- The posterior mass of the policies whose action at `t` is `u`
(Da Costa et al. 2020 eq. 11). -/
noncomputable def actionMass (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) :
    ENNReal :=
  ∑ π : Policy U T, if π ⟨t, ht⟩ = u then x.policyPosterior o β t π else 0

/-- **Action**: `u` carries the most posterior mass. With ties, this holds of
each of the tied actions. -/
def Selects (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) : Prop :=
  ∀ u' : U, x.actionMass o β t ht u' ≤ x.actionMass o β t ht u

/-- `r` is a result of turn `t`: precision is settled at its temperature, and
its action is selected under the posterior at that temperature. -/
def Yields (t : ℕ) (ht : t < T) (r : TurnOutput U) : Prop :=
  x.PrecisionSettled o r.temperature t ∧ x.Selects o r.temperature t ht r.action

omit [Fintype U] [DecidableEq U]

/-! ### The first turn: nothing distinguishes the policies yet -/

/-- Before any action the belief is the same under every policy. -/
theorem beliefUnder_zero (π π' : Policy U T) :
    x.beliefUnder o π 0 = x.beliefUnder o π' 0 := rfl

/-- At the first turn `F` is the same for every policy. -/
theorem freeEnergy_zero (π π' : Policy U T) :
    x.freeEnergy o π 0 = x.freeEnergy o π' 0 := rfl

/-! ### F is accumulated surprise, and `⊤` for a policy ruled out -/

/-- The belief at `t + 1` is the update of the belief at `t` along `π`'s action. -/
theorem beliefUnder_succ (π : Policy U T) (t : ℕ) {s : Belief S}
    (hs : x.beliefUnder o π t = some s) :
    x.beliefUnder o π (t + 1) =
      bayesUpdate x.gen.model (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) (o (t + 1)) s := by
  simp [beliefUnder, hs]

/-- Each later summand of `F(π)` is the surprise `−ln P(o_{t+1} | o_0…o_t, π)`. -/
theorem stepFreeEnergy_succ (π : Policy U T) (t : ℕ) {s s' : Belief S}
    (hs : x.beliefUnder o π t = some s) (hs' : x.beliefUnder o π (t + 1) = some s') :
    x.stepFreeEnergy o π (t + 1) =
      ↑(-Real.log (observationProbability x.gen.model.A
        (x.gen.model.B (x.actionAt π t)) (o (t + 1)) s.p)) := by
  have hb : bayesUpdate x.gen.model (x.gen.model.B (x.actionAt π t))
      (x.gen.model.B_nonneg _) (o (t + 1)) s = some s' := by
    simpa [beliefUnder, hs] using hs'
  simp only [stepFreeEnergy, hs, hs']
  exact variationalFreeEnergy_of_update x.gen.model _ (x.gen.model.B_nonneg _)
    (x.gen.model.B_rowsum _) (o (t + 1)) s (bayesUpdate_eq_some _ _ _ _ _ _ hb)

omit [DecidableEq S] in
theorem variationalFreeEnergy_ne_bot (lik prior q : S → ℝ) :
    variationalFreeEnergy lik prior q ≠ ⊥ := by
  unfold variationalFreeEnergy PolicyVariationalFreeEnergy.variationalFreeEnergy
  split_ifs
  · simp
  · exact EReal.coe_ne_bot _

theorem stepFreeEnergy_ne_bot (π : Policy U T) (t : ℕ) :
    x.stepFreeEnergy o π t ≠ ⊥ := by
  cases t with
  | zero =>
    cases h : x.beliefUnder o π 0 <;>
      simp [stepFreeEnergy, h, variationalFreeEnergy_ne_bot]
  | succ t =>
    cases h1 : x.beliefUnder o π t <;> cases h2 : x.beliefUnder o π (t + 1) <;>
      simp [stepFreeEnergy, h1, h2, variationalFreeEnergy_ne_bot]

theorem freeEnergy_ne_bot (π : Policy U T) (t : ℕ) : x.freeEnergy o π t ≠ ⊥ := by
  induction t with
  | zero => exact x.stepFreeEnergy_ne_bot o π 0
  | succ t ih =>
    unfold freeEnergy
    exact EReal.add_ne_bot_iff.mpr ⟨ih, x.stepFreeEnergy_ne_bot o π (t + 1)⟩

/-- Once a policy has no belief it has none at the next turn. -/
theorem beliefUnder_none_succ (π : Policy U T) (t : ℕ)
    (h : x.beliefUnder o π t = none) : x.beliefUnder o π (t + 1) = none := by
  simp [beliefUnder, h]

theorem stepFreeEnergy_of_beliefUnder_none (π : Policy U T) (t : ℕ)
    (h : x.beliefUnder o π t = none) : x.stepFreeEnergy o π t = ⊤ := by
  cases t with
  | zero => simp [stepFreeEnergy, h]
  | succ t => simp [stepFreeEnergy, h]

/-- A policy with no belief at `t` has `F = ⊤`. -/
theorem freeEnergy_of_beliefUnder_none (π : Policy U T) (t : ℕ)
    (h : x.beliefUnder o π t = none) : x.freeEnergy o π t = ⊤ := by
  cases t with
  | zero => exact x.stepFreeEnergy_of_beliefUnder_none o π 0 h
  | succ t =>
    unfold freeEnergy
    rw [x.stepFreeEnergy_of_beliefUnder_none o π (t + 1) h]
    exact EReal.add_top_of_ne_bot (x.freeEnergy_ne_bot o π t)

/-- The first summand of `F(π)` is the surprise `−ln P(o_0)` under `D`. -/
theorem stepFreeEnergy_zero (π : Policy U T) {s' : Belief S}
    (hs' : x.beliefUnder o π 0 = some s') :
    x.stepFreeEnergy o π 0 =
      ↑(-Real.log (observationProbability x.gen.model.A noTransition (o 0)
        x.gen.model.q₀)) := by
  simp only [stepFreeEnergy, hs']
  exact variationalFreeEnergy_of_update x.gen.model noTransition noTransition_nonneg
    noTransition_rowsum (o 0) (initialBeliefAsBelief x.gen.model)
    (bayesUpdate_eq_some _ _ _ _ _ _ hs')

/-- A policy that has a belief at `t + 1` had one at `t`. -/
theorem beliefUnder_some_of_succ (π : Policy U T) (t : ℕ) {s' : Belief S}
    (h : x.beliefUnder o π (t + 1) = some s') : ∃ s, x.beliefUnder o π t = some s := by
  cases hs : x.beliefUnder o π t with
  | none => rw [x.beliefUnder_none_succ o π t hs] at h; exact absurd h (by simp)
  | some s => exact ⟨s, rfl⟩

/-- A policy that still has a belief at `t` has finite `F`. -/
theorem freeEnergy_ne_top_of_beliefUnder_some (π : Policy U T) (t : ℕ) :
    ∀ {s : Belief S}, x.beliefUnder o π t = some s → x.freeEnergy o π t ≠ ⊤ := by
  induction t with
  | zero =>
    intro s hs
    change x.stepFreeEnergy o π 0 ≠ ⊤
    rw [x.stepFreeEnergy_zero o π hs]
    exact EReal.coe_ne_top _
  | succ t ih =>
    intro s' hs'
    obtain ⟨s, hs⟩ := x.beliefUnder_some_of_succ o π t hs'
    unfold freeEnergy
    rw [x.stepFreeEnergy_succ o π t hs hs']
    exact EReal.add_ne_top (ih hs) (EReal.coe_ne_top _)

/-- **`F(π) = ⊤` exactly when `π` has been ruled out by an observation.** -/
theorem freeEnergy_eq_top_iff (π : Policy U T) (t : ℕ) :
    x.freeEnergy o π t = ⊤ ↔ x.beliefUnder o π t = none := by
  constructor
  · intro h
    cases hs : x.beliefUnder o π t with
    | none => rfl
    | some s => exact absurd h (x.freeEnergy_ne_top_of_beliefUnder_some o π t hs)
  · exact x.freeEnergy_of_beliefUnder_none o π t

variable [Fintype U]

/-- A policy ruled out by an observation has posterior mass exactly 0. -/
theorem policyPosterior_of_ruledOut (β : PolicyTemperature) (t : ℕ)
    (π : Policy U T) (h : x.beliefUnder o π t = none) :
    x.policyPosterior o β t π = 0 :=
  extendedPolicyPosterior_top _ _ _ _ _ (x.freeEnergy_of_beliefUnder_none o π t h)

/-! ### The last step: no action remains -/

omit [Fintype U] in
/-- At the last step `G` contributes nothing: it is 0 for a policy that has a
belief and `⊤` (read as 0 by the precision sum) for one ruled out. -/
theorem expectedFreeEnergy_final_toReal (π : Policy U T) :
    (x.expectedFreeEnergy o π T).toReal = 0 := by
  unfold expectedFreeEnergy
  cases x.beliefUnder o π T <;> simp

/-- At the last step the precision condition holds exactly at the prior
temperature: with no action left to evaluate, nothing moves β. -/
theorem precisionSettled_final (β : PolicyTemperature) :
    x.PrecisionSettled o β T ↔ β.beta = x.betaPrior.beta := by
  simp only [PrecisionSettled, precisionError, expectedFreeEnergy_final_toReal, mul_zero,
    Finset.sum_const_zero, add_zero]
  constructor <;> intro h <;> linarith

/-! ### Action -/

variable [DecidableEq U]

/-- The action masses add up to the total posterior mass: every policy takes
exactly one action at `t`. -/
theorem sum_actionMass (β : PolicyTemperature) (t : ℕ) (ht : t < T) :
    ∑ u : U, x.actionMass o β t ht u = ∑ π : Policy U T, x.policyPosterior o β t π := by
  simp only [actionMass]
  rw [Finset.sum_comm]
  simp

/-- Some action is always selected. -/
theorem exists_selects [Nonempty U] (β : PolicyTemperature) (t : ℕ) (ht : t < T) :
    ∃ u : U, x.Selects o β t ht u := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (x.actionMass o β t ht)
    Finset.univ_nonempty
  exact ⟨u, fun u' => hu u' (Finset.mem_univ u')⟩

end Trial

/-! ## A worked case: from turn 1 on, F separates the policies

Two states, two outcomes, two actions. The outcome shows the state exactly,
and action `u` moves the state to `u` whatever it was. `D` is half and half.
The world shows `true` twice. At turn 1 the policy that began with `false`
predicted the outcome `false` with certainty and is ruled out; the policy that
began with `true` is not. So their `F` differ, and a common `F` at turn 1
cannot be assumed. -/

namespace TurnExample

/-- The model of the worked case. -/
noncomputable def model : ForwardModel Bool Bool Bool where
  B := fun u _ s' => if s' = u then 1 else 0
  B_nonneg := fun _ _ _ => by split_ifs <;> norm_num
  B_rowsum := fun _ _ => by simp
  A := fun s o => if s = o then 1 else 0
  A_nonneg := fun _ _ => by split_ifs <;> norm_num
  A_colsum := fun _ => by simp
  q₀ := fun _ => 1 / 2
  q₀_nonneg := fun _ => by norm_num
  q₀_sum := by simp

/-- A two-step trial on that model, indifferent preferences, uniform habit. -/
noncomputable def trial : Trial Bool Bool Bool 2 where
  gen := ⟨model, Preference.constant (fun _ => 1 / 2) (fun _ => by norm_num),
    Habit.uniform _⟩
  betaPrior := ⟨1, one_pos⟩
  horizon_pos := by norm_num

/-- The world shows `true` at every step. -/
def obs : ℕ → Bool := fun _ => true

theorem actionAt_const (u : Bool) : trial.actionAt (fun _ => u) 0 = u := by
  simp [Trial.actionAt, policySeq]

/-- Every policy has a belief at turn 0: the first observation is possible. -/
theorem belief_zero (π : Policy Bool 2) : ∃ s, trial.beliefUnder obs π 0 = some s := by
  cases h : trial.beliefUnder obs π 0 with
  | some s => exact ⟨s, rfl⟩
  | none =>
    have h0 := (bayesUpdate_eq_none_iff _ _ _ _ _).mp h
    simp [observationProbability, predictedState_noTransition, initialBeliefAsBelief,
      trial, model, obs] at h0

/-- The policy that begins with `false` is ruled out at turn 1. -/
theorem false_ruledOut : trial.beliefUnder obs (fun _ => false) 1 = none := by
  obtain ⟨s, hs⟩ := belief_zero (fun _ => false)
  rw [trial.beliefUnder_succ obs _ 0 hs, bayesUpdate_eq_none_iff, actionAt_const]
  simp [observationProbability, predictedState, trial, model, obs]

/-- The policy that begins with `true` still has a belief at turn 1. -/
theorem true_kept : ∃ s, trial.beliefUnder obs (fun _ => true) 1 = some s := by
  obtain ⟨s, hs⟩ := belief_zero (fun _ => true)
  cases h : trial.beliefUnder obs (fun _ => true) 1 with
  | some s' => exact ⟨s', rfl⟩
  | none =>
    rw [trial.beliefUnder_succ obs _ 0 hs, bayesUpdate_eq_none_iff, actionAt_const] at h
    have h0 := h
    have hsum := s.sum_one
    simp [observationProbability, predictedState, trial, model, obs] at h0 hsum
    linarith

/-- **At turn 1 the two policies have different `F`.** -/
theorem freeEnergy_ne :
    trial.freeEnergy obs (fun _ => false) 1 ≠ trial.freeEnergy obs (fun _ => true) 1 := by
  obtain ⟨s, hs⟩ := true_kept
  rw [trial.freeEnergy_of_beliefUnder_none obs _ 1 false_ruledOut]
  exact (trial.freeEnergy_ne_top_of_beliefUnder_some obs _ 1 hs).symm

/-- The ruled-out policy has posterior mass 0 at every temperature. -/
theorem false_posterior_zero (β : PolicyTemperature) :
    trial.policyPosterior obs β 1 (fun _ => false) = 0 :=
  trial.policyPosterior_of_ruledOut obs β 1 _ false_ruledOut

end TurnExample

end DarkTower.AIF
