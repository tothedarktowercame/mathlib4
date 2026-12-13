import DarkTower.AIF.Certificates

/-!
# The record of one step of a trial

`Turn` says what one step of a trial computes. This module says what a run
must **record** of such a step so that the record can be checked against
`Turn`: one group of fields for each square of the drawing of the step
(`wip/aif-cascade-squares.html`, section 0; `CascadeOfSquaresLeanTurn`), and
`StepRecord.Valid`, the relations those fields must satisfy.

It follows `Certificates` (Joe, 2026-09-18: "the implemented Clojure code
should be able to give us data that we can certify using exactly this Lean
specification ... the outlines and shapes and data types and results should
match"), and Joe, 2026-12-13: "Lean should be able to verify that when the
Clojure runs, its functioning conforms to the Lean model, which means that the
data structures/shapes need to be verifiable in Lean and therefore also
specified in Lean to a suitable level."

* **Shapes are in the types.** The record is indexed by the number of
  policies, states, outcomes and actions of the run. A vector of the wrong
  length is not a record.
* **Presence is in the types.** Every square's yield is a field. Where a
  producer did not compute a quantity it must say so with a
  `QuantityStatus`, as in `Certificates`; a bare `0` cannot stand for
  "not computed".
* **Validity is a relation on recorded values**, within a declared tolerance
  `ε`. It does not ask that a run be reproducible.

| square | fields | what `Valid` asks |
|---|---|---|
| The model | `A`, `B`, `D`, `W` | each row of `A` and `B`, and `D`, is a distribution; `W ≥ 0` |
| Preferences | `C` | at each step of the trial, a positive distribution |
| Habit | `E` | nonnegative |
| Starting temperature | `beta0` | positive |
| The allowable policies | `policy` | (none: the action each policy takes at each of the trial's `H` actions) |
| Observation | `obs` | (none) |
| Belief under each policy, and F | `priorUnder`, `FBefore`, `logEvidence`, `belief`, `F` | the belief is the prior times the likelihood of the observation, renormalised; a policy has a belief exactly when it had a prior and the evidence is positive; `F` is `FBefore` minus the log of the evidence; at step 0 the prior is `D` and `FBefore` is 0 |
| Expected free energy G | `risk`, `ambiguity`, `novelty`, `G` | each term is the one rolled out from the recorded belief through `A`, `B`, `C`, `W` and the policy's remaining actions; `G` is their combination |
| Posterior and temperature | `logPosterior`, `posterior`, `logPrior`, `policyPrior`, `beta` | a policy has a log posterior exactly when it is live (finite `F`, positive habit); otherwise its posterior is 0; differences of log posteriors over **all** live pairs are those of `ln E − F − G/β` (of `ln E − G/β` for the prior); each posterior is the exponential of its logarithm to a factor `e^{±ε}`; the precision equation holds |
| Action | `stateEstimate`, `action` | the estimate is the posterior-weighted belief; no action has more posterior mass; no action at the last step |
| What is handed down | `handedDown`, `handedFirst` | the likelihood applied to the posterior-weighted predicted next state; nothing at the last step; at step 0 also the likelihood applied to `D` |

Indices: the trial has `H` actions and the steps `0 … H`, as `Turn.Trial`
has. `B u s s'` is the probability of `s'` after `u` from `s`. Preferences are
indexed by step and policies by action, so every clause ranges over a finite
index.

## Corrected after claude-11's reading (whistle r12, 2026-12-13)

The first form of `Valid` had six defects; each is a criterion of DQ11 in
`wm-defproject.clj` and is corrected here.

1. (DQ11.2) The posterior check bound only pairs of policies with positive
   posterior, so a point mass on one policy passed. Now the logarithms are
   recorded and compared over all live pairs. `Valid.posterior_pos` and
   `Valid.posterior_odds_le` state what a point mass among several live
   policies now violates.
2. (DQ11.3) A policy with habit 0 was scored as habit 1, since
   `Real.log 0 = 0`. It is now not live: `Valid.posterior_eq_zero_of_habit_zero`.
3. (DQ11.4) Belief and `F` were tied to nothing. The belief before the
   observation, `F` before this step, and the log of the evidence are now
   recorded and checked.
4. (DQ11.5) The terms of `G` were free. They are now `riskOf`, `ambiguityOf`
   and `noveltyOf`.
5. (DQ11.6) The policy-averaged state is recorded; what is handed down is
   checked; there is no action at the last step.
6. (DQ11.7) Preferences and policies range over the trial's steps and
   actions; a preference is a positive distribution.

From its second reading (r13):

7. (DQ11.8) Tolerances on probabilities were absolute, so where the
   observation was unlikely under every policy (evidence below `ε`) any
   belief and a wrong posterior passed. The evidence and the posteriors are
   now known to a factor `e^{±ε}` of their recorded logarithms, and Bayes is
   checked in quotient form. Tolerances on `F`, on the terms of `G` and on
   the precision equation stay absolute.
8. (DQ11.9) What is handed down before the first step (`handedFirst`).

From its third reading (r14):

9. (DQ11) The tolerance on the terms of `G` was absolute, and the score
   divides `G` by the temperature: at `β = 0.01` the recorded odds could be a
   factor of two from `Turn`'s. The tolerance is now `ε·β`.
10. (DQ11) A belief could be recorded as zero where it was only small, which
    would rule a policy out at the next step. `BeliefValid.zero_iff` asks for
    zero exactly where the likelihood times the prior is zero.

Declared: the tolerance on the precision equation is absolute. It bounds the
recorded temperature's distance from a root only where the equation is not
nearly flat in `β`.

Open, from r13: `PreferenceValid` is stricter than `Turn.Preference`, which
asks only `C ≥ 0`. A `Turn` step with a zero in `C` has a policy with
infinite `G` and finite `F`, and has no valid record here (DQ11.10).

## Not done

* An executable check over rationals with a soundness proof, as
  `CertificateChecker` has for `GCertificate` (DQ11). The record already holds
  the logarithms of the evidence and of the posteriors; `ln E`, `ln C` and the
  logarithms inside risk and ambiguity are still taken by `Valid`, not
  recorded.
* Nothing here proves that the quantities `Turn` defines satisfy `Valid`
  (DQ11), so `Valid` is not yet shown to be satisfiable by a real step. The
  definitions follow `Trial.beliefUnder`, `Trial.freeEnergy`,
  `Trial.expectedFreeEnergy` (with `Modal.risk_of_pos` for the form of risk)
  and `Trial.predictedOutcomeAt`.
* One step's record does not chain to the step before: that `priorUnder` is
  the previous belief pushed through the policy's last action, and `FBefore`
  the previous `F`, belongs to the record of a trial. So does the smoothed
  state estimate that learning uses; `stateEstimate` here is the filtered one.
* Learning, two levels, and several kinds of outcome are not here.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- A recorded quantity, with how it came to its value. -/
structure Recorded (α : Type*) where
  value : α
  status : QuantityStatus

/-- `v` is a distribution within `ε`: nonnegative, summing to one. -/
def IsDist {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ |∑ i, v i - 1| ≤ ε

theorem IsDist.mono {n : ℕ} {ε ε' : ℝ} {v : Fin n → ℝ} (h : IsDist ε v) (hε : ε ≤ ε') :
    IsDist ε' v := ⟨h.1, h.2.trans hε⟩

/-- The record of one step of a trial with `nP` policies, `nS` states, `nO`
outcomes, `nU` actions and `H` actions in the trial (steps `0 … H`). One group
of fields for each square. -/
structure StepRecord (nP nS nO nU H : ℕ) where
  /-- Which step of the trial this is. -/
  step : Fin (H + 1)
  -- The model
  A : Fin nS → Fin nO → ℝ
  /-- `B u s s'`: the probability of `s'` after action `u` from `s`. -/
  B : Fin nU → Fin nS → Fin nS → ℝ
  D : Fin nS → ℝ
  W : Fin nO → Fin nS → ℝ
  -- Preferences, by step of the trial
  C : Fin (H + 1) → Fin nO → ℝ
  -- Habit
  E : Fin nP → Recorded ℝ
  -- Starting temperature
  beta0 : ℝ
  -- The allowable policies: the action each takes at each of the trial's actions
  policy : Fin nP → Fin H → Fin nU
  -- Observation at this step
  obs : Fin nO
  /-- Each policy's belief before this step's observation. `none`: the policy
  was ruled out at an earlier step. -/
  priorUnder : Fin nP → Option (Fin nS → ℝ)
  /-- `F` of each policy before this step; 0 at step 0. -/
  FBefore : Fin nP → Option ℝ
  /-- The logarithm of the probability each policy gave this observation. -/
  logEvidence : Fin nP → Option ℝ
  /-- Belief under each policy after the observation. `none`: ruled out. -/
  belief : Fin nP → Option (Fin nS → ℝ)
  F : Fin nP → Recorded (Option ℝ)
  -- Expected free energy G and its terms
  risk : Fin nP → Recorded ℝ
  ambiguity : Fin nP → Recorded ℝ
  novelty : Fin nP → Recorded ℝ
  G : Fin nP → ℝ
  /-- The logarithm of each policy's posterior. `none`: the policy is not
  live, and its posterior is 0. -/
  logPosterior : Fin nP → Option ℝ
  posterior : Fin nP → ℝ
  logPrior : Fin nP → Option ℝ
  policyPrior : Fin nP → ℝ
  beta : ℝ
  /-- The posterior-weighted belief about the state at this step. -/
  stateEstimate : Fin nS → ℝ
  /-- The action taken. `none` at the last step. -/
  action : Option (Fin nU)
  /-- The outcome predicted for the next step, which a level below receives
  as its first-state belief through the link. `none` at the last step. -/
  handedDown : Option (Fin nO → ℝ)
  /-- The outcome predicted for step 0 before anything is observed, which
  starts the first run of a level below. Present exactly at step 0. -/
  handedFirst : Option (Fin nO → ℝ)

namespace StepRecord

variable {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H)

/-! ### Belief and F -/

/-- The probability a prior belief gives this step's observation. -/
noncomputable def evidence (pr : Fin nS → ℝ) : ℝ := ∑ s, r.A s r.obs * pr s

/-- The mass policy `p`'s belief gives state `s`; 0 where `p` is ruled out. -/
noncomputable def beliefMass (p : Fin nP) (s : Fin nS) : ℝ :=
  match r.belief p with
  | some b => b s
  | none => 0

/-- The model square's fields are distributions. -/
def ModelValid (ε : ℝ) : Prop :=
  (∀ s, IsDist ε (r.A s)) ∧ (∀ u s, IsDist ε (r.B u s)) ∧ IsDist ε r.D ∧ (∀ o s, 0 ≤ r.W o s)

/-- Each step's preference is a positive distribution. -/
def PreferenceValid (ε : ℝ) : Prop :=
  ∀ τ, IsDist ε (r.C τ) ∧ ∀ o, 0 < r.C τ o

/-- The belief is the prior times the likelihood of the observation,
renormalised, and `F` grows by minus the log of the evidence. -/
structure BeliefValid (ε : ℝ) : Prop where
  /-- At step 0 every policy starts from `D` with `F = 0`. -/
  first : r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0
  prior_iff : ∀ p, (r.priorUnder p).isSome ↔ (r.FBefore p).isSome
  prior_dist : ∀ p pr, r.priorUnder p = some pr → IsDist ε pr
  /-- A policy has a belief exactly when it had a prior that gave the
  observation positive probability. -/
  belief_iff : ∀ p, (r.belief p).isSome ↔ ∃ pr, r.priorUnder p = some pr ∧ 0 < r.evidence pr
  belief_dist : ∀ p b, r.belief p = some b → IsDist ε b
  /-- Bayes, in quotient form: `belief = likelihood · prior / evidence`. The
  evidence is positive by `belief_iff`. -/
  bayes : ∀ p pr b, r.priorUnder p = some pr → r.belief p = some b →
    ∀ s, |b s - r.A s r.obs * pr s / r.evidence pr| ≤ ε
  /-- A state has belief zero exactly when the likelihood times the prior
  is zero there. A small belief may not be recorded as zero: the next
  observation might be possible only in that state. -/
  zero_iff : ∀ p pr b, r.priorUnder p = some pr → r.belief p = some b →
    ∀ s, b s = 0 ↔ r.A s r.obs * pr s = 0
  F_iff : ∀ p, ((r.F p).value).isSome ↔ (r.belief p).isSome
  logEvidence_iff : ∀ p, (r.logEvidence p).isSome ↔ (r.belief p).isSome
  /-- The recorded logarithm is the logarithm of the evidence, within `ε` as
  a logarithm: the evidence is known to a factor, however small it is. -/
  logEvidence_eq : ∀ p pr l, r.priorUnder p = some pr → r.logEvidence p = some l →
    Real.exp (l - ε) ≤ r.evidence pr ∧ r.evidence pr ≤ Real.exp (l + ε)
  /-- `F = F before − ln evidence`. -/
  F_eq : ∀ p f fb l, (r.F p).value = some f → r.FBefore p = some fb →
    r.logEvidence p = some l → |f - (fb - l)| ≤ ε

/-! ### Expected free energy, rolled out from the recorded belief -/

/-- The state predicted `k` steps after this one under policy `p`, from the
belief `b`. Beyond the trial's last action it stays as it is. -/
noncomputable def predState (p : Fin nP) (b : Fin nS → ℝ) : ℕ → Fin nS → ℝ
  | 0 => b
  | k + 1 => fun s' =>
      if h : r.step.val + k < H then
        ∑ s, predState p b k s * r.B (r.policy p ⟨r.step.val + k, h⟩) s s'
      else predState p b k s'

/-- The outcome predicted `k` steps after this one. -/
noncomputable def predOutcome (p : Fin nP) (b : Fin nS → ℝ) (k : ℕ) (o : Fin nO) : ℝ :=
  ∑ s, r.predState p b k s * r.A s o

/-- Risk over the steps left: the divergence of each predicted outcome from
that step's preference (`Modal.risk_of_pos`). -/
noncomputable def riskOf (p : Fin nP) (b : Fin nS → ℝ) : ℝ :=
  ∑ k : Fin (H - r.step.val), ∑ o,
    r.predOutcome p b (k.val + 1) o *
      Real.log (r.predOutcome p b (k.val + 1) o /
        r.C ⟨r.step.val + k.val + 1, by have := k.isLt; omega⟩ o)

/-- Ambiguity over the steps left: the expected entropy of the likelihood. -/
noncomputable def ambiguityOf (p : Fin nP) (b : Fin nS → ℝ) : ℝ :=
  ∑ k : Fin (H - r.step.val), ∑ s,
    r.predState p b (k.val + 1) s * (-∑ o, r.A s o * Real.log (r.A s o))

/-- Novelty over the steps left (`Trial.noveltyStep`). It has no logarithm. -/
noncomputable def noveltyOf (p : Fin nP) (b : Fin nS → ℝ) : ℝ :=
  ∑ k : Fin (H - r.step.val), ∑ s,
    r.predState p b (k.val + 1) s * ∑ o, r.A s o * r.W o s

/-- Each term of `G` is the one rolled out from the recorded belief, `G` is
their combination, and a term claimed identically zero is zero. The
tolerance is `ε·β`: the score divides `G` by the temperature, so an error of
`ε·β` in `G` is an error of `ε` in the score. -/
structure GValid (ε : ℝ) : Prop where
  risk_eq : ∀ p b, r.belief p = some b → |(r.risk p).value - r.riskOf p b| ≤ ε * r.beta
  ambiguity_eq : ∀ p b, r.belief p = some b →
    |(r.ambiguity p).value - r.ambiguityOf p b| ≤ ε * r.beta
  novelty_eq : ∀ p b, r.belief p = some b →
    |(r.novelty p).value - r.noveltyOf p b| ≤ ε * r.beta
  sum_eq : ∀ p, (r.belief p).isSome →
    |r.G p - ((r.risk p).value + (r.ambiguity p).value - (r.novelty p).value)| ≤ ε * r.beta
  novelty_zero : ∀ p red, (r.novelty p).status = .reducedIdenticallyZero red →
    (r.novelty p).value = 0
  ambiguity_zero : ∀ p red, (r.ambiguity p).status = .reducedIdenticallyZero red →
    (r.ambiguity p).value = 0

/-! ### Posterior and temperature -/

/-- A policy is **live**: it has a finite `F` and positive habit. Only live
policies have posterior mass. -/
def Live (p : Fin nP) : Prop := ((r.F p).value).isSome ∧ 0 < (r.E p).value

/-- The score whose differences are the log-odds of the posterior:
`ln E − F − G/β`. Read only for live policies, where `E > 0`. -/
noncomputable def score (p : Fin nP) (f : ℝ) : ℝ :=
  Real.log (r.E p).value - f - r.G p / r.beta

/-- The posterior and the prior over policies have the log-odds of their
scores over all live policies, policies that are not live have mass zero, and
the temperature satisfies the precision equation. -/
structure PosteriorValid (ε : ℝ) : Prop where
  beta0_pos : 0 < r.beta0
  beta_pos : 0 < r.beta
  habit_nonneg : ∀ p, 0 ≤ (r.E p).value
  posterior_dist : IsDist ε r.posterior
  prior_dist : IsDist ε r.policyPrior
  logPosterior_iff : ∀ p, (r.logPosterior p).isSome ↔ r.Live p
  logPrior_iff : ∀ p, (r.logPrior p).isSome ↔ r.Live p
  posterior_none : ∀ p, r.logPosterior p = none → r.posterior p = 0
  prior_none : ∀ p, r.logPrior p = none → r.policyPrior p = 0
  /-- Each posterior is the exponential of its recorded logarithm, to a
  factor. -/
  posterior_exp : ∀ p l, r.logPosterior p = some l →
    Real.exp (l - ε) ≤ r.posterior p ∧ r.posterior p ≤ Real.exp (l + ε)
  prior_exp : ∀ p l, r.logPrior p = some l →
    Real.exp (l - ε) ≤ r.policyPrior p ∧ r.policyPrior p ≤ Real.exp (l + ε)
  /-- Over **all** pairs of live policies. -/
  posterior_odds : ∀ p q lp lq fp fq, r.logPosterior p = some lp → r.logPosterior q = some lq →
    (r.F p).value = some fp → (r.F q).value = some fq →
    |(lp - lq) - (r.score p fp - r.score q fq)| ≤ ε
  prior_odds : ∀ p q lp lq, r.logPrior p = some lp → r.logPrior q = some lq →
    |(lp - lq) - (r.score p 0 - r.score q 0)| ≤ ε
  /-- `β = β₀ + (π − π₀)·G`. -/
  precision : |r.beta0 - r.beta + ∑ p, (r.posterior p - r.policyPrior p) * r.G p| ≤ ε

/-! ### Action and what is handed down -/

/-- The posterior mass of the policies that take action `u` at this step. -/
noncomputable def actionMass (h : r.step.val < H) (u : Fin nU) : ℝ :=
  ∑ p, if r.policy p ⟨r.step.val, h⟩ = u then r.posterior p else 0

/-- The state predicted for the next step: each policy's belief pushed
through its action at this step, weighted by the posterior
(`Trial.predictedStateAt`). This is not the state after the action taken. -/
noncomputable def predictedNext (h : r.step.val < H) (s' : Fin nS) : ℝ :=
  ∑ p, r.posterior p * ∑ s, r.B (r.policy p ⟨r.step.val, h⟩) s s' * r.beliefMass p s

/-- The state estimate is the posterior-weighted belief; the action has the
most posterior mass; there is none at the last step. -/
structure ActionValid (ε : ℝ) : Prop where
  estimate : ∀ s, |r.stateEstimate s - ∑ p, r.posterior p * r.beliefMass p s| ≤ ε
  action_iff : r.action.isSome ↔ r.step.val < H
  most : ∀ (h : r.step.val < H) a, r.action = some a →
    ∀ u, r.actionMass h u ≤ r.actionMass h a + ε

/-- What is handed down is the likelihood applied to the predicted next
state; nothing is handed down at the last step. -/
structure HandedDownValid (ε : ℝ) : Prop where
  handed_iff : r.handedDown.isSome ↔ r.step.val < H
  handed_eq : ∀ (h : r.step.val < H) d, r.handedDown = some d →
    ∀ o, |d o - ∑ s', r.A s' o * r.predictedNext h s'| ≤ ε
  first_iff : r.handedFirst.isSome ↔ r.step.val = 0
  /-- `A·D` (`Trial.predictedStateAt 0`). -/
  first_eq : ∀ d, r.handedFirst = some d → ∀ o, |d o - ∑ s, r.A s o * r.D s| ≤ ε

/-- **A valid record of one step**, at tolerance `ε`. -/
structure Valid (ε : ℝ) : Prop where
  model : r.ModelValid ε
  preference : r.PreferenceValid ε
  belief : r.BeliefValid ε
  g : r.GValid ε
  posterior : r.PosteriorValid ε
  action : r.ActionValid ε
  handedDown : r.HandedDownValid ε

/-- A record whose `F` is marked as computed for every policy with a belief
witnesses that `F` reached the posterior from a computation, not from a
declared neutral value. -/
def FComputedThroughout : Prop :=
  ∀ p, (r.belief p).isSome → (r.F p).status = .computed

/-! ### What the corrected relation refuses -/

variable {r} {ε : ℝ}

/-- A live policy's posterior is at least the exponential of its recorded
logarithm, to the tolerance as a factor. The logarithm is tied to every other
live policy's by `posterior_odds`. -/
theorem Valid.exp_logPosterior_le (h : r.Valid ε) {p : Fin nP} (hp : r.Live p) :
    ∃ l, r.logPosterior p = some l ∧ Real.exp (l - ε) ≤ r.posterior p := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp ((h.posterior.logPosterior_iff p).mpr hp)
  exact ⟨l, hl, (h.posterior.posterior_exp p l hl).1⟩

/-- **The case the first form let through.** At every tolerance, every live
policy has positive posterior: a point mass on one of several live policies
is not valid. -/
theorem Valid.posterior_pos (h : r.Valid ε) {p : Fin nP} (hp : r.Live p) :
    0 < r.posterior p := by
  obtain ⟨l, -, hl⟩ := h.exp_logPosterior_le hp
  exact (Real.exp_pos _).trans_le hl

/-- The posterior odds of two live policies are those of their scores, to
the factor `e^{3ε}`: one tolerance for each posterior and one for the
difference of the logarithms. -/
theorem Valid.posterior_odds_le (h : r.Valid ε) {p q : Fin nP} {fp fq : ℝ}
    (hp : (r.F p).value = some fp) (hq : (r.F q).value = some fq)
    (hEp : 0 < (r.E p).value) (hEq : 0 < (r.E q).value) :
    r.posterior p ≤
      r.posterior q * Real.exp (r.score p fp - r.score q fq + 3 * ε) := by
  have lp : r.Live p := ⟨by simp [hp], hEp⟩
  have lq : r.Live q := ⟨by simp [hq], hEq⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((h.posterior.logPosterior_iff p).mpr lp)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.posterior.logPosterior_iff q).mpr lq)
  have e1 := (h.posterior.posterior_exp p a ha).2
  have e2 := (h.posterior.posterior_exp q b hb).1
  have e3 := (abs_le.mp (h.posterior.posterior_odds p q a b fp fq ha hb hp hq)).2
  calc r.posterior p ≤ Real.exp (a + ε) := e1
    _ ≤ Real.exp ((b - ε) + (r.score p fp - r.score q fq + 3 * ε)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (b - ε) * Real.exp (r.score p fp - r.score q fq + 3 * ε) := Real.exp_add _ _
    _ ≤ r.posterior q * Real.exp (r.score p fp - r.score q fq + 3 * ε) :=
        mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le

/-- In an exact record the posterior odds of two live policies are the
exponential of the difference of their scores. -/
theorem Valid.posterior_odds_exact (h : r.Valid 0) {p q : Fin nP} {fp fq : ℝ}
    (hp : (r.F p).value = some fp) (hq : (r.F q).value = some fq)
    (hEp : 0 < (r.E p).value) (hEq : 0 < (r.E q).value) :
    r.posterior p = r.posterior q * Real.exp (r.score p fp - r.score q fq) := by
  have h1 := h.posterior_odds_le hp hq hEp hEq
  have h2 := h.posterior_odds_le hq hp hEq hEp
  simp only [mul_zero, add_zero] at h1 h2
  have hneg : r.score q fq - r.score p fp = -(r.score p fp - r.score q fq) := by ring
  rw [hneg, Real.exp_neg] at h2
  have hpos := Real.exp_pos (r.score p fp - r.score q fq)
  refine le_antisymm h1 ?_
  have := mul_le_mul_of_nonneg_right h2 hpos.le
  rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this

/-- A policy with habit zero has posterior zero: it is not scored as if its
habit were one. -/
theorem Valid.posterior_eq_zero_of_habit_zero (h : r.Valid ε) {p : Fin nP}
    (hE : (r.E p).value = 0) : r.posterior p = 0 := by
  apply h.posterior.posterior_none
  by_contra hne
  have := (h.posterior.logPosterior_iff p).mp (Option.ne_none_iff_isSome.mp hne)
  exact absurd this.2 (by rw [hE]; exact lt_irrefl 0)

/-- A policy with no belief has posterior zero. -/
theorem Valid.posterior_eq_zero_of_no_belief (h : r.Valid ε) {p : Fin nP}
    (hb : r.belief p = none) : r.posterior p = 0 := by
  apply h.posterior.posterior_none
  by_contra hne
  have hl := (h.posterior.logPosterior_iff p).mp (Option.ne_none_iff_isSome.mp hne)
  have := (h.belief.F_iff p).mp hl.1
  simp [hb] at this

/-- A belief is the prior reweighted by the likelihood of the observation, in
an exact record. -/
theorem Valid.belief_eq (h : r.Valid 0) {p : Fin nP} {pr b : Fin nS → ℝ}
    (hpr : r.priorUnder p = some pr) (hb : r.belief p = some b) (s : Fin nS) :
    b s = r.A s r.obs * pr s / r.evidence pr := by
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.belief.bayes p pr b hpr hb s))

/-- At the last step nothing is expected: `G` is zero within the tolerances
of its terms. -/
theorem Valid.G_last (h : r.Valid ε) (hlast : r.step.val = H) {p : Fin nP}
    (hb : (r.belief p).isSome) : |r.G p| ≤ 4 * (ε * r.beta) := by
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  haveI : IsEmpty (Fin (H - r.step.val)) := by
    rw [hlast, Nat.sub_self]; infer_instance
  have h1 := h.g.risk_eq p b hb'
  have h2 := h.g.ambiguity_eq p b hb'
  have h3 := h.g.novelty_eq p b hb'
  have h4 := h.g.sum_eq p hb
  simp only [riskOf, ambiguityOf, noveltyOf, Finset.univ_eq_empty, Finset.sum_empty,
    sub_zero] at h1 h2 h3
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end StepRecord

end DarkTower.AIF
