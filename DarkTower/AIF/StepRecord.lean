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
| Preferences | `C` | nonnegative |
| Habit | `E` | nonnegative |
| Starting temperature | `beta0` | positive |
| The allowable policies | `policy` | (none: the action each policy takes at each step) |
| Observation | `obs` | (none) |
| Belief under each policy, and F | `belief`, `F` | a belief is a distribution; a policy has a belief exactly when it has a finite `F` |
| Expected free energy G | `risk`, `ambiguity`, `novelty`, `G` | `G = risk + ambiguity − novelty`; `0` at the last step; a term claimed identically zero is zero |
| Posterior and temperature | `posterior`, `policyPrior`, `beta` | both are distributions; a policy with no belief has posterior `0`; log-odds between policies are those of `ln E − F − G/β`, and of `ln E − G/β` for the prior; the precision equation holds |
| Action | `action` | no action has more posterior mass |
| What is handed down | `handedDown` | a distribution |

## Known defects (claude-11, whistle r12, 2026-12-13; not yet corrected)

1. The posterior check is vacuous: the log-odds clause binds only pairs with
   both posteriors positive, so a point mass on any policy passes. The same
   for the policy prior. Recording log posteriors and checking all pairs with
   finite `F` would close it.
2. A policy with habit `0` is scored as if its habit were `1`, since
   `Real.log 0 = 0`. Such policies belong with the ruled-out ones.
3. Belief and `F` are tied to nothing: the record lacks each policy's belief
   before this step's observation.
4. The terms of `G` are free; only their sum is checked.
5. Missing: the policy-averaged state; `handedDown` as the model applied to
   the predicted next state; no action at the last step.
6. `C` and `policy` range over all of `ℕ`; they should be bounded by the
   horizon, and `C` should be a positive distribution at each step.

## Not done

* An executable check over rationals with a soundness proof, as
  `CertificateChecker` has for `GCertificate`. The log-odds clauses need a
  bounded approximation of the logarithm, or the producer's logarithms
  recorded and checked for consistency.
* Nothing here proves that the quantities `Turn` defines satisfy `Valid`.
* Learning is recorded once per trial, not per step, and is not here. Nor is
  the record of two levels, or of several kinds of outcome.
* `handedDown` is not tied to the belief and the model.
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
outcomes and `nU` actions. One group of fields for each square. -/
structure StepRecord (nP nS nO nU : ℕ) where
  /-- Which step of the trial this is, and the trial's length. -/
  step : ℕ
  horizon : ℕ
  -- The model
  A : Fin nS → Fin nO → ℝ
  B : Fin nU → Fin nS → Fin nS → ℝ
  D : Fin nS → ℝ
  W : Fin nO → Fin nS → ℝ
  -- Preferences, by step
  C : ℕ → Fin nO → ℝ
  -- Habit
  E : Fin nP → Recorded ℝ
  -- Starting temperature
  beta0 : ℝ
  -- The allowable policies: the action each takes at each step
  policy : Fin nP → ℕ → Fin nU
  -- Observation at this step
  obs : Fin nO
  -- Belief under each policy, and F. `none`: the policy is ruled out.
  belief : Fin nP → Option (Fin nS → ℝ)
  F : Fin nP → Recorded (Option ℝ)
  -- Expected free energy G and its terms
  risk : Fin nP → Recorded ℝ
  ambiguity : Fin nP → Recorded ℝ
  novelty : Fin nP → Recorded ℝ
  G : Fin nP → ℝ
  -- Posterior and temperature, settled together
  posterior : Fin nP → ℝ
  policyPrior : Fin nP → ℝ
  beta : ℝ
  -- Action
  action : Fin nU
  -- What is handed to the level below
  handedDown : Fin nO → ℝ

namespace StepRecord

variable {nP nS nO nU : ℕ} (r : StepRecord nP nS nO nU)

/-- The posterior mass of the policies that take action `u` at this step. -/
noncomputable def actionMass (u : Fin nU) : ℝ :=
  ∑ p, if r.policy p r.step = u then r.posterior p else 0

/-- The score whose differences are the log-odds of the posterior:
`ln E − F − G/β`. -/
noncomputable def score (p : Fin nP) (f : ℝ) : ℝ :=
  Real.log (r.E p).value - f - r.G p / r.beta

/-- The model square's fields are distributions. -/
def ModelValid (ε : ℝ) : Prop :=
  (∀ s, IsDist ε (r.A s)) ∧ (∀ u s, IsDist ε (r.B u s)) ∧ IsDist ε r.D ∧ (∀ o s, 0 ≤ r.W o s)

/-- A belief is a distribution, and a policy has one exactly when its `F` is
finite. -/
def BeliefValid (ε : ℝ) : Prop :=
  (∀ p b, r.belief p = some b → IsDist ε b) ∧
  (∀ p, (r.belief p).isSome ↔ ((r.F p).value).isSome)

/-- `G` is its terms; nothing is expected at the last step; a term claimed
identically zero is zero. -/
def GValid (ε : ℝ) : Prop :=
  (∀ p, |r.G p - ((r.risk p).value + (r.ambiguity p).value - (r.novelty p).value)| ≤ ε) ∧
  (r.step = r.horizon → ∀ p, r.G p = 0) ∧
  (∀ p, 0 ≤ (r.novelty p).value) ∧
  (∀ p red, (r.novelty p).status = .reducedIdenticallyZero red → (r.novelty p).value = 0) ∧
  (∀ p red, (r.ambiguity p).status = .reducedIdenticallyZero red → (r.ambiguity p).value = 0)

/-- The posterior and the prior over policies are distributions with the
log-odds of their scores, a ruled-out policy has posterior zero, and the
temperature satisfies the precision equation. -/
def PosteriorValid (ε : ℝ) : Prop :=
  0 < r.beta0 ∧ 0 < r.beta ∧ (∀ p, 0 ≤ (r.E p).value) ∧
  IsDist ε r.posterior ∧ IsDist ε r.policyPrior ∧
  (∀ p, r.belief p = none → r.posterior p = 0) ∧
  (∀ p q fp fq, (r.F p).value = some fp → (r.F q).value = some fq →
    0 < r.posterior p → 0 < r.posterior q →
    |Real.log (r.posterior p / r.posterior q) - (r.score p fp - r.score q fq)| ≤ ε) ∧
  (∀ p q, 0 < r.policyPrior p → 0 < r.policyPrior q →
    |Real.log (r.policyPrior p / r.policyPrior q) - (r.score p 0 - r.score q 0)| ≤ ε) ∧
  |r.beta0 - r.beta + ∑ p, (r.posterior p - r.policyPrior p) * r.G p| ≤ ε

/-- No action has more posterior mass than the one recorded, within `ε`. -/
def ActionValid (ε : ℝ) : Prop :=
  ∀ u, r.actionMass u ≤ r.actionMass r.action + ε

/-- **A valid record of one step**, at tolerance `ε`. -/
structure Valid (ε : ℝ) : Prop where
  step_le : r.step ≤ r.horizon
  model : r.ModelValid ε
  preference : ∀ τ o, 0 ≤ r.C τ o
  belief : r.BeliefValid ε
  g : r.GValid ε
  posterior : r.PosteriorValid ε
  action : r.ActionValid ε
  handedDown : IsDist ε r.handedDown

/-- A record whose `F` is marked as computed for every policy with a belief
witnesses that `F` reached the posterior from a computation, not from a
declared neutral value. -/
def FComputedThroughout : Prop :=
  ∀ p, (r.belief p).isSome → (r.F p).status = .computed

end StepRecord

end DarkTower.AIF
