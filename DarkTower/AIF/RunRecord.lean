import DarkTower.AIF.StepRecord
import DarkTower.AIF.TrialLearning

/-!
# The record of a run: a whole trial, a stopped run, two levels, several kinds

Diagram queue DQ11 (`futon2 wm-defproject.clj`). `StepRecord` says what a run
must record of one step with one outcome observed. This module says what
must be recorded of a run, on top of it, and does not change `StepRecord`.

* **What was received at a step** (`Rcv`): an outcome (`said`), a vector read
  through a kernel (`soft`, what a level receives from the level below), or
  nothing. `StepRecord.likOf` is the likelihood of what was received in each
  state; there is none for nothing received.
* `BeliefValidWith`: `StepRecord.BeliefValid` with that likelihood in place
  of `A s obs`. `beliefValidWith_said_iff`: for an outcome observed it **is**
  `BeliefValid`.
* `BeliefValidNothing`: **a step with nothing received**: the belief is the
  prior, `F` is `F` before, and the logarithm of the evidence is **absent**,
  not 0 (DQ5; the code records no `F` term there).
* `ValidRcv`: a valid step for what was received. `validRcv_said_iff`: for
  the outcome in the record's `obs` it is `StepRecord.Valid`.
* `ValidAtStop`: **the step at which a run stops** (DQ4): everything a step
  has up to the temperature and the state estimate, no action, and nothing
  handed down.
* `TrialRecord`, `TrialRecord.Valid`: **the record of a trial**, stopped or
  run to its planned length.
  - A step, what was received at it, and the end-of-run estimate about it
    are stored exactly for the steps up to the stop: **nothing is stored for
    a step after the stop** (`Valid.step_none_after`, `rcv_none_after`).
  - Every step records the same model, preferences, habit, starting
    temperature and policies.
  - **The chain** one step cannot hold: a policy's prior at a step is its
    belief at the step before pushed through its last action, with exactly
    the same support; a policy with no belief has no prior; `F` before is
    the `F` of the step before, as the same number.
  - **Learning**: the model, preference, first-state belief and habit the
    steps record are the ones read from the counts before the run; the counts
    after are those plus the learning rate times what was received against
    the end-of-run estimates, over the steps run; the habit grows by the
    posterior at the stop.
  - `Valid.ruledOut_stays`: a policy with no belief at a step has none at the
    next.
* `TwoLevelRecord`, `TwoLevelRecord.Valid`: **two levels**, with the one-kind
  link. One lower trial record for each upper step run. The lower run at an
  upper step starts from the link applied to what the upper level handed
  down for that step; what it passes up is its end-of-run estimate of its
  first state; the upper level receives that as a soft vector read through
  the link, and learns from the link applied to it; the lower counts after
  one run are the counts before the next.
* `KindTables`, `KindTables.Flattens`: **several kinds of outcome**. The
  step's outcome index is the whole observation, numbered by `whole`. Beside
  the step are recorded each kind's likelihood, its precision and the rate of
  the precision, its preference and its outcome. The step's likelihood is the
  product over kinds of the per-kind likelihood made precise; its preference
  the product of the per-kind preferences; its outcome the whole observation
  of the per-kind outcomes. `G` is then for the whole observation, since
  `StepRecord.GValid` rolls out the step's own likelihood (DQ2).
* `Concentrations.preference_pos`: **a preference read from counts is
  positive at every step**, so for a trial read from counts
  `StepRecord.PreferenceValid` asks no more than the trial has (the open
  point from r13 Q3). A `Turn` trial whose preference has a zero is not read
  from counts and has no valid record; that is declared, not repaired.

## Declared

* **`obs` in a step that did not receive an outcome.** `StepRecord.obs` is
  not optional. In a step whose `Rcv` is `soft` or `nothing` it is not read
  by `ValidRcv`; a producer must not take it as what was observed. Making it
  optional changes `StepRecord` and is not done here.
* **Not checked: that the end-of-run estimates are the smoothing of the
  recorded beliefs.** `smoothed` is recorded and checked to be a
  distribution; the backward pass that produces it is not restated over
  records. The transition counts, which need pairwise smoothing, are not in
  the record.
* **Not proved: that the quantities `Turn` and `TrialLearning` define give a
  valid record**, and there is **no executable check** over rationals with a
  soundness proof. Both are open criteria of DQ11. Until the first is
  proved, `TrialRecord.Valid` is not shown to be satisfiable by a real run.
* The two-level record is for the one-kind link and a lower trial. Several
  lower factors and upper kinds, and more than two levels, are recorded by
  the same relations per kind and per pair of levels; they are not written
  out.
* The precision recorded per kind is checked against its rate (`ζ = 1/rate`,
  or 0 for a muted kind). That the rate is the one `PrecisionLearning`
  computes from the run is not checked here.
* Tolerances are as in `StepRecord`. Copies of one number in two places
  (`F` before, carried counts) are asked to be equal, not close.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- What a level received at a step. -/
inductive Rcv (nS nO : ℕ)
  /-- An outcome. -/
  | said (o : Fin nO)
  /-- A vector `ξ` over `n` values read through the kernel `K`, and the
  outcome vector `ℓ` that learning uses. -/
  | soft (n : ℕ) (K : Fin nS → Fin n → ℝ) (ξ : Fin n → ℝ) (ℓ : Fin nO → ℝ)
  /-- Nothing. -/
  | nothing

namespace Rcv

variable {nS nO : ℕ}

/-- The outcome vector learning uses: the point vector of an outcome, the
recorded vector for a soft input, zero for nothing received. -/
def vec : Rcv nS nO → Fin nO → ℝ
  | said o => fun o' => if o' = o then 1 else 0
  | soft _ _ _ ℓ => ℓ
  | nothing => fun _ => 0

end Rcv

namespace StepRecord

variable {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H)

/-- The likelihood of what was received, in each state. None for nothing
received. -/
noncomputable def likOf : Rcv nS nO → Option (Fin nS → ℝ)
  | .said o => some fun s => r.A s o
  | .soft _ K ξ _ => some fun s => Real.exp (∑ ω, ξ ω * Real.log (K s ω))
  | .nothing => none

/-- The probability a prior gives what was received. -/
noncomputable def evidenceWith (lik pr : Fin nS → ℝ) : ℝ := ∑ s, lik s * pr s

/-- `BeliefValid` with the likelihood `lik` of what was received. -/
structure BeliefValidWith (lik : Fin nS → ℝ) (ε : ℝ) : Prop where
  first : r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0
  prior_iff : ∀ p, (r.priorUnder p).isSome ↔ (r.FBefore p).isSome
  prior_dist : ∀ p pr, r.priorUnder p = some pr → IsDist ε pr
  belief_iff : ∀ p, (r.belief p).isSome ↔
    ∃ pr, r.priorUnder p = some pr ∧ 0 < evidenceWith lik pr
  belief_dist : ∀ p b, r.belief p = some b → IsDist ε b
  bayes : ∀ p pr b, r.priorUnder p = some pr → r.belief p = some b →
    ∀ s, |b s - lik s * pr s / evidenceWith lik pr| ≤ ε
  zero_iff : ∀ p pr b, r.priorUnder p = some pr → r.belief p = some b →
    ∀ s, b s = 0 ↔ lik s * pr s = 0
  F_iff : ∀ p, ((r.F p).value).isSome ↔ (r.belief p).isSome
  logEvidence_iff : ∀ p, (r.logEvidence p).isSome ↔ (r.belief p).isSome
  logEvidence_eq : ∀ p pr l, r.priorUnder p = some pr → r.logEvidence p = some l →
    Real.exp (l - ε) ≤ evidenceWith lik pr ∧ evidenceWith lik pr ≤ Real.exp (l + ε)
  F_eq : ∀ p f fb l, (r.F p).value = some f → r.FBefore p = some fb →
    r.logEvidence p = some l → |f - (fb - l)| ≤ ε

/-- **For an outcome observed it is `BeliefValid`.** -/
theorem beliefValidWith_said_iff (ε : ℝ) :
    r.BeliefValidWith (fun s => r.A s r.obs) ε ↔ r.BeliefValid ε :=
  ⟨fun h => ⟨h.first, h.prior_iff, h.prior_dist, h.belief_iff, h.belief_dist, h.bayes,
      h.zero_iff, h.F_iff, h.logEvidence_iff, h.logEvidence_eq, h.F_eq⟩,
    fun h => ⟨h.first, h.prior_iff, h.prior_dist, h.belief_iff, h.belief_dist, h.bayes,
      h.zero_iff, h.F_iff, h.logEvidence_iff, h.logEvidence_eq, h.F_eq⟩⟩

/-- **A step with nothing received.** The belief is the prior and `F` is `F`
before. The logarithm of the evidence is absent: there was no evidence. -/
structure BeliefValidNothing (ε : ℝ) : Prop where
  first : r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0
  prior_iff : ∀ p, (r.priorUnder p).isSome ↔ (r.FBefore p).isSome
  prior_dist : ∀ p pr, r.priorUnder p = some pr → IsDist ε pr
  belief_eq : ∀ p, r.belief p = r.priorUnder p
  logEvidence_absent : ∀ p, r.logEvidence p = none
  F_eq : ∀ p, (r.F p).value = r.FBefore p

/-- The belief square, for what was received. -/
def BeliefValidRcv (rc : Rcv nS nO) (ε : ℝ) : Prop :=
  match r.likOf rc with
  | some lik => r.BeliefValidWith lik ε
  | none => r.BeliefValidNothing ε

theorem beliefValidRcv_said (o : Fin nO) (ε : ℝ) :
    r.BeliefValidRcv (.said o) ε ↔ r.BeliefValidWith (fun s => r.A s o) ε := Iff.rfl

theorem beliefValidRcv_nothing (ε : ℝ) :
    r.BeliefValidRcv .nothing ε ↔ r.BeliefValidNothing ε := Iff.rfl

/-- **A valid step for what was received.** -/
structure ValidRcv (rc : Rcv nS nO) (ε : ℝ) : Prop where
  model : r.ModelValid ε
  preference : r.PreferenceValid ε
  belief : r.BeliefValidRcv rc ε
  g : r.GValid ε
  posterior : r.PosteriorValid ε
  action : r.ActionValid ε
  handedDown : r.HandedDownValid ε
  /-- Where an outcome was received, the record's `obs` is that outcome. -/
  obs_said : ∀ o, rc = .said o → r.obs = o

/-- **For the outcome in the record it is `StepRecord.Valid`.** -/
theorem validRcv_said_iff (ε : ℝ) : r.ValidRcv (.said r.obs) ε ↔ r.Valid ε := by
  constructor
  · intro h
    exact ⟨h.model, h.preference, (r.beliefValidWith_said_iff ε).mp h.belief, h.g, h.posterior,
      h.action, h.handedDown⟩
  · intro h
    exact ⟨h.model, h.preference, (r.beliefValidWith_said_iff ε).mpr h.belief, h.g,
      h.posterior, h.action, h.handedDown, fun o ho => (Rcv.said.inj ho)⟩

/-- **The step at which a run stops**: the belief, `F`, `G`, the posterior
and the temperature as at any step, and the state estimate; no action, and
nothing handed down. -/
structure ValidAtStop (rc : Rcv nS nO) (ε : ℝ) : Prop where
  model : r.ModelValid ε
  preference : r.PreferenceValid ε
  belief : r.BeliefValidRcv rc ε
  g : r.GValid ε
  posterior : r.PosteriorValid ε
  estimate : ∀ s, |r.stateEstimate s - ∑ p, r.posterior p * r.beliefMass p s| ≤ ε
  no_action : r.action = none
  nothing_handed : r.handedDown = none
  obs_said : ∀ o, rc = .said o → r.obs = o

/-- A step with nothing received has no logarithm of evidence for any
policy. -/
theorem ValidRcv.logEvidence_none_of_nothing {ε : ℝ} (h : r.ValidRcv .nothing ε)
    (p : Fin nP) : r.logEvidence p = none :=
  ((r.beliefValidRcv_nothing ε).mp h.belief).logEvidence_absent p

/-- A policy with no prior at a step has no belief after it, whatever was
received. -/
theorem belief_none_of_prior_none {rc : Rcv nS nO} {ε : ℝ} (h : r.BeliefValidRcv rc ε)
    {p : Fin nP} (hp : r.priorUnder p = none) : r.belief p = none := by
  unfold BeliefValidRcv at h
  cases hl : r.likOf rc with
  | none =>
    rw [hl] at h
    rw [h.belief_eq p, hp]
  | some lik =>
    rw [hl] at h
    by_contra hne
    obtain ⟨pr, hpr, -⟩ := (h.belief_iff p).mp (Option.ne_none_iff_isSome.mp hne)
    rw [hp] at hpr
    exact absurd hpr (by simp)

end StepRecord

/-! ## The record of a trial -/

/-- The record of a trial with `H` planned actions, stopped at `stop`. -/
structure TrialRecord (nP nS nO nU H : ℕ) where
  /-- The step at which the run stopped; `H` for a run to its planned length. -/
  stop : Fin (H + 1)
  step : Fin (H + 1) → Option (StepRecord nP nS nO nU H)
  rcv : Fin (H + 1) → Option (Rcv nS nO)
  /-- The end-of-run estimate of the state at each step run. -/
  smoothed : Fin (H + 1) → Option (Fin nS → ℝ)
  /-- The learning rate. -/
  eta : ℝ
  aBefore : Fin nS → Fin nO → ℝ
  aAfter : Fin nS → Fin nO → ℝ
  cBefore : Fin nO → ℝ
  cAfter : Fin nO → ℝ
  dBefore : Fin nS → ℝ
  dAfter : Fin nS → ℝ
  eBefore : Fin nP → ℝ
  eAfter : Fin nP → ℝ

namespace TrialRecord

variable {nP nS nO nU H : ℕ} (R : TrialRecord nP nS nO nU H)

/-- The outcome vector learning uses at a step; zero where nothing is
stored. -/
def vecAt (t : Fin (H + 1)) : Fin nO → ℝ :=
  match R.rcv t with
  | some rc => rc.vec
  | none => fun _ => 0

/-- The end-of-run estimate at a step; zero where nothing is stored. -/
def smoothedAt (t : Fin (H + 1)) : Fin nS → ℝ :=
  match R.smoothed t with
  | some x => x
  | none => fun _ => 0

/-- **A valid record of a trial**, at tolerance `ε`. -/
structure Valid (ε : ℝ) : Prop where
  /-- Stored exactly for the steps up to the stop. -/
  step_iff : ∀ t, (R.step t).isSome ↔ t ≤ R.stop
  rcv_iff : ∀ t, (R.rcv t).isSome ↔ t ≤ R.stop
  smoothed_iff : ∀ t, (R.smoothed t).isSome ↔ t ≤ R.stop
  index : ∀ t r, R.step t = some r → r.step = t
  /-- Every step records the same model, preferences, habit, starting
  temperature and policies. -/
  same : ∀ t t' r r', R.step t = some r → R.step t' = some r' →
    r.A = r'.A ∧ r.B = r'.B ∧ r.D = r'.D ∧ r.W = r'.W ∧ r.C = r'.C ∧
      (∀ p, (r.E p).value = (r'.E p).value) ∧ r.beta0 = r'.beta0 ∧ r.policy = r'.policy
  /-- Each step before the stop is a valid step for what was received. -/
  before : ∀ t r rc, t < R.stop → R.step t = some r → R.rcv t = some rc → r.ValidRcv rc ε
  /-- The step at the stop. -/
  atStop : ∀ r rc, R.step R.stop = some r → R.rcv R.stop = some rc → r.ValidAtStop rc ε
  /-- The chain: a policy with no belief has no prior at the next step. -/
  chain_none : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r',
    R.step t = some r → R.step ⟨t.val + 1, by omega⟩ = some r' →
    ∀ p, r.belief p = none → r'.priorUnder p = none
  /-- The chain: the prior at the next step is the belief pushed through the
  policy's action, with exactly its support. -/
  chain_some : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r',
    R.step t = some r → R.step ⟨t.val + 1, by omega⟩ = some r' →
    ∀ p b, r.belief p = some b → ∃ pr, r'.priorUnder p = some pr ∧
      ∀ s', |pr s' - ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s'| ≤ ε ∧
        (pr s' = 0 ↔ ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s' = 0)
  /-- The chain: `F` before is the `F` of the step before. -/
  chain_F : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r',
    R.step t = some r → R.step ⟨t.val + 1, by omega⟩ = some r' →
    ∀ p, r'.FBefore p = (r.F p).value
  /-- The model the steps record is the one read from the counts before. -/
  counts_pos : (∀ s o, 0 < R.aBefore s o) ∧ (∀ o, 0 < R.cBefore o) ∧ (∀ s, 0 < R.dBefore s) ∧
    (∀ p, 0 ≤ R.eBefore p)
  model_A : ∀ t r, R.step t = some r → ∀ s o,
    |r.A s o - R.aBefore s o / ∑ o', R.aBefore s o'| ≤ ε
  model_C : ∀ t r, R.step t = some r → ∀ τ o,
    |r.C τ o - R.cBefore o / ∑ o', R.cBefore o'| ≤ ε
  model_D : ∀ t r, R.step t = some r → ∀ s,
    |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ ε
  model_E : ∀ t r, R.step t = some r → ∀ p, (r.E p).value = R.eBefore p
  /-- Learning over the steps run. -/
  eta_nonneg : 0 ≤ R.eta
  smoothed_dist : ∀ t x, R.smoothed t = some x → IsDist ε x
  learn_a : ∀ s o, |R.aAfter s o -
    (R.aBefore s o + R.eta * ∑ t, R.vecAt t o * R.smoothedAt t s)| ≤ ε
  learn_c : ∀ o, |R.cAfter o - (R.cBefore o + R.eta * ∑ t, R.vecAt t o)| ≤ ε
  learn_d : ∀ s, |R.dAfter s - (R.dBefore s + R.smoothedAt 0 s)| ≤ ε
  learn_e : ∀ r, R.step R.stop = some r →
    ∀ p, |R.eAfter p - (R.eBefore p + R.eta * r.posterior p)| ≤ ε

variable {R} {ε : ℝ}

/-- **Nothing is stored for a step after the stop.** -/
theorem Valid.step_none_after (h : R.Valid ε) {t : Fin (H + 1)} (ht : R.stop < t) :
    R.step t = none := by
  by_contra hne
  exact absurd ((h.step_iff t).mp (Option.ne_none_iff_isSome.mp hne)) (not_le.mpr ht)

theorem Valid.rcv_none_after (h : R.Valid ε) {t : Fin (H + 1)} (ht : R.stop < t) :
    R.rcv t = none := by
  by_contra hne
  exact absurd ((h.rcv_iff t).mp (Option.ne_none_iff_isSome.mp hne)) (not_le.mpr ht)

/-- What is not stored adds no count. -/
theorem Valid.vecAt_after (h : R.Valid ε) {t : Fin (H + 1)} (ht : R.stop < t) (o : Fin nO) :
    R.vecAt t o = 0 := by
  unfold vecAt
  rw [h.rcv_none_after ht]

/-- A step with nothing received adds no likelihood or preference count. -/
theorem vecAt_nothing {t : Fin (H + 1)} (ht : R.rcv t = some .nothing) (o : Fin nO) :
    R.vecAt t o = 0 := by
  unfold vecAt
  rw [ht]
  rfl

/-- **A policy ruled out stays ruled out**: with no belief at a step before
the stop, it has none at the next. -/
theorem Valid.ruledOut_stays (h : R.Valid ε) (t : Fin (H + 1)) (ht : t.val < H)
    (hstop : t < R.stop) {r r' : StepRecord nP nS nO nU H} (hr : R.step t = some r)
    (hr' : R.step ⟨t.val + 1, by omega⟩ = some r') {p : Fin nP} (hb : r.belief p = none) :
    r'.belief p = none := by
  have hprior := h.chain_none t ht r r' hr hr' p hb
  have hle : (⟨t.val + 1, by omega⟩ : Fin (H + 1)) ≤ R.stop := by
    rw [Fin.le_def]; exact Nat.succ_le_of_lt (Fin.lt_def.mp hstop)
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp ((h.rcv_iff _).mpr hle)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact r'.belief_none_of_prior_none (h.before _ r' rc hlt hr' hrc).belief hprior
  · have hr'' : R.step R.stop = some r' := heq ▸ hr'
    have hrc'' : R.rcv R.stop = some rc := heq ▸ hrc
    exact r'.belief_none_of_prior_none (h.atStop r' rc hr'' hrc'').belief hprior

end TrialRecord

/-! ## Two levels -/

/-- The record of two levels joined by the one-kind link: an upper trial,
and one lower trial for each upper step run. -/
structure TwoLevelRecord (nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁ : ℕ) where
  upper : TrialRecord nP₂ nS₂ nO₂ nU₂ H₂
  lower : Fin (H₂ + 1) → Option (TrialRecord nP₁ nS₁ nO₁ nU₁ H₁)
  /-- The link: for each upper outcome, a belief about the lower first state. -/
  link : Fin nO₂ → Fin nS₁ → ℝ
  /-- What the lower run passed up at each upper step. -/
  passed : Fin (H₂ + 1) → Option (Fin nS₁ → ℝ)

namespace TwoLevelRecord

variable {nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁ : ℕ}
  (R : TwoLevelRecord nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁)

/-- What the upper level handed down for upper step `t`: before the first
step, the prediction recorded at step 0; otherwise the prediction recorded at
the step before. -/
def handedFor (t : Fin (H₂ + 1)) : Option (Fin nO₂ → ℝ) :=
  if h : t.val = 0 then (R.upper.step t).bind fun r => r.handedFirst
  else (R.upper.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown

/-- **A valid record of two levels.** -/
structure Valid (ε : ℝ) : Prop where
  upper : R.upper.Valid ε
  link_dist : ∀ o, IsDist ε (R.link o)
  /-- A lower run and what it passed up, exactly for the upper steps run. -/
  lower_iff : ∀ t, (R.lower t).isSome ↔ t ≤ R.upper.stop
  passed_iff : ∀ t, (R.passed t).isSome ↔ t ≤ R.upper.stop
  lower_valid : ∀ t L, R.lower t = some L → L.Valid ε
  /-- Descent: the lower run starts from the link applied to what was handed
  down for this upper step. -/
  descend : ∀ t L r₁ d, R.lower t = some L → L.step 0 = some r₁ → R.handedFor t = some d →
    ∀ s, |r₁.D s - ∑ o, R.link o s * d o| ≤ ε
  /-- Something was handed down for every upper step run. -/
  handed_some : ∀ t, t ≤ R.upper.stop → (R.handedFor t).isSome
  /-- Ascent: what is passed up is the lower run's end-of-run estimate of its
  first state. -/
  ascend : ∀ t L, R.lower t = some L → R.passed t = L.smoothed 0
  /-- The upper level receives it as a soft vector read through the link,
  and learns from the link applied to it. -/
  received : ∀ t x r₂, R.passed t = some x → R.upper.step t = some r₂ →
    ∃ K ℓ, R.upper.rcv t = some (.soft nS₁ K x ℓ) ∧
      (∀ s₂ s₁, |K s₂ s₁ - ∑ o, r₂.A s₂ o * R.link o s₁| ≤ ε) ∧
      (∀ o, |ℓ o - ∑ s₁, R.link o s₁ * x s₁| ≤ ε)
  /-- The lower counts after one run are the counts before the next. -/
  carried : ∀ (t : Fin (H₂ + 1)) (ht : t.val < H₂) L L',
    R.lower t = some L → R.lower ⟨t.val + 1, by omega⟩ = some L' →
    L'.aBefore = L.aAfter ∧ L'.cBefore = L.cAfter ∧ L'.dBefore = L.dAfter ∧
      L'.eBefore = L.eAfter

variable {R} {ε : ℝ}

/-- No lower run is stored for an upper step after the stop. -/
theorem Valid.lower_none_after (h : R.Valid ε) {t : Fin (H₂ + 1)} (ht : R.upper.stop < t) :
    R.lower t = none := by
  by_contra hne
  exact absurd ((h.lower_iff t).mp (Option.ne_none_iff_isSome.mp hne)) (not_le.mpr ht)

end TwoLevelRecord

/-! ## Several kinds of outcome -/

/-- What is recorded per kind beside a step whose outcome is the whole
observation: `nK` kinds, kind `m` with `nOk m` outcome levels. -/
structure KindTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS nO : ℕ) where
  /-- Each kind's likelihood. -/
  Ak : ∀ m, Fin nS → Fin (nOk m) → ℝ
  /-- The precision of each kind, in each state. -/
  zeta : Fin nK → Fin nS → ℝ
  /-- The rate of each precision. -/
  rate : Fin nK → Fin nS → ℝ
  /-- Each kind's preference. -/
  Ck : ∀ m, Fin (nOk m) → ℝ
  /-- Each kind's outcome at this step. -/
  obsK : ∀ m, Fin (nOk m)
  /-- How the whole observation is numbered. -/
  whole : Fin nO ≃ (∀ m, Fin (nOk m))

namespace KindTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ} (k : KindTables nK nOk nS nO)

/-- Kind `m`'s likelihood made precise: each entry raised to the precision
and renormalised (`Modal.temper`). -/
noncomputable def tempered (m : Fin nK) (s : Fin nS) (a : Fin (nOk m)) : ℝ :=
  k.Ak m s a ^ k.zeta m s / ∑ b, k.Ak m s b ^ k.zeta m s

/-- **The step's fields are the whole-observation form of the per-kind
tables.** -/
structure Flattens {nP nU H : ℕ} (r : StepRecord nP nS nO nU H) (ε : ℝ) : Prop where
  kind_dist : ∀ m s, IsDist ε (k.Ak m s)
  pref_dist : ∀ m, IsDist ε (k.Ck m) ∧ ∀ a, 0 < k.Ck m a
  /-- A precision is one over its rate, or 0 for a muted kind. -/
  precision : ∀ m s, k.zeta m s = 0 ∨ (0 < k.rate m s ∧ |k.zeta m s * k.rate m s - 1| ≤ ε)
  /-- The step's likelihood is the product over kinds. -/
  likelihood : ∀ s o, |r.A s o - ∏ m, k.tempered m s (k.whole o m)| ≤ ε
  /-- The step's preference is the product over kinds, at every step. -/
  preference : ∀ τ o, |r.C τ o - ∏ m, k.Ck m (k.whole o m)| ≤ ε
  /-- The step's outcome is the whole observation of the per-kind outcomes. -/
  outcome : r.obs = k.whole.symm k.obsK

/-- The per-kind outcomes are read back from the step's outcome. -/
theorem Flattens.obsK_eq {nP nU H : ℕ} {r : StepRecord nP nS nO nU H} {ε : ℝ}
    (h : k.Flattens r ε) (m : Fin nK) : k.whole r.obs m = k.obsK m := by
  rw [h.outcome, Equiv.apply_symm_apply]

end KindTables

/-! ## A preference read from counts is positive -/

namespace Concentrations

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Nonempty S] [Nonempty O] {T : ℕ} (c : Concentrations S O U T)

/-- **A preference read from counts is positive at every step.** So for a
trial read from counts, the record's `PreferenceValid` asks no more than the
trial has. -/
theorem preference_pos (τ : ℕ) (o : O) : 0 < c.preference.mass τ o := by
  simp only [preference, Preference.constant_mass]
  exact div_pos (c.c_pos o) c.c_total_pos

end Concentrations

end DarkTower.AIF
