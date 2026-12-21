import DarkTower.AIF.StepRecord
import DarkTower.AIF.TrialLearning

/-!
# The record of a run: a whole trial, a stopped run, levels, several kinds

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
  `RunValid` holds the stored steps, chain, estimates, handed belief and
  stopping test. `CountsValid` holds the model and learning clauses which
  read the count fields. `valid_iff_runValid_and_countsValid` proves that
  the existing `Valid` structure is exactly their conjunction.
  - A step, what was received at it, and the end-of-run estimate about it
    are stored exactly for the steps up to the stop: **nothing is stored for
    a step after the stop** (`Valid.step_none_after`, `rcv_none_after`).
  - Every step records the same model, preferences, habit, starting
    temperature and policies.
  - **The chain** one step cannot hold: a policy's prior at a step is its
    belief at the step before pushed through its last action, with exactly
    the same support; a policy with no belief has no prior; `F` before is
    the `F` of the step before, as the same number.
  - **A first-state belief handed down** (`dHanded`; claude-11, r45 Q2 and
    r48): a level under another starts each run from a belief handed down
    to it, not from its own first-state counts. The record says which:
    where `dHanded` is a belief, every step records that belief as its `D`
    (`Valid.handed_D`), and the clause that ties `D` to the first-state
    counts (`Valid.model_D`) is asked only where `dHanded` is `none`. Before
    this field the trial record tied `D` to the counts and the two-level
    record tied it to what was handed down, so a valid two-level record
    forced the two to agree.
  - **Learning**: the model, preference, first-state belief and habit the
    steps record are the ones read from the counts before the run. Each table
    has a forgetting rate and (but for the first-state counts) a learning
    rate; the counts after are the forgetting rate times the counts before
    plus the learning rate times what was received against the end-of-run
    estimates, over the steps run; the habit grows by the posterior at the
    stop. Rate 1 is no forgetting.
  - **The stopping test**: its value is stored for each step run; a run that
    stopped before its planned length stopped where the value is at or below
    the bound, and at every earlier step the value is above it.
  - The temperature at the stop needs no field of its own: `ValidAtStop` has
    `PosteriorValid`, whose precision equation holds at the recorded
    temperature; at the planned last step `G` is 0 within tolerance
    (`StepRecord.Valid.G_last`) and the equation then gives the starting
    temperature, which is DQ4's result.
  - `Valid.ruledOut_stays`: a policy with no belief at a step has none at the
    next.
* `RecLevel`: **the record of a level, seen from the level above**, as
  `Levels.Level` is a level seen from above: the type of the records of its
  runs, which are valid, the first-state belief a run was handed, what it
  passed up, and when one run's record carries to the next (`Carries`).
  `RecLevel.ofTrial`: a trial is a level; it was handed `dHanded`, passes up
  its end-of-run estimate of its first state, and carries its four tables
  with the same rates and the same bound of the stopping test
  (`TrialRecord.Carries`).
* `StackRecord below`, `StackRecord.Valid`: **a level stacked on the level
  `below`**, with the one-kind link. The upper trial's record, and one
  record of the level below for each upper step run. The lower run at an
  upper step was handed the link applied to what the upper level handed
  down for that step (`descend`, read through `below.handed`); what it
  passes up is what `below.passed` says; the upper level receives that as a
  soft vector read through the link, and learns from the link applied to
  it; each lower run's record carries to the next (`below.Carries`). The
  clauses do not mention what the level below is.
* `RecLevel.stack`: **two levels stacked are a level**, so records stack to
  any depth, as `Level.stack` does for runs. It carries (`StackRecord.Carries`)
  when the upper tables and settings carry, the link is the same, and the
  lower record at the upper stop carries to the next run's first lower
  record (claude-11, r48 Q3).
* `TwoLevelRecord` is a trial stacked on a trial; `ThreeLevelRecord` a trial
  stacked on that. `LevelRecordOfRun` proves that runs of stacked levels have
  valid records.
* `KindTables`, `KindTables.Flattens`: **several kinds of outcome**. The
  step's outcome index is the whole observation, numbered by `whole`. Beside
  the step are recorded each kind's likelihood, the precision the step used,
  **one number per kind** (the prior precision: one over the kind's prior
  rate, and exactly 0 for the muted kinds, which are recorded), the precise
  likelihood as stored (`Az`), its preference and its outcome. The step's
  likelihood is the product over kinds of the per-kind likelihood made
  precise; its preference the product of the per-kind preferences; its
  outcome the whole observation of the per-kind outcomes. `G` is then for
  the whole observation, since `StepRecord.GValid` rolls out the step's own
  likelihood (DQ2).
* `TrialKinds`: **the per-kind tables of a trial**: tables for each step
  stored, each flattening to its step, all agreeing with the trial's tables
  on everything but the outcome, and the trial's precision computed from
  those same tables. So the trial's precision cannot be computed from one
  set of tables and the steps recorded under another.
* `TrialPrecision`, `TrialPrecision.Valid`: **the precision of the trial and
  its carry** (DQ15; Joe 2026-12-14: carried, one per kind), recorded once:
  0 on the muted kinds; on the others its rate is `KindTables.rateOf`, the
  kind's prior rate plus the sum over states and steps of the per-state
  terms, computed from the recorded end-of-run estimates and what was
  received, leaving out steps with nothing received; the precision is one
  over the larger of the floor and the rate; and the next trial's prior rate
  is the carried rate: unchanged for a muted kind, otherwise the larger of
  the floor and `ω·rate + (1 − ω)·rate₁`. `Valid.zeta_pos`,
  `Valid.floor_le_next`; `Valid.zeta_mul_next`: with `ω = 1` the next trial's
  prior precision is the precision this trial inferred.
* `TrialPrecision.Follows`, `First`: **across trials**: the later trial's
  prior rate is the earlier one's next rate, with the same carry settings
  and muted kinds; at the first trial the prior rate is the first prior rate.
  `Follows.rate0_muted`. `Follows` is about the precision only. The counts
  are chained between the lower runs of a stack by
  `StackRecord.Valid.carried`, through `TrialRecord.Carries`; a single-level
  machine's consecutive trials are not related by any clause of
  `TrialRecord.Valid`, and `TrialRecord.Carries` is the relation to ask of
  them.
* **Which kinds received something** at a step is in its tables
  (`KindTables.rcvK`). The rate of a kind's precision leaves out the steps at
  which that kind received nothing, and the mask is false for every kind
  exactly where the step received nothing (`TrialKinds.mask`).
* `Smallest`: **a smallest record proved valid** at tolerance 0 (one state,
  one outcome, one policy, no action; `Smallest.valid`), and the same record
  with one learned count off by one proved not valid
  (`Smallest.not_valid_of_wrong_count`). This shows the clauses are
  consistent with each other and that the check is not vacuous. It does not
  show that a run of `Turn` has a valid record. `RunRecordExample` has a
  second record, with two policies and a step that receives nothing.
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
* **Runtime trust boundary: the end-of-run estimates about the steps before the
  stop are the smoothing of the recorded beliefs.** `smoothed` is recorded
  and checked to be a distribution, and at the stop step it is checked to be
  that step's state estimate (`Valid.smoothed_stop`; claude-11, r41). The
  backward pass that produces the earlier ones is not restated over records,
  so this generic record alone could accept other estimates there.
  `TaskModelContract.TrialRecord.RecomputedSmoothing` makes the first build's
  boundary explicit: an independently recomputed runtime vector must equal
  the stored vector. Transition learning and its pairwise mass certificate
  are in `TaskModelContract.LearnedTransitions`.
* **What is proved of a run.** `TurnRecord` proves that the quantities `Turn`
  defines give a valid `StepRecord` at a turn and at the last step.
  `TrialRecordOfRun` proves that a run of a trial read from counts, with
  hard observations, stopped on a test or run to its planned length, gives a
  valid `TrialRecord` at tolerance 0 (`Concentrations.runRecord_valid`).
  `SoftTurnRecord` and `SoftTrialRecordOfRun` prove the same for a step and
  a run that read soft vectors or received nothing, and `LevelRecordOfRun`
  for a stack of levels of any depth (`StackRecord`), three levels with their
  own sizes included. `KindsRecordOfRun` proves the per-kind tables, carried
  precision, and masked vectors, and `KindsLevelRecordOfRun` proves the
  stacked kinds record. `RationalCheck` and `RationalCheckRollout` have an
  executable check for a step, and `RationalCheckTrial` one for a
  `TrialRecord`, each proved sound, a soft step included (`RationalCheckSoft`). `RationalCheckLevels`
  has one for a stack of levels of any depth. `RationalCheckKinds` checks the
  per-kind record; `RationalCheckKindsStack` checks its stack coupling.
* **A level whose first-state belief is handed down still learns its
  first-state counts** from its estimate of its first state (`learn_d` is
  asked whatever `dHanded` is) and does not read them, as in `Levels`
  (`Link.carry_d`; the reference overwrites `D` for the linked factors only).
* `RecLevel.TopValid`: **the topmost level's record** also says that what it
  was handed is its own first-state counts normalised (claude-11, r50 Q6);
  `RecLevel.dCounts` reads those counts.
* **For the producer** (claude-11, r51 Q4, r52 Q5): the outermost record,
  single-level or stacked, is checked with
  `RationalCheckLevels.QRecLevel.checkTop`. It accepts a record handed
  nothing (`dHanded = none`, where `model_D` is asked) and a record handed
  its own first-state counts normalised. The trial check alone
  (`RationalCheckTrial`) passes a record with `dHanded = some d` for any
  distribution `d`.
* The stacked record is for the one-kind link. **The record of a level is
  over one indexed state type** (`RecLevel nS`): several state factors
  (`FactorLink`), a state with an outside kind (`OutsideKind`) and the
  per-kind tables of an upper level enter by numbering the whole state, and
  are represented by `KindsStackRecord`.  Its `linked` kind is tied to what
  the lower record passed up; every other kind has an optional outside
  vector, tied to that kind's mask.  `RecLevel.stackKinds` makes this node
  available beneath another stack.
* **The tie to the settings a run was made under** (the file that holds the
  starting counts and the rates) is outside the Lean: the record holds the
  counts and rates it used, and nothing here says where they came from.
* The generic record does not choose a stopping statistic.  The first task
  build chooses `1 - P(completed)` and `RationalCheckTaskContract` checks
  every stored value against its recorded estimate.
* `KindTables.rateOf` and the learning clauses read each kind's stored
  vector directly. `TrialKinds.input` ties those vectors and the precise
  per-kind likelihoods to the kernel and vector of the soft receipt.
* **The precision is one per kind.** A precision per kind and state
  (`Modal.precisionRateOn`, `KindCounts.IsTrialPrecision`) is the later
  extension Joe named; the record had that form until claude-11's r42, and a
  run of the carried specification could meet it only with one state.
* `KindsRecordOfRun.record_precision_valid` proves that a stopped run of the
  carried specification gives a valid `TrialPrecision`.
* `KindTables.Az` is where a producer puts the precise likelihood it used.
  It is checked against `A^ζ` renormalised over the reals.
  `RationalCheckKinds.QTempered` certifies it through `exp(ζ·ln A)` with
  stored logarithms.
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
received. For a soft vector it is the specification's `softLikelihood`, the
product of the kernel's entries raised to the vector's weights: a state whose
kernel entry is 0 where the vector has positive weight has likelihood 0. (The
exponential of the weighted logarithms is not that: the logarithm of 0 is 0
here, so it would give such a state the factor 1.) -/
noncomputable def likOf : Rcv nS nO → Option (Fin nS → ℝ)
  | .said o => some fun s => r.A s o
  | .soft _ K ξ _ => some fun s => softLikelihood K ξ s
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

/-- The four whole-observation count tables of a single-kind trial.  A
record with kinds has no such tables and stores `none` instead. -/
structure WholeCounts (nS nO : ℕ) where
  aBefore : Fin nS → Fin nO → ℝ
  aAfter : Fin nS → Fin nO → ℝ
  cBefore : Fin nO → ℝ
  cAfter : Fin nO → ℝ

/-- The record of a trial with `H` planned actions, stopped at `stop`. -/
structure TrialRecord (nP nS nO nU H : ℕ) where
  /-- The step at which the run stopped; `H` for a run to its planned length. -/
  stop : Fin (H + 1)
  step : Fin (H + 1) → Option (StepRecord nP nS nO nU H)
  rcv : Fin (H + 1) → Option (Rcv nS nO)
  /-- The end-of-run estimate of the state at each step run. -/
  smoothed : Fin (H + 1) → Option (Fin nS → ℝ)
  /-- The learning rate of the likelihood, preference and habit counts. -/
  etaA : ℝ
  etaC : ℝ
  etaE : ℝ
  /-- The forgetting rate of each table: 1 for no forgetting. -/
  omegaA : ℝ
  omegaC : ℝ
  omegaD : ℝ
  omegaE : ℝ
  /-- The value the stopping test read at each step run, and the bound it is
  compared with (for the paper's test, the entropy of the estimate the run
  would pass up, and `χ`). -/
  testValue : Fin (H + 1) → Option ℝ
  testBound : ℝ
  /-- Whole-observation counts, present for a single-kind record and absent
  for a record whose count tables are per kind. -/
  wholeCounts : Option (WholeCounts nS nO)
  dBefore : Fin nS → ℝ
  dAfter : Fin nS → ℝ
  eBefore : Fin nP → ℝ
  eAfter : Fin nP → ℝ
  /-- The first-state belief handed down from the level above, where the run
  started from one; `none` where it started from its own counts. -/
  dHanded : Option (Fin nS → ℝ)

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

/-- The clauses of a trial record which do not read its count tables. -/
structure RunValid (ε : ℝ) : Prop where
  step_iff : ∀ t, (R.step t).isSome ↔ t ≤ R.stop
  rcv_iff : ∀ t, (R.rcv t).isSome ↔ t ≤ R.stop
  smoothed_iff : ∀ t, (R.smoothed t).isSome ↔ t ≤ R.stop
  index : ∀ t r, R.step t = some r → r.step = t
  same : ∀ t t' r r', R.step t = some r → R.step t' = some r' →
    r.A = r'.A ∧ r.B = r'.B ∧ r.D = r'.D ∧ r.W = r'.W ∧ r.C = r'.C ∧
      (∀ p, (r.E p).value = (r'.E p).value) ∧ r.beta0 = r'.beta0 ∧ r.policy = r'.policy
  before : ∀ t r rc, t < R.stop → R.step t = some r → R.rcv t = some rc → r.ValidRcv rc ε
  atStop : ∀ r rc, R.step R.stop = some r → R.rcv R.stop = some rc → r.ValidAtStop rc ε
  chain_none : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r', R.step t = some r →
    R.step ⟨t.val + 1, by omega⟩ = some r' → ∀ p, r.belief p = none → r'.priorUnder p = none
  chain_some : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r', R.step t = some r →
    R.step ⟨t.val + 1, by omega⟩ = some r' → ∀ p b, r.belief p = some b →
      ∃ pr, r'.priorUnder p = some pr ∧ ∀ s',
        |pr s' - ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s'| ≤ ε ∧
          (pr s' = 0 ↔ ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s' = 0)
  chain_F : ∀ (t : Fin (H + 1)) (ht : t.val < H) r r', R.step t = some r →
    R.step ⟨t.val + 1, by omega⟩ = some r' → ∀ p, r'.FBefore p = (r.F p).value
  handed_D : ∀ d, R.dHanded = some d → IsDist ε d ∧ ∀ t r, R.step t = some r → r.D = d
  smoothed_dist : ∀ t x, R.smoothed t = some x → IsDist ε x
  smoothed_stop : ∀ r x, R.step R.stop = some r → R.smoothed R.stop = some x →
    ∀ s, |x s - r.stateEstimate s| ≤ ε
  test_iff : ∀ t, (R.testValue t).isSome ↔ t ≤ R.stop
  test_met : R.stop.val < H → ∀ v, R.testValue R.stop = some v → v ≤ R.testBound
  test_not_before : ∀ t v, t < R.stop → R.testValue t = some v → R.testBound < v

/-- The clauses of a trial record which read or update its count tables. -/
structure CountsValid (ε : ℝ) : Prop where
  whole_present : ∃ whole, R.wholeCounts = some whole
  counts_pos : ∀ whole, R.wholeCounts = some whole →
    (∀ s o, 0 < whole.aBefore s o) ∧ (∀ o, 0 < whole.cBefore o) ∧
      (∀ s, 0 < R.dBefore s) ∧ (∀ p, 0 ≤ R.eBefore p)
  model_A : ∀ whole, R.wholeCounts = some whole → ∀ t r, R.step t = some r → ∀ s o,
    |r.A s o - whole.aBefore s o / ∑ o', whole.aBefore s o'| ≤ ε
  model_C : ∀ whole, R.wholeCounts = some whole → ∀ t r, R.step t = some r → ∀ τ o,
    |r.C τ o - whole.cBefore o / ∑ o', whole.cBefore o'| ≤ ε
  model_D : R.dHanded = none → ∀ t r, R.step t = some r → ∀ s,
    |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ ε
  model_E : ∀ t r, R.step t = some r → ∀ p, (r.E p).value = R.eBefore p
  eta_nonneg : 0 ≤ R.etaA ∧ 0 ≤ R.etaC ∧ 0 ≤ R.etaE
  omega_rate : (0 < R.omegaA ∧ R.omegaA ≤ 1) ∧ (0 < R.omegaC ∧ R.omegaC ≤ 1) ∧
    (0 < R.omegaD ∧ R.omegaD ≤ 1) ∧ (0 < R.omegaE ∧ R.omegaE ≤ 1)
  learn_a : ∀ whole, R.wholeCounts = some whole → ∀ s o, |whole.aAfter s o -
    (R.omegaA * whole.aBefore s o + R.etaA * ∑ t, R.vecAt t o * R.smoothedAt t s)| ≤ ε
  learn_c : ∀ whole, R.wholeCounts = some whole → ∀ o, |whole.cAfter o -
    (R.omegaC * whole.cBefore o + R.etaC * ∑ t, R.vecAt t o)| ≤ ε
  learn_d : ∀ s, |R.dAfter s - (R.omegaD * R.dBefore s + R.smoothedAt 0 s)| ≤ ε
  learn_e : ∀ r, R.step R.stop = some r →
    ∀ p, |R.eAfter p - (R.omegaE * R.eBefore p + R.etaE * r.posterior p)| ≤ ε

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
  whole_present : ∃ whole, R.wholeCounts = some whole
  counts_pos : ∀ whole, R.wholeCounts = some whole →
    (∀ s o, 0 < whole.aBefore s o) ∧ (∀ o, 0 < whole.cBefore o) ∧
      (∀ s, 0 < R.dBefore s) ∧ (∀ p, 0 ≤ R.eBefore p)
  model_A : ∀ whole, R.wholeCounts = some whole → ∀ t r, R.step t = some r → ∀ s o,
    |r.A s o - whole.aBefore s o / ∑ o', whole.aBefore s o'| ≤ ε
  model_C : ∀ whole, R.wholeCounts = some whole → ∀ t r, R.step t = some r → ∀ τ o,
    |r.C τ o - whole.cBefore o / ∑ o', whole.cBefore o'| ≤ ε
  /-- Asked only of a run that started from its own counts. -/
  model_D : R.dHanded = none → ∀ t r, R.step t = some r → ∀ s,
    |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ ε
  /-- Where the first-state belief was handed down, it is a distribution and
  every step records it, as the same numbers. -/
  handed_D : ∀ d, R.dHanded = some d → IsDist ε d ∧ ∀ t r, R.step t = some r → r.D = d
  model_E : ∀ t r, R.step t = some r → ∀ p, (r.E p).value = R.eBefore p
  /-- Learning over the steps run, after forgetting once
  (`Concentrations.learnForgetting`). -/
  eta_nonneg : 0 ≤ R.etaA ∧ 0 ≤ R.etaC ∧ 0 ≤ R.etaE
  omega_rate : (0 < R.omegaA ∧ R.omegaA ≤ 1) ∧ (0 < R.omegaC ∧ R.omegaC ≤ 1) ∧
    (0 < R.omegaD ∧ R.omegaD ≤ 1) ∧ (0 < R.omegaE ∧ R.omegaE ≤ 1)
  smoothed_dist : ∀ t x, R.smoothed t = some x → IsDist ε x
  /-- The end-of-run estimate about the stop step is that step's recorded
  state estimate: nothing was read after it. -/
  smoothed_stop : ∀ r x, R.step R.stop = some r → R.smoothed R.stop = some x →
    ∀ s, |x s - r.stateEstimate s| ≤ ε
  learn_a : ∀ whole, R.wholeCounts = some whole → ∀ s o, |whole.aAfter s o -
    (R.omegaA * whole.aBefore s o + R.etaA * ∑ t, R.vecAt t o * R.smoothedAt t s)| ≤ ε
  learn_c : ∀ whole, R.wholeCounts = some whole → ∀ o, |whole.cAfter o -
    (R.omegaC * whole.cBefore o + R.etaC * ∑ t, R.vecAt t o)| ≤ ε
  learn_d : ∀ s, |R.dAfter s - (R.omegaD * R.dBefore s + R.smoothedAt 0 s)| ≤ ε
  learn_e : ∀ r, R.step R.stop = some r →
    ∀ p, |R.eAfter p - (R.omegaE * R.eBefore p + R.etaE * r.posterior p)| ≤ ε
  /-- The stopping test: its value is stored for the steps run; a run that
  stopped before its planned length stopped where the test was met, and the
  test was not met at any earlier step. -/
  test_iff : ∀ t, (R.testValue t).isSome ↔ t ≤ R.stop
  test_met : R.stop.val < H → ∀ v, R.testValue R.stop = some v → v ≤ R.testBound
  test_not_before : ∀ t v, t < R.stop → R.testValue t = some v → R.testBound < v

def Valid.runValid {ε : ℝ} (h : R.Valid ε) : R.RunValid ε where
  step_iff := h.step_iff; rcv_iff := h.rcv_iff; smoothed_iff := h.smoothed_iff
  index := h.index; same := h.same; before := h.before; atStop := h.atStop
  chain_none := h.chain_none; chain_some := h.chain_some; chain_F := h.chain_F
  handed_D := h.handed_D; smoothed_dist := h.smoothed_dist; smoothed_stop := h.smoothed_stop
  test_iff := h.test_iff; test_met := h.test_met; test_not_before := h.test_not_before

def Valid.countsValid {ε : ℝ} (h : R.Valid ε) : R.CountsValid ε where
  whole_present := h.whole_present
  counts_pos := h.counts_pos; model_A := h.model_A; model_C := h.model_C; model_D := h.model_D
  model_E := h.model_E; eta_nonneg := h.eta_nonneg; omega_rate := h.omega_rate
  learn_a := h.learn_a; learn_c := h.learn_c; learn_d := h.learn_d; learn_e := h.learn_e

theorem valid_iff_runValid_and_countsValid {ε : ℝ} :
    R.Valid ε ↔ R.RunValid ε ∧ R.CountsValid ε := by
  constructor
  · intro h; exact ⟨h.runValid, h.countsValid⟩
  · rintro ⟨hr, hc⟩
    exact {
      step_iff := hr.step_iff, rcv_iff := hr.rcv_iff, smoothed_iff := hr.smoothed_iff,
      index := hr.index, same := hr.same, before := hr.before, atStop := hr.atStop,
      chain_none := hr.chain_none, chain_some := hr.chain_some, chain_F := hr.chain_F,
      whole_present := hc.whole_present,
      counts_pos := hc.counts_pos, model_A := hc.model_A, model_C := hc.model_C,
      model_D := hc.model_D, handed_D := hr.handed_D, model_E := hc.model_E,
      eta_nonneg := hc.eta_nonneg, omega_rate := hc.omega_rate,
      smoothed_dist := hr.smoothed_dist, smoothed_stop := hr.smoothed_stop,
      learn_a := hc.learn_a, learn_c := hc.learn_c, learn_d := hc.learn_d, learn_e := hc.learn_e,
      test_iff := hr.test_iff, test_met := hr.test_met, test_not_before := hr.test_not_before }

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

/-! ## Levels -/

/-- Whole-observation tables carried from one single-kind run to the next. -/
def WholeCounts.Carries {nS nO : ℕ} (w w' : WholeCounts nS nO) : Prop :=
  w'.aBefore = w.aAfter ∧ w'.cBefore = w.cAfter

/-- The tables one run of a trial left are the tables the next started from,
under the same rates and the same bound of the stopping test. -/
def TrialRecord.Carries {nP nS nO nU H : ℕ} (L L' : TrialRecord nP nS nO nU H) : Prop :=
  (∃ w w', L.wholeCounts = some w ∧ L'.wholeCounts = some w' ∧ w.Carries w') ∧
  (L'.dBefore = L.dAfter ∧ L'.eBefore = L.eAfter) ∧
  (L'.etaA = L.etaA ∧ L'.etaC = L.etaC ∧ L'.etaE = L.etaE) ∧
  (L'.omegaA = L.omegaA ∧ L'.omegaC = L.omegaC ∧ L'.omegaD = L.omegaD ∧
    L'.omegaE = L.omegaE) ∧
  L'.testBound = L.testBound

/-- **The record of a level, seen from the level above** (as `Level` is a
level seen from above): the records of its runs, which of them are valid,
the first-state belief a run was handed, what it passed up, and when one
run's record carries to the next. -/
structure RecLevel (nS : ℕ) where
  Rec : Type
  Valid : Rec → ℝ → Prop
  /-- The first-state belief the run was handed. -/
  handed : Rec → Option (Fin nS → ℝ)
  /-- What the run passed up: its end-of-run estimate of its first state. -/
  passed : Rec → Option (Fin nS → ℝ)
  /-- The first-state counts the level's own trial started from. -/
  dCounts : Rec → Fin nS → ℝ
  /-- What the first run left is what the second started from. -/
  Carries : Rec → Rec → Prop

/-- **A valid record of the outermost level** (claude-11, whistles r50 Q6,
r52 Q5): it is valid, and either it was handed nothing, or what it was handed
is its own first-state counts normalised. `Valid` alone does not say so: a
record with a handed belief is not asked the counts clause
(`TrialRecord.Valid.model_D`), so it would pass for any distribution. Below
the top what is handed is tied by the descent clause of the record above; at
the top nothing is above, and the tie is this one. A record handed nothing
is asked the counts clause by `Valid` itself, for a trial and for the upper
trial of a stack. So this is the one validity to ask of the outermost
record, single-level or stacked. -/
def RecLevel.TopValid {nS : ℕ} (rl : RecLevel nS) (R : rl.Rec) (ε : ℝ) : Prop :=
  rl.Valid R ε ∧ (rl.handed R = none ∨ ∃ d, rl.handed R = some d ∧
    ∀ s, |d s - rl.dCounts R s / ∑ s', rl.dCounts R s'| ≤ ε)

/-- **A trial is a level**: its record is a `TrialRecord`. -/
def RecLevel.ofTrial (nP nS nO nU H : ℕ) : RecLevel nS where
  Rec := TrialRecord nP nS nO nU H
  Valid := fun R ε => R.Valid ε
  handed := fun R => R.dHanded
  passed := fun R => R.smoothed 0
  dCounts := fun R => R.dBefore
  Carries := TrialRecord.Carries

/-- **The record of a level stacked on the level `below`**, joined by the
one-kind link: the upper trial's record, and the record of one run of the
level below for each upper step run. -/
structure StackRecord {nS₁ : ℕ} (below : RecLevel nS₁) (nP₂ nS₂ nO₂ nU₂ H₂ : ℕ) where
  upper : TrialRecord nP₂ nS₂ nO₂ nU₂ H₂
  lower : Fin (H₂ + 1) → Option below.Rec
  /-- The link: for each upper outcome, a belief about the lower first state. -/
  link : Fin nO₂ → Fin nS₁ → ℝ
  /-- What the lower run passed up at each upper step. -/
  passed : Fin (H₂ + 1) → Option (Fin nS₁ → ℝ)

namespace StackRecord

variable {nS₁ : ℕ} {below : RecLevel nS₁} {nP₂ nS₂ nO₂ nU₂ H₂ : ℕ}
  (R : StackRecord below nP₂ nS₂ nO₂ nU₂ H₂)

/-- What the upper level handed down for upper step `t`: before the first
step, the prediction recorded at step 0; otherwise the prediction recorded at
the step before. -/
def handedFor (t : Fin (H₂ + 1)) : Option (Fin nO₂ → ℝ) :=
  if h : t.val = 0 then (R.upper.step t).bind fun r => r.handedFirst
  else (R.upper.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown

/-- **A valid record of a stacked level.** -/
structure Valid (ε : ℝ) : Prop where
  upper : R.upper.Valid ε
  link_dist : ∀ o, IsDist ε (R.link o)
  /-- A lower run and what it passed up, exactly for the upper steps run. -/
  lower_iff : ∀ t, (R.lower t).isSome ↔ t ≤ R.upper.stop
  passed_iff : ∀ t, (R.passed t).isSome ↔ t ≤ R.upper.stop
  lower_valid : ∀ t L, R.lower t = some L → below.Valid L ε
  /-- Descent: the lower run was handed the link applied to what the upper
  level handed down for this upper step. -/
  descend : ∀ t L d, R.lower t = some L → R.handedFor t = some d →
    ∃ d₁, below.handed L = some d₁ ∧ ∀ s, |d₁ s - ∑ o, R.link o s * d o| ≤ ε
  /-- Something was handed down for every upper step run. -/
  handed_some : ∀ t, t ≤ R.upper.stop → (R.handedFor t).isSome
  /-- Ascent: what is passed up is what the lower run passed up. -/
  ascend : ∀ t L, R.lower t = some L → R.passed t = below.passed L
  /-- The upper level receives it as a soft vector read through the link,
  and learns from the link applied to it. -/
  received : ∀ t x r₂, R.passed t = some x → R.upper.step t = some r₂ →
    ∃ K ℓ, R.upper.rcv t = some (.soft nS₁ K x ℓ) ∧
      (∀ s₂ s₁, |K s₂ s₁ - ∑ o, r₂.A s₂ o * R.link o s₁| ≤ ε) ∧
      (∀ o, |ℓ o - ∑ s₁, R.link o s₁ * x s₁| ≤ ε)
  /-- One lower run's record carries to the next. -/
  carried : ∀ (t : Fin (H₂ + 1)) (ht : t.val < H₂) L L',
    R.lower t = some L → R.lower ⟨t.val + 1, by omega⟩ = some L' → below.Carries L L'

/-- What one run of a stacked level left is what the next started from: the
upper tables and settings, the same link, and the lower record at the upper
stop carries to the next run's first lower record. -/
def Carries (R R' : StackRecord below nP₂ nS₂ nO₂ nU₂ H₂) : Prop :=
  R.upper.Carries R'.upper ∧ R'.link = R.link ∧
    ∀ L L', R.lower R.upper.stop = some L → R'.lower 0 = some L' → below.Carries L L'

variable {R} {ε : ℝ}

/-- No lower run is stored for an upper step after the stop. -/
theorem Valid.lower_none_after (h : R.Valid ε) {t : Fin (H₂ + 1)} (ht : R.upper.stop < t) :
    R.lower t = none := by
  by_contra hne
  exact absurd ((h.lower_iff t).mp (Option.ne_none_iff_isSome.mp hne)) (not_le.mpr ht)

end StackRecord

/-- **Two levels stacked are a level**: its record is a `StackRecord`; it
was handed what its upper trial was handed, and passes up its upper trial's
end-of-run estimate of its first state. -/
def RecLevel.stack {nS₁ : ℕ} (below : RecLevel nS₁) (nP₂ nS₂ nO₂ nU₂ H₂ : ℕ) : RecLevel nS₂ where
  Rec := StackRecord below nP₂ nS₂ nO₂ nU₂ H₂
  Valid := fun R ε => R.Valid ε
  handed := fun R => R.upper.dHanded
  passed := fun R => R.upper.smoothed 0
  dCounts := fun R => R.upper.dBefore
  Carries := StackRecord.Carries

/-- **The record of two levels**: an upper trial stacked on a trial. -/
abbrev TwoLevelRecord (nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁ : ℕ) : Type :=
  StackRecord (RecLevel.ofTrial nP₁ nS₁ nO₁ nU₁ H₁) nP₂ nS₂ nO₂ nU₂ H₂

/-- **The record of three levels**: a trial stacked on two levels. -/
abbrev ThreeLevelRecord (nP₃ nS₃ nO₃ nU₃ H₃ nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁ : ℕ) : Type :=
  StackRecord ((RecLevel.ofTrial nP₁ nS₁ nO₁ nU₁ H₁).stack nP₂ nS₂ nO₂ nU₂ H₂) nP₃ nS₃ nO₃ nU₃ H₃

/-! ## Several kinds of outcome -/

/-- What is recorded per kind beside a step whose outcome is the whole
observation: `nK` kinds, kind `m` with `nOk m` outcome levels. The precision
is one number per kind (DQ15, Joe 2026-12-14). -/
structure KindTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS nO : ℕ) where
  /-- The size of the disjoint union of the kinds' outcome levels. -/
  nΩ : ℕ
  /-- A numbering of the disjoint union used by a soft receipt. -/
  tagged : Fin nΩ ≃ Σ m, Fin (nOk m)
  /-- Each kind's likelihood. -/
  Ak : ∀ m, Fin nS → Fin (nOk m) → ℝ
  /-- The precision the step's likelihood was computed at, one per kind: the
  prior precision. -/
  zeta : Fin nK → ℝ
  /-- The prior rate of each kind's precision. -/
  rate0 : Fin nK → ℝ
  /-- The muted kinds. -/
  muted : Fin nK → Bool
  /-- The kinds that received something at this step. -/
  rcvK : Fin nK → Bool
  /-- The vector received for each kind. -/
  vecK : ∀ m, Fin (nOk m) → ℝ
  /-- Each kind's likelihood made precise, as the producer stored it. -/
  Az : ∀ m, Fin nS → Fin (nOk m) → ℝ
  /-- Each kind's preference. -/
  Ck : ∀ m, Fin (nOk m) → ℝ
  /-- Each kind's outcome at this step. -/
  obsK : ∀ m, Fin (nOk m)
  /-- How the whole observation is numbered. -/
  whole : Fin nO ≃ (∀ m, Fin (nOk m))

/-- Per-kind count tables stored beside a trial record.  The ordinary
`TrialRecord` retains its whole-observation tables; these are the tables the
kinds specification actually carries between trials. -/
structure KindCountTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS : ℕ) where
  aBefore : ∀ m, Fin nS → Fin (nOk m) → ℝ
  aAfter : ∀ m, Fin nS → Fin (nOk m) → ℝ
  cBefore : ∀ m, Fin (nOk m) → ℝ
  cAfter : ∀ m, Fin (nOk m) → ℝ

namespace KindTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ} (k : KindTables nK nOk nS nO)

/-- Kind `m`'s likelihood made precise by `z`: each entry raised to the
kind's precision and renormalised (`Modal.temper`). -/
noncomputable def temperedAt (z : Fin nK → ℝ) (m : Fin nK) (s : Fin nS)
    (a : Fin (nOk m)) : ℝ :=
  k.Ak m s a ^ z m / ∑ b, k.Ak m s b ^ z m

/-- Kind `m`'s likelihood at the precision the step used. -/
noncomputable def tempered (m : Fin nK) (s : Fin nS) (a : Fin (nOk m)) : ℝ :=
  k.temperedAt k.zeta m s a

/-- Kind `m`'s outcome vector, from a vector over whole observations: its
marginal in that kind. -/
def kindVec (v : Fin nO → ℝ) (m : Fin nK) (a : Fin (nOk m)) : ℝ :=
  ∑ o, if k.whole o m = a then v o else 0

/-- **The rate of a kind's precision after the recorded trial**, at the
precision `z` (`Modal.precisionRateKind`): the kind's prior rate plus, over
the states and the steps at which **this kind** received something (`kt`
holds each step's tables, and so its mask), the end-of-run estimate of the
state times (the outcomes expected under the precise likelihood less those
received), against `ln A`. A step at which the kind received nothing, or a
step not stored, is left out. -/
noncomputable def rateOf {nP nU H : ℕ} (R : TrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)) (z : Fin nK → ℝ) (m : Fin nK) : ℝ :=
  k.rate0 m + ∑ s, ∑ t : Fin (H + 1),
    match kt t with
    | none => 0
    | some k' =>
      if k'.rcvK m = true then
        R.smoothedAt t s *
          ∑ a, (k.temperedAt z m s a - k'.vecK m a) * Real.log (k.Ak m s a)
      else 0

/-- Every kind's vector is a point at its recorded outcome. -/
def Points : Prop := ∀ m a, k.vecK m a = if a = k.obsK m then 1 else 0

/-- Marginalising a one-hot whole-observation vector recovers the stored
per-kind point vector. -/
theorem kindVec_eq_vecK_of_points (hp : k.Points) (a : Fin nO → ℝ)
    (ha : a = fun o => if o = k.whole.symm k.obsK then 1 else 0)
    (m : Fin nK) (x : Fin (nOk m)) : k.kindVec a m x = k.vecK m x := by
  subst a
  unfold kindVec
  rw [Finset.sum_eq_single (k.whole.symm k.obsK)]
  · rw [hp]
    simp [eq_comm]
  · intro b hb hne
    simp [hne]
  · simp

/-- **The step's fields are the whole-observation form of the per-kind
tables.** -/
structure Flattens {nP nU H : ℕ} (r : StepRecord nP nS nO nU H) (ε : ℝ) : Prop where
  kind_dist : ∀ m s, IsDist ε (k.Ak m s)
  pref_dist : ∀ m, IsDist ε (k.Ck m) ∧ ∀ a, 0 < k.Ck m a
  /-- The step's precision is the prior precision: 0 exactly for the muted
  kinds, and one over the kind's prior rate for the others. -/
  precision : ∀ m, (k.muted m = true → k.zeta m = 0) ∧
    (k.muted m = false → 0 < k.rate0 m ∧ |k.zeta m * k.rate0 m - 1| ≤ ε)
  /-- The stored precise likelihood is the likelihood made precise. -/
  stored : ∀ m s a, |k.Az m s a - k.tempered m s a| ≤ ε
  /-- The step's likelihood is the product over kinds. -/
  likelihood : ∀ s o, |r.A s o - ∏ m, k.tempered m s (k.whole o m)| ≤ ε
  /-- The step's preference is the product over kinds, at every step. -/
  preference : ∀ τ o, |r.C τ o - ∏ m, k.Ck m (k.whole o m)| ≤ ε
  /-- Point vectors make the step's outcome the whole per-kind outcome. -/
  outcome : k.Points → r.obs = k.whole.symm k.obsK

/-- The per-kind outcomes are read back from the step's outcome. -/
theorem Flattens.obsK_eq {nP nU H : ℕ} {r : StepRecord nP nS nO nU H} {ε : ℝ}
    (h : k.Flattens r ε) (hp : k.Points) (m : Fin nK) : k.whole r.obs m = k.obsK m := by
  rw [h.outcome hp, Equiv.apply_symm_apply]

end KindTables

namespace TrialRecord

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
  (R : TrialRecord nP nS nO nU H)

/-- The vector recorded for kind `m` at step `t`, and zero when its table is
absent or its received mask is false. -/
def kindVecAt (R : TrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO))
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) : ℝ :=
  match kt t with
  | none => 0
  | some k => if k.rcvK m = true then k.vecK m a else 0

/-- Valid per-kind count tables for a record with kinds.  The first-state
and habit clauses are the corresponding clauses of `CountsValid`; the
likelihood and preference clauses instead read one table per kind. -/
structure KindCountsValid
    (kc : KindCountTables nK nOk nS)
    (k : KindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO))
    (ε : ℝ) : Prop where
  counts_pos :
    (∀ m s o, 0 < kc.aBefore m s o) ∧
    (∀ m s o, 0 < kc.aAfter m s o) ∧
    (∀ m o, 0 < kc.cBefore m o) ∧
    (∀ m o, 0 < kc.cAfter m o) ∧
    (∀ s, 0 < R.dBefore s) ∧ (∀ p, 0 ≤ R.eBefore p)
  model_Ak : ∀ m s o,
    |k.Ak m s o - kc.aBefore m s o / ∑ a, kc.aBefore m s a| ≤ ε
  model_Ck : ∀ m o,
    |k.Ck m o - kc.cBefore m o / ∑ a, kc.cBefore m a| ≤ ε
  model_D : R.dHanded = none → ∀ t r, R.step t = some r → ∀ s,
    |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ ε
  model_E : ∀ t r, R.step t = some r → ∀ p, (r.E p).value = R.eBefore p
  eta_nonneg : 0 ≤ R.etaA ∧ 0 ≤ R.etaC ∧ 0 ≤ R.etaE
  omega_rate :
    (0 < R.omegaA ∧ R.omegaA ≤ 1) ∧ (0 < R.omegaC ∧ R.omegaC ≤ 1) ∧
    (0 < R.omegaD ∧ R.omegaD ≤ 1) ∧ (0 < R.omegaE ∧ R.omegaE ≤ 1)
  learn_a : ∀ m s o, |kc.aAfter m s o -
    (R.omegaA * kc.aBefore m s o +
      R.etaA * ∑ t, R.kindVecAt kt t m o * R.smoothedAt t s)| ≤ ε
  learn_c : ∀ m o, |kc.cAfter m o -
    (R.omegaC * kc.cBefore m o + R.etaC * ∑ t, R.kindVecAt kt t m o)| ≤ ε
  learn_d : ∀ s,
    |R.dAfter s - (R.omegaD * R.dBefore s + R.smoothedAt 0 s)| ≤ ε
  learn_e : ∀ r, R.step R.stop = some r → ∀ p,
    |R.eAfter p - (R.omegaE * R.eBefore p + R.etaE * r.posterior p)| ≤ ε

end TrialRecord

/-- **The precision of a trial and its carry**, recorded once for the trial,
one number per kind: the precision inferred from the run, its rate, the floor
on the rate; the settings of the carry (the first prior rate and the
forgetting rate of the precision); and the prior rate of the next trial. -/
structure TrialPrecision (nK : ℕ) where
  zeta : Fin nK → ℝ
  rate : Fin nK → ℝ
  floor : ℝ
  /-- The first prior rate of each kind: what forgetting pulls back towards. -/
  rate1 : Fin nK → ℝ
  /-- The forgetting rate of the precision: 1 carries the rate as it is. -/
  omega : ℝ
  /-- The prior rate of each kind at the next trial. -/
  next : Fin nK → ℝ

/-- The trial's precision is 0 on the muted kinds; on the others its rate is
the one computed from the record at that precision, and the precision is one
over the larger of the floor and the rate (`KindCounts.IsTrialPrecisionKind`).
The next trial's prior rate is the carried rate
(`PrecisionSettings.carriedRate`): unchanged for a muted kind; otherwise the
larger of the floor and the rate pulled back towards the first prior rate. -/
structure TrialPrecision.Valid {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (P : TrialPrecision nK) (k : KindTables nK nOk nS nO) (R : TrialRecord nP nS nO nU H)
    (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)) (ε : ℝ) : Prop where
  floor_pos : 0 < P.floor
  omega_rate : 0 < P.omega ∧ P.omega ≤ 1
  rate1_pos : ∀ m, 0 < P.rate1 m
  muted : ∀ m, k.muted m = true → P.zeta m = 0
  rate_eq : ∀ m, k.muted m = false → |P.rate m - k.rateOf R kt P.zeta m| ≤ ε
  settled : ∀ m, k.muted m = false → |P.zeta m * max P.floor (P.rate m) - 1| ≤ ε
  next_muted : ∀ m, k.muted m = true → P.next m = k.rate0 m
  next_eq : ∀ m, k.muted m = false →
    |P.next m - max P.floor (P.omega * P.rate m + (1 - P.omega) * P.rate1 m)| ≤ ε

/-- A trial's precision is positive on every kind that is not muted, in an
exact record. -/
theorem TrialPrecision.Valid.zeta_pos {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {P : TrialPrecision nK} {k : KindTables nK nOk nS nO} {R : TrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)}
    (h : P.Valid k R kt 0) {m : Fin nK} (hm : k.muted m = false) : 0 < P.zeta m := by
  have hs := h.settled m hm
  have hmax : 0 < max P.floor (P.rate m) := lt_of_lt_of_le h.floor_pos (le_max_left _ _)
  have heq : P.zeta m * max P.floor (P.rate m) = 1 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hs)
  by_contra hneg
  have hle : P.zeta m ≤ 0 := not_lt.mp hneg
  have : P.zeta m * max P.floor (P.rate m) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hmax.le
  linarith

/-- The next trial's prior rate is at least the floor, for a kind that is
not muted, in an exact record. -/
theorem TrialPrecision.Valid.floor_le_next {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {P : TrialPrecision nK} {k : KindTables nK nOk nS nO} {R : TrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)}
    (h : P.Valid k R kt 0) {m : Fin nK} (hm : k.muted m = false) : P.floor ≤ P.next m := by
  have := sub_eq_zero.mp (abs_nonpos_iff.mp (h.next_eq m hm))
  rw [this]
  exact le_max_left _ _

/-- **With no forgetting of the precision, the next trial's prior precision
is the precision this trial inferred**: `ζ · next = 1`, in an exact record
(`KindCounts.priorPrecision_nextRate`). -/
theorem TrialPrecision.Valid.zeta_mul_next {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {P : TrialPrecision nK} {k : KindTables nK nOk nS nO} {R : TrialRecord nP nS nO nU H}
    {kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)}
    (h : P.Valid k R kt 0) (hω : P.omega = 1) {m : Fin nK} (hm : k.muted m = false) :
    P.zeta m * P.next m = 1 := by
  have hn := sub_eq_zero.mp (abs_nonpos_iff.mp (h.next_eq m hm))
  have hs := sub_eq_zero.mp (abs_nonpos_iff.mp (h.settled m hm))
  rw [hn, hω]
  simpa using hs

/-- **One trial's precision record follows another's**: the later trial's
prior rate is the earlier one's next rate, and the settings of the carry and
the muted kinds are the same. `k`, `k'` are the two trials' tables. -/
structure TrialPrecision.Follows {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ}
    (P P' : TrialPrecision nK) (k k' : KindTables nK nOk nS nO) : Prop where
  rate0 : ∀ m, k'.rate0 m = P.next m
  rate1 : P'.rate1 = P.rate1
  omega : P'.omega = P.omega
  floor : P'.floor = P.floor
  muted : k'.muted = k.muted

/-- Per-kind count tables, the shared first-state and habit counts, record
rates, and precision carried from one kinds trial to the next. -/
structure TrialRecord.KindsCarries {nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ} (R R' : TrialRecord nP nS nO nU H)
    (kc kc' : KindCountTables nK nOk nS) (P P' : TrialPrecision nK)
    (k k' : KindTables nK nOk nS nO) : Prop where
  counts_a : kc'.aBefore = kc.aAfter
  counts_c : kc'.cBefore = kc.cAfter
  counts_de : R'.dBefore = R.dAfter ∧ R'.eBefore = R.eAfter
  rates :
    (R'.etaA = R.etaA ∧ R'.etaC = R.etaC ∧ R'.etaE = R.etaE) ∧
    (R'.omegaA = R.omegaA ∧ R'.omegaC = R.omegaC ∧ R'.omegaD = R.omegaD ∧
      R'.omegaE = R.omegaE) ∧
    R'.testBound = R.testBound
  follows : P.Follows P' k k'

/-- **The first trial**: every kind's prior rate is its first prior rate. -/
def TrialPrecision.First {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ} (P : TrialPrecision nK)
    (k : KindTables nK nOk nS nO) : Prop :=
  ∀ m, k.rate0 m = P.rate1 m

/-- A muted kind's prior rate is the same at the next trial. -/
theorem TrialPrecision.Follows.rate0_muted {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {P P' : TrialPrecision nK} {k k' : KindTables nK nOk nS nO}
    {R : TrialRecord nP nS nO nU H} {kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)}
    {ε : ℝ} (hf : P.Follows P' k k') (h : P.Valid k R kt ε)
    {m : Fin nK} (hm : k.muted m = true) : k'.rate0 m = k.rate0 m := by
  rw [hf.rate0 m, h.next_muted m hm]

/-- **The per-kind tables of a trial.** `k` holds the trial's tables; `kt`
the tables stored with each step; `P` the trial's precision. -/
structure TrialKinds {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    (k : KindTables nK nOk nS nO) (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO))
    (R : TrialRecord nP nS nO nU H) (P : TrialPrecision nK) (ε : ℝ) : Prop where
  /-- Tables are stored exactly for the steps run. -/
  stored : ∀ t, (kt t).isSome ↔ t ≤ R.stop
  /-- Each step's tables flatten to that step. -/
  flattens : ∀ t k' r, kt t = some k' → R.step t = some r → k'.Flattens r ε
  /-- The received mask and per-kind vectors agree. -/
  vectors : ∀ t k', kt t = some k' → ∀ m,
    (k'.rcvK m = false → k'.vecK m = 0) ∧
    (k'.rcvK m = true → ∀ a, 0 ≤ k'.vecK m a)
  /-- A stored kinds step at which some kind received has a soft input: the
  numbered precise likelihood and the concatenation of its per-kind vectors.
  (When no kind received, `mask` makes the receipt `nothing`; asking for a
  soft receipt there would contradict it.)  For point vectors, its
  whole vector is the corresponding one-hot whole observation.  Outside
  that all-points case no kinds clause reads the receipt's whole-observation
  vector, so a producer may store any such vector. -/
  input : ∀ t k' r, kt t = some k' → R.step t = some r → (∃ m, k'.rcvK m = true) →
    ∃ K : Fin nS → Fin k'.nΩ → ℝ, ∃ ξ : Fin k'.nΩ → ℝ, ∃ ℓ : Fin nO → ℝ,
      R.rcv t = some (.soft k'.nΩ K ξ ℓ) ∧
      (∀ s i, |K s i - k'.Az (k'.tagged i).1 s (k'.tagged i).2| ≤ ε) ∧
      (∀ i, ξ i = k'.vecK (k'.tagged i).1 (k'.tagged i).2) ∧
      (k'.Points → ℓ = fun o => if o = k'.whole.symm k'.obsK then 1 else 0)
  /-- Every step's tables are the trial's, but for the outcome. -/
  same : ∀ t k', kt t = some k' →
    k'.Ak = k.Ak ∧ k'.zeta = k.zeta ∧ k'.rate0 = k.rate0 ∧ k'.muted = k.muted ∧
      k'.Ck = k.Ck ∧ k'.whole = k.whole
  /-- No kind received anything exactly where the step received nothing. -/
  mask : ∀ t k', kt t = some k' →
    (R.rcv t = some .nothing ↔ ∀ m, k'.rcvK m = false)
  /-- The trial's precision is computed from the trial's tables and the
  steps' masks. -/
  precision : P.Valid k R kt ε

/-- The rate of the trial's precision reads the same likelihood, prior rate
and numbering as any stored step's tables. -/
theorem TrialKinds.rateOf_eq {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {k : KindTables nK nOk nS nO} {kt : Fin (H + 1) → Option (KindTables nK nOk nS nO)}
    {R : TrialRecord nP nS nO nU H} {P : TrialPrecision nK} {ε : ℝ}
    (h : TrialKinds k kt R P ε) {t : Fin (H + 1)} {k' : KindTables nK nOk nS nO}
    (hk : kt t = some k') (z : Fin nK → ℝ) (m : Fin nK) :
    k'.rateOf R kt z m = k.rateOf R kt z m := by
  obtain ⟨hA, -, hr, -, -, -⟩ := h.same t k' hk
  unfold KindTables.rateOf KindTables.temperedAt
  rw [hA, hr]

/-- Run, per-kind table, precision, and per-kind count validity bundled over
one shared trial table and one shared family of stored tables. -/
structure TrialRecord.KindsValid {nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ} (R : TrialRecord nP nS nO nU H)
    (k : KindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (KindTables nK nOk nS nO))
    (P : TrialPrecision nK) (kc : KindCountTables nK nOk nS) (ε : ℝ) : Prop where
  run : R.RunValid ε
  kinds : TrialKinds k kt R P ε
  counts : R.KindCountsValid kc k kt ε

/-- All data belonging to one trial record with kinds, bundled so that it
can be used as one node of a level record. -/
structure KindsTrialRecord (nK : ℕ) (nOk : Fin nK → ℕ)
    (nP nS nO nU H : ℕ) where
  record : TrialRecord nP nS nO nU H
  table : KindTables nK nOk nS nO
  tables : Fin (H + 1) → Option (KindTables nK nOk nS nO)
  precision : TrialPrecision nK
  counts : KindCountTables nK nOk nS

namespace KindsTrialRecord

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}

/-- The bundled kinds record is valid when its shared trial table and stored
tables satisfy all three parts of `TrialRecord.KindsValid`. -/
def Valid (R : KindsTrialRecord nK nOk nP nS nO nU H) (ε : ℝ) : Prop :=
  R.record.KindsValid R.table R.tables R.precision R.counts ε

/-- What one kinds trial left is what the next started from. -/
def Carries (R R' : KindsTrialRecord nK nOk nP nS nO nU H) : Prop :=
  R.record.KindsCarries R'.record R.counts R'.counts R.precision R'.precision
    R.table R'.table

end KindsTrialRecord

/-- A record with kinds can itself be the lower node of another recorded
level.  Its handed belief, passed estimate, and first-state counts are the
same fields used by an ordinary trial record. -/
def RecLevel.ofKinds (nK : ℕ) (nOk : Fin nK → ℕ)
    (nP nS nO nU H : ℕ) : RecLevel nS where
  Rec := KindsTrialRecord nK nOk nP nS nO nU H
  Valid := KindsTrialRecord.Valid
  handed := fun R => R.record.dHanded
  passed := fun R => R.record.smoothed 0
  dCounts := fun R => R.record.dBefore
  Carries := KindsTrialRecord.Carries

/-- A level record whose upper node has kinds.  `linked` names the kind fed
from the level below.  Every other kind may instead carry a vector supplied
from outside the pair. -/
structure KindsStackRecord {nS₁ : ℕ} (below : RecLevel nS₁)
    (nK : ℕ) (nOk : Fin nK → ℕ) (nP nS nO nU H : ℕ) where
  upper : KindsTrialRecord nK nOk nP nS nO nU H
  lower : Fin (H + 1) → Option below.Rec
  linked : Fin nK
  link : Fin (nOk linked) → Fin nS₁ → ℝ
  passed : Fin (H + 1) → Option (Fin nS₁ → ℝ)
  outside : (t : Fin (H + 1)) → (m : Fin nK) → Option (Fin (nOk m) → ℝ)

namespace KindsStackRecord

variable {nS₁ : ℕ} {below : RecLevel nS₁} {nK : ℕ} {nOk : Fin nK → ℕ}
  {nP nS nO nU H : ℕ}

/-- What the upper trial handed down at a stored step. -/
def handedFor (R : KindsStackRecord below nK nOk nP nS nO nU H)
    (t : Fin (H + 1)) : Option (Fin nO → ℝ) :=
  if h : t.val = 0 then (R.upper.record.step t).bind fun r => r.handedFirst
  else (R.upper.record.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown

/-- Validity of a stacked record whose upper node has kinds.  The linked
kind is the marginal passed up from the lower record.  Every other received
kind is tied to the vector stored in `outside`; absence there is tied to the
kind's mask. -/
structure Valid (R : KindsStackRecord below nK nOk nP nS nO nU H)
    (ε : ℝ) : Prop where
  upper : R.upper.Valid ε
  link_dist : ∀ o, IsDist ε (R.link o)
  lower_iff : ∀ t, (R.lower t).isSome ↔ t ≤ R.upper.record.stop
  passed_iff : ∀ t, (R.passed t).isSome ↔ t ≤ R.upper.record.stop
  lower_valid : ∀ t L, R.lower t = some L → below.Valid L ε
  descend : ∀ t L d, R.lower t = some L → R.handedFor t = some d →
    ∃ d₁, below.handed L = some d₁ ∧
      ∀ s, |d₁ s - ∑ o, R.link (R.upper.table.whole o R.linked) s * d o| ≤ ε
  handed_some : ∀ t, t ≤ R.upper.record.stop → (R.handedFor t).isSome
  ascend : ∀ t L, R.lower t = some L → R.passed t = below.passed L
  linked_received : ∀ t x k', R.passed t = some x → R.upper.tables t = some k' →
    k'.rcvK R.linked = true ∧
      ∀ o, |k'.vecK R.linked o - ∑ s, R.link o s * x s| ≤ ε
  outside_received : ∀ t m k', m ≠ R.linked → R.upper.tables t = some k' →
    ((R.outside t m).isSome ↔ k'.rcvK m = true) ∧
      ∀ v, R.outside t m = some v → ∀ o, |k'.vecK m o - v o| ≤ ε
  carried : ∀ (t : Fin (H + 1)) (ht : t.val < H) L L',
    R.lower t = some L → R.lower ⟨t.val + 1, by omega⟩ = some L' → below.Carries L L'

/-- What one stacked kinds run left is what the next started from. -/
def Carries (R R' : KindsStackRecord below nK nOk nP nS nO nU H) : Prop :=
  R.upper.Carries R'.upper ∧ R'.linked = R.linked ∧
    (HEq R'.link R.link) ∧
    ∀ L L', R.lower R.upper.record.stop = some L → R'.lower 0 = some L' →
      below.Carries L L'

end KindsStackRecord

/-- Stacking a kinds node over any recorded lower level gives another
record level, so it may itself be used below a further stack. -/
def RecLevel.stackKinds {nS₁ : ℕ} (below : RecLevel nS₁)
    (nK : ℕ) (nOk : Fin nK → ℕ) (nP nS nO nU H : ℕ) : RecLevel nS where
  Rec := KindsStackRecord below nK nOk nP nS nO nU H
  Valid := KindsStackRecord.Valid
  handed := fun R => R.upper.record.dHanded
  passed := fun R => R.upper.record.smoothed 0
  dCounts := fun R => R.upper.record.dBefore
  Carries := KindsStackRecord.Carries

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

/-! ## A smallest record -/

namespace Smallest

/-- One state, one outcome, one policy, no action: the only step. -/
def step : StepRecord 1 1 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

theorem step_belief : step.BeliefValidRcv (.said 0) 0 := by
  show step.BeliefValidWith (fun s => step.A s 0) 0
  refine
    { first := fun _ _ => ⟨rfl, rfl⟩
      prior_iff := fun _ => by simp [step]
      prior_dist := ?_
      belief_iff := fun _ => by simp [step, StepRecord.evidenceWith]
      belief_dist := ?_
      bayes := ?_
      zero_iff := ?_
      F_iff := fun _ => by simp [step]
      logEvidence_iff := fun _ => by simp [step]
      logEvidence_eq := ?_
      F_eq := ?_ }
  · intro p pr h
    simp only [step, Option.some.injEq] at h
    subst h
    simp [IsDist]
  · intro p b h
    simp only [step, Option.some.injEq] at h
    subst h
    simp [IsDist]
  · intro p pr b h1 h2 s
    simp only [step, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [StepRecord.evidenceWith, step]
  · intro p pr b h1 h2 s
    simp only [step, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [step]
  · intro p pr l h1 h2
    simp only [step, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [StepRecord.evidenceWith, step]
  · intro p f fb l h1 h2 h3
    simp only [step, Option.some.injEq] at h1 h2 h3
    subst h1; subst h2; subst h3
    simp

theorem step_g : step.GValid 0 := by
  haveI : IsEmpty (Fin (0 - step.step.val)) := by
    show IsEmpty (Fin 0); infer_instance
  refine
    { risk_eq := fun p b _ => by
        simp [StepRecord.riskOf, step]
      ambiguity_eq := fun p b _ => by
        simp [StepRecord.ambiguityOf, step]
      novelty_eq := fun p b _ => by
        simp [StepRecord.noveltyOf, step]
      sum_eq := fun p _ => by simp [step]
      novelty_zero := fun _ _ _ => rfl
      ambiguity_zero := fun _ _ _ => rfl }

theorem step_posterior : step.PosteriorValid 0 := by
  refine
    { beta0_pos := by simp [step]
      beta_pos := by simp [step]
      habit_nonneg := fun _ => by simp [step]
      posterior_dist := by simp [IsDist, step]
      prior_dist := by simp [IsDist, step]
      logPosterior_iff := fun _ => by simp [StepRecord.Live, step]
      logPrior_iff := fun _ => by simp [StepRecord.Live, step]
      posterior_none := fun _ h => by simp [step] at h
      prior_none := fun _ h => by simp [step] at h
      posterior_exp := ?_
      prior_exp := ?_
      posterior_odds := ?_
      prior_odds := ?_
      precision := by simp [step] }
  · intro p l h
    simp only [step, Option.some.injEq] at h
    subst h
    simp [step]
  · intro p l h
    simp only [step, Option.some.injEq] at h
    subst h
    simp [step]
  · intro p q lp lq fp fq h1 h2 h3 h4
    simp only [step, Option.some.injEq] at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4
    obtain rfl : p = q := Subsingleton.elim _ _
    simp
  · intro p q lp lq h1 h2
    simp only [step, Option.some.injEq] at h1 h2
    subst h1; subst h2
    obtain rfl : p = q := Subsingleton.elim _ _
    simp

theorem step_validAtStop : step.ValidAtStop (.said 0) 0 where
  model := by
    refine ⟨fun s => ?_, fun u s => ?_, ?_, fun o s => ?_⟩ <;> simp [IsDist, step]
  preference := fun τ => by simp [IsDist, step]
  belief := step_belief
  g := step_g
  posterior := step_posterior
  estimate := fun s => by simp [step, StepRecord.beliefMass]
  no_action := rfl
  nothing_handed := rfl
  obs_said := fun o _ => Subsingleton.elim _ _

/-- The trial with that one step, learning at rate 1 with no forgetting; the
preference count after learning is a parameter. -/
def wholeCounts (cAfter : ℝ) : WholeCounts 1 1 where
  aBefore := fun _ _ => 1
  aAfter := fun _ _ => 2
  cBefore := fun _ => 1
  cAfter := fun _ => cAfter

def trial (cAfter : ℝ) : TrialRecord 1 1 1 1 0 where
  stop := 0
  step := fun _ => some step
  rcv := fun _ => some (.said 0)
  smoothed := fun _ => some fun _ => 1
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some (wholeCounts cAfter)
  dBefore := fun _ => 1
  dAfter := fun _ => 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

theorem vecAt_trial (c : ℝ) (t : Fin 1) (o : Fin 1) : (trial c).vecAt t o = 1 := by
  have : o = 0 := Subsingleton.elim _ _
  simp [TrialRecord.vecAt, trial, Rcv.vec, this]

theorem smoothedAt_trial (c : ℝ) (t : Fin 1) (s : Fin 1) : (trial c).smoothedAt t s = 1 := by
  simp [TrialRecord.smoothedAt, trial]

/-- **The smallest record is valid**, at tolerance 0. -/
theorem valid : (trial 2).Valid 0 where
  step_iff := fun t => by simp [trial, Fin.le_def]
  rcv_iff := fun t => by simp [trial, Fin.le_def]
  smoothed_iff := fun t => by simp [trial, Fin.le_def]
  index := fun t r h => by
    simp only [trial, Option.some.injEq] at h
    subst h
    have ht : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst ht
    rfl
  same := fun t t' r r' h h' => by
    simp only [trial, Option.some.injEq] at h h'
    subst h; subst h'
    simp
  before := fun t r rc ht => absurd ht (by simp [trial, Fin.lt_def])
  atStop := fun r rc h h' => by
    simp only [trial, Option.some.injEq] at h h'
    subst h; subst h'
    exact step_validAtStop
  chain_none := fun t ht => absurd ht (Nat.not_lt_zero _)
  chain_some := fun t ht => absurd ht (Nat.not_lt_zero _)
  chain_F := fun t ht => absurd ht (Nat.not_lt_zero _)
  whole_present := ⟨wholeCounts 2, rfl⟩
  counts_pos := fun whole hw => by
    have : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp [wholeCounts, trial]
  model_A := fun whole hw t r h s o => by
    have hwhole : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, step, wholeCounts]
  model_C := fun whole hw t r h τ o => by
    have hwhole : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, step, wholeCounts]
  handed_D := fun d h => by cases h
  model_D := fun _ t r h s => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, step]
  model_E := fun t r h p => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, step]
  eta_nonneg := by simp [trial]
  omega_rate := by simp [trial]
  smoothed_dist := fun t x h => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [IsDist]
  smoothed_stop := fun r x h hx s => by
    simp only [trial, Option.some.injEq] at h hx
    subst h
    subst hx
    simp [step]
  learn_a := fun whole hw s o => by
    have hwhole : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [vecAt_trial, smoothedAt_trial]
    simp [trial, wholeCounts]
    norm_num
  learn_c := fun whole hw o => by
    have hwhole : whole = wholeCounts 2 := Option.some.inj (by simpa [trial] using hw.symm)
    subst whole
    simp only [vecAt_trial]
    simp [trial, wholeCounts]
    norm_num
  learn_d := fun s => by
    simp only [smoothedAt_trial]
    simp [trial]
    norm_num
  learn_e := fun r h p => by
    simp only [trial, Option.some.injEq] at h
    subst h
    simp [trial, step]
    norm_num
  test_iff := fun t => by simp [trial, Fin.le_def]
  test_met := fun h => absurd h (by simp [trial])
  test_not_before := fun t v ht => absurd ht (by simp [trial, Fin.lt_def])

/-- **The same record with the learned preference count off by one is not
valid.** -/
theorem not_valid_of_wrong_count : ¬ (trial 3).Valid 0 := by
  intro h
  have hc := h.learn_c (wholeCounts 3) rfl 0
  simp only [vecAt_trial] at hc
  simp [trial, wholeCounts] at hc
  norm_num at hc

end Smallest

end DarkTower.AIF
