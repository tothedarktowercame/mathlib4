import DarkTower.AIF.RationalCheckSoft
import DarkTower.AIF.RunRecord

/-!
# A check of the record of a trial over the rationals

Diagram queue DQ11 (`futon2 wm-defproject.clj`); design read by claude-11
(whistle r41, 2026-12-14). `RationalCheck` and `RationalCheckRollout` check
one step. `RunRecord.TrialRecord.Valid` asks more of a trial: which steps are
stored, the step at the stop, the chain between steps, the model read from
the counts, learning with forgetting, and the stopping test. This module
gives a check of all of it that can be run, for a trial whose steps each
observed an outcome, and proves what passing it implies.

* `QRcv`: **what a step received, over the rationals**: an outcome, a soft
  vector read through a kernel, or nothing. The format has all three. A soft
  step carries the stored logarithms of its kernel (`logK`) and its stored
  likelihood per state (`lik`), which a check of it will need. Its
  likelihood is the specification's `Π_ω K(s, ω)^ξ(ω)` (`softLikelihood`). So
  for each state, either some `ω` has `K s ω = 0` with `ξ ω ≠ 0`, and then
  `lik s` must be 0; or `lik s` is to be certified (`LogCert`) against
  `Σ ξ ω · logK s ω` over the `ω` with `K s ω ≠ 0`. The belief is then
  rational arithmetic on `lik`.
* `QStepRecord.QBeliefNothing`: the belief clauses of a step that received
  nothing (the belief is the prior, `F` is `F` before, no logarithm of
  evidence), into `StepRecord.BeliefValidNothing`.
* `QStepRecord.QBeliefRcv`: the belief clauses for what was received. For a
  soft vector it is `RationalCheckSoft.QBeliefSoft`: the belief clauses for
  the stored likelihood, and the stored likelihood certified against the
  kernel's stored logarithms at a twelfth of the tolerance.
  `QOneStep.check_soft`: a trial whose step read a soft vector passes.
  `check_softWrong`: a kernel whose stored logarithm is not its logarithm is
  refused. `check_softWrongLik`: a stored likelihood that is not the
  kernel's is refused, the kernel's logarithm being certified
  (`softWrongLik_kernel`). These have one state, where the belief does not
  depend on the likelihood.
* `QSoftTwoStates`: **a two-state step that read a soft vector**, whose
  belief (2/5, 3/5) depends on the likelihood (1/2, 3/4): it passes
  (`check_record`, `record_valid`). Refused: a belief that is not the update
  on what was read (`check_wrongBelief`), and a record consistent in itself but built on
  the wrong column of the kernel (`check_wrongColumn`). At tolerance 1/100
  it still passes, and the belief that ignores what was read is refused
  (`check_record_fine`, `check_priorBelief`).
* `QStepRecord.QBefore`, `QAtStop`, with `.sound`: the clauses of a step
  before the stop and of the step at the stop (no action, nothing handed
  down), into `StepRecord.ValidRcv` and `ValidAtStop`.
* `QTrialRecord`: the record of a trial with every number a rational: the
  steps (`QStepRecord`), what each received, the logarithms stored beside
  each (`QRollout`), the end-of-run estimates, the rates, the test values
  and the counts before and after. `toReal` reads it as a `TrialRecord`.
* `QRunValid` checks exactly the clauses of `TrialRecord.RunValid`.
  `checkRun` is therefore usable for a record with kinds and no
  whole-observation counts.  `QCountsValid` checks the remaining count and
  learning clauses of `TrialRecord.CountsValid`.
* `QValid := QRunValid ∧ QCountsValid`, and
  `check δ δl n := decide (QValid δ δl n)`: **the full check.**
* `check_sound`: **a trial record that passes the check at tolerance `δ` is
  `TrialRecord.Valid` at `3δ`.** The steps are valid at `3δ`; every other
  clause holds at `δ`.
* `dHanded`: the first-state belief handed down, where there was one; the
  check asks that it is a distribution and that every step's `D` is it, and
  asks the counts clause for `D` only where there was none.
  `QOneStep.check_handed`, `check_handedWrong`: passes, and refuses a record
  whose step has another `D` than the belief handed down.
* `QOneStep`: a trial of no actions, one step: passes (`check_record`); with
  a learned count off by one it is refused (`check_wrong`).
* `QTwoSteps`: **a trial of one action, two steps**, the first the
  `QTwoOutcomes` step: the chain between the steps and the learning from two
  observations are exercised (`check_record`, `record_valid`). The same
  record with `F` before the second step not the `F` of the first is refused
  (`check_brokenChain`).
* `QNothingSecond`: the same trial with nothing received at the second step
  (`check_record`); the same record with a count learned from that step is
  refused (`check_counted`).

## Declared

* Soundness is proved for steps that received an outcome, a soft vector or
  nothing. A soft step needs the tolerance to be at most 1 and the vector
  nonnegative with total at most 2. The per-kind tables have no rational
  check. The format mirrors `Rcv`, so
  the kernel is written at each soft step; it is the link, the same at every
  step, and a producer may write it once per trial and copy it.
* As `TrialRecord.Valid`: the end-of-run estimate about the stop step is
  checked to be the stop step's state estimate; the estimates about earlier
  steps are checked only to be distributions; the test values are checked
  against the bound, not against the estimates.
* Copies of one number in two places (`F` before, the model across steps,
  the habit) are checked as equal rationals.
* For a record of real size the kernel may be too slow to reduce the check;
  then it is run by evaluation, which is not a proof. The implication
  `check = true → Valid` is always a theorem.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- **What a step received, over the rationals.** -/
inductive QRcv (nS nO : ℕ)
  /-- An outcome. -/
  | said (o : Fin nO)
  /-- A vector `ξ` over `n` values read through the kernel `K`, the stored
  logarithms `logK` of the kernel's entries, the stored likelihood `lik` of
  what was received in each state, and the outcome vector `ℓ` that learning
  uses. -/
  | soft (n : ℕ) (K : Fin nS → Fin n → ℚ) (logK : Fin nS → Fin n → ℚ) (ξ : Fin n → ℚ)
      (lik : Fin nS → ℚ) (ℓ : Fin nO → ℚ)
  /-- Nothing. -/
  | nothing

namespace QRcv

variable {nS nO : ℕ}

/-- Read over the reals. -/
def toReal : QRcv nS nO → Rcv nS nO
  | said o => .said o
  | soft n K _ ξ _ ℓ => .soft n (fun s ω => (K s ω : ℝ)) (castV ξ) (castV ℓ)
  | nothing => .nothing

/-- The outcome vector learning uses. -/
def vec : QRcv nS nO → Fin nO → ℚ
  | said o => fun o' => if o' = o then 1 else 0
  | soft _ _ _ _ _ ℓ => ℓ
  | nothing => fun _ => 0

theorem vec_cast (rc : QRcv nS nO) (o : Fin nO) : rc.toReal.vec o = (rc.vec o : ℝ) := by
  cases rc with
  | said o' =>
    show (if o = o' then (1 : ℝ) else 0) = ((if o = o' then (1 : ℚ) else 0 : ℚ) : ℝ)
    split_ifs <;> simp
  | soft n K lk ξ lik ℓ => rfl
  | nothing =>
    show (0 : ℝ) = ((0 : ℚ) : ℝ)
    simp

end QRcv

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H) (w : QRollout nP nS nO H)

/-- The belief clauses of a step that received nothing, over the rationals. -/
def QBeliefNothing (δ : ℚ) : Prop :=
  (r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0) ∧
  (∀ p, (r.priorUnder p).isSome = (r.FBefore p).isSome) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, QDist δ pr) ∧
  (∀ p, r.belief p = r.priorUnder p) ∧
  (∀ p, (r.logEvidence p).isNone = true) ∧
  (∀ p, (r.F p).value = r.FBefore p)

instance (δ : ℚ) : Decidable (r.QBeliefNothing δ) := by unfold QBeliefNothing; infer_instance

theorem QBeliefNothing.sound {δ : ℚ} (h : r.QBeliefNothing δ) {ε : ℝ} (hε : (δ : ℝ) ≤ ε) :
    r.toReal.BeliefValidNothing ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0 p
    obtain ⟨a, b⟩ := h1 h0 p
    constructor
    · show (r.priorUnder p).map castV = some (fun s => (r.D s : ℝ))
      rw [a]; rfl
    · show (r.FBefore p).map castQ = some 0
      rw [b]; simp [castQ]
  · intro p
    show ((r.priorUnder p).map castV).isSome ↔ ((r.FBefore p).map castQ).isSome
    rw [Option.isSome_map, Option.isSome_map, h2 p]
  · intro p pr hpr
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    exact (h3 p pr' hp').isDist.mono hε
  · intro p
    show (r.belief p).map castV = (r.priorUnder p).map castV
    rw [h4 p]
  · intro p
    show (r.logEvidence p).map castQ = none
    rw [Option.isNone_iff_eq_none.mp (h5 p)]; rfl
  · intro p
    show ((r.F p).value).map castQ = (r.FBefore p).map castQ
    rw [h6 p]

/-- **The belief clauses for what was received.** For an outcome: the
record's `obs` is that outcome and `QBelief` holds. For nothing:
`QBeliefNothing`. For a soft vector: `False`, until the soft step is
proved. -/
def QBeliefRcv (rc : QRcv nS nO) (δ : ℚ) (n : ℕ) : Prop :=
  match rc with
  | .said o => r.obs = o ∧ r.QBelief δ n
  | .soft _ K logK ξ lik _ => r.QBeliefSoft K logK ξ lik δ n
  | .nothing => r.QBeliefNothing δ

instance (δ : ℚ) (n : ℕ) : (rc : QRcv nS nO) → Decidable (r.QBeliefRcv rc δ n)
  | .said o => inferInstanceAs (Decidable (r.obs = o ∧ r.QBelief δ n))
  | .soft _ K logK ξ lik _ => inferInstanceAs (Decidable (r.QBeliefSoft K logK ξ lik δ n))
  | .nothing => inferInstanceAs (Decidable (r.QBeliefNothing δ))

theorem QBeliefRcv.sound {rc : QRcv nS nO} {δ : ℚ} {n : ℕ} (h : r.QBeliefRcv rc δ n) {ε : ℝ}
    (hδ : (0 : ℝ) ≤ (δ : ℝ)) (h2ε : 2 * (δ : ℝ) ≤ ε) :
    r.toReal.BeliefValidRcv rc.toReal ε ∧ ∀ o, rc.toReal = .said o → r.toReal.obs = o := by
  have hε : (δ : ℝ) ≤ ε := by linarith
  cases rc with
  | said o =>
    obtain ⟨ho, hb⟩ : r.obs = o ∧ r.QBelief δ n := h
    subst ho
    exact ⟨(r.toReal.beliefValidWith_said_iff ε).mpr (QBelief.sound r hb hε),
      fun o ho => Rcv.said.inj ho⟩
  | soft m K lk ξ lik ℓ =>
    have hb : r.QBeliefSoft K lk ξ lik δ n := h
    exact ⟨hb.sound r h2ε, fun o ho => by cases ho⟩
  | nothing =>
    have hb : r.QBeliefNothing δ := h
    exact ⟨(r.toReal.beliefValidRcv_nothing ε).mpr (QBeliefNothing.sound r hb hε),
      fun o ho => by cases ho⟩

/-- The clauses every stored step has: the model, the preferences, the sum
of the terms of `G`, the posterior and temperature, and the rollout. -/
def QCommon (δ δl : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ r.QModel δ ∧ r.QPreference δ ∧ r.QGSum δ ∧ r.QPosterior δ n ∧
    r.QRolloutValid w δ δl n

instance (δ δl : ℚ) (n : ℕ) : Decidable (r.QCommon w δ δl n) := by
  unfold QCommon; infer_instance

/-- **A step before the stop**, for what it received. -/
def QBefore (rc : QRcv nS nO) (δ δl : ℚ) (n : ℕ) : Prop :=
  r.QCommon w δ δl n ∧ r.QBeliefRcv rc δ n ∧ r.QAction δ ∧ r.QHanded δ

instance (rc : QRcv nS nO) (δ δl : ℚ) (n : ℕ) : Decidable (r.QBefore w rc δ δl n) := by
  unfold QBefore; infer_instance

/-- **The step at which a run stops**, for what it received: no action,
nothing handed down. -/
def QAtStop (rc : QRcv nS nO) (δ δl : ℚ) (n : ℕ) : Prop :=
  r.QCommon w δ δl n ∧ r.QBeliefRcv rc δ n ∧
    (∀ s, |r.stateEstimate s - ∑ p, r.posterior p * r.qbeliefMass p s| ≤ δ) ∧
    r.action = none ∧ (r.handedDown).isNone = true

instance (rc : QRcv nS nO) (δ δl : ℚ) (n : ℕ) : Decidable (r.QAtStop w rc δ δl n) := by
  unfold QAtStop; infer_instance

/-- What the common clauses give over the reals. -/
theorem QCommon.sound {δ δl : ℚ} {n : ℕ} (h : r.QCommon w δ δl n) :
    r.toReal.ModelValid (3 * (δ : ℝ)) ∧ r.toReal.PreferenceValid (3 * (δ : ℝ)) ∧
      r.toReal.GValid (3 * (δ : ℝ)) ∧ r.toReal.PosteriorValid (3 * (δ : ℝ)) := by
  obtain ⟨hδ, hm, hp, hg, hpo, hr⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  have hmod := QModel.sound r hm
  have hpref := QPreference.sound r hp
  have hgs := QGSum.sound r hg hpo.2.1 hle
  obtain ⟨hrisk, hamb, hnov⟩ := r.rollout_sound w hδ hpo.2.1 hr
  exact ⟨⟨fun s => (hmod.1 s).mono hle, fun u s => (hmod.2.1 u s).mono hle,
      hmod.2.2.1.mono hle, hmod.2.2.2⟩,
    fun τ => ⟨(hpref τ).1.mono hle, (hpref τ).2⟩,
    ⟨hrisk, hamb, hnov, hgs.sum_eq, hgs.novelty_zero, hgs.ambiguity_zero⟩,
    QPosterior.sound r hpo hδ le_rfl⟩

/-- **A step that passes the clauses for a step before the stop is a valid
step for what it received, at three times the tolerance.** -/
theorem QBefore.sound {rc : QRcv nS nO} {δ δl : ℚ} {n : ℕ} (h : r.QBefore w rc δ δl n) :
    r.toReal.ValidRcv rc.toReal (3 * (δ : ℝ)) := by
  obtain ⟨hc, hb, ha, hh⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hc.1
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  obtain ⟨hm, hp, hg, hpo⟩ := hc.sound r w
  obtain ⟨hbel, hobs⟩ := hb.sound r (ε := 3 * (δ : ℝ)) hδ' (by linarith)
  exact ⟨hm, hp, hbel, hg, hpo, QAction.sound r ha hle, QHanded.sound r hh hle, hobs⟩

/-- **A step that passes the clauses for the stop is a valid stopping
step.** -/
theorem QAtStop.sound {rc : QRcv nS nO} {δ δl : ℚ} {n : ℕ} (h : r.QAtStop w rc δ δl n) :
    r.toReal.ValidAtStop rc.toReal (3 * (δ : ℝ)) := by
  obtain ⟨hc, hb, hest, hact, hhand⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hc.1
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  obtain ⟨hm, hp, hg, hpo⟩ := hc.sound r w
  obtain ⟨hbel, hobs⟩ := hb.sound r (ε := 3 * (δ : ℝ)) hδ' (by linarith)
  exact
    { model := hm
      preference := hp
      belief := hbel
      g := hg
      posterior := hpo
      estimate := fun s => by
        simp only [beliefMass_cast]
        have c : |(r.stateEstimate s : ℝ) - ∑ p, (r.posterior p : ℝ) * (r.qbeliefMass p s : ℝ)| ≤
            (δ : ℝ) := by exact_mod_cast hest s
        exact c.trans hle
      no_action := hact
      nothing_handed := by
        show (r.handedDown).map castV = none
        rw [Option.isNone_iff_eq_none.mp hhand]; rfl
      obs_said := hobs }

end QStepRecord

/-! ## The record of a trial over the rationals -/

/-- Rational whole-observation counts, absent from records with kinds. -/
structure QWholeCounts (nS nO : ℕ) where
  aBefore : Fin nS → Fin nO → ℚ
  aAfter : Fin nS → Fin nO → ℚ
  cBefore : Fin nO → ℚ
  cAfter : Fin nO → ℚ
deriving DecidableEq

/-- **The record of a trial, over the rationals**:
every number is a rational. As `TrialRecord`, with the logarithms stored
beside each step. -/
structure QTrialRecord (nP nS nO nU H : ℕ) where
  stop : Fin (H + 1)
  step : Fin (H + 1) → Option (QStepRecord nP nS nO nU H)
  rcv : Fin (H + 1) → Option (QRcv nS nO)
  /-- The logarithms stored beside each step; read only where a step is. -/
  logs : Fin (H + 1) → QRollout nP nS nO H
  smoothed : Fin (H + 1) → Option (Fin nS → ℚ)
  etaA : ℚ
  etaC : ℚ
  etaE : ℚ
  omegaA : ℚ
  omegaC : ℚ
  omegaD : ℚ
  omegaE : ℚ
  testValue : Fin (H + 1) → Option ℚ
  testBound : ℚ
  wholeCounts : Option (QWholeCounts nS nO)
  dBefore : Fin nS → ℚ
  dAfter : Fin nS → ℚ
  eBefore : Fin nP → ℚ
  eAfter : Fin nP → ℚ
  /-- The first-state belief handed down, where there was one. -/
  dHanded : Option (Fin nS → ℚ)

namespace QTrialRecord

variable {nP nS nO nU H : ℕ} (R : QTrialRecord nP nS nO nU H)

def wholeToReal (w : QWholeCounts nS nO) : WholeCounts nS nO where
  aBefore := fun s o => w.aBefore s o
  aAfter := fun s o => w.aAfter s o
  cBefore := fun o => w.cBefore o
  cAfter := fun o => w.cAfter o

/-- The record read over the reals. -/
def toReal : TrialRecord nP nS nO nU H where
  stop := R.stop
  step := fun t => (R.step t).map QStepRecord.toReal
  rcv := fun t => (R.rcv t).map QRcv.toReal
  smoothed := fun t => (R.smoothed t).map castV
  etaA := R.etaA
  etaC := R.etaC
  etaE := R.etaE
  omegaA := R.omegaA
  omegaC := R.omegaC
  omegaD := R.omegaD
  omegaE := R.omegaE
  testValue := fun t => (R.testValue t).map castQ
  testBound := R.testBound
  wholeCounts := R.wholeCounts.map wholeToReal
  dBefore := fun s => R.dBefore s
  dAfter := fun s => R.dAfter s
  eBefore := fun p => R.eBefore p
  eAfter := fun p => R.eAfter p
  dHanded := R.dHanded.map castV

/-- The outcome vector learning uses at a step; zero where nothing is
stored. -/
def qvecAt (t : Fin (H + 1)) (o : Fin nO) : ℚ :=
  match R.rcv t with
  | some rc => rc.vec o
  | none => 0

/-- The end-of-run estimate at a step; zero where nothing is stored. -/
def qsmoothedAt (t : Fin (H + 1)) (s : Fin nS) : ℚ :=
  match R.smoothed t with
  | some x => x s
  | none => 0

theorem vecAt_cast (t : Fin (H + 1)) (o : Fin nO) :
    R.toReal.vecAt t o = (R.qvecAt t o : ℝ) := by
  unfold TrialRecord.vecAt qvecAt
  show (match (R.rcv t).map QRcv.toReal with
    | some rc => rc.vec
    | none => fun _ => 0) o = _
  cases R.rcv t with
  | none => simp
  | some rc => exact rc.vec_cast o

theorem smoothedAt_cast (t : Fin (H + 1)) (s : Fin nS) :
    R.toReal.smoothedAt t s = (R.qsmoothedAt t s : ℝ) := by
  unfold TrialRecord.smoothedAt qsmoothedAt
  show (match (R.smoothed t).map castV with
    | some x => x
    | none => fun _ => 0) s = _
  cases R.smoothed t <;> simp [castV]

/-! ### The clauses -/

/-- What is stored, and for which steps. -/
def QStored : Prop :=
  (∀ t, (R.step t).isSome = true ↔ t ≤ R.stop) ∧
  (∀ t, (R.rcv t).isSome = true ↔ t ≤ R.stop) ∧
  (∀ t, (R.smoothed t).isSome = true ↔ t ≤ R.stop) ∧
  (∀ t, (R.testValue t).isSome = true ↔ t ≤ R.stop) ∧
  (∀ t, ∀ r ∈ R.step t, r.step = t)

instance : Decidable R.QStored := by unfold QStored; infer_instance

/-- Every step records the same model, preferences, habit, starting
temperature and policies. -/
def QSame : Prop :=
  ∀ t t', ∀ r ∈ R.step t, ∀ r' ∈ R.step t',
    (∀ s o, r.A s o = r'.A s o) ∧ (∀ u s s', r.B u s s' = r'.B u s s') ∧
      (∀ s, r.D s = r'.D s) ∧ (∀ o s, r.W o s = r'.W o s) ∧ (∀ τ o, r.C τ o = r'.C τ o) ∧
      (∀ p, (r.E p).value = (r'.E p).value) ∧ r.beta0 = r'.beta0 ∧
      (∀ p k, r.policy p k = r'.policy p k)

instance : Decidable R.QSame := by unfold QSame; infer_instance

/-- Each step before the stop passes the clauses of a step, and the step at
the stop those of a stopping step, for what it received. -/
def QSteps (δ δl : ℚ) (n : ℕ) : Prop :=
  (∀ t, t < R.stop → ∀ r ∈ R.step t, ∀ rc ∈ R.rcv t, r.QBefore (R.logs t) rc δ δl n) ∧
  (∀ r ∈ R.step R.stop, ∀ rc ∈ R.rcv R.stop, r.QAtStop (R.logs R.stop) rc δ δl n)

instance (δ δl : ℚ) (n : ℕ) : Decidable (R.QSteps δ δl n) := by unfold QSteps; infer_instance

/-- The chain between a step and the next. -/
def QChain (δ : ℚ) : Prop :=
  ∀ t : Fin (H + 1), ∀ ht : t.val < H, ∀ r ∈ R.step t,
    ∀ r' ∈ R.step ⟨t.val + 1, by omega⟩, ∀ p,
      ((r.belief p).isNone = true → (r'.priorUnder p).isNone = true) ∧
      (∀ b ∈ r.belief p, ∃ pr ∈ r'.priorUnder p, ∀ s',
        |pr s' - ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s'| ≤ δ ∧
          (pr s' = 0 ↔ ∑ s, b s * r.B (r.policy p ⟨t.val, ht⟩) s s' = 0)) ∧
      r'.FBefore p = (r.F p).value

instance (δ : ℚ) : Decidable (R.QChain δ) := by unfold QChain; infer_instance

/-- The model the steps record is the one read from the counts before. -/
def QCounts (δ : ℚ) : Prop :=
  ∃ w ∈ R.wholeCounts,
  (∀ s o, 0 < w.aBefore s o) ∧ (∀ o, 0 < w.cBefore o) ∧ (∀ s, 0 < R.dBefore s) ∧
  (∀ p, 0 ≤ R.eBefore p) ∧
  (∀ t, ∀ r ∈ R.step t, ∀ s o, |r.A s o - w.aBefore s o / ∑ o', w.aBefore s o'| ≤ δ) ∧
  (∀ t, ∀ r ∈ R.step t, ∀ τ o, |r.C τ o - w.cBefore o / ∑ o', w.cBefore o'| ≤ δ) ∧
  (R.dHanded.isNone = true →
    ∀ t, ∀ r ∈ R.step t, ∀ s, |r.D s - R.dBefore s / ∑ s', R.dBefore s'| ≤ δ) ∧
  (∀ t, ∀ r ∈ R.step t, ∀ p, (r.E p).value = R.eBefore p)

instance (δ : ℚ) : Decidable (R.QCounts δ) := by unfold QCounts; infer_instance

/-- Learning over the steps run, after forgetting once. -/
def QLearn (δ : ℚ) : Prop :=
  ∃ w ∈ R.wholeCounts,
  (0 ≤ R.etaA ∧ 0 ≤ R.etaC ∧ 0 ≤ R.etaE) ∧
  ((0 < R.omegaA ∧ R.omegaA ≤ 1) ∧ (0 < R.omegaC ∧ R.omegaC ≤ 1) ∧
    (0 < R.omegaD ∧ R.omegaD ≤ 1) ∧ (0 < R.omegaE ∧ R.omegaE ≤ 1)) ∧
  (∀ s o, |w.aAfter s o -
    (R.omegaA * w.aBefore s o + R.etaA * ∑ t, R.qvecAt t o * R.qsmoothedAt t s)| ≤ δ) ∧
  (∀ o, |w.cAfter o - (R.omegaC * w.cBefore o + R.etaC * ∑ t, R.qvecAt t o)| ≤ δ) ∧
  (∀ s, |R.dAfter s - (R.omegaD * R.dBefore s + R.qsmoothedAt 0 s)| ≤ δ) ∧
  (∀ r ∈ R.step R.stop, ∀ p,
    |R.eAfter p - (R.omegaE * R.eBefore p + R.etaE * r.posterior p)| ≤ δ)

instance (δ : ℚ) : Decidable (R.QLearn δ) := by unfold QLearn; infer_instance

/-- The handed first-state belief and the smoothed estimates, which belong
to the run part rather than the count part. -/
def QRunState (δ : ℚ) : Prop :=
  (∀ d ∈ R.dHanded,
    QStepRecord.QDist δ d ∧ ∀ t, ∀ r ∈ R.step t, ∀ s, r.D s = d s) ∧
  (∀ t, ∀ x ∈ R.smoothed t, QStepRecord.QDist δ x) ∧
  (∀ r ∈ R.step R.stop, ∀ x ∈ R.smoothed R.stop,
    ∀ s, |x s - r.stateEstimate s| ≤ δ)

instance (δ : ℚ) : Decidable (R.QRunState δ) := by unfold QRunState; infer_instance

/-- The stopping test. -/
def QTest : Prop :=
  (R.stop.val < H → ∀ v ∈ R.testValue R.stop, v ≤ R.testBound) ∧
  (∀ t, t < R.stop → ∀ v ∈ R.testValue t, R.testBound < v)

instance : Decidable R.QTest := by unfold QTest; infer_instance

/-- The rational clauses corresponding exactly to `TrialRecord.RunValid`. -/
def QRunValid (δ δl : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ R.QStored ∧ R.QSame ∧ R.QSteps δ δl n ∧ R.QChain δ ∧
    R.QRunState δ ∧ R.QTest

instance (δ δl : ℚ) (n : ℕ) : Decidable (R.QRunValid δ δl n) := by
  unfold QRunValid; infer_instance

/-- The rational clauses corresponding exactly to
`TrialRecord.CountsValid`. -/
def QCountsValid (δ : ℚ) : Prop := 0 ≤ δ ∧ R.QCounts δ ∧ R.QLearn δ

instance (δ : ℚ) : Decidable (R.QCountsValid δ) := by
  unfold QCountsValid; infer_instance

/-- **All rational clauses of a trial record.** -/
def QValid (δ δl : ℚ) (n : ℕ) : Prop :=
  R.QRunValid δ δl n ∧ R.QCountsValid δ

instance (δ δl : ℚ) (n : ℕ) : Decidable (R.QValid δ δl n) := by unfold QValid; infer_instance

/-- **The check of a trial record**: a Boolean computed by rational
arithmetic alone. -/
def check (δ δl : ℚ) (n : ℕ) : Bool := decide (R.QValid δ δl n)

/-- **The run-only check**, independent of whole-observation counts. -/
def checkRun (δ δl : ℚ) (n : ℕ) : Bool := decide (R.QRunValid δ δl n)

/-- A stored real step is the cast of a stored rational step. -/
theorem rcv_eq_some {t : Fin (H + 1)} {rc : Rcv nS nO}
    (h : R.toReal.rcv t = some rc) : ∃ rc', R.rcv t = some rc' ∧ rc = rc'.toReal := by
  obtain ⟨rc', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rc', h1, h2.symm⟩

/-- A stored real step is the cast of a stored rational step. -/
theorem step_eq_some {t : Fin (H + 1)} {r : StepRecord nP nS nO nU H}
    (h : R.toReal.step t = some r) : ∃ r', R.step t = some r' ∧ r = r'.toReal := by
  obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r', h1, h2.symm⟩

/-- **A trial record that passes the run-only check satisfies `RunValid` at
three times the check's tolerance.** -/
theorem checkRun_sound {δ δl : ℚ} {n : ℕ} (h : R.checkRun δ δl n = true) :
    R.toReal.RunValid (3 * (δ : ℝ)) := by
  obtain ⟨hδ, hst, hsame, hsteps, hchain, hstate, htest⟩ := of_decide_eq_true h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  obtain ⟨hs1, hs1', hs2, hs3, hs4⟩ := hst
  obtain ⟨hc9, hl3, hl3'⟩ := hstate
  refine
    { step_iff := fun t => ?_, rcv_iff := fun t => ?_, smoothed_iff := fun t => ?_,
      index := ?_, same := ?_, before := ?_, atStop := ?_, chain_none := ?_,
      chain_some := ?_, chain_F := ?_, handed_D := ?_, smoothed_dist := ?_, smoothed_stop := ?_,
      test_iff := fun t => ?_, test_met := ?_, test_not_before := ?_ }
  · show ((R.step t).map QStepRecord.toReal).isSome = true ↔ _
    rw [Option.isSome_map]; exact hs1 t
  · show ((R.rcv t).map QRcv.toReal).isSome = true ↔ _
    rw [Option.isSome_map]; exact hs1' t
  · show ((R.smoothed t).map castV).isSome = true ↔ _
    rw [Option.isSome_map]; exact hs2 t
  · intro t r hr
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    exact hs4 t r' hr'
  · intro t t' r₁ r₂ h₁ h₂
    obtain ⟨r₁', h₁', rfl⟩ := R.step_eq_some h₁
    obtain ⟨r₂', h₂', rfl⟩ := R.step_eq_some h₂
    obtain ⟨eA, eB, eD, eW, eC, eE, eβ, eπ⟩ := hsame t t' r₁' h₁' r₂' h₂'
    refine ⟨?_, ?_, ?_, ?_, ?_, fun p => ?_, ?_, ?_⟩
    · funext s o
      show ((r₁'.A s o : ℚ) : ℝ) = ((r₂'.A s o : ℚ) : ℝ)
      rw [eA s o]
    · funext u s s'
      show ((r₁'.B u s s' : ℚ) : ℝ) = ((r₂'.B u s s' : ℚ) : ℝ)
      rw [eB u s s']
    · funext s
      show ((r₁'.D s : ℚ) : ℝ) = ((r₂'.D s : ℚ) : ℝ)
      rw [eD s]
    · funext o s
      show ((r₁'.W o s : ℚ) : ℝ) = ((r₂'.W o s : ℚ) : ℝ)
      rw [eW o s]
    · funext τ o
      show ((r₁'.C τ o : ℚ) : ℝ) = ((r₂'.C τ o : ℚ) : ℝ)
      rw [eC τ o]
    · show (((r₁'.E p).value : ℚ) : ℝ) = (((r₂'.E p).value : ℚ) : ℝ)
      rw [eE p]
    · show ((r₁'.beta0 : ℚ) : ℝ) = ((r₂'.beta0 : ℚ) : ℝ)
      rw [eβ]
    · funext p k
      exact eπ p k
  · intro t r rc ht hr hrc
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    obtain ⟨rc', hrc', rfl⟩ := R.rcv_eq_some hrc
    exact (hsteps.1 t ht r' hr' rc' hrc').sound r' (R.logs t)
  · intro r rc hr hrc
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    obtain ⟨rc', hrc', rfl⟩ := R.rcv_eq_some hrc
    exact (hsteps.2 r' hr' rc' hrc').sound r' (R.logs R.stop)
  · intro t ht r₁ r₂ h₁ h₂ p hb
    obtain ⟨r₁', h₁', rfl⟩ := R.step_eq_some h₁
    obtain ⟨r₂', h₂', rfl⟩ := R.step_eq_some h₂
    have hb' : (r₁'.belief p).map castV = none := hb
    rw [Option.map_eq_none_iff] at hb'
    have := (hchain t ht r₁' h₁' r₂' h₂' p).1 (by rw [hb']; rfl)
    show (r₂'.priorUnder p).map castV = none
    rw [Option.isNone_iff_eq_none.mp this]; rfl
  · intro t ht r₁ r₂ h₁ h₂ p b hb
    obtain ⟨r₁', h₁', rfl⟩ := R.step_eq_some h₁
    obtain ⟨r₂', h₂', rfl⟩ := R.step_eq_some h₂
    obtain ⟨b', hb', rfl⟩ := QStepRecord.map_castV_eq_some hb
    obtain ⟨pr, hpr, hval⟩ := (hchain t ht r₁' h₁' r₂' h₂' p).2.1 b' hb'
    refine ⟨castV pr, ?_, fun s' => ?_⟩
    · show (r₂'.priorUnder p).map castV = some (castV pr)
      rw [Option.mem_def.mp hpr]; rfl
    · obtain ⟨v1, v2⟩ := hval s'
      constructor
      · have c : |((pr s' : ℚ) : ℝ) - ∑ s, ((b' s : ℚ) : ℝ) *
            ((r₁'.B (r₁'.policy p ⟨t.val, ht⟩) s s' : ℚ) : ℝ)| ≤ (δ : ℝ) := by
          exact_mod_cast v1
        exact c.trans hle
      · show ((pr s' : ℚ) : ℝ) = 0 ↔ ∑ s, ((b' s : ℚ) : ℝ) *
            ((r₁'.B (r₁'.policy p ⟨t.val, ht⟩) s s' : ℚ) : ℝ) = 0
        exact_mod_cast v2
  · intro t ht r₁ r₂ h₁ h₂ p
    obtain ⟨r₁', h₁', rfl⟩ := R.step_eq_some h₁
    obtain ⟨r₂', h₂', rfl⟩ := R.step_eq_some h₂
    show (r₂'.FBefore p).map castQ = ((r₁'.F p).value).map castQ
    rw [(hchain t ht r₁' h₁' r₂' h₂' p).2.2]
  · intro d hd
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp (show R.dHanded.map castV = some d from hd)
    obtain ⟨h1, h2⟩ := hc9 d' hd'
    refine ⟨h1.isDist.mono hle, fun t r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    funext s
    show ((r'.D s : ℚ) : ℝ) = ((d' s : ℚ) : ℝ)
    rw [h2 t r' hr' s]
  · intro t x hx
    obtain ⟨x', hx', rfl⟩ := QStepRecord.map_castV_eq_some hx
    exact (hl3 t x' hx').isDist.mono hle
  · intro r x hr hx s
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    obtain ⟨x', hx', rfl⟩ := QStepRecord.map_castV_eq_some hx
    have c : |((x' s : ℚ) : ℝ) - ((r'.stateEstimate s : ℚ) : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast hl3' r' hr' x' hx' s
    exact c.trans hle
  · show ((R.testValue t).map castQ).isSome = true ↔ _
    rw [Option.isSome_map]; exact hs3 t
  · intro hlt v hv
    obtain ⟨v', hv', rfl⟩ := QStepRecord.map_cast_eq_some hv
    show ((v' : ℚ) : ℝ) ≤ (R.testBound : ℝ)
    exact_mod_cast htest.1 hlt v' hv'
  · intro t v ht hv
    obtain ⟨v', hv', rfl⟩ := QStepRecord.map_cast_eq_some hv
    show (R.testBound : ℝ) < ((v' : ℚ) : ℝ)
    exact_mod_cast htest.2 t ht v' hv'

/-- **The rational count clauses imply `CountsValid` at three times their
tolerance.** -/
theorem QCountsValid.sound {δ : ℚ} (h : R.QCountsValid δ) :
    R.toReal.CountsValid (3 * (δ : ℝ)) := by
  obtain ⟨hδ, hcounts, hlearn⟩ := h
  obtain ⟨w, hw, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := hcounts
  obtain ⟨wl, hwl, hl1, hl2, hl4, hl5, hl6, hl7⟩ := hlearn
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨wholeToReal w, ?_⟩
    change R.wholeCounts.map wholeToReal = some (wholeToReal w)
    rw [hw]; rfl
  · intro whole hwhole
    change R.wholeCounts.map wholeToReal = some whole at hwhole
    rw [hw] at hwhole
    have heq : whole = wholeToReal w := (Option.some.inj hwhole).symm
    subst whole
    exact ⟨fun s o => by
        show (0 : ℝ) < (w.aBefore s o : ℝ); exact_mod_cast hc1 s o,
      fun o => by show (0 : ℝ) < (w.cBefore o : ℝ); exact_mod_cast hc2 o,
      fun s => by show (0 : ℝ) < (R.dBefore s : ℝ); exact_mod_cast hc3 s,
      fun p => by show (0 : ℝ) ≤ (R.eBefore p : ℝ); exact_mod_cast hc4 p⟩
  · intro whole hwhole t r hr s o
    change R.wholeCounts.map wholeToReal = some whole at hwhole
    rw [hw] at hwhole
    have heq : whole = wholeToReal w := (Option.some.inj hwhole).symm
    subst whole
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have c : |((r'.A s o : ℚ) : ℝ) - (w.aBefore s o : ℝ) /
        ∑ o', (w.aBefore s o' : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast hc5 t r' hr' s o
    exact c.trans hle
  · intro whole hwhole t r hr τ o
    change R.wholeCounts.map wholeToReal = some whole at hwhole
    rw [hw] at hwhole
    have heq : whole = wholeToReal w := (Option.some.inj hwhole).symm
    subst whole
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have c : |((r'.C τ o : ℚ) : ℝ) - (w.cBefore o : ℝ) /
        ∑ o', (w.cBefore o' : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast hc6 t r' hr' τ o
    exact c.trans hle
  · intro hn t r hr s
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have hn' : R.dHanded.isNone = true := by
      have hm : R.dHanded.map castV = none := hn
      cases hd : R.dHanded with
      | none => rfl
      | some d => rw [hd] at hm; simp at hm
    have c : |((r'.D s : ℚ) : ℝ) - (R.dBefore s : ℝ) /
        ∑ s', (R.dBefore s' : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast hc7 hn' t r' hr' s
    exact c.trans hle
  · intro t r hr p
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    show (((r'.E p).value : ℚ) : ℝ) = ((R.eBefore p : ℚ) : ℝ)
    rw [hc8 t r' hr' p]
  · exact ⟨by show (0 : ℝ) ≤ (R.etaA : ℝ); exact_mod_cast hl1.1,
      by show (0 : ℝ) ≤ (R.etaC : ℝ); exact_mod_cast hl1.2.1,
      by show (0 : ℝ) ≤ (R.etaE : ℝ); exact_mod_cast hl1.2.2⟩
  · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩ := hl2
    exact ⟨⟨by show (0 : ℝ) < (R.omegaA : ℝ); exact_mod_cast a1,
        by show (R.omegaA : ℝ) ≤ 1; exact_mod_cast a2⟩,
      ⟨by show (0 : ℝ) < (R.omegaC : ℝ); exact_mod_cast b1,
        by show (R.omegaC : ℝ) ≤ 1; exact_mod_cast b2⟩,
      ⟨by show (0 : ℝ) < (R.omegaD : ℝ); exact_mod_cast d1,
        by show (R.omegaD : ℝ) ≤ 1; exact_mod_cast d2⟩,
      ⟨by show (0 : ℝ) < (R.omegaE : ℝ); exact_mod_cast e1,
        by show (R.omegaE : ℝ) ≤ 1; exact_mod_cast e2⟩⟩
  · intro whole hwhole s o
    change R.wholeCounts.map wholeToReal = some whole at hwhole
    rw [hwl] at hwhole
    have heq : whole = wholeToReal wl := (Option.some.inj hwhole).symm
    subst whole
    simp only [vecAt_cast, smoothedAt_cast]
    have c : |(wl.aAfter s o : ℝ) - ((R.omegaA : ℝ) * (wl.aBefore s o : ℝ) +
        (R.etaA : ℝ) * ∑ t, (R.qvecAt t o : ℝ) * (R.qsmoothedAt t s : ℝ))| ≤
        (δ : ℝ) := by exact_mod_cast hl4 s o
    exact c.trans hle
  · intro whole hwhole o
    change R.wholeCounts.map wholeToReal = some whole at hwhole
    rw [hwl] at hwhole
    have heq : whole = wholeToReal wl := (Option.some.inj hwhole).symm
    subst whole
    simp only [vecAt_cast]
    have c : |(wl.cAfter o : ℝ) - ((R.omegaC : ℝ) * (wl.cBefore o : ℝ) +
        (R.etaC : ℝ) * ∑ t, (R.qvecAt t o : ℝ))| ≤ (δ : ℝ) := by
      exact_mod_cast hl5 o
    exact c.trans hle
  · intro s
    simp only [smoothedAt_cast]
    have c : |(R.dAfter s : ℝ) - ((R.omegaD : ℝ) * (R.dBefore s : ℝ) +
        (R.qsmoothedAt 0 s : ℝ))| ≤ (δ : ℝ) := by exact_mod_cast hl6 s
    exact c.trans hle
  · intro r hr p
    obtain ⟨r', hr', rfl⟩ := R.step_eq_some hr
    have c : |(R.eAfter p : ℝ) - ((R.omegaE : ℝ) * (R.eBefore p : ℝ) +
        (R.etaE : ℝ) * (r'.posterior p : ℝ))| ≤ (δ : ℝ) := by
      exact_mod_cast hl7 r' hr' p
    exact c.trans hle

/-- **A trial record that passes the full check is valid at three times the
check's tolerance.** -/
theorem check_sound {δ δl : ℚ} {n : ℕ} (h : R.check δ δl n = true) :
    R.toReal.Valid (3 * (δ : ℝ)) := by
  obtain ⟨hr, hc⟩ := of_decide_eq_true h
  rw [TrialRecord.valid_iff_runValid_and_countsValid]
  exact ⟨R.checkRun_sound (decide_eq_true hr), hc.sound⟩

end QTrialRecord

/-! ## A trial of one step -/

namespace QOneStep

/-- The smallest step as a whole trial: it starts and stops at step 0. One
observation is learned at rate 1 with no forgetting. -/
def record : QTrialRecord 1 1 1 1 0 where
  stop := 0
  step := fun _ => some QSmallest.step
  rcv := fun _ => some (.said 0)
  logs := fun _ => QSmallest.logs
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
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun _ _ => 2
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := fun _ => 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

/-- The same with the learned likelihood count off by one. -/
def wrong : QTrialRecord 1 1 1 1 0 :=
  { record with wholeCounts := record.wholeCounts.map fun w => { w with aAfter := fun _ _ => 3 } }

/-- A record without whole-observation counts is refused. -/
def absent : QTrialRecord 1 1 1 1 0 := { record with wholeCounts := none }

/-- **The check passes the one-step trial.** -/
theorem check_record : record.check (1 / 100) (1 / 100) 4 = true := by decide +kernel

/-- **and refuses the wrong count.** -/
theorem check_wrong : wrong.check (1 / 100) (1 / 100) 4 = false := by decide +kernel

/-- **The checker refuses absence where a single-kind record needs counts.** -/
theorem check_absent : absent.check (1 / 100) (1 / 100) 4 = false := by decide +kernel

/-- **The same absent counts do not affect the run-only check.** -/
theorem checkRun_absent : absent.checkRun (1 / 100) (1 / 100) 4 = true := by
  decide +kernel

/-- The same run started from a first-state belief handed down from above:
the belief the step records. -/
def handed : QTrialRecord 1 1 1 1 0 := { record with dHanded := some fun _ => 1 }

/-- Handed a belief that is not the one the step records. -/
def handedWrong : QTrialRecord 1 1 1 1 0 := { record with dHanded := some fun _ => 1 / 2 }

/-- **The check passes a run whose first-state belief was handed down** -/
theorem check_handed : handed.check (1 / 100) (1 / 100) 4 = true := by decide +kernel

/-- **and refuses one whose step records another belief than the one handed
down.** -/
theorem check_handedWrong : handedWrong.check (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- **The run-only check also refuses the wrong handed belief**, the
`RunValid.handed_D` clause. -/
theorem checkRun_handedWrong :
    handedWrong.checkRun (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- The same step read as a soft vector: one value, kernel entry 1 with
stored logarithm 0, the whole weight on it, stored likelihood 1. -/
def soft : QTrialRecord 1 1 1 1 0 :=
  { record with
    rcv := fun _ => some (.soft 1 (fun _ _ => 1) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
      (fun _ => 1)) }

/-- The same with a kernel the stored numbers do not come from: the kernel
entry is 1/2, while its stored logarithm is 0 and the stored likelihood 1.
Only the certificate of the stored likelihood sees it; the belief clauses
read the stored likelihood and are met. -/
def softWrong : QTrialRecord 1 1 1 1 0 :=
  { record with
    rcv := fun _ => some (.soft 1 (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
      (fun _ => 1)) }

/-- The same with a stored likelihood that is not the kernel's: the kernel
entry is 1/2 and its stored logarithm is its logarithm to four places, while
the stored likelihood is 1. The kernel's certificate is met
(`softWrongLik_kernel`), so only the certificate of the stored likelihood can
refuse it. -/
def softWrongLik : QTrialRecord 1 1 1 1 0 :=
  { record with
    rcv := fun _ => some (.soft 1 (fun _ _ => 1 / 2) (fun _ _ => -6931 / 10000) (fun _ => 1)
      (fun _ => 1) (fun _ => 1)) }

/-- The kernel's stored logarithm in `softWrongLik` is certified. -/
theorem softWrongLik_kernel : LogCert 256 ((1 / 10) / 12) (-6931 / 10000) (1 / 2) := by
  decide +kernel

/-- **A stored likelihood that is not the kernel's is refused**, at a
tolerance and depth at which the kernel's logarithm is certified. -/
theorem check_softWrongLik : softWrongLik.check (1 / 10) (1 / 100) 256 = false := by
  decide +kernel

/-- At that tolerance and depth the sound soft record still passes. -/
theorem check_soft_coarse : soft.check (1 / 10) (1 / 100) 256 = true := by decide +kernel

/-- **A trial whose step read a soft vector passes the check.** -/
theorem check_soft : soft.check (1 / 100) (1 / 100) 4 = true := by decide +kernel

/-- **A kernel whose stored logarithm is not its logarithm is refused.** -/
theorem check_softWrong : softWrong.check (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

end QOneStep

/-! ## A two-state step that read a soft vector -/

namespace QSoftTwoStates

/-- A vector over two values. -/
def v2 (a b : ℚ) : Fin 2 → ℚ := fun i => if i = 0 then a else b

/-- Two states, one outcome, one policy, no action. The prior is (1/2, 1/2);
the vector read puts all its weight on the second value, where the kernel is
1/2 in the first state and 3/4 in the second. So the likelihood is
(1/2, 3/4), the evidence 5/8, and the belief (2/5, 3/5): the belief depends
on the likelihood. -/
def step : QStepRecord 1 2 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some (-47 / 100)
  belief := fun _ => some (v2 (2 / 5) (3 / 5))
  F := fun _ => ⟨some (47 / 100), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (2 / 5) (3 / 5)
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- No step is left, so no logarithm of the rollout is read. -/
def logs : QRollout 1 2 1 0 where
  logA := fun _ _ => 0
  logC := fun _ _ => 0
  logPred := fun _ _ _ => 0

/-- What was read: the kernel, its logarithms to four places, the vector,
the stored likelihood, and the outcome vector learning uses. -/
def rcv : QRcv 2 1 :=
  .soft 2 (fun s => if s = 0 then v2 (1 / 2) (1 / 2) else v2 (1 / 4) (3 / 4))
    (fun s => if s = 0 then v2 (-6931 / 10000) (-6931 / 10000)
      else v2 (-13863 / 10000) (-2877 / 10000))
    (v2 0 1) (v2 (1 / 2) (3 / 4)) (fun _ => 1)

/-- The step as a whole trial, learned at rate 1 with no forgetting. -/
def record : QTrialRecord 1 2 1 1 0 where
  stop := 0
  step := fun _ => some step
  rcv := fun _ => some rcv
  logs := fun _ => logs
  smoothed := fun _ => some (v2 (2 / 5) (3 / 5))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun s _ => v2 (7 / 5) (8 / 5) s
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := v2 (7 / 5) (8 / 5)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

/-- The same with the belief recorded as (4/5, 1/5), which is not the update
of the prior on what was read. (The prior itself, (1/2, 1/2), is within the
tolerance 1/10 of the belief (2/5, 3/5) and would pass at this tolerance.) -/
def wrongBelief : QTrialRecord 1 2 1 1 0 :=
  { record with step := fun _ => some { step with belief := fun _ => some (v2 (4 / 5) (1 / 5)) } }

/-- A record that is consistent with a stored likelihood (1/2, 1/2), the
kernel's first column, where the vector weights the second: its belief,
evidence, `F`, estimate and learned counts all follow from that likelihood.
Only the certificate of the stored likelihood can refuse it. -/
def wrongColumn : QTrialRecord 1 2 1 1 0 :=
  { record with
    step := fun _ => some
      { step with
        logEvidence := fun _ => some (-6931 / 10000)
        belief := fun _ => some (v2 (1 / 2) (1 / 2))
        F := fun _ => ⟨some (6931 / 10000), .computed⟩
        stateEstimate := v2 (1 / 2) (1 / 2) }
    rcv := fun _ => some
      (.soft 2 (fun s => if s = 0 then v2 (1 / 2) (1 / 2) else v2 (1 / 4) (3 / 4))
        (fun s => if s = 0 then v2 (-6931 / 10000) (-6931 / 10000)
          else v2 (-13863 / 10000) (-2877 / 10000))
        (v2 0 1) (v2 (1 / 2) (1 / 2)) (fun _ => 1))
    smoothed := fun _ => some (v2 (1 / 2) (1 / 2))
    wholeCounts := record.wholeCounts.map fun w => { w with aAfter := fun _ _ => 3 / 2 }
    dAfter := fun _ => 3 / 2 }

/-- **A two-state trial whose step read a soft vector passes the check.** -/
theorem check_record : record.check (1 / 10) (1 / 100) 256 = true := by decide +kernel

/-- **A belief that is not the update on what was read is refused.** -/
theorem check_wrongBelief : wrongBelief.check (1 / 10) (1 / 100) 256 = false := by
  decide +kernel

/-- **A record built on the wrong column of the kernel is refused.** -/
theorem check_wrongColumn : wrongColumn.check (1 / 10) (1 / 100) 256 = false := by
  decide +kernel

/-- The belief recorded as the prior, as if nothing had been read. -/
def priorBelief : QTrialRecord 1 2 1 1 0 :=
  { record with step := fun _ => some { step with belief := fun _ => some (v2 (1 / 2) (1 / 2)) } }

/-- **At tolerance 1/100 the record still passes** -/
theorem check_record_fine : record.check (1 / 100) (1 / 100) 2048 = true := by decide +kernel

/-- **and the belief that ignores what was read is refused.** -/
theorem check_priorBelief : priorBelief.check (1 / 100) (1 / 100) 2048 = false := by
  decide +kernel

/-- So the two-state record, read over the reals, is a valid trial record:
its belief is the specification's soft update to within 3/10. -/
theorem record_valid : record.toReal.Valid (3 * ((1 / 10 : ℚ) : ℝ)) :=
  record.check_sound check_record

end QSoftTwoStates

/-! ## A trial of two steps -/

namespace QTwoSteps

open QTwoOutcomes

/-- The second and last step after `QTwoOutcomes.step`: the prior is the
first belief pushed through the action, `F` before is the first step's `F`,
outcome 0 is observed again, and no step is left, so `G` is 0. -/
def last : QStepRecord 1 1 2 1 1 where
  step := 1
  A := fun _ _ => 1 / 2
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ => pref
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some (-lnHalf)
  logEvidence := fun _ => some lnHalf
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some (-lnHalf - lnHalf), .computed⟩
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
  handedFirst := none

/-- **A trial of one action**: `QTwoOutcomes.step`, then `last`. Outcome 0 is
observed twice; counts are learned at rate 1 with no forgetting; the run goes
to its planned length. -/
def record : QTrialRecord 1 1 2 1 1 where
  stop := 1
  step := fun t => if t = 0 then some QTwoOutcomes.step else some last
  rcv := fun _ => some (.said 0)
  logs := fun _ => QTwoOutcomes.logs
  smoothed := fun _ => some fun _ => 1
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun t => if t = 0 then some 1 else some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun _ o => if o = 0 then 3 else 1
    cBefore := fun o => if o = 0 then 1 else 3
    cAfter := fun _ => 3 }
  dBefore := fun _ => 1
  dAfter := fun _ => 2
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := none

/-- The same with `F` before the second step not the `F` of the first. -/
def brokenChain : QTrialRecord 1 1 2 1 1 :=
  { record with
    step := fun t => if t = 0 then some QTwoOutcomes.step
      else some { last with FBefore := fun _ => some 0, F := fun _ => ⟨some (-lnHalf), .computed⟩ } }

#guard record.check (1 / 20) (1 / 50) 64
#guard !brokenChain.check (1 / 20) (1 / 50) 64

/-- **The check passes the two-step trial.** -/
theorem check_record : record.check (1 / 20) (1 / 50) 64 = true := by decide +kernel

/-- **and refuses the broken chain**: each of its steps passes the step
check, and the trial does not. -/
theorem check_brokenChain : brokenChain.check (1 / 20) (1 / 50) 64 = false := by
  decide +kernel

/-- So the two-step record, read over the reals, is a valid trial record at
3/20. -/
theorem record_valid : record.toReal.Valid (3 * ((1 / 20 : ℚ) : ℝ)) :=
  record.check_sound check_record

end QTwoSteps

/-! ## A trial whose second step received nothing -/

namespace QNothingSecond

open QTwoOutcomes

/-- The second step with nothing received: the belief is the prior, `F` is
`F` before, and there is no logarithm of evidence. -/
def last : QStepRecord 1 1 2 1 1 :=
  { QTwoSteps.last with
    logEvidence := fun _ => none
    F := fun _ => ⟨some (-lnHalf), .computed⟩ }

/-- `QTwoSteps.record` with nothing received at the second step: one
observation is learned, not two. -/
def record : QTrialRecord 1 1 2 1 1 :=
  { QTwoSteps.record with
    step := fun t => if t = 0 then some QTwoOutcomes.step else some last
    rcv := fun t => if t = 0 then some (.said 0) else some .nothing
    wholeCounts := QTwoSteps.record.wholeCounts.map fun w => { w with
      aAfter := fun _ o => if o = 0 then 2 else 1
      cAfter := fun o => if o = 0 then 2 else 3 } }

/-- The same with the counts of `QTwoSteps.record`: an observation counted at
the step that received nothing. -/
def counted : QTrialRecord 1 1 2 1 1 :=
  { record with
    wholeCounts := record.wholeCounts.map fun w => { w with
      aAfter := fun _ o => if o = 0 then 3 else 1
      cAfter := fun _ => 3 } }

#guard record.check (1 / 20) (1 / 50) 64
#guard !counted.check (1 / 20) (1 / 50) 64

/-- **The check passes the trial whose second step received nothing.** -/
theorem check_record : record.check (1 / 20) (1 / 50) 64 = true := by decide +kernel

/-- **and refuses the record that counts an observation there.** -/
theorem check_counted : counted.check (1 / 20) (1 / 50) 64 = false := by decide +kernel

end QNothingSecond

end DarkTower.AIF

#print axioms DarkTower.AIF.QTrialRecord.check_sound
#print axioms DarkTower.AIF.QTwoSteps.check_record
