import DarkTower.AIF.RunRecord

/-!
# The task-level contract used by the first War Machine build

This module specializes the generic kinds record without changing it.  The
unit preserved across the specialization is a trial record and its finite
candidate policies.  The extra conditions say what the four task outcomes
mean, what evidence permits a stop, where the candidate roster came from,
and how transition counts are learned.

Completion and the station where the line stopped are one joint outcome.
This avoids treating a deterministic projection as independent evidence.
Relevance is pending on a stopped run and is not pending on a completed run.
The ready-gain outcome remains independent data.

The stopping value is `1 - P(completed)` in the recorded smoothed estimate.
The generic record still does not recompute earlier smoothing.  A producer
crosses that trust boundary only by supplying `RecomputedSmoothing`, which
states that an independently recomputed vector is the stored vector.  The
runtime recomputation, rather than a self-consistent record, is trusted.

The first build learns `B`: transition counts after the trial are the
forgotten prior counts plus the learning rate times recomputed pairwise
smoothed mass.  The action is the enacted operational binding of a pattern
or cascade, not merely a retrieved pattern identifier.

The roster contract records a finite, bounded action set, a corpus/version
pin, and one retrieval and gating receipt per offered candidate.  Retrieval
quality and pattern mining are deliberately Clojure responsibilities.

## Declared

* The digest fields are abstract natural-number pins; Clojure supplies the
  content-addressed representation.
* This module does not prove that retrieval found the best patterns.
* It does not recompute smoothing inside Lean; it names that runtime trust
  boundary and makes every dependent certificate take it explicitly.
-/

namespace DarkTower.AIF

inductive TaskStation where
  | noJam | setup | selection | authoring | review | revision | close
  deriving DecidableEq, Fintype, Repr

inductive TaskCompletion where
  | stopped | completed
  deriving DecidableEq, Fintype, Repr

inductive TaskRelevance where
  | pending | irrelevant | relevant
  deriving DecidableEq, Fintype, Repr

inductive ReadyGain where
  | none | one | several
  deriving DecidableEq, Fintype, Repr

/-- Completion and station are stored as one outcome, so their dependence is
represented rather than multiplied as two likelihood kinds. -/
structure CompletionStation where
  completion : TaskCompletion
  station : TaskStation
  deriving DecidableEq, Repr

/-- The four task-level observations made at the close of one run. -/
structure TaskOutcome where
  completionStation : CompletionStation
  relevance : TaskRelevance
  readyGain : ReadyGain
  deriving DecidableEq, Repr

/-- The semantic rules for a task-level outcome. -/
def TaskOutcome.Valid (o : TaskOutcome) : Prop :=
  match o.completionStation.completion with
  | .stopped => o.completionStation.station ≠ .noJam ∧ o.relevance = .pending
  | .completed => o.completionStation.station = .noJam ∧ o.relevance ≠ .pending

instance (o : TaskOutcome) : Decidable o.Valid := by
  unfold TaskOutcome.Valid
  cases o.completionStation.completion <;> infer_instance

/-- A completed task with no jam and a delivered relevance judgement. -/
def TaskOutcome.completedExample : TaskOutcome :=
  ⟨⟨.completed, .noJam⟩, .relevant, .one⟩

/-- A stopped task identifies its station and leaves relevance pending. -/
def TaskOutcome.stoppedExample : TaskOutcome :=
  ⟨⟨.stopped, .selection⟩, .pending, .none⟩

example : TaskOutcome.completedExample.Valid := by decide
example : TaskOutcome.stoppedExample.Valid := by decide

/-- Falsifier: a stop without an incident station. -/
example : ¬ (TaskOutcome.mk ⟨.stopped, .noJam⟩ .pending .none).Valid := by decide

/-- Falsifier: completed work cannot leave relevance pending. -/
example : ¬ (TaskOutcome.mk ⟨.completed, .noJam⟩ .pending .one).Valid := by decide

/-- Falsifier: completed work cannot also report a jam. -/
example : ¬ (TaskOutcome.mk ⟨.completed, .authoring⟩ .relevant .one).Valid := by decide

inductive TaskState where
  | open | completed
  deriving DecidableEq, Fintype, Repr

/-- The task-life stopping statistic: posterior mass not yet completed. -/
def completionResidual (X : TaskState → ℝ) : ℝ := 1 - X .completed

def completionResidualFin (X : Fin 2 → ℝ) : ℝ := 1 - X 1

/-- A record's stop values are the intended task-life statistic, not merely
numbers on the correct side of the threshold. -/
structure TrialRecord.TaskStoppingEvidence {nP nO nU H : ℕ}
    (R : TrialRecord nP 2 nO nU H) : Prop where
  value_eq : ∀ t X, t ≤ R.stop → R.smoothed t = some X →
    R.testValue t = some (completionResidualFin X)

/-- The explicit trust boundary for pre-stop smoothing.  `expected` is
recomputed from the sealed model, inputs and policy posterior by the runtime;
the record must contain exactly that result. -/
structure TrialRecord.RecomputedSmoothing {nP nS nO nU H : ℕ}
    (R : TrialRecord nP nS nO nU H) (expected : Fin (H + 1) → Fin nS → ℝ) : Prop where
  eq_record : ∀ t, t ≤ R.stop → R.smoothed t = expected t

/-- A finite candidate roster fixed for one trial.  Every offered candidate
has a retrieval receipt and an admitting gate receipt. -/
structure CandidateRoster (n : ℕ) where
  bound : ℕ
  sourcePin : ℕ
  patternId : Fin n → ℕ
  bindingPin : Fin n → ℕ
  retrievalReceipt : Fin n → ℕ
  gateReceipt : Fin n → ℕ

def CandidateRoster.Valid {n : ℕ} (r : CandidateRoster n) : Prop :=
  n ≤ r.bound ∧ r.sourcePin ≠ 0 ∧
    (∀ i, r.patternId i ≠ 0) ∧ (∀ i, r.bindingPin i ≠ 0) ∧
    (∀ i, r.retrievalReceipt i ≠ 0) ∧ (∀ i, r.gateReceipt i ≠ 0)

instance {n : ℕ} (r : CandidateRoster n) : Decidable r.Valid := by
  unfold CandidateRoster.Valid
  infer_instance

/-- Selection is over exactly the fixed roster, by its finite index. -/
structure CandidateRoster.Selection {n : ℕ} (r : CandidateRoster n) where
  candidate : Fin n
  rosterValid : r.Valid

namespace CandidateRoster

def exampleRoster : CandidateRoster 2 where
  bound := 4
  sourcePin := 101
  patternId := fun i => i.val + 1
  bindingPin := fun i => i.val + 11
  retrievalReceipt := fun i => i.val + 21
  gateReceipt := fun i => i.val + 31

example : exampleRoster.Valid := by decide

/-- Falsifier: an unpinned corpus is not an action space certificate. -/
example : ¬ ({ exampleRoster with sourcePin := 0 }).Valid := by decide

/-- Falsifier: the bound must cover every offered candidate. -/
example : ¬ ({ exampleRoster with bound := 1 }).Valid := by decide

end CandidateRoster

/-- Transition learning is on in the first task build. -/
inductive TransitionScope where | fixed | learned
  deriving DecidableEq, Repr

def firstTaskTransitionScope : TransitionScope := .learned

theorem firstTaskTransitionScope_eq : firstTaskTransitionScope = .learned := rfl

/-- The record-side certificate for one learned transition table.  `pairMass`
is independently recomputed smoothing for consecutive states under the
enacted operational binding. -/
structure LearnedTransitions (nS nU : ℕ) where
  before : Fin nU → Fin nS → Fin nS → ℝ
  after : Fin nU → Fin nS → Fin nS → ℝ
  omega : ℝ
  eta : ℝ
  pairMass : Fin nU → Fin nS → Fin nS → ℝ

def LearnedTransitions.Valid {nS nU : ℕ} (b : LearnedTransitions nS nU) : Prop :=
  0 < b.omega ∧ b.omega ≤ 1 ∧ 0 ≤ b.eta ∧
    (∀ u s' s, 0 < b.before u s' s) ∧
    ∀ u s' s, b.after u s' s = b.omega * b.before u s' s + b.eta * b.pairMass u s' s

/-- The selected roster entry identifies the enacted binding whose action
indexes the learned transition table. -/
structure EnactedBinding {n nU : ℕ} (r : CandidateRoster n) where
  selected : r.Selection
  action : Fin nU
  enactmentReceipt : ℕ
  receipt_pos : enactmentReceipt ≠ 0

end DarkTower.AIF
