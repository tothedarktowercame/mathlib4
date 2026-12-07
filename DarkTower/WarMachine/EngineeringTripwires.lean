import Mathlib.Data.List.Defs
import Mathlib.Tactic

/-!
# Engineering tripwires

These are engineering invariants of the runner with no literature derivation.

The catalogue requirement in `p4ng/sec-catalog.tex`, “Interoceptive Tripwires
(R20),” says:

> The machine's own run is observed at its phase boundaries by invariant
> tripwires, with a measured coverage and a stated map of blind spots; a
> tripped wire stops the run and records why.

The same catalogue unit names the harness as:

> each wire is a near-infinite-precision prior over *machine trajectories*
> (turn conservation, ledger closure, review-commit provenance binding,
> append-only repair stores and their status lattice, wedge and livelock
> detectors, wall-clock overrides, loaded-code/file-code coherence, and an
> environment-alphabet wire on which any unknown job state trips rather than
> defaulting)

Parr et al. (2022), pp. 215–216, in
`futon2/holes/labs/wm-contract/refs/parr2022.txt:10988-11006`, says:

> A creature’s generative model is not just about the external world but also—
> and perhaps even more importantly—about the internal milieu.

and:

> Cybernetic theories [...] assume that a central objective of living
> organisms is maintaining homeostasis [...] ensuring that physiological
> parameters remain within viable ranges

and:

> This form of homeostatic regulation can be achieved in Active Inference by
> specifying the viable ranges of physiological parameters as priors over
> interoceptive observations.

This passage supports only the reading that a wire is a viable range on an
internal reading. None of T1–T13 is derived from it. The definitions below
state the predicates implemented by `futon2.aif.tripwire` for T1, T9, and T11.
-/

namespace DarkTower.WarMachine.EngineeringTripwires

inductive WireId where
  | T1 | T2 | T3 | T4 | T5 | T6 | T7 | T8 | T9 | T10 | T11 | T12 | T13
  deriving DecidableEq, Repr

inductive Transition where
  | start | «end»
  deriving DecidableEq, Repr

inductive Phase where
  | opportunity | reviewerDispatch | other
  deriving DecidableEq, Repr

structure Attempt where
  selectedStopLine : Option String
  freshCommit : Option String
  deriving DecidableEq, Repr

structure Finding where
  repairId : String
  kind : String
  target : Option String
  failedCommit : Option String
  openedAtMs : Option Nat
  deriving DecidableEq, Repr

structure FindingSignature where
  kind : String
  target : Option String
  failedCommit : Option String
  deriving DecidableEq, Repr

structure RunRecord where
  readable : Bool
  target : Option String
  exactAbsentRunOutput : Bool
  exactAbsentTerminalCommit : Bool
  groundedCommitReference : Option Bool
  deriving DecidableEq, Repr

/-- `present` records the result of Clojure's `commit-present?`, including its
string checks and `git cat-file -e`; Lean does not model Git. -/
structure ReferencedCommit where
  repo : String
  sha : String
  present : Bool
  deriving DecidableEq, Repr

structure GroundingEvent where
  eventId : String
  entityId : String
  deriving DecidableEq, Repr

structure GroundingWitness where
  implementationId : Option String
  deriving DecidableEq, Repr

inductive RepairStatus where
  | open | awaitingValidation | resolved | superseded | other (name : String)
  deriving DecidableEq, Repr

structure RepairRecord where
  path : String
  contentSha : String
  directoryRank : Nat
  repairId : Option String
  status : Option RepairStatus
  deriving DecidableEq, Repr

/-- Observed results of `find-ns`, `image-file-divergence`, and
`foreign-var-roots`; Lean does not inspect a running JVM or source files. -/
structure TrackedNamespace where
  name : String
  loaded : Bool
  hasLineDivergence : Bool
  hasForeignRoot : Bool
  deriving DecidableEq, Repr

structure Timestamp where
  value : String
  parsed : Bool
  deriving DecidableEq, Repr

structure JobSnapshot where
  jobId : String
  state : Option String
  timestamps : List Timestamp
  deriving DecidableEq, Repr

structure Observation where
  dispatchedTurns : Option Nat := none
  agencyDispatchCount : Option Nat := none
  transition : Option Transition := none
  durationMs : Option Nat := none
  phaseBudgetMs : Option Nat := none
  stalledJob : Bool := false
  jobs : List JobSnapshot := []
  phase : Phase := .other
  forced : Bool := false
  cohortHistory : List Attempt := []
  closedRepairIds : List String := []
  findings : List Finding := []
  nowMs : Nat := 0
  runHistory : List RunRecord := []
  t12WindowSize : Option Nat := none
  referencedJobIds : Option (List String) := none
  agencyJobIds : List String := []
  referencedCommits : Option (List ReferencedCommit) := none
  aMatrixEvents : Option (List GroundingEvent) := none
  groundingWitnesses : Option (List GroundingWitness) := none
  cohortMode : Bool := false
  groundedCommitSha : Option String := none
  reviewerPrompt : Option String := none
  /-- Observed result of Clojure's `exact-sha-in-text?`; Lean does not model
  Java regular expressions. -/
  promptContainsExactSha : Bool := false
  repairBefore : Option (List RepairRecord) := none
  repairAfter : Option (List RepairRecord) := none
  outcomeCohortComplete : Bool := false
  outcomeEnumerated : Bool := false
  noFindingRequired : Bool := false
  durableAttemptId : Option String := none
  effectiveFindingStatuses : List RepairStatus := []
  trackedNamespaces : List TrackedNamespace := []
  freshAuthor : Bool := false
  reviewerResolvedSha : Option String := none
  reviewerCommitTimeMs : Option Nat := none
  authorWindowStartMs : Option Nat := none
  sameAsFailedPredecessor : Bool := false
  deriving DecidableEq, Repr

inductive Witness where
  | turnConservation (dispatched agency : Nat)
  | stalledJob
  | phaseBudgetExceeded (duration budget : Nat)
  | unknownJobState (jobId : String) (state : Option String)
  | unparseableJobTime (jobId : String) (timestamps : List Timestamp)
  | consecutiveStopLineWedge
  | duplicateFindingLivelock
  | zeroGroundingTargetWedge
  | missingAgencyJobs (ids : List String)
  | missingCommits (commits : List ReferencedCommit)
  | beliefWitnessCountMismatch
  | beliefEventWithoutGrounding
  | groundingWitnessWithoutImplementation
  | reviewGroundingCommitMismatch (promptPresent : Bool)
  | repairRecordMutated
  | repairRecordDeleted
  | invalidRepairStatusEdge
  | unknownOutcome
  | missingDurableStopLine
  | loadedFileCodeMismatch
  | reviewerArtifactAbsent
  | reviewerArtifactPredatesAuthorWindow
  | reviewerArtifactIsFailedPredecessor
  deriving DecidableEq, Repr

/-! ## Shared evaluation and action rule -/

abbrev Evaluation := List Witness

structure ActionResult where
  recorded : Bool
  announced : Bool
  stopped : Bool
  deriving DecidableEq, Repr

abbrev ActionRule := Evaluation → ActionResult

/-- The catalogue's stop-and-record requirement, restricted to tripped wires. -/
def StopsAndRecords (rule : ActionRule) : Prop :=
  ∀ witnesses, witnesses ≠ [] →
    (rule witnesses).recorded = true ∧ (rule witnesses).stopped = true

def haltRule : ActionRule := fun _ =>
  { recorded := true, announced := true, stopped := true }

/-- The production default: record and announce; only an attached debugger stops. -/
def defaultRule (debuggerAttached : Bool) : ActionRule := fun _ =>
  { recorded := true, announced := true, stopped := debuggerAttached }

theorem haltRule_stopsAndRecords : StopsAndRecords haltRule := by
  intro witnesses tripped
  simp [haltRule]

theorem defaultRule_withoutDebugger_doesNotStopAndRecord :
    ¬ StopsAndRecords (defaultRule false) := by
  intro h
  have result := h [Witness.stalledJob] (by simp)
  simp [defaultRule] at result

/-! ## T1 — turn conservation -/

def evalT1 (o : Observation) : Evaluation :=
  match o.dispatchedTurns, o.agencyDispatchCount with
  | some dispatched, some agency =>
      if dispatched ≠ agency then [Witness.turnConservation dispatched agency] else []
  | _, _ => []

theorem evalT1_nonempty_iff (o : Observation) :
    evalT1 o ≠ [] ↔
      ∃ dispatched agency,
        o.dispatchedTurns = some dispatched ∧
        o.agencyDispatchCount = some agency ∧ dispatched ≠ agency := by
  cases h₁ : o.dispatchedTurns with
  | none => simp [evalT1, h₁]
  | some dispatched =>
      cases h₂ : o.agencyDispatchCount with
      | none => simp [evalT1, h₁, h₂]
      | some agency =>
          by_cases different : dispatched ≠ agency
          · simp [evalT1, h₁, h₂, different]
          · simp [evalT1, h₁, h₂, different]

theorem evalT1_absent_dispatched_clears (o : Observation)
    (absent : o.dispatchedTurns = none) : evalT1 o = [] := by
  simp [evalT1, absent]

theorem evalT1_absent_agency_clears (o : Observation)
    (absent : o.agencyDispatchCount = none) : evalT1 o = [] := by
  cases h : o.dispatchedTurns <;> simp [evalT1, h, absent]

example : evalT1 { dispatchedTurns := some 4, agencyDispatchCount := some 4 } = [] := by
  decide

example : evalT1 { dispatchedTurns := some 4, agencyDispatchCount := some 3 } =
    [Witness.turnConservation 4 3] := by
  decide

/-! ## T9 — phase wall-clock budget -/

def evalT9 (o : Observation) : Evaluation :=
  if o.stalledJob then [Witness.stalledJob]
  else
    match o.transition, o.durationMs, o.phaseBudgetMs with
    | some .end, some duration, some budget =>
        if 0 < budget ∧ 2 * budget < duration then
          [Witness.phaseBudgetExceeded duration budget]
        else []
    | _, _, _ => []

theorem evalT9_nonempty_iff (o : Observation) :
    evalT9 o ≠ [] ↔
      o.stalledJob = true ∨
      ∃ duration budget,
        o.stalledJob = false ∧ o.transition = some .end ∧
        o.durationMs = some duration ∧ o.phaseBudgetMs = some budget ∧
        0 < budget ∧ 2 * budget < duration := by
  cases stalled : o.stalledJob with
  | false =>
      cases transition : o.transition with
      | none => simp [evalT9, stalled, transition]
      | some t =>
          cases t with
          | start => simp [evalT9, stalled, transition]
          | «end» =>
              cases duration : o.durationMs with
              | none => simp [evalT9, stalled, transition, duration]
              | some d =>
                  cases budget : o.phaseBudgetMs with
                  | none => simp [evalT9, stalled, transition, duration, budget]
                  | some b =>
                      by_cases exceeded : 0 < b ∧ 2 * b < d
                      · simp [evalT9, stalled, transition, duration, budget, exceeded]
                      · simp [evalT9, stalled, transition, duration, budget, exceeded]
  | true => simp [evalT9, stalled]

theorem evalT9_absent_duration_clears (o : Observation)
    (notStalled : o.stalledJob = false) (absent : o.durationMs = none) :
    evalT9 o = [] := by
  cases transition : o.transition with
  | none => simp [evalT9, notStalled, transition, absent]
  | some t => cases t <;> simp [evalT9, notStalled, transition, absent]

theorem evalT9_absent_budget_clears (o : Observation)
    (notStalled : o.stalledJob = false) (absent : o.phaseBudgetMs = none) :
    evalT9 o = [] := by
  cases transition : o.transition with
  | none => simp [evalT9, notStalled, transition, absent]
  | some t => cases t <;> simp [evalT9, notStalled, transition, absent]

example : evalT9 { stalledJob := true } = [Witness.stalledJob] := by decide

example : evalT9
    { transition := some .end, durationMs := some 200, phaseBudgetMs := some 100 } = [] := by
  decide

example : evalT9
    { transition := some .end, durationMs := some 201, phaseBudgetMs := some 100 } =
      [Witness.phaseBudgetExceeded 201 100] := by
  decide

/-! ## T11 — Agency job-state alphabet and timestamps -/

def knownJobStates : List String :=
  ["queued", "pending", "running", "done", "failed", "cancelled", "timed-out"]

def validJobState (state : Option String) : Bool :=
  match state with
  | none => false
  | some value => knownJobStates.contains value

def validJobTimestamps (timestamps : List Timestamp) : Bool :=
  !timestamps.isEmpty && timestamps.all (·.parsed)

def jobWitnesses (job : JobSnapshot) : Evaluation :=
  (if validJobState job.state then []
   else [Witness.unknownJobState job.jobId job.state]) ++
  (if validJobTimestamps job.timestamps then []
   else [Witness.unparseableJobTime job.jobId job.timestamps])

def evalT11 (o : Observation) : Evaluation :=
  o.jobs.flatMap jobWitnesses

theorem jobWitnesses_nonempty_iff (job : JobSnapshot) :
    jobWitnesses job ≠ [] ↔
      validJobState job.state = false ∨ validJobTimestamps job.timestamps = false := by
  cases stateValid : validJobState job.state <;>
    cases timesValid : validJobTimestamps job.timestamps <;>
    simp [jobWitnesses, stateValid, timesValid]

theorem evalT11_nonempty_iff (o : Observation) :
    evalT11 o ≠ [] ↔
      ∃ job ∈ o.jobs,
        validJobState job.state = false ∨ validJobTimestamps job.timestamps = false := by
  simp only [evalT11, ne_eq, List.flatMap_eq_nil_iff]
  push Not
  simp only [jobWitnesses_nonempty_iff]

theorem evalT11_no_snapshots_clears (o : Observation) (absent : o.jobs = []) :
    evalT11 o = [] := by
  simp [evalT11, absent]

theorem evalT11_missing_state_witnesses (o : Observation) (job : JobSnapshot)
    (member : job ∈ o.jobs) (missing : job.state = none) : evalT11 o ≠ [] := by
  rw [evalT11_nonempty_iff]
  exact ⟨job, member, Or.inl (by simp [validJobState, missing])⟩

theorem evalT11_no_timestamps_witnesses (o : Observation) (job : JobSnapshot)
    (member : job ∈ o.jobs) (absent : job.timestamps = []) : evalT11 o ≠ [] := by
  rw [evalT11_nonempty_iff]
  exact ⟨job, member, Or.inr (by simp [validJobTimestamps, absent])⟩

example : evalT11
    { jobs := [{ jobId := "j1", state := some "done",
                 timestamps := [{ value := "2026-12-07T00:00:00Z", parsed := true }] }] } = [] := by
  decide

example : evalT11
    { jobs := [{ jobId := "j1", state := none, timestamps := [] }] } =
      [Witness.unknownJobState "j1" none, Witness.unparseableJobTime "j1" []] := by
  decide

/-! ## Shared history-window phase gate -/

def historyGate (o : Observation) : Prop :=
  o.forced = true ∨ (o.phase = .opportunity ∧ o.transition = some .start)

def historyGateB (o : Observation) : Bool :=
  o.forced || (o.phase == .opportunity && o.transition == some .start)

theorem historyGate_iff (o : Observation) :
    historyGate o ↔
      o.forced = true ∨ (o.phase = .opportunity ∧ o.transition = some .start) := by
  rfl

theorem historyGateB_eq_true_iff (o : Observation) :
    historyGateB o = true ↔ historyGate o := by
  simp [historyGateB, historyGate, Bool.or_eq_true, Bool.and_eq_true]

def takeLast (n : Nat) (xs : List α) : List α :=
  xs.drop (xs.length - n)

/-! ## T7 — consecutive stop-line wedge -/

def T7Condition (o : Observation) : Bool :=
  let recent := takeLast 3 o.cohortHistory
  match recent with
  | [a, b, c] =>
      historyGateB o && a.selectedStopLine.isSome &&
      (b.selectedStopLine == a.selectedStopLine) &&
      (c.selectedStopLine == a.selectedStopLine) &&
      !((o.closedRepairIds.map some).contains a.selectedStopLine) &&
      a.freshCommit.isNone && b.freshCommit.isNone && c.freshCommit.isNone
  | _ => false

def evalT7 (o : Observation) : Evaluation :=
  if T7Condition o then [Witness.consecutiveStopLineWedge] else []

theorem evalT7_nonempty_iff (o : Observation) :
    evalT7 o ≠ [] ↔ T7Condition o = true := by
  simp [evalT7]

theorem T7Condition_iff (o : Observation) :
    T7Condition o = true ↔
      ∃ a b c repairId,
        takeLast 3 o.cohortHistory = [a, b, c] ∧
        historyGate o ∧ a.selectedStopLine = some repairId ∧
        b.selectedStopLine = some repairId ∧ c.selectedStopLine = some repairId ∧
        repairId ∉ o.closedRepairIds ∧
        a.freshCommit = none ∧ b.freshCommit = none ∧ c.freshCommit = none := by
  rw [T7Condition]
  generalize recentEq : takeLast 3 o.cohortHistory = recent
  rcases recent with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · simp
  · simp
  · cases rest with
    | cons d rest => simp
    | nil =>
        cases selected : a.selectedStopLine with
        | none => simp [selected]
        | some repairId =>
            simp [selected, historyGateB_eq_true_iff, and_assoc]

theorem evalT7_inactive_clears (o : Observation) (inactive : ¬ historyGate o) :
    evalT7 o = [] := by
  by_contra tripped
  have condition := (evalT7_nonempty_iff o).mp tripped
  rw [T7Condition] at condition
  generalize recentEq : takeLast 3 o.cohortHistory = recent at condition
  cases recent with
  | nil => simp at condition
  | cons a rest =>
      cases rest with
      | nil => simp at condition
      | cons b rest =>
          cases rest with
          | nil => simp at condition
          | cons c rest =>
              cases rest with
              | nil =>
                  have active : historyGateB o = true := by aesop
                  exact inactive ((historyGateB_eq_true_iff o).mp active)
              | cons d rest => simp at condition

theorem evalT7_short_history_clears (o : Observation)
    (short : o.cohortHistory.length < 3) : evalT7 o = [] := by
  by_contra tripped
  have condition := (evalT7_nonempty_iff o).mp tripped
  rw [T7Condition] at condition
  have recentShort : (takeLast 3 o.cohortHistory).length < 3 := by
    simp [takeLast]
    omega
  generalize recentEq : takeLast 3 o.cohortHistory = recent at condition recentShort
  rcases recent with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at condition
  · simp at condition
  · simp at condition
  · cases rest
    · simp at recentShort
    · simp at condition

theorem evalT7_missing_selected_clears (o : Observation)
    (missing : ∀ attempt ∈ takeLast 3 o.cohortHistory,
      attempt.selectedStopLine = none) : evalT7 o = [] := by
  by_contra tripped
  have condition := (evalT7_nonempty_iff o).mp tripped
  rw [T7Condition] at condition
  generalize recentEq : takeLast 3 o.cohortHistory = recent at condition
  cases recent with
  | nil => simp at condition
  | cons a rest =>
      have aMissing : a.selectedStopLine = none := missing a (by simp [recentEq])
      cases rest with
      | nil => simp at condition
      | cons b rest =>
          cases rest with
          | nil => simp at condition
          | cons c rest =>
              cases rest <;> simp [aMissing] at condition

example : evalT7
    { forced := true,
      cohortHistory :=
        [{ selectedStopLine := some "r", freshCommit := none },
         { selectedStopLine := some "r", freshCommit := none },
         { selectedStopLine := some "r", freshCommit := none }] } =
    [Witness.consecutiveStopLineWedge] := by decide

example : evalT7
    { forced := true,
      cohortHistory :=
        [{ selectedStopLine := some "r", freshCommit := none },
         { selectedStopLine := some "r", freshCommit := none }] } = [] := by decide

example : evalT7
    { forced := true,
      cohortHistory :=
        [{ selectedStopLine := some "r", freshCommit := none },
         { selectedStopLine := some "r", freshCommit := some "abc" },
         { selectedStopLine := some "r", freshCommit := none }] } = [] := by decide

/-! ## T8 — duplicate-finding livelock -/

def livelockWindowMs : Nat := 24 * 60 * 60 * 1000

def Finding.signature (finding : Finding) : FindingSignature :=
  { kind := finding.kind, target := finding.target, failedCommit := finding.failedCommit }

def findingEligible (closedIds : List String) (finding : Finding) : Bool :=
  !closedIds.contains finding.repairId &&
    (finding.target.isSome || finding.failedCommit.isSome)

def groupFor (o : Observation) (signature : FindingSignature) : List Finding :=
  o.findings.filter fun finding =>
    findingEligible o.closedRepairIds finding && finding.signature == signature

def newestOpenedMs : List Finding → Option Nat
  | [] => none
  | finding :: rest =>
      match finding.openedAtMs, newestOpenedMs rest with
      | none, newest => newest
      | some opened, none => some opened
      | some opened, some newest => some (max opened newest)

def groupIsLive (nowMs : Nat) (group : List Finding) : Bool :=
  match newestOpenedMs group with
  | none => true
  | some newest => decide (nowMs - newest ≤ livelockWindowMs)

def T8Condition (o : Observation) : Bool :=
  historyGateB o && o.findings.any fun anchor =>
    findingEligible o.closedRepairIds anchor &&
      decide (2 < (groupFor o anchor.signature).length) &&
      groupIsLive o.nowMs (groupFor o anchor.signature)

def evalT8 (o : Observation) : Evaluation :=
  if T8Condition o then [Witness.duplicateFindingLivelock] else []

theorem evalT8_nonempty_iff (o : Observation) :
    evalT8 o ≠ [] ↔
      historyGate o ∧
        ∃ anchor ∈ o.findings,
          findingEligible o.closedRepairIds anchor = true ∧
          2 < (groupFor o anchor.signature).length ∧
          groupIsLive o.nowMs (groupFor o anchor.signature) = true := by
  simp [evalT8, T8Condition, historyGateB, historyGate, Bool.or_eq_true,
    Bool.and_eq_true, List.any_eq_true]

theorem groupFor_characterisation (o : Observation) (signature : FindingSignature)
    (finding : Finding) :
    finding ∈ groupFor o signature ↔
      finding ∈ o.findings ∧ finding.repairId ∉ o.closedRepairIds ∧
      (finding.target.isSome ∨ finding.failedCommit.isSome) ∧
      finding.signature = signature := by
  simp [groupFor, findingEligible, Bool.or_eq_true, and_assoc]

theorem evalT8_inactive_clears (o : Observation) (inactive : ¬ historyGate o) :
    evalT8 o = [] := by
  by_contra tripped
  exact inactive ((evalT8_nonempty_iff o).mp tripped).1

theorem evalT8_no_findings_clears (o : Observation) (absent : o.findings = []) :
    evalT8 o = [] := by
  by_contra tripped
  obtain ⟨_, anchor, member, _⟩ := (evalT8_nonempty_iff o).mp tripped
  simp [absent] at member

theorem evalT8_missing_discriminator_clears (o : Observation)
    (missing : ∀ finding ∈ o.findings,
      finding.target = none ∧ finding.failedCommit = none) : evalT8 o = [] := by
  by_contra tripped
  obtain ⟨_, anchor, member, eligible, _⟩ := (evalT8_nonempty_iff o).mp tripped
  obtain ⟨target, failed⟩ := missing anchor member
  simp [findingEligible, target, failed] at eligible

def finding (id : String) (openedAtMs : Option Nat) : Finding :=
  { repairId := id, kind := "same", target := some "target",
    failedCommit := none, openedAtMs := openedAtMs }

example : evalT8
    { forced := true, nowMs := livelockWindowMs,
      findings := [finding "a" (some 0), finding "b" (some 0)] } = [] := by decide

example : evalT8
    { forced := true, nowMs := livelockWindowMs,
      findings := [finding "a" (some 0), finding "b" (some 0), finding "c" (some 0)] } =
    [Witness.duplicateFindingLivelock] := by decide

example : evalT8
    { forced := true, nowMs := livelockWindowMs + 1,
      findings := [finding "a" (some 0), finding "b" (some 0), finding "c" (some 0)] } = [] := by
  decide

example : evalT8
    { forced := true, findings := [finding "a" none, finding "b" none, finding "c" none] } =
    [Witness.duplicateFindingLivelock] := by decide

/-! ## T12 — zero-grounding target wedge -/

def zeroGrounding (record : RunRecord) : Bool :=
  record.readable && record.target.isSome && record.exactAbsentRunOutput &&
    record.exactAbsentTerminalCommit && record.groundedCommitReference == some false

def samePresentTargets : List RunRecord → Bool
  | [] => false
  | first :: rest => first.target.isSome && rest.all (fun record => record.target == first.target)

def T12Condition (o : Observation) : Bool :=
  let window := o.t12WindowSize.getD 4
  let recent := takeLast window o.runHistory
  historyGateB o && decide (0 < window) && decide (recent.length = window) &&
    recent.all zeroGrounding && samePresentTargets recent

def evalT12 (o : Observation) : Evaluation :=
  if T12Condition o then [Witness.zeroGroundingTargetWedge] else []

theorem evalT12_nonempty_iff (o : Observation) :
    evalT12 o ≠ [] ↔
      let window := o.t12WindowSize.getD 4
      let recent := takeLast window o.runHistory
      historyGate o ∧ 0 < window ∧ recent.length = window ∧
        (∀ record ∈ recent, zeroGrounding record = true) ∧
        samePresentTargets recent = true := by
  simp [evalT12, T12Condition, historyGateB, historyGate, Bool.or_eq_true,
    Bool.and_eq_true]

theorem evalT12_inactive_clears (o : Observation) (inactive : ¬ historyGate o) :
    evalT12 o = [] := by
  by_contra tripped
  exact inactive ((evalT12_nonempty_iff o).mp tripped).1

theorem evalT12_zero_window_clears (o : Observation) (zero : o.t12WindowSize = some 0) :
    evalT12 o = [] := by
  by_contra tripped
  have positive := ((evalT12_nonempty_iff o).mp tripped).2.1
  simp [zero] at positive

theorem evalT12_short_history_clears (o : Observation)
    (short : o.runHistory.length < o.t12WindowSize.getD 4) : evalT12 o = [] := by
  by_contra tripped
  have count := ((evalT12_nonempty_iff o).mp tripped).2.2.1
  have recentLength : (takeLast (o.t12WindowSize.getD 4) o.runHistory).length =
      o.runHistory.length := by simp [takeLast, Nat.sub_eq_zero_of_le (Nat.le_of_lt short)]
  omega

theorem evalT12_missing_target_clears (o : Observation)
    (missing : ∃ record ∈ takeLast (o.t12WindowSize.getD 4) o.runHistory,
      record.target = none) : evalT12 o = [] := by
  by_contra tripped
  obtain ⟨record, member, targetNone⟩ := missing
  have allZero := ((evalT12_nonempty_iff o).mp tripped).2.2.2.1
  have := allZero record member
  simp [zeroGrounding, targetNone] at this

theorem evalT12_missing_grounded_reference_clears (o : Observation)
    (missing : ∃ record ∈ takeLast (o.t12WindowSize.getD 4) o.runHistory,
      record.groundedCommitReference = none) : evalT12 o = [] := by
  by_contra tripped
  obtain ⟨record, member, referenceNone⟩ := missing
  have allZero := ((evalT12_nonempty_iff o).mp tripped).2.2.2.1
  have := allZero record member
  simp [zeroGrounding, referenceNone] at this

def zeroRun (target : String) : RunRecord :=
  { readable := true, target := some target, exactAbsentRunOutput := true,
    exactAbsentTerminalCommit := true, groundedCommitReference := some false }

example : evalT12
    { forced := true, runHistory := [zeroRun "x", zeroRun "x", zeroRun "x"] } = [] := by decide

example : evalT12
    { forced := true,
      runHistory := [zeroRun "x", zeroRun "x", zeroRun "x", zeroRun "x"] } =
    [Witness.zeroGroundingTargetWedge] := by decide

example : evalT12
    { forced := true,
      runHistory := [zeroRun "x", zeroRun "x", zeroRun "y", zeroRun "x"] } = [] := by decide

/-! ## T2 — ledger closure -/

def missingJobIds (o : Observation) : List String :=
  match o.referencedJobIds with
  | none => []
  | some ids => ids.filter fun id => !o.agencyJobIds.contains id

def absentCommits (o : Observation) : List ReferencedCommit :=
  match o.referencedCommits with
  | none => []
  | some commits => commits.filter fun commit => !commit.present

def evalT2 (o : Observation) : Evaluation :=
  (if missingJobIds o |>.isEmpty then [] else [Witness.missingAgencyJobs (missingJobIds o)]) ++
  (if absentCommits o |>.isEmpty then [] else [Witness.missingCommits (absentCommits o)])

theorem evalT2_nonempty_iff (o : Observation) :
    evalT2 o ≠ [] ↔
      (∃ referenced, o.referencedJobIds = some referenced ∧
        ∃ id ∈ referenced, id ∉ o.agencyJobIds) ∨
      (∃ referenced, o.referencedCommits = some referenced ∧
        ∃ commit ∈ referenced, commit.present = false) := by
  classical
  cases jobs : o.referencedJobIds with
  | none => cases commits : o.referencedCommits <;>
      simp [evalT2, missingJobIds, absentCommits, jobs, commits, List.isEmpty_iff]
  | some refs =>
      cases commits : o.referencedCommits with
      | none => simp [evalT2, missingJobIds, absentCommits, jobs, commits, List.isEmpty_iff]
      | some cs =>
          simp [evalT2, missingJobIds, absentCommits, jobs, commits, List.isEmpty_iff]
          constructor
          · intro h
            by_cases missing : ∃ x ∈ refs, x ∉ o.agencyJobIds
            · exact Or.inl missing
            · right
              apply h
              intro x member
              by_contra absent
              exact missing ⟨x, member, absent⟩
          · rintro (missing | absent) allPresent
            · obtain ⟨x, member, notPresent⟩ := missing
              exact (notPresent (allPresent x member)).elim
            · exact absent

theorem evalT2_absent_job_references_clear_jobs (o : Observation)
    (absent : o.referencedJobIds = none) : missingJobIds o = [] := by
  simp [missingJobIds, absent]

theorem evalT2_absent_commit_references_clear_commits (o : Observation)
    (absent : o.referencedCommits = none) : absentCommits o = [] := by
  simp [absentCommits, absent]

example : evalT2
    { referencedJobIds := some ["j1"], agencyJobIds := ["j1"],
      referencedCommits := some [{ repo := "r", sha := "s", present := true }] } = [] := by decide

example : evalT2 { referencedJobIds := some ["missing"] } =
    [Witness.missingAgencyJobs ["missing"]] := by decide

example : evalT2
    { referencedCommits := some [{ repo := "r", sha := "bad", present := false }] } =
    [Witness.missingCommits [{ repo := "r", sha := "bad", present := false }]] := by decide

/-! ## T4 — A-matrix grounding provenance -/

def implementationIds (witnesses : List GroundingWitness) : List String :=
  witnesses.filterMap (·.implementationId)

def ungroundedEvents (events : List GroundingEvent)
    (witnesses : List GroundingWitness) : List GroundingEvent :=
  events.filter fun event => !(implementationIds witnesses).contains event.entityId

def unnamedWitnesses (witnesses : List GroundingWitness) : List GroundingWitness :=
  witnesses.filter fun witness => witness.implementationId.isNone

def evalT4 (o : Observation) : Evaluation :=
  match o.aMatrixEvents with
  | none => []
  | some events =>
      let witnesses := o.groundingWitnesses.getD []
      (if events.length = witnesses.length then [] else [Witness.beliefWitnessCountMismatch]) ++
      (if (ungroundedEvents events witnesses).isEmpty then []
       else [Witness.beliefEventWithoutGrounding]) ++
      (if (unnamedWitnesses witnesses).isEmpty then []
       else [Witness.groundingWitnessWithoutImplementation])

theorem evalT4_nonempty_iff (o : Observation) :
    evalT4 o ≠ [] ↔
      ∃ events, o.aMatrixEvents = some events ∧
        let witnesses := o.groundingWitnesses.getD []
        events.length ≠ witnesses.length ∨
        (∃ event ∈ events, event.entityId ∉ implementationIds witnesses) ∨
        ∃ witness ∈ witnesses, witness.implementationId = none := by
  classical
  cases events : o.aMatrixEvents with
  | none => simp [evalT4, events]
  | some es =>
      simp [evalT4, events, ungroundedEvents, unnamedWitnesses, List.isEmpty_iff]
      constructor
      · intro h
        by_cases counts : es.length = (o.groundingWitnesses.getD []).length
        · by_cases grounded : ∀ event ∈ es,
              event.entityId ∈ implementationIds (o.groundingWitnesses.getD [])
          · exact Or.inr (Or.inr (h counts grounded))
          · push Not at grounded
            exact Or.inr (Or.inl grounded)
        · exact Or.inl counts
      · rintro (counts | ungrounded | unnamed) countsEq allGrounded
        · exact (counts countsEq).elim
        · obtain ⟨event, member, absent⟩ := ungrounded
          exact (absent (allGrounded event member)).elim
        · exact unnamed

theorem evalT4_absent_events_clears (o : Observation)
    (absent : o.aMatrixEvents = none) : evalT4 o = [] := by
  simp [evalT4, absent]

theorem evalT4_present_empty_events_clear (o : Observation)
    (events : o.aMatrixEvents = some []) (witnesses : o.groundingWitnesses.getD [] = []) :
    evalT4 o = [] := by
  simp [evalT4, events, witnesses, ungroundedEvents, unnamedWitnesses]

theorem evalT4_absent_witnesses_with_event_witnesses (event : GroundingEvent) :
    evalT4 { aMatrixEvents := some [event], groundingWitnesses := none } =
      [Witness.beliefWitnessCountMismatch, Witness.beliefEventWithoutGrounding] := by
  simp [evalT4, ungroundedEvents, implementationIds, unnamedWitnesses]

example : evalT4 { aMatrixEvents := some [], groundingWitnesses := none } = [] := by decide

example : evalT4
    { aMatrixEvents := some [{ eventId := "e", entityId := "x" }] } =
    [Witness.beliefWitnessCountMismatch, Witness.beliefEventWithoutGrounding] := by decide

example : evalT4
    { aMatrixEvents := some [{ eventId := "e", entityId := "x" }],
      groundingWitnesses := some [{ implementationId := some "y" }] } =
    [Witness.beliefEventWithoutGrounding] := by decide

example : evalT4
    { aMatrixEvents := some [], groundingWitnesses := some [{ implementationId := none }] } =
    [Witness.beliefWitnessCountMismatch, Witness.groundingWitnessWithoutImplementation] := by decide

/-! ## T5 — review commit binding -/

def evalT5 (o : Observation) : Evaluation :=
  if (o.cohortMode || o.forced) && o.groundedCommitSha.isSome &&
      (o.reviewerPrompt.isNone || !o.promptContainsExactSha) then
    [Witness.reviewGroundingCommitMismatch o.reviewerPrompt.isSome]
  else []

theorem evalT5_nonempty_iff (o : Observation) :
    evalT5 o ≠ [] ↔
      (o.cohortMode = true ∨ o.forced = true) ∧
      (∃ sha, o.groundedCommitSha = some sha) ∧
      (o.reviewerPrompt = none ∨ o.promptContainsExactSha = false) := by
  cases cohort : o.cohortMode <;> cases forced : o.forced <;>
    cases commit : o.groundedCommitSha <;> cases prompt : o.reviewerPrompt <;>
    cases exact : o.promptContainsExactSha <;>
    simp [evalT5, cohort, forced, commit, prompt, exact]

theorem evalT5_absent_grounded_commit_clears (o : Observation)
    (absent : o.groundedCommitSha = none) : evalT5 o = [] := by
  simp [evalT5, absent]

theorem evalT5_absent_prompt_witnesses (o : Observation) (sha : String)
    (active : o.cohortMode = true ∨ o.forced = true)
    (commit : o.groundedCommitSha = some sha) (absent : o.reviewerPrompt = none) :
    evalT5 o = [Witness.reviewGroundingCommitMismatch false] := by
  simp [evalT5, active, commit, absent, Bool.or_eq_true]

example : evalT5 { cohortMode := true } = [] := by decide

example : evalT5 { cohortMode := true, groundedCommitSha := some "abc" } =
    [Witness.reviewGroundingCommitMismatch false] := by decide

example : evalT5
    { cohortMode := true, groundedCommitSha := some "abc", reviewerPrompt := some "wrong",
      promptContainsExactSha := false } = [Witness.reviewGroundingCommitMismatch true] := by decide

example : evalT5
    { cohortMode := true, groundedCommitSha := some "abc", reviewerPrompt := some "abc",
      promptContainsExactSha := true } = [] := by decide

/-! ## T6 — repair-store immutability and status lattice -/

def recordAt (path : String) (records : List RepairRecord) : Option RepairRecord :=
  records.find? (·.path == path)

def changedRecords (before after : List RepairRecord) : List RepairRecord :=
  before.filter fun old =>
    match recordAt old.path after with
    | none => false
    | some new => old.contentSha != new.contentSha

def deletedRecords (before after : List RepairRecord) : List RepairRecord :=
  before.filter fun old => (recordAt old.path after).isNone

def allowedStatusChange (before after : Option RepairStatus) : Bool :=
  before == after ||
    (before == none && after == some .open) ||
    (before == some .open && after == some .awaitingValidation) ||
    (before == some .awaitingValidation && after == some .resolved) ||
    (before == some .open && after == some .superseded)

def statusOrder (records : List RepairRecord) : List RepairRecord :=
  [0, 1, 2, 3, 4].flatMap fun rank => records.filter (·.directoryRank == rank)

/-- The `effective-statuses` fold. Equal-rank records retain the input list's
order, which is whatever order the Clojure snapshot map yields. -/
def effectiveStatus (repairId : String) (records : List RepairRecord) : Option RepairStatus :=
  (statusOrder records).foldl (fun current record =>
    if record.repairId == some repairId && record.status.isSome then record.status else current) none

def statusIds (records : List RepairRecord) : List String :=
  (records.filterMap (·.repairId)).eraseDups

def invalidStatusRecords (before after : List RepairRecord) : List String :=
  (statusIds after).filter fun id =>
    let oldStatus := effectiveStatus id before
    let newStatus := effectiveStatus id after
    oldStatus != newStatus && !allowedStatusChange oldStatus newStatus

theorem changedRecords_nonempty_iff (before after : List RepairRecord) :
    changedRecords before after ≠ [] ↔
      ∃ old ∈ before, ∃ new,
        recordAt old.path after = some new ∧ old.contentSha ≠ new.contentSha := by
  classical
  simp only [changedRecords, ne_eq, List.filter_eq_nil_iff]
  push Not
  constructor
  · rintro ⟨old, member, changed⟩
    cases found : recordAt old.path after with
    | none => simp [found] at changed
    | some new =>
        simp [found] at changed
        exact ⟨old, member, new, found, changed⟩
  · rintro ⟨old, member, new, found, changed⟩
    exact ⟨old, member, by simp [found, changed]⟩

theorem deletedRecords_nonempty_iff (before after : List RepairRecord) :
    deletedRecords before after ≠ [] ↔
      ∃ old ∈ before, recordAt old.path after = none := by
  simp [deletedRecords, recordAt, List.filter_eq_nil_iff]

theorem invalidStatusRecords_nonempty_iff (before after : List RepairRecord) :
    invalidStatusRecords before after ≠ [] ↔
      ∃ id ∈ statusIds after,
        effectiveStatus id before ≠ effectiveStatus id after ∧
        allowedStatusChange (effectiveStatus id before) (effectiveStatus id after) = false := by
  simp [invalidStatusRecords, List.filter_eq_nil_iff]

def evalT6 (o : Observation) : Evaluation :=
  match o.repairBefore, o.repairAfter with
  | some before, some after =>
      (if (changedRecords before after).isEmpty then [] else [Witness.repairRecordMutated]) ++
      (if (deletedRecords before after).isEmpty then [] else [Witness.repairRecordDeleted]) ++
      (if (invalidStatusRecords before after).isEmpty then [] else [Witness.invalidRepairStatusEdge])
  | _, _ => []

theorem evalT6_nonempty_iff (o : Observation) :
    evalT6 o ≠ [] ↔
      ∃ before after, o.repairBefore = some before ∧ o.repairAfter = some after ∧
        (changedRecords before after ≠ [] ∨ deletedRecords before after ≠ [] ∨
         invalidStatusRecords before after ≠ []) := by
  cases before : o.repairBefore <;> cases after : o.repairAfter
  · simp [evalT6, before, after]
  · simp [evalT6, before, after]
  · simp [evalT6, before, after]
  · simp [evalT6, before, after]
    tauto

theorem evalT6_absent_before_clears (o : Observation)
    (absent : o.repairBefore = none) : evalT6 o = [] := by
  simp [evalT6, absent]

theorem evalT6_absent_after_clears (o : Observation)
    (absent : o.repairAfter = none) : evalT6 o = [] := by
  cases o.repairBefore <;> simp [evalT6, absent]

def repair (path sha : String) (rank : Nat) (id : Option String)
    (status : Option RepairStatus) : RepairRecord :=
  { path := path, contentSha := sha, directoryRank := rank, repairId := id, status := status }

example : evalT6
    { repairBefore := some [repair "p" "a" 0 (some "r") (some .open)],
      repairAfter := some [repair "p" "b" 0 (some "r") (some .open)] } =
    [Witness.repairRecordMutated] := by decide

example : evalT6
    { repairBefore := some [repair "p" "a" 0 (some "r") (some .open)], repairAfter := some [] } =
    [Witness.repairRecordDeleted] := by decide

example : evalT6
    { repairBefore := some [repair "p" "a" 0 (some "r") (some .resolved)],
      repairAfter := some [repair "p" "a" 0 (some "r") (some .open)] } =
    [Witness.invalidRepairStatusEdge] := by decide

example : evalT6
    { repairBefore := some [repair "f" "a" 0 (some "r") (some .open)],
      repairAfter := some [repair "f" "a" 0 (some "r") (some .open),
        repair "i" "b" 2 (some "r") (some .awaitingValidation)] } = [] := by decide

example : evalT6
    { repairBefore := some [repair "p" "a" 1 (some "r") (some .awaitingValidation)],
      repairAfter := some [repair "p" "a" 1 (some "r") (some .resolved)] } = [] := by decide

example : evalT6
    { repairBefore := some [repair "p" "a" 0 (some "r") (some .open)],
      repairAfter := some [repair "p" "a" 0 (some "r") (some .superseded)] } = [] := by decide

example : evalT6
    { repairBefore := some [], repairAfter := some [repair "new" "a" 0 (some "r") (some .open)] } = [] := by decide

example : evalT6
    { repairBefore := some [],
      repairAfter := some [repair "new" "a" 1 (some "r") (some .awaitingValidation)] } =
    [Witness.invalidRepairStatusEdge] := by decide

example : evalT6
    { repairBefore := some [repair "p" "a" 0 (some "r") (some .open)],
      repairAfter := some [repair "p" "a" 0 (some "r") (some (.other "unknown"))] } =
    [Witness.invalidRepairStatusEdge] := by decide

/-! ## T3 — exit and stop-line completeness -/

def t3Gate (o : Observation) : Bool :=
  o.phase == .opportunity && o.transition == some .end && (o.cohortMode || o.forced)

theorem t3Gate_iff (o : Observation) : t3Gate o = true ↔
    o.phase = .opportunity ∧ o.transition = some .end ∧
      (o.cohortMode = true ∨ o.forced = true) := by
  simp [t3Gate, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

def hasDurableStatus (o : Observation) : Bool :=
  o.effectiveFindingStatuses.contains .open ||
    o.effectiveFindingStatuses.contains .superseded

def evalT3 (o : Observation) : Evaluation :=
  if t3Gate o then
    (if o.outcomeCohortComplete || o.outcomeEnumerated then [] else [Witness.unknownOutcome]) ++
    (if !o.outcomeCohortComplete && !o.noFindingRequired && !hasDurableStatus o then
       [Witness.missingDurableStopLine] else [])
  else []

theorem evalT3_nonempty_iff (o : Observation) :
    evalT3 o ≠ [] ↔ t3Gate o = true ∧
      ((!o.outcomeCohortComplete && !o.outcomeEnumerated) ||
       (!o.outcomeCohortComplete && !o.noFindingRequired && !hasDurableStatus o)) = true := by
  cases gate : t3Gate o <;> cases complete : o.outcomeCohortComplete <;>
    cases enumerated : o.outcomeEnumerated <;> cases required : o.noFindingRequired <;>
    cases status : hasDurableStatus o <;> simp [evalT3, gate, complete, enumerated, required, status]

theorem evalT3_inactive_clears (o : Observation) (inactive : t3Gate o = false) :
    evalT3 o = [] := by simp [evalT3, inactive]

def t3Observation (enumerated noFinding : Bool) : Observation :=
  { phase := .opportunity, transition := some Transition.«end», cohortMode := true,
    outcomeEnumerated := enumerated, noFindingRequired := noFinding }

example : evalT3 (t3Observation true true) = [] := by decide

example : evalT3 (t3Observation false true) = [Witness.unknownOutcome] := by decide

example : evalT3 (t3Observation true false) = [Witness.missingDurableStopLine] := by decide

example : evalT3 (t3Observation false false) =
    [Witness.unknownOutcome, Witness.missingDurableStopLine] := by decide

/-! ## T10 — loaded/file code coherence -/

def staleNamespace (tracked : TrackedNamespace) : Bool :=
  tracked.loaded && (tracked.hasLineDivergence || tracked.hasForeignRoot)

theorem staleNamespace_iff (tracked : TrackedNamespace) : staleNamespace tracked = true ↔
    tracked.loaded = true ∧
      (tracked.hasLineDivergence = true ∨ tracked.hasForeignRoot = true) := by
  simp [staleNamespace, Bool.and_eq_true, Bool.or_eq_true]

def evalT10 (o : Observation) : Evaluation :=
  if historyGateB o && o.trackedNamespaces.any staleNamespace then
    [Witness.loadedFileCodeMismatch]
  else []

theorem evalT10_nonempty_iff (o : Observation) :
    evalT10 o ≠ [] ↔ historyGateB o = true ∧
      ∃ tracked ∈ o.trackedNamespaces,
        staleNamespace tracked = true := by
  simp [evalT10, List.any_eq_true]

theorem evalT10_inactive_clears (o : Observation) (inactive : historyGateB o = false) :
    evalT10 o = [] := by simp [evalT10, inactive]

theorem evalT10_unloaded_clears (o : Observation)
    (unloaded : ∀ tracked ∈ o.trackedNamespaces, tracked.loaded = false) : evalT10 o = [] := by
  by_contra tripped
  obtain ⟨_, tracked, member, stale⟩ := (evalT10_nonempty_iff o).mp tripped
  simp [staleNamespace, unloaded tracked member] at stale

def tracked (loaded divergence foreign : Bool) : TrackedNamespace :=
  { name := "n", loaded := loaded, hasLineDivergence := divergence, hasForeignRoot := foreign }

example : evalT10 { forced := true, trackedNamespaces := [tracked false true false] } = [] := by decide

example : evalT10 { forced := true, trackedNamespaces := [tracked true true false] } =
    [Witness.loadedFileCodeMismatch] := by decide

example : evalT10 { forced := true, trackedNamespaces := [tracked true false true] } =
    [Witness.loadedFileCodeMismatch] := by decide

/-! ## T13 — author-artifact binding -/

def artifactWindowToleranceMs : Nat := 2 * 60 * 1000

def t13Gate (o : Observation) : Bool :=
  o.freshAuthor && (o.cohortMode || o.forced) &&
    (o.forced || (o.phase == .reviewerDispatch && o.transition == some .start))

theorem t13Gate_iff (o : Observation) : t13Gate o = true ↔
    o.freshAuthor = true ∧ (o.cohortMode = true ∨ o.forced = true) ∧
      (o.forced = true ∨ (o.phase = .reviewerDispatch ∧ o.transition = some .start)) := by
  simp [t13Gate, Bool.and_eq_true, Bool.or_eq_true, and_assoc]

def predatesAuthorWindow (o : Observation) : Bool :=
  match o.reviewerResolvedSha, o.authorWindowStartMs with
  | some _, some start =>
      match o.reviewerCommitTimeMs with
      | none => true
      | some time => decide (time < start - artifactWindowToleranceMs)
  | _, _ => false

theorem predatesAuthorWindow_iff (o : Observation) : predatesAuthorWindow o = true ↔
    ∃ sha start, o.reviewerResolvedSha = some sha ∧ o.authorWindowStartMs = some start ∧
      (o.reviewerCommitTimeMs = none ∨
       ∃ time, o.reviewerCommitTimeMs = some time ∧
         time < start - artifactWindowToleranceMs) := by
  cases sha : o.reviewerResolvedSha <;> cases start : o.authorWindowStartMs <;>
    cases time : o.reviewerCommitTimeMs <;>
    simp [predatesAuthorWindow, sha, start, time]

def evalT13 (o : Observation) : Evaluation :=
  if t13Gate o then
    (if o.reviewerResolvedSha.isNone then [Witness.reviewerArtifactAbsent] else []) ++
    (if predatesAuthorWindow o then [Witness.reviewerArtifactPredatesAuthorWindow] else []) ++
    (if o.sameAsFailedPredecessor then [Witness.reviewerArtifactIsFailedPredecessor] else [])
  else []

theorem evalT13_nonempty_iff (o : Observation) :
    evalT13 o ≠ [] ↔ t13Gate o = true ∧
      (o.reviewerResolvedSha = none ∨ predatesAuthorWindow o = true ∨
       o.sameAsFailedPredecessor = true) := by
  cases gate : t13Gate o <;> cases sha : o.reviewerResolvedSha <;>
    cases old : predatesAuthorWindow o <;> cases failed : o.sameAsFailedPredecessor <;>
    simp [evalT13, gate, sha, old, failed]

theorem evalT13_not_fresh_clears (o : Observation) (notFresh : o.freshAuthor = false) :
    evalT13 o = [] := by simp [evalT13, t13Gate, notFresh]

theorem evalT13_absent_sha_witnesses (o : Observation) (gate : t13Gate o = true)
    (absent : o.reviewerResolvedSha = none) : evalT13 o ≠ [] := by
  rw [evalT13_nonempty_iff]
  exact ⟨gate, Or.inl absent⟩

example : evalT13 { freshAuthor := false } = [] := by decide

example : evalT13 { freshAuthor := true, forced := true } =
    [Witness.reviewerArtifactAbsent] := by decide

def t13Observation (time : Option Nat) : Observation :=
  { freshAuthor := true, forced := true, reviewerResolvedSha := some "s",
    authorWindowStartMs := some 200000, reviewerCommitTimeMs := time }

example : evalT13 (t13Observation none) =
    [Witness.reviewerArtifactPredatesAuthorWindow] := by decide

example : evalT13 (t13Observation (some 79999)) =
    [Witness.reviewerArtifactPredatesAuthorWindow] := by decide

example : evalT13 (t13Observation (some 80000)) = [] := by decide

def t13FailedObservation : Observation :=
  { freshAuthor := true, forced := true, reviewerResolvedSha := some "s",
    sameAsFailedPredecessor := true }

example : evalT13 t13FailedObservation = [Witness.reviewerArtifactIsFailedPredecessor] := by decide

end DarkTower.WarMachine.EngineeringTripwires
