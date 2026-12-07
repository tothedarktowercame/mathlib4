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
  | opportunity | other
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

end DarkTower.WarMachine.EngineeringTripwires
