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
  deriving DecidableEq, Repr

inductive Witness where
  | turnConservation (dispatched agency : Nat)
  | stalledJob
  | phaseBudgetExceeded (duration budget : Nat)
  | unknownJobState (jobId : String) (state : Option String)
  | unparseableJobTime (jobId : String) (timestamps : List Timestamp)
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

end DarkTower.WarMachine.EngineeringTripwires
