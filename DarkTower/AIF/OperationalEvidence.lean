/-!
# Runtime evidence for one War Machine click

This module fixes the structure checked by generated per-click certificates.
It proves only that the click's artifact references, compilation history,
visual-capture accounting, and typed operator-event order are complete.

Declared:
* this does not prove `KindsValid`, retrieval quality, or task success;
* a generated certificate must separately pin the Clojure record and checker;
* at least one visual capture is required; a capture failure is retained but
  does not satisfy that requirement.
-/

namespace DarkTower.AIF.OperationalEvidence

structure Ref where
  path : String
  sha256 : String
deriving DecidableEq, Repr

def Ref.Valid (r : Ref) : Prop :=
  r.path ≠ "" ∧ r.sha256.length = 64

instance (r : Ref) : Decidable r.Valid := by
  unfold Ref.Valid
  infer_instance

inductive CompilationState where
  | success | failure | killed
deriving DecidableEq, Repr

structure Compilation where
  historyId : String
  database : Ref
  command : String
  startedAt : String
  endedAt : String
  state : CompilationState
  exitCode : Option Int
  gitCommit : String
deriving Repr

def Compilation.Valid (c : Compilation) : Prop :=
  c.historyId ≠ "" ∧ c.database.Valid ∧ c.command ≠ "" ∧
  c.startedAt ≠ "" ∧ c.endedAt ≠ "" ∧ c.gitCommit ≠ "" ∧
  match c.state with
  | .success => c.exitCode = some 0
  | .failure => ∃ code, c.exitCode = some code ∧ code ≠ 0
  | .killed => c.exitCode = none

instance (c : Compilation) : Decidable c.Valid := by
  unfold Compilation.Valid
  cases c.state <;> infer_instance

inductive Capture where
  | captured (surface moment : String) (artifact : Ref)
  | failed (surface moment reason : String)
deriving Repr

def Capture.Accounted : Capture → Prop
  | .captured surface moment artifact =>
      surface ≠ "" ∧ moment ≠ "" ∧ artifact.Valid
  | .failed surface moment reason =>
      surface ≠ "" ∧ moment ≠ "" ∧ reason ≠ ""

def Capture.isCaptured : Capture → Bool
  | .captured .. => true
  | .failed .. => false

instance (c : Capture) : Decidable c.Accounted := by
  cases c <;> simp [Capture.Accounted] <;> infer_instance

structure OperatorEvent where
  seq : Nat
  kind : String
  intent : String
  timestamp : String
  turn : Ref
deriving Repr

def OperatorEvent.Valid (e : OperatorEvent) : Prop :=
  e.kind ≠ "" ∧ e.intent ≠ "" ∧ e.timestamp ≠ "" ∧ e.turn.Valid

instance (e : OperatorEvent) : Decidable e.Valid := by
  unfold OperatorEvent.Valid
  infer_instance

structure Click where
  schemaVersion : Nat
  runId : String
  clickId : String
  modelPin : String
  rosterPin : String
  record : Ref
  campaignEvent : Ref
  inspectionSummary : Ref
  compilation : Compilation
  captures : List Capture
  operatorEvents : List OperatorEvent
deriving Repr

def Click.Valid (c : Click) : Prop :=
  c.schemaVersion = 1 ∧ c.runId ≠ "" ∧ c.clickId ≠ "" ∧
  c.modelPin ≠ "" ∧ c.rosterPin ≠ "" ∧
  c.record.Valid ∧ c.campaignEvent.Valid ∧ c.inspectionSummary.Valid ∧
  c.compilation.Valid ∧
  (∀ capture ∈ c.captures, capture.Accounted) ∧
  (∃ capture ∈ c.captures, capture.isCaptured = true) ∧
  (∀ event ∈ c.operatorEvents, event.Valid) ∧
  c.operatorEvents.map (·.seq) = List.range c.operatorEvents.length

instance (c : Click) : Decidable c.Valid := by
  unfold Click.Valid
  infer_instance

end DarkTower.AIF.OperationalEvidence
