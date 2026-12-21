import DarkTower.WarMachine.LifecycleProperties
import DarkTower.WarMachine.RequirementsReader

/-! # Partial reader for retained lifecycle-click evidence

This reader never completes an old record with plausible values. Each clause
is either checked from retained inputs or reported unverifiable with its
missing-input reasons.
-/

namespace DarkTower.WarMachine.LifecycleClickReader

open LifecycleTurn LifecycleClickModel LifecycleProperties LiveField
open RequirementsReader

inductive ClauseVerdict where
  | holds
  | violated (detail : String)
  | unverifiable (reasons : List String)
  deriving DecidableEq, Repr

inductive LifecycleClause where
  | freshReading
  | fieldPublicationMatches | admittedUnique | excludedUnique
  | admittedExcludedDisjoint | completePublishedField | exclusionsTyped
  | selectedPublished | selectedAdmitted | selectedSourcePinned
  | readingFromSelectedSource | observationFromSelectedSource
  | demonstrationNamesField
  | beliefsBounded | stepCostValid
  | boundaryReading | boundaryPhase | boundaryActionEvidence
  | boundaryCommit | boundaryObservation
  | modelOutcome
  | ruledDistinctResiduals | ruledNothingPreservesState
  | ruledNoOperatorAttempt | ruledExhaustionAttempt | ruledReturnOutcome
  deriving DecidableEq, Repr, Fintype

structure PartialLiveClick where
  record : Evidence (ClickRecord Unit)
  fieldRef : Evidence FieldRef
  selected : Evidence String
  selectedSource : Evidence (Option SourcePin)
  readingSource : Evidence (Option SourcePin)
  observationSource : Evidence (Option SourcePin)

structure PartialState where
  state : Evidence LifecycleState
  phase : Evidence LifecyclePhase
  residuals : Evidence (List Residual)
  beliefs : Evidence (ResidualId → ℚ)
  fuel : Evidence Fuel

structure PartialObservation where
  received : Evidence ClickReceived
  observation : Evidence ResidualObservation
  author : Evidence Identity
  judge : Evidence Identity
  provenance : Evidence EvidenceProvenance

structure PartialLifecycleClickFacts where
  publication : Evidence LiveFieldPublication
  liveClick : PartialLiveClick
  reading : Evidence MissionReading
  before : PartialState
  selectedAction : Evidence LifecycleAction
  received : PartialObservation
  after : PartialState
  outcome : Evidence LifecycleOutcome
  enactedAction : Evidence LifecycleAction
  enactmentEvidence : Evidence EnactmentEvidence
  groundedCommit : Evidence Revision
  stepTokenCost : Evidence Tokens
  authorTokenCost : Evidence Tokens
  judgeTokenCost : Evidence Tokens
  instrumentTokenCost : Evidence Tokens
  model : Evidence ClickModel
  genericRecord : Evidence String

end DarkTower.WarMachine.LifecycleClickReader
