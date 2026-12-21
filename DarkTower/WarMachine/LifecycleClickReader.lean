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
  facts : Evidence LifecycleClickFacts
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

private def missing {α : Type} : Evidence α → List String
  | .known _ => []
  | .nr reason => [reason]

private def check {α : Type} (label : String) (e : Evidence α)
    (p : α → Bool) : ClauseVerdict :=
  match e with
  | .known x => if p x then .holds else .violated label
  | .nr reason => .unverifiable [reason]

private def check₂ {α β : Type} (label : String) (ea : Evidence α) (eb : Evidence β)
    (p : α → β → Bool) : ClauseVerdict :=
  match ea, eb with
  | .known a, .known b => if p a b then .holds else .violated label
  | _, _ => .unverifiable (missing ea ++ missing eb)

private def checkLive (label : String) (p : LiveFieldPublication → ClickRecord Unit → Bool)
    (x : PartialLifecycleClickFacts) : ClauseVerdict :=
  match x.publication, x.liveClick.record with
  | .known pub, .known click => if p pub click then .holds else .violated label
  | ep, ec => .unverifiable (missing ep ++ missing ec)

private def checkClick (label : String) (p : ClickRecord Unit → Bool)
    (x : PartialLifecycleClickFacts) : ClauseVerdict :=
  match x.liveClick.record with
  | .known click => if p click then .holds else .violated label
  | .nr reason => .unverifiable [reason]

private def boundaryObservationVerdict (x : PartialLifecycleClickFacts) : ClauseVerdict :=
  match x.received.author, x.received.judge, x.received.provenance with
  | .known author, .known judge, .known provenance =>
      if author != judge && provenance != .authorAssertion then .holds
      else .violated "observation lacks independent judgment"
  | a, b, c => .unverifiable (missing a ++ missing b ++ missing c)

def verdictFor (x : PartialLifecycleClickFacts) : LifecycleClause → ClauseVerdict
  | .freshReading => check₂ "reading is not fresh for selected source"
      x.reading x.liveClick.selectedSource
      (fun reading source => match source with
        | some live => reading.source == live && reading.contentHash == live.sha256
        | none => false)
  | .fieldPublicationMatches => checkLive "field publication mismatch" fieldPublicationMatches x
  | .admittedUnique => checkClick "admitted list has duplicates" admittedUnique x
  | .excludedUnique => checkClick "excluded list has duplicates" excludedUnique x
  | .admittedExcludedDisjoint => checkClick "admitted and excluded overlap" admittedExcludedDisjoint x
  | .completePublishedField => checkLive "published field is incomplete" completePublishedField x
  | .exclusionsTyped => checkClick "an exclusion is untyped" exclusionsTyped x
  | .selectedPublished => checkLive "selected target is not published" selectedPublished x
  | .selectedAdmitted => checkClick "selected target is not admitted" selectedAdmitted x
  | .selectedSourcePinned => checkLive "selected source is not pinned" selectedSourcePinned x
  | .readingFromSelectedSource => check "reading source differs from selected source"
      x.liveClick.record readingFromSelectedSource
  | .observationFromSelectedSource => check "observation source differs from selected source"
      x.liveClick.record observationFromSelectedSource
  | .demonstrationNamesField => checkLive "demonstration names another field"
      demonstrationNamesField x
  | .beliefsBounded => .unverifiable ["needs proof term; not computed here"]
  | .stepCostValid =>
      match x.stepTokenCost, x.authorTokenCost, x.judgeTokenCost, x.instrumentTokenCost with
      | .known step, .known author, .known judge, .known instrument =>
          if step == author + judge + instrument then .holds
          else .violated "step cost is not the sum of component costs"
      | a, b, c, d => .unverifiable (missing a ++ missing b ++ missing c ++ missing d)
  | .boundaryReading => check₂ "reading differs from before-state reading" x.reading x.before.state
      (fun reading state => decide (reading = state.reading))
  | .boundaryPhase => .unverifiable ["needs proof term; not computed here"]
  | .boundaryActionEvidence =>
      match x.selectedAction, x.enactedAction, x.enactmentEvidence with
      | .known selected, .known enacted, .known evidence =>
          if selected = enacted ∧ evidence.selected = selected ∧ evidence.enacted = enacted
          then .holds else .violated "selected/enacted action evidence mismatch"
      | a, b, c => .unverifiable (missing a ++ missing b ++ missing c)
  | .boundaryCommit => check₂ "grounded commit differs from enactment evidence"
      x.groundedCommit x.enactmentEvidence (fun commit evidence => evidence.groundedCommit == commit)
  | .boundaryObservation => boundaryObservationVerdict x
  | .modelOutcome => .unverifiable ["needs proof term; not computed here"]
  | .ruledDistinctResiduals => .unverifiable ["needs proof term; not computed here"]
  | .ruledNothingPreservesState => .unverifiable ["needs proof term; not computed here"]
  | .ruledNoOperatorAttempt => .unverifiable ["needs proof term; not computed here"]
  | .ruledExhaustionAttempt => .unverifiable ["needs proof term; not computed here"]
  | .ruledReturnOutcome => .unverifiable ["needs proof term; not computed here"]

noncomputable def lifecycleVerdicts (x : PartialLifecycleClickFacts) :
    List (LifecycleClause × ClauseVerdict) :=
  (List.ofFn fun i : Fin (Fintype.card LifecycleClause) =>
    let clause := Fintype.equivFin LifecycleClause |>.symm i
    (clause, verdictFor x clause))

end DarkTower.WarMachine.LifecycleClickReader
