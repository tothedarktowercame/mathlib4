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

def LifecycleClause.all : List LifecycleClause :=
  [.freshReading, .fieldPublicationMatches, .admittedUnique, .excludedUnique,
   .admittedExcludedDisjoint, .completePublishedField, .exclusionsTyped,
   .selectedPublished, .selectedAdmitted, .selectedSourcePinned,
   .readingFromSelectedSource, .observationFromSelectedSource, .demonstrationNamesField,
   .beliefsBounded, .stepCostValid, .boundaryReading, .boundaryPhase,
   .boundaryActionEvidence, .boundaryCommit, .boundaryObservation, .modelOutcome,
   .ruledDistinctResiduals, .ruledNothingPreservesState, .ruledNoOperatorAttempt,
   .ruledExhaustionAttempt, .ruledReturnOutcome]

def lifecycleVerdicts (x : PartialLifecycleClickFacts) :
    List (LifecycleClause × ClauseVerdict) :=
  LifecycleClause.all.map fun clause => (clause, verdictFor x clause)

def PartialLifecycleClickFacts.total (c : LifecycleClickFacts) (model : ClickModel) :
    PartialLifecycleClickFacts :=
  { facts := .known c
    publication := .known c.publication
    liveClick :=
      { record := .known c.liveClick
        fieldRef := .known c.liveClick.fieldRef
        selected := .known c.liveClick.selected
        selectedSource := .known c.liveClick.selectedSource
        readingSource := .known c.liveClick.readingSource
        observationSource := .known c.liveClick.observationSource }
    reading := .known c.reading
    before :=
      { state := .known c.before, phase := .known c.before.phase
        residuals := .known c.before.residuals, beliefs := .known c.before.claimBelief
        fuel := .known c.before.fuel }
    selectedAction := .known c.selectedAction
    received :=
      { received := .known c.received
        observation := (match c.received with
          | .observed o => .known o
          | .nothing _ => .nr "click received nothing")
        author := (match c.received with
          | .observed o => .known o.author
          | .nothing _ => .nr "click received nothing")
        judge := (match c.received with
          | .observed o => .known o.judge
          | .nothing _ => .nr "click received nothing")
        provenance := (match c.received with
          | .observed o => .known o.evidence
          | .nothing _ => .nr "click received nothing") }
    after :=
      { state := .known c.after, phase := .known c.after.phase
        residuals := .known c.after.residuals, beliefs := .known c.after.claimBelief
        fuel := .known c.after.fuel }
    outcome := .known c.outcome
    enactedAction := .known c.enactedAction
    enactmentEvidence := .known c.enactmentEvidence
    groundedCommit := .known c.groundedCommit
    stepTokenCost := .known c.stepTokenCost
    authorTokenCost := .known c.authorTokenCost
    judgeTokenCost := .known c.judgeTokenCost
    instrumentTokenCost := .known c.instrumentTokenCost
    model := .known model
    genericRecord := .nr "generic record is separate from click totality" }

/-- Clauses whose reader result is computed rather than deliberately left for
a proof-producing checker. -/
def readerDecidable : LifecycleClause → Bool
  | .beliefsBounded | .boundaryPhase | .modelOutcome
  | .ruledDistinctResiduals | .ruledNothingPreservesState
  | .ruledNoOperatorAttempt | .ruledExhaustionAttempt | .ruledReturnOutcome => false
  | _ => true

/-- A conforming total click cannot be rejected by any clause this reader
computes. The remaining eight clauses deliberately return `unverifiable` and
need proof terms rather than computation in this first reader. -/
theorem total_conforming_not_violated (c : LifecycleClickFacts) (model : ClickModel)
    (h : ModelAdapterConsistent ⟨c, model⟩) (clause : LifecycleClause)
    (hc : readerDecidable clause = true) (detail : String) :
    verdictFor (.total c model) clause ≠ .violated detail := by
  rcases h with ⟨hfresh, hlive, hb0, hb1, hcost, hboundary, houtcome, hrules⟩
  rcases hboundary with ⟨hreading, hphase, haction, hes, hee, hcommit, hobservation⟩
  cases clause <;> simp only [readerDecidable, Bool.true_eq] at hc <;>
    simp_all [verdictFor, PartialLifecycleClickFacts.total, check, check₂, checkLive,
      checkClick, boundaryObservationVerdict, MissionReading.FreshFor,
      RunsAgainstLiveField, StepCostValid, JudgeIndependent]
  all_goals cases hrec : c.received <;> simp_all [verdictFor,
    PartialLifecycleClickFacts.total, boundaryObservationVerdict, JudgeIndependent]

/-- A computed `holds` verdict for step cost states the actual retained
`StepCostValid` conjunct. -/
theorem stepCost_holds_sound (c : LifecycleClickFacts) (model : ClickModel)
    (h : verdictFor (.total c model) .stepCostValid = .holds) : StepCostValid c := by
  simpa [verdictFor, PartialLifecycleClickFacts.total, StepCostValid] using h

noncomputable def goodResolvedTotal : PartialLifecycleClickFacts :=
  .total goodResolvedClick loopModel

noncomputable def sameJudgeTotal : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.author := .known "judge" }

noncomputable def unknownEvidenceTotal : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.provenance := .nr "evidence provenance not retained" }

def violatedClauses (x : PartialLifecycleClickFacts) : List LifecycleClause :=
  (lifecycleVerdicts x).filterMap fun (clause, verdict) =>
    match verdict with | .violated _ => some clause | _ => none

theorem goodResolvedTotal_no_violations : violatedClauses goodResolvedTotal = [] := by decide

theorem sameJudgeTotal_one_violation :
    violatedClauses sameJudgeTotal = [.boundaryObservation] := by decide

theorem unknownEvidenceTotal_observation_unverifiable :
    verdictFor unknownEvidenceTotal .boundaryObservation =
      .unverifiable ["evidence provenance not retained"] := by rfl

end DarkTower.WarMachine.LifecycleClickReader
