import DarkTower.WarMachine.LifecycleProperties
import DarkTower.WarMachine.RequirementsReader

/-! # Partial reader for retained lifecycle-click evidence

This reader never completes an old record with plausible values. Each clause
is either checked from retained inputs or reported unverifiable with its
missing-input reasons.

Every computed clause has a two-way correspondence with the rule component
it checks: the twelve live-field clauses, fresh reading, step cost, all five
boundary clauses, and all five ruled clauses. `beliefsBounded` remains
unverifiable because `ClaimBeliefsBounded` quantifies over every residual id,
not merely the finite residual list carried by a state. `modelOutcome` also
remains unverifiable because it needs the generic-model proof term. Neither is
replaced by a weaker finite or Boolean check.
-/

namespace DarkTower.WarMachine.LifecycleClickReader

set_option maxHeartbeats 800000

open LifecycleTurn LifecycleClickModel LifecycleProperties LiveField
open LifecycleTurn.Examples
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

private def boundaryObservationIndependence (o : ResidualObservation) : ClauseVerdict :=
  if o.author != o.judge && o.evidence != .authorAssertion then .holds
  else .violated "observation lacks independent judgment"

/-- A separately retained projection is optional on the observed arm. When it
is present, it must agree with the authoritative `ResidualObservation`. -/
private def checkObservedProjection {α : Type} [BEq α]
    (label : String) (projection : Evidence α) (observed : α) : ClauseVerdict :=
  match projection with
  | .known value => if value == observed then .holds else .violated label
  | .nr _ => .holds

private def combineVerdicts : List ClauseVerdict → ClauseVerdict
  | [] => .holds
  | verdict :: rest =>
      match verdict, combineVerdicts rest with
      | .violated detail, _ => .violated detail
      | _, .violated detail => .violated detail
      | .holds, .holds => .holds
      | .unverifiable reasons, .holds => .unverifiable reasons
      | .holds, .unverifiable reasons => .unverifiable reasons
      | .unverifiable reasons, .unverifiable later => .unverifiable (reasons ++ later)

private theorem combineVerdicts_eq_holds (verdicts : List ClauseVerdict) :
    combineVerdicts verdicts = .holds ↔ ∀ verdict ∈ verdicts, verdict = .holds := by
  induction verdicts with
  | nil => simp [combineVerdicts]
  | cons verdict rest ih =>
      cases verdict <;> cases hrest : combineVerdicts rest <;>
        simp_all [combineVerdicts]
      exact ih

private def boundaryObservationVerdict (x : PartialLifecycleClickFacts) : ClauseVerdict :=
  match x.received.received with
  | .nr reason => .unverifiable [reason]
  | .known (.nothing _) =>
      check "nothing received but artifact revision is present" x.enactmentEvidence
        (fun evidence => evidence.artifactRevision.isNone)
  | .known (.observed receivedObservation) =>
      let observationAgreement := check "retained observation is missing"
        x.received.observation (fun _ => true)
      let artifactAgreement := check "enactment artifact revision differs from observation revision"
        x.enactmentEvidence
        (fun evidence => evidence.artifactRevision == some receivedObservation.artifactRevision)
      let groundedAgreement := check "observation revision differs from grounded commit"
        x.groundedCommit (fun commit => receivedObservation.artifactRevision == commit)
      let independence := boundaryObservationIndependence receivedObservation
      let authorAgreement := checkObservedProjection
        "retained author disagrees with observed author"
        x.received.author receivedObservation.author
      let judgeAgreement := checkObservedProjection
        "retained judge disagrees with observed judge"
        x.received.judge receivedObservation.judge
      let provenanceAgreement := checkObservedProjection
        "retained provenance disagrees with observed provenance"
        x.received.provenance receivedObservation.evidence
      let actionAgreement := check "selected action does not attempt the observed residual"
        x.selectedAction (fun action => action == .attemptFill receivedObservation.residual)
      let residualAgreement := check "observed residual is absent or operator-reserved"
        x.before.residuals (fun residuals => residuals.any fun residual =>
          residual.id == receivedObservation.residual && residual.resolver != .operator)
      combineVerdicts [observationAgreement, artifactAgreement, groundedAgreement,
        independence, authorAgreement, judgeAgreement, provenanceAgreement,
        actionAgreement, residualAgreement]

private def legalPhase : LifecyclePhase → LifecyclePhase → Bool
  | .identify, .identify | .map, .map | .derive, .derive | .argue, .argue
  | .verify, .verify | .instantiate, .instantiate | .document, .document
  | .identify, .map | .map, .derive | .derive, .argue | .argue, .verify
  | .verify, .instantiate | .instantiate, .document | .verify, .derive
  | .argue, .map | .document, .map => true
  | _, _ => false

theorem legalPhase_true_iff (a b : LifecyclePhase) :
    legalPhase a b = true ↔ LegalPhaseMove a b := by
  cases a <;> cases b <;> simp only [legalPhase, Bool.false_eq_true, false_iff,
    Bool.true_eq, true_iff]
  all_goals first
    | exact .stay _ | exact .identifyMap | exact .mapDerive | exact .deriveArgue
    | exact .argueVerify | exact .verifyInstantiate | exact .instantiateDocument
    | exact .verifyDerive | exact .argueMap | exact .documentMap
    | intro h; cases h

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
  | .beliefsBounded => .unverifiable
      ["needs proof term: ClaimBeliefsBounded quantifies over every residual id; checking only listed residuals would weaken the rule"]
  | .stepCostValid =>
      match x.stepTokenCost, x.authorTokenCost, x.judgeTokenCost, x.instrumentTokenCost with
      | .known step, .known author, .known judge, .known instrument =>
          if step == author + judge + instrument then .holds
          else .violated "step cost is not the sum of component costs"
      | a, b, c, d => .unverifiable (missing a ++ missing b ++ missing c ++ missing d)
  | .boundaryReading => check₂ "reading differs from before-state reading" x.reading x.before.state
      (fun reading state => decide (reading = state.reading))
  | .boundaryPhase => check₂ "illegal lifecycle phase move" x.before.phase x.after.phase legalPhase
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
  | .ruledDistinctResiduals =>
      match x.before.residuals, x.after.residuals with
      | .known before, .known after =>
          if (before.map (·.id)).Nodup ∧ (after.map (·.id)).Nodup then .holds
          else .violated "residual ids are not distinct"
      | a, b => .unverifiable (missing a ++ missing b)
  | .ruledNothingPreservesState =>
      match x.received.received, x.before.phase, x.after.phase,
          x.before.residuals, x.after.residuals with
      | .known (.nothing _), .known bp, .known ap, .known br, .known ar =>
          if ap = bp ∧ ar = br then .holds else .violated "nothing changed phase or residuals"
      | .known (.observed _), _, _, _, _ => .holds
      | a, b, c, d, e => .unverifiable (missing a ++ missing b ++ missing c ++ missing d ++ missing e)
  | .ruledNoOperatorAttempt =>
      match x.selectedAction, x.before.residuals with
      | .known (.attemptFill id), .known rs =>
          if rs.all (fun r => r.id != id || r.resolver != .operator) then .holds
          else .violated "attempt selected on operator residual"
      | .known (.returnToOperator _ _), .known _ => .holds
      | a, b => .unverifiable (missing a ++ missing b)
  | .ruledExhaustionAttempt =>
      match x.outcome, x.selectedAction with
      | .known (.fuelExhausted _), .known (.attemptFill _) => .holds
      | .known (.fuelExhausted _), .known _ => .violated "fuel exhaustion did not select attempt"
      | .known _, .known _ => .holds
      | a, b => .unverifiable (missing a ++ missing b)
  | .ruledReturnOutcome =>
      match x.selectedAction, x.outcome with
      | .known (.returnToOperator id request), .known (.operatorReturn id' request' _) =>
          if id = id' ∧ request = request' then .holds else .violated "return action/outcome mismatch"
      | .known (.returnToOperator _ _), .known _ => .violated "return action did not return to operator"
      | .known (.attemptFill _), .known _ => .holds
      | a, b => .unverifiable (missing a ++ missing b)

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
  | .beliefsBounded | .modelOutcome => false
  | _ => true

/-- A computed `holds` verdict for step cost states the actual retained
`StepCostValid` conjunct. -/
theorem stepCost_holds_sound (c : LifecycleClickFacts) (model : ClickModel)
    (h : verdictFor (.total c model) .stepCostValid = .holds) : StepCostValid c := by
  simpa [verdictFor, PartialLifecycleClickFacts.total, StepCostValid] using h

/-! The following one-field variants exercise each observed/nothing component
of the boundary-observation verdict against the complete `BoundaryValid` arm. -/

def wrongArtifactRevisionClick : LifecycleClickFacts :=
  { goodResolvedClick with enactmentEvidence :=
      { goodResolvedClick.enactmentEvidence with artifactRevision := some "wrong-revision" } }

theorem boundaryObservation_wrong_artifact_violated :
    verdictFor (.total wrongArtifactRevisionClick loopModel) .boundaryObservation =
      .violated "enactment artifact revision differs from observation revision" := by decide

theorem boundaryObservation_rule_refuses_wrong_artifact :
    ¬ BoundaryValid wrongArtifactRevisionClick := by
  simp [BoundaryValid, wrongArtifactRevisionClick, goodResolvedClick, goodObservation,
    obs, base, resolvedClick]

def wrongObservationGroundedCommitClick : LifecycleClickFacts :=
  { goodResolvedClick with groundedCommit := "wrong-grounded-commit" }

theorem boundaryObservation_wrong_grounded_commit_violated :
    verdictFor (.total wrongObservationGroundedCommitClick loopModel) .boundaryObservation =
      .violated "observation revision differs from grounded commit" := by decide

def wrongObservedActionClick : LifecycleClickFacts :=
  { goodResolvedClick with selectedAction := .attemptFill "another-residual" }

theorem boundaryObservation_wrong_action_violated :
    verdictFor (.total wrongObservedActionClick loopModel) .boundaryObservation =
      .violated "selected action does not attempt the observed residual" := by decide

def missingObservedResidualClick : LifecycleClickFacts :=
  { goodResolvedClick with before := { goodResolvedClick.before with residuals := [] } }

theorem boundaryObservation_missing_residual_violated :
    verdictFor (.total missingObservedResidualClick loopModel) .boundaryObservation =
      .violated "observed residual is absent or operator-reserved" := by decide

def nothingWithArtifactClick : LifecycleClickFacts :=
  { goodResolvedClick with received := .nothing .low }

theorem boundaryObservation_nothing_with_artifact_violated :
    verdictFor (.total nothingWithArtifactClick loopModel) .boundaryObservation =
      .violated "nothing received but artifact revision is present" := by decide

theorem boundaryObservation_holds_sound (c : LifecycleClickFacts) (model : ClickModel)
    (h : verdictFor (.total c model) .boundaryObservation = .holds) :
      match c.received with
      | .observed o => c.enactmentEvidence.artifactRevision = some o.artifactRevision ∧
          o.artifactRevision = c.groundedCommit ∧ JudgeIndependent o ∧
          c.selectedAction = .attemptFill o.residual ∧
          ∃ r ∈ c.before.residuals, r.id = o.residual ∧ r.resolver ≠ .operator
      | .nothing _ => c.enactmentEvidence.artifactRevision = none := by
  cases hrec : c.received with
  | nothing cost =>
      simpa [verdictFor, PartialLifecycleClickFacts.total, boundaryObservationVerdict,
        hrec, check] using h
  | observed o =>
      simp [verdictFor, PartialLifecycleClickFacts.total,
        boundaryObservationVerdict, boundaryObservationIndependence, hrec,
        checkObservedProjection, combineVerdicts_eq_holds, check,
        JudgeIndependent, List.any_eq_true] at h
      exact h

/-- Soundness on genuinely partial evidence: when the retained receipt itself
contains `o`, a `holds` verdict entails the rule's own independence predicate
on `o`, irrespective of whether the optional projected fields were retained. -/
theorem boundaryObservation_partial_holds_implies_judgeIndependent
    (x : PartialLifecycleClickFacts) (o : ResidualObservation)
    (hreceived : x.received.received = .known (.observed o))
    (hholds : verdictFor x .boundaryObservation = .holds) :
    JudgeIndependent o := by
  simp [verdictFor, boundaryObservationVerdict, hreceived,
    boundaryObservationIndependence, combineVerdicts_eq_holds,
    JudgeIndependent] at hholds
  exact hholds.2.2.2.1

theorem boundaryObservation_complete (c : LifecycleClickFacts) (model : ClickModel)
    (h : match c.received with
      | .observed o => c.enactmentEvidence.artifactRevision = some o.artifactRevision ∧
          o.artifactRevision = c.groundedCommit ∧ JudgeIndependent o ∧
          c.selectedAction = .attemptFill o.residual ∧
          ∃ r ∈ c.before.residuals, r.id = o.residual ∧ r.resolver ≠ .operator
      | .nothing _ => c.enactmentEvidence.artifactRevision = none) :
    verdictFor (.total c model) .boundaryObservation = .holds := by
  cases hrec : c.received with
  | nothing cost =>
      simp_all [verdictFor, PartialLifecycleClickFacts.total,
        boundaryObservationVerdict, check]
  | observed o =>
      simp only [hrec] at h
      rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩
      simp only [JudgeIndependent] at h₃
      simp_all [verdictFor, PartialLifecycleClickFacts.total,
        boundaryObservationVerdict, boundaryObservationIndependence,
        checkObservedProjection, combineVerdicts, check, List.any_eq_true]

/-- The five computed boundary verdicts together recover exactly
`BoundaryValid`: reading equality, legal phase, selected/enacted evidence,
grounded commit, and the complete received-observation/nothing arm. -/
theorem boundary_holds_sound (c : LifecycleClickFacts) (model : ClickModel)
    (hreading : verdictFor (.total c model) .boundaryReading = .holds)
    (hphase : verdictFor (.total c model) .boundaryPhase = .holds)
    (haction : verdictFor (.total c model) .boundaryActionEvidence = .holds)
    (hcommit : verdictFor (.total c model) .boundaryCommit = .holds)
    (hobservation : verdictFor (.total c model) .boundaryObservation = .holds) :
    BoundaryValid c := by
  unfold BoundaryValid
  have hr : c.reading = c.before.reading := by
    simpa [verdictFor, PartialLifecycleClickFacts.total, check₂] using hreading
  have hp : LegalPhaseMove c.before.phase c.after.phase :=
    (legalPhase_true_iff _ _).mp (by
      simpa [verdictFor, PartialLifecycleClickFacts.total, check₂] using hphase)
  have ha : c.selectedAction = c.enactedAction ∧
      c.enactmentEvidence.selected = c.selectedAction ∧
      c.enactmentEvidence.enacted = c.enactedAction := by
    simpa [verdictFor, PartialLifecycleClickFacts.total] using haction
  have hc : c.enactmentEvidence.groundedCommit = c.groundedCommit := by
    simpa [verdictFor, PartialLifecycleClickFacts.total, check₂] using hcommit
  exact ⟨hr, hp, ha.1, ha.2.1, ha.2.2, hc,
    boundaryObservation_holds_sound c model hobservation⟩

theorem ruledDistinct_holds_iff (c : LifecycleClickFacts) (model : ClickModel) :
    verdictFor (.total c model) .ruledDistinctResiduals = .holds ↔
      (c.before.residuals.map (·.id)).Nodup ∧ (c.after.residuals.map (·.id)).Nodup := by
  simp [verdictFor, PartialLifecycleClickFacts.total]

theorem ruledDistinct_violated_iff (c : LifecycleClickFacts) (model : ClickModel) :
    (∃ detail, verdictFor (.total c model) .ruledDistinctResiduals = .violated detail) ↔
      ¬((c.before.residuals.map (·.id)).Nodup ∧
        (c.after.residuals.map (·.id)).Nodup) := by
  by_cases h : (c.before.residuals.map (·.id)).Nodup ∧
      (c.after.residuals.map (·.id)).Nodup <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, h]

theorem ruledNothing_holds_iff (c : LifecycleClickFacts) (model : ClickModel) :
    verdictFor (.total c model) .ruledNothingPreservesState = .holds ↔
      ∀ cost, c.received = .nothing cost →
        c.after.phase = c.before.phase ∧ c.after.residuals = c.before.residuals := by
  cases hrec : c.received
  · simp [verdictFor, PartialLifecycleClickFacts.total, hrec]
  · by_cases h : c.after.phase = c.before.phase ∧ c.after.residuals = c.before.residuals <;>
      simp [verdictFor, PartialLifecycleClickFacts.total, hrec, h]

theorem ruledNothing_violated_iff (c : LifecycleClickFacts) (model : ClickModel) :
    (∃ detail, verdictFor (.total c model) .ruledNothingPreservesState = .violated detail) ↔
      ¬(∀ cost, c.received = .nothing cost →
        c.after.phase = c.before.phase ∧ c.after.residuals = c.before.residuals) := by
  cases hrec : c.received
  · simp [verdictFor, PartialLifecycleClickFacts.total, hrec]
  · by_cases h : c.after.phase = c.before.phase ∧
        c.after.residuals = c.before.residuals <;>
      simp [verdictFor, PartialLifecycleClickFacts.total, hrec, h]

theorem ruledNoOperatorAttempt_holds_iff (c : LifecycleClickFacts) (model : ClickModel) :
    verdictFor (.total c model) .ruledNoOperatorAttempt = .holds ↔
      ∀ id, c.selectedAction = .attemptFill id →
        ∀ r ∈ c.before.residuals, r.id = id → r.resolver ≠ .operator := by
  cases haction : c.selectedAction <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, haction, List.all_eq_true]

theorem ruledNoOperatorAttempt_violated_iff (c : LifecycleClickFacts) (model : ClickModel) :
    (∃ detail, verdictFor (.total c model) .ruledNoOperatorAttempt = .violated detail) ↔
      ¬(∀ id, c.selectedAction = .attemptFill id →
        ∀ r ∈ c.before.residuals, r.id = id → r.resolver ≠ .operator) := by
  cases hs : c.selectedAction with
  | attemptFill residual =>
      by_cases hp : ∀ x ∈ c.before.residuals,
          x.id ≠ residual ∨ x.resolver ≠ .operator
      · have hnone : ¬∃ x ∈ c.before.residuals,
            x.id = residual ∧ x.resolver = .operator := by
          rintro ⟨x, hx, hid, hresolver⟩
          rcases hp x hx with hne | hne
          · exact hne hid
          · exact hne hresolver
        simp only [verdictFor, PartialLifecycleClickFacts.total, hs,
          List.all_eq_true]
        have hpBool : ∀ x ∈ c.before.residuals,
            (x.id != residual || x.resolver != .operator) = true := by
          intro x hx
          simpa using hp x hx
        rw [if_pos hpBool]
        simp [hnone]
      · simp [verdictFor, PartialLifecycleClickFacts.total, hs,
          List.all_eq_true, hp]
        push_neg at hp
        exact hp
  | returnToOperator residual request =>
      simp [verdictFor, PartialLifecycleClickFacts.total, hs]

theorem ruledExhaustion_holds_iff (c : LifecycleClickFacts) (model : ClickModel) :
    verdictFor (.total c model) .ruledExhaustionAttempt = .holds ↔
      ∀ state, c.outcome = .fuelExhausted state →
        ∃ id, c.selectedAction = .attemptFill id := by
  cases hout : c.outcome <;> cases haction : c.selectedAction <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, hout, haction]

theorem ruledExhaustion_violated_iff (c : LifecycleClickFacts) (model : ClickModel) :
    (∃ detail, verdictFor (.total c model) .ruledExhaustionAttempt = .violated detail) ↔
      ¬(∀ state, c.outcome = .fuelExhausted state →
        ∃ id, c.selectedAction = .attemptFill id) := by
  cases hout : c.outcome <;> cases haction : c.selectedAction <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, hout, haction]

theorem ruledReturn_holds_iff (c : LifecycleClickFacts) (model : ClickModel) :
    verdictFor (.total c model) .ruledReturnOutcome = .holds ↔
      ∀ id request, c.selectedAction = .returnToOperator id request →
        ∃ ending, c.outcome = .operatorReturn id request ending := by
  cases haction : c.selectedAction <;> cases hout : c.outcome <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, haction, hout, and_comm, eq_comm]

theorem ruledReturn_violated_iff (c : LifecycleClickFacts) (model : ClickModel) :
    (∃ detail, verdictFor (.total c model) .ruledReturnOutcome = .violated detail) ↔
      ¬(∀ id request, c.selectedAction = .returnToOperator id request →
        ∃ ending, c.outcome = .operatorReturn id request ending) := by
  cases hs : c.selectedAction <;> cases ho : c.outcome <;>
    try simp [verdictFor, PartialLifecycleClickFacts.total, hs, ho]
  rename_i residualAction requestAction residualOutcome requestOutcome ending
  by_cases hid : residualAction = residualOutcome <;>
    by_cases hrequest : requestAction = requestOutcome <;>
    simp [verdictFor, PartialLifecycleClickFacts.total, hs, ho, hid, hrequest] <;>
    aesop

/-- A conforming total click cannot be rejected by any computed clause. Only
belief boundedness and the model outcome remain proof-producing checks. -/
theorem total_conforming_not_violated (c : LifecycleClickFacts) (model : ClickModel)
    (h : ModelAdapterConsistent ⟨c, model⟩) (clause : LifecycleClause)
    (hc : readerDecidable clause = true) (detail : String) :
    verdictFor (.total c model) clause ≠ .violated detail := by
  rcases h with ⟨hfresh, hlive, hb0, hb1, hcost, hboundary, houtcome, hrules⟩
  rcases hboundary with ⟨hreading, hphase, haction, hes, hee, hcommit, hobservation⟩
  rcases hrules with ⟨hdistinctBefore, hdistinctAfter, hnothing,
    hoperator, hexhaustion, hreturn⟩
  have hdistinct := And.intro hdistinctBefore hdistinctAfter
  have hphaseBool : legalPhase c.before.phase c.after.phase = true :=
    (legalPhase_true_iff _ _).2 hphase
  cases clause <;> simp only [readerDecidable, Bool.true_eq] at hc
  case boundaryObservation => simp [boundaryObservation_complete c model hobservation]
  case ruledDistinctResiduals =>
    rw [(ruledDistinct_holds_iff c model).2 hdistinct]
    simp
  case ruledNothingPreservesState =>
    rw [(ruledNothing_holds_iff c model).2 hnothing]
    simp
  case ruledNoOperatorAttempt =>
    rw [(ruledNoOperatorAttempt_holds_iff c model).2 hoperator]
    simp
  case ruledExhaustionAttempt =>
    rw [(ruledExhaustion_holds_iff c model).2 hexhaustion]
    simp
  case ruledReturnOutcome =>
    rw [(ruledReturn_holds_iff c model).2 hreturn]
    simp
  all_goals
    simp_all [verdictFor, PartialLifecycleClickFacts.total, check, check₂, checkLive,
      checkClick, MissionReading.FreshFor, RunsAgainstLiveField, StepCostValid,
      JudgeIndependent]

noncomputable def goodResolvedTotal : PartialLifecycleClickFacts :=
  .total goodResolvedClick loopModel

noncomputable def sameJudgeTotal : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.author := .known "judge" }

noncomputable def unknownEvidenceTotal : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.provenance := .nr "evidence provenance not retained" }

/-- The review probe: the authoritative observed judge equals the author, while
the separately retained projections still contain the original good values. -/
noncomputable def observedSameJudgePartial : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.received := .known (.observed
      { goodObservation with judge := goodObservation.author }) }

noncomputable def mismatchedAuthorProjection : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.author := .known "different-author" }

noncomputable def mismatchedJudgeProjection : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.judge := .known "different-judge" }

noncomputable def mismatchedProvenanceProjection : PartialLifecycleClickFacts :=
  { goodResolvedTotal with received.provenance := .known .authorAssertion }

def violatedClauses (x : PartialLifecycleClickFacts) : List LifecycleClause :=
  (lifecycleVerdicts x).filterMap fun (clause, verdict) =>
    match verdict with | .violated _ => some clause | _ => none

theorem goodResolvedTotal_no_violations : violatedClauses goodResolvedTotal = [] := by decide

theorem sameJudgeTotal_one_violation :
    violatedClauses sameJudgeTotal = [.boundaryObservation] := by decide

theorem unknownEvidenceTotal_observation_holds :
    verdictFor unknownEvidenceTotal .boundaryObservation = .holds := by decide

theorem observedSameJudgePartial_boundaryObservation_violated :
    verdictFor observedSameJudgePartial .boundaryObservation =
      .violated "observation lacks independent judgment" := by decide

theorem mismatchedAuthorProjection_violated :
    verdictFor mismatchedAuthorProjection .boundaryObservation =
      .violated "retained author disagrees with observed author" := by decide

theorem mismatchedJudgeProjection_violated :
    verdictFor mismatchedJudgeProjection .boundaryObservation =
      .violated "retained judge disagrees with observed judge" := by decide

theorem mismatchedProvenanceProjection_violated :
    verdictFor mismatchedProvenanceProjection .boundaryObservation =
      .violated "retained provenance disagrees with observed provenance" := by decide

/-! `run512e33df` encodes only retained fields from
`futon2/data/wm-runs/tick-run-record-2026-12-20-512e33df-47d1-45a3-87d5-9a87e555fa7a.edn`,
sha256 `b73d7a798aa6a5a8a4d5947dbc51c125820947d8e811976750e3c6af15701ac8`.
The old `want-cascade` action and `grounded-progress` outcome are deliberately
not mapped to lifecycle constructors. -/

private def absent {α : Type} (reason : String) : Evidence α := .nr reason

def run512e33df : PartialLifecycleClickFacts :=
  { facts := absent "LifecycleClickFacts not retained"
    publication := absent
      "retained in old form, not encoded: [:outer/selection :giraffe/run-id] 20261220T045235.906Z-322a379e with :giraffe/manifest-sha256; needs the adapter rule from a Giraffe run to LiveFieldPublication"
    liveClick :=
      { record := absent
          "retained in old form, not encoded: [:outer/selection :outer-field/admitted] (256) and :outer-field/excluded (140, each with :reason and :pin); needs the adapter rule to ClickRecord, and the exclusion content is under the operator's hold"
        fieldRef := absent
          "retained in old form, not encoded: the Giraffe run id above; no demonstration field reference"
        selected := .known "M-descriptive-essay-of-the-stack"
        selectedSource := .known (some
          ⟨"/home/joe/code/futon7/holes/M-descriptive-essay-of-the-stack.md",
           "443e4452349e7fa4f7246bd456256e1fd076585e4550fa140e61f0f193d4daee"⟩)
        readingSource := absent "reading source not retained"
        observationSource := absent "observation source not retained" }
    reading := absent "MissionReading not retained; selected-target-reading is not-applicable"
    before :=
      { state := absent "before lifecycle state not retained"
        phase := absent "before phase not retained"
        residuals := absent "before residuals not retained"
        beliefs := absent "prior belief not retained"
        fuel := absent "fuel allowance not retained" }
    selectedAction := absent "old want-cascade is not a LifecycleAction"
    received :=
      { received := absent "ClickReceived not retained"
        observation := absent "ResidualObservation not retained"
        author := .known "wm-author"
        judge := .known "wm-reviewer"
        provenance := absent "evidence provenance not retained" }
    after :=
      { state := absent "after lifecycle state not retained"
        phase := absent "after phase not retained"
        residuals := absent "after residuals not retained"
        beliefs := absent "posterior belief not retained"
        fuel := absent "fuel after not retained" }
    outcome := absent "old grounded-progress is not a LifecycleOutcome"
    enactedAction := absent "enactment-record absent: no-d-task-completion"
    enactmentEvidence := absent "EnactmentEvidence not retained"
    groundedCommit := .known "1f53631993364daa080dee8df3966d0cf7c08f07"
    stepTokenCost := absent "whole-run tokens are not lifecycle step cost"
    authorTokenCost := absent
      "derivable only under an unstated rule: sum of per-job tokens by role"
    judgeTokenCost := absent
      "derivable only under an unstated rule: sum of per-job tokens by role"
    instrumentTokenCost := absent "instrument and instrument token cost not retained"
    model := absent "likelihood and transition tables not retained"
    genericRecord := absent "generic run record not retained" }

def unverifiableClauses (x : PartialLifecycleClickFacts) : List LifecycleClause :=
  (lifecycleVerdicts x).filterMap fun (clause, verdict) =>
    match verdict with | .unverifiable _ => some clause | _ => none

theorem run512e33df_all_unverifiable : unverifiableClauses run512e33df = LifecycleClause.all := by
  decide

/-- The repaired observation checker does not turn an absent retained
`ClickReceived` into either a pass or a refusal. -/
theorem run512e33df_boundaryObservation_unverifiable :
    verdictFor run512e33df .boundaryObservation =
      .unverifiable ["ClickReceived not retained"] := by
  decide

theorem run512e33df_unverifiable_count : (unverifiableClauses run512e33df).length = 26 := by
  decide

theorem run512e33df_none_violated : violatedClauses run512e33df = [] := by decide

#eval lifecycleVerdicts run512e33df

end DarkTower.WarMachine.LifecycleClickReader
