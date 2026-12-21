import DarkTower.AIF.Turn
import DarkTower.AIF.Stopping
import DarkTower.AIF.Levels
import DarkTower.AIF.Received
import DarkTower.AIF.LikelihoodPrecision
import DarkTower.AIF.RunRecord
import DarkTower.WarMachine.LiveField

/-!
# A lifecycle turn for the War Machine

Statements for the adapter between a hash-pinned live mission and the generic
active-inference turn.  This file supplies vocabulary and obligations only: it
does not claim that a click satisfies them.

The lifecycle state records a current phase rather than a probability over
phases.  Phase inference and structure learning are not yet specified; legal
moves are explicit and include revisits.  Instrument reliability is a rational
probability in `(1/2, 1]`, from which a finite observation likelihood can be
built without treating a record's assertion as evidence of its own accuracy.
-/

namespace DarkTower.WarMachine.LifecycleTurn

open DarkTower.AIF
open DarkTower.WarMachine.LiveField

abbrev Identity := String
abbrev ResidualId := String
abbrev Revision := String
abbrev ContentHash := String
abbrev Modality := String
abbrev Tokens := Nat

/-- A mission source and the exact bytes read from it. -/
structure MissionReading where
  source : SourcePin
  contentHash : ContentHash
  receiptHash : ContentHash
  deriving DecidableEq, Repr

/-- Freshness is equality with the live source hash, not a supplied flag. -/
def MissionReading.FreshFor (reading : MissionReading) (live : SourcePin) : Prop :=
  reading.source = live ∧ reading.contentHash = live.sha256

inductive Resolver where
  | operator
  | agent (identity : Identity)
  deriving DecidableEq, Repr

inductive LifecyclePhase where
  | identify | map | derive | argue | verify | instantiate | document
  deriving DecidableEq, Repr, Fintype

/-- Legal phase movement includes deliberate return from verification. -/
inductive LegalPhaseMove : LifecyclePhase → LifecyclePhase → Prop where
  | stay (p) : LegalPhaseMove p p
  | identifyMap : LegalPhaseMove .identify .map
  | mapDerive : LegalPhaseMove .map .derive
  | deriveArgue : LegalPhaseMove .derive .argue
  | argueVerify : LegalPhaseMove .argue .verify
  | verifyInstantiate : LegalPhaseMove .verify .instantiate
  | instantiateDocument : LegalPhaseMove .instantiate .document
  | verifyDerive : LegalPhaseMove .verify .derive
  | argueMap : LegalPhaseMove .argue .map
  | documentMap : LegalPhaseMove .document .map

/-- The first-slice residual, kept extensible by an explicit kind. -/
inductive ResidualKind where
  | executableWitnessOrRecordedMismatch (claim : String)
  deriving DecidableEq, Repr

structure Residual where
  id : ResidualId
  kind : ResidualKind
  resolver : Resolver
  deriving DecidableEq, Repr

/-- A finite resource allowance measured in tokens. -/
structure Fuel where
  tokens : Tokens
  deriving DecidableEq, Repr

/-- The retained state; fill belief is not a caller-supplied completion flag. -/
structure LifecycleState where
  reading : MissionReading
  phase : LifecyclePhase
  residuals : List Residual
  fillBelief : ResidualId → ℚ
  breadcrumbs : List ContentHash
  fuel : Fuel

/-- Reliability is a probability of a correct finite observation. -/
structure Reliability where
  probability : ℚ
  informative : 1 / 2 < probability
  atMostOne : probability ≤ 1

structure Instrument where
  modality : Modality
  revision : Revision
  codeHash : ContentHash
  reliability : Reliability

inductive ResidualTruth where
  | unfilled | filled
  deriving DecidableEq, Repr, Fintype

inductive ObservationValue where
  | passingWitness
  | recordedMismatch
  | inconclusive
  deriving DecidableEq, Repr, Fintype

inductive CostBucket where
  | low | medium | high | overBudget
  deriving DecidableEq, Repr, Fintype

/-- The first-slice likelihood induced by an instrument's reliability. -/
def instrumentLikelihood (instrument : Instrument) : ResidualTruth → ObservationValue → ℝ
  | .filled, .passingWitness => instrument.reliability.probability
  | .filled, .recordedMismatch => 1 - instrument.reliability.probability
  | .unfilled, .passingWitness => 1 - instrument.reliability.probability
  | .unfilled, .recordedMismatch => instrument.reliability.probability
  | _, .inconclusive => 0

/-- Bayes update of the probability that one residual is filled. -/
noncomputable def bayesFill (instrument : Instrument) (observed : ObservationValue)
    (prior : ℚ) : ℝ :=
  let yes := instrumentLikelihood instrument .filled observed * prior
  let no := instrumentLikelihood instrument .unfilled observed * (1 - prior)
  yes / (yes + no)

inductive EvidenceProvenance where
  | independentReplay (receipt : ContentHash)
  | externalJudgment (receipt : ContentHash)
  | authorAssertion
  deriving DecidableEq, Repr

structure ResidualObservation where
  residual : ResidualId
  instrument : Instrument
  value : ObservationValue
  artifactRevision : Revision
  author : Identity
  judge : Identity
  evidence : EvidenceProvenance
  cost : CostBucket

/-- The deciding evidence is independent; replaying author-written code is allowed. -/
def JudgeIndependent (o : ResidualObservation) : Prop :=
  o.author ≠ o.judge ∧ o.evidence ≠ .authorAssertion

structure Breadcrumb where
  prior : LifecycleState
  observation : ResidualObservation
  posterior : LifecycleState
  accountHash : ContentHash
  hazelReceipt : ContentHash

inductive LifecycleAction where
  | attemptFill (residual : ResidualId)
  | returnToOperator (residual : ResidualId) (question : String)
  deriving DecidableEq, Repr

structure EnactmentEvidence where
  selected : LifecycleAction
  enacted : LifecycleAction
  groundedCommit : Revision
  artifactRevision : Revision
  deriving DecidableEq, Repr

/-- Each terminal case retains its ending state; exhaustion is not filling. -/
inductive LifecycleOutcome where
  | residualFilled (residual : ResidualId) (breadcrumb : Breadcrumb)
  | operatorReturn (residual : ResidualId) (question : String) (state : LifecycleState)
  | fuelExhausted (state : LifecycleState)

/-- Finite carriers and the A/B/C/D/E data supplied to a generic turn. -/
structure LifecycleTurnCarriers (S U O : Type*) [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] (H : Nat) where
  stateOf : LifecycleState → S
  actionOf : LifecycleAction → U
  observationOf : ResidualObservation → O
  truthOf : LifecycleState → ResidualId → ResidualTruth
  trial : Trial S O U H

/-- Runtime facts retained at the adapter boundary.

`selectedAction` is decoded from the immutable selection-boundary record;
`enactedAction` and `enactmentEvidence` are decoded independently from the
enactment/close record.  The checker, not the click producer, performs both
decodings.  Supplying both sides in one unchecked record proves nothing. -/
structure LifecycleClickRecord (S U O : Type*) (nP nS nO nU H : Nat) where
  publication : LiveFieldPublication
  liveClick : LiveField.ClickRecord Unit
  reading : MissionReading
  before : LifecycleState
  selectedAction : LifecycleAction
  observation : ResidualObservation
  after : LifecycleState
  outcome : LifecycleOutcome
  enactedAction : LifecycleAction
  enactmentEvidence : EnactmentEvidence
  groundedCommit : Revision
  measuredTokenCost : Tokens
  authorTokenCost : Tokens
  judgeTokenCost : Tokens
  instrumentTokenCost : Tokens
  step : Fin (H + 1)
  policy : Fin nP
  stateIndex : S → Fin nS
  actionIndex : U → Fin nU
  observationIndex : O → Fin nO
  policyOf : Fin nP → Policy U H
  trialRecord : TrialRecord nP nS nO nU H

/-- Fill beliefs are probabilities. -/
def FillBeliefsBounded (state : LifecycleState) : Prop :=
  ∀ residual, 0 ≤ state.fillBelief residual ∧ state.fillBelief residual ≤ 1

/-- The lifecycle posterior is the instrument-induced Bayes update. -/
def FillBeliefTransition (before after : LifecycleState)
    (observation : ResidualObservation) : Prop :=
  0 < instrumentLikelihood observation.instrument .filled observation.value *
      before.fillBelief observation.residual +
    instrumentLikelihood observation.instrument .unfilled observation.value *
      (1 - before.fillBelief observation.residual) ∧
  (after.fillBelief observation.residual : ℝ) =
      bayesFill observation.instrument observation.value
        (before.fillBelief observation.residual) ∧
  ∀ residual, residual ≠ observation.residual →
    after.fillBelief residual = before.fillBelief residual

def Breadcrumb.Valid (breadcrumb : Breadcrumb) : Prop :=
  FillBeliefsBounded breadcrumb.prior ∧ FillBeliefsBounded breadcrumb.posterior ∧
    FillBeliefTransition breadcrumb.prior breadcrumb.posterior breadcrumb.observation

/-- The outcome is exactly the close record for this observation and ending state. -/
def OutcomeMatches (click : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  (∃ residual breadcrumb,
      click.outcome = .residualFilled residual breadcrumb ∧
      residual = click.observation.residual ∧
      breadcrumb.prior = click.before ∧ breadcrumb.posterior = click.after ∧
      breadcrumb.observation = click.observation ∧ breadcrumb.Valid) ∨
  (∃ residual question,
      click.outcome = .operatorReturn residual question click.after) ∨
  click.outcome = .fuelExhausted click.after

/-- The measured cost includes authoring, judging, and running the instrument. -/
def StepCostValid (click : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  click.measuredTokenCost =
    click.authorTokenCost + click.judgeTokenCost + click.instrumentTokenCost

/-- Fuel accounting and exhaustion semantics for one attempted step. -/
def FuelTransition (click : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  (click.measuredTokenCost ≤ click.before.fuel.tokens →
    click.after.fuel.tokens = click.before.fuel.tokens - click.measuredTokenCost) ∧
  (click.outcome = .fuelExhausted click.after ↔
    click.before.fuel.tokens < click.measuredTokenCost) ∧
  (click.outcome = .fuelExhausted click.after →
    ∀ residual, click.after.fillBelief residual = click.before.fillBelief residual)

/-- A record step is the supplied generic trial at the lifecycle image points. -/
def RecordRepresentsTrial {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU : Nat} (carriers : LifecycleTurnCarriers S U O H)
    (click : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  ∃ record received,
    Function.Bijective click.stateIndex ∧
    Function.Bijective click.actionIndex ∧
    Function.Bijective click.observationIndex ∧
    Function.Bijective click.policyOf ∧
    click.trialRecord.step click.step = some record ∧
    click.trialRecord.rcv click.step = some received ∧
    record.obs = click.observationIndex (carriers.observationOf click.observation) ∧
    received = .said record.obs ∧
    record.action = some (click.actionIndex (carriers.actionOf click.selectedAction)) ∧
    (∀ state observation,
      record.A (click.stateIndex (carriers.stateOf state))
          (click.observationIndex (carriers.observationOf observation)) =
        carriers.trial.gen.model.A (carriers.stateOf state)
          (carriers.observationOf observation)) ∧
    (∀ state action next,
      record.B (click.actionIndex (carriers.actionOf action))
          (click.stateIndex (carriers.stateOf state))
          (click.stateIndex (carriers.stateOf next)) =
        carriers.trial.gen.model.B (carriers.actionOf action)
          (carriers.stateOf state) (carriers.stateOf next)) ∧
    (∀ state,
      record.D (click.stateIndex (carriers.stateOf state)) =
        carriers.trial.gen.model.q₀ (carriers.stateOf state)) ∧
    (∀ t observation,
      record.C t (click.observationIndex (carriers.observationOf observation)) =
        carriers.trial.gen.C.mass t.val (carriers.observationOf observation)) ∧
    (∀ policy,
      (record.E policy).value = carriers.trial.gen.E.weight (click.policyOf policy)) ∧
    (∀ policy t,
      record.policy policy t = click.actionIndex ((click.policyOf policy) t)) ∧
    (∃ prior posterior,
      record.priorUnder click.policy = some prior ∧
      record.belief click.policy = some posterior ∧
      prior (click.stateIndex (carriers.stateOf click.before)) =
        click.before.fillBelief click.observation.residual ∧
      posterior (click.stateIndex (carriers.stateOf click.after)) =
        click.after.fillBelief click.observation.residual)

/-- At every represented lifecycle point, A is the named instrument likelihood. -/
def InstrumentLikelihoodCorrespondence {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H : Nat} (carriers : LifecycleTurnCarriers S U O H) : Prop :=
  ∀ state (observation : ResidualObservation),
    carriers.trial.gen.model.A (carriers.stateOf state)
        (carriers.observationOf observation) =
      instrumentLikelihood observation.instrument
        (carriers.truthOf state observation.residual) observation.value

/-- A click is an instance only through checked source, carrier, record and enactment facts. -/
structure LifecycleTurnInstance {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU : Nat} (carriers : LifecycleTurnCarriers S U O H)
    (click : LifecycleClickRecord S U O nP nS nO nU H) (ε : ℝ) : Prop where
  sourceFresh : ∃ live, click.liveClick.selectedSource = some live ∧
    click.reading.FreshFor live
  liveField : RunsAgainstLiveField click.publication click.liveClick
  readingStartsState : click.reading = click.before.reading
  beliefsBeforeBounded : FillBeliefsBounded click.before
  beliefsAfterBounded : FillBeliefsBounded click.after
  likelihoodFromInstrument : InstrumentLikelihoodCorrespondence carriers
  recordRepresentsTrial : RecordRepresentsTrial carriers click
  genericRecordValid : click.trialRecord.Valid ε
  beliefTransition : FillBeliefTransition click.before click.after click.observation
  outcomeMatches : OutcomeMatches click
  selectionEnacted : click.selectedAction = click.enactedAction
  enactmentEvidenceRetained :
    click.enactmentEvidence.selected = click.selectedAction ∧
    click.enactmentEvidence.enacted = click.enactedAction ∧
    click.enactmentEvidence.groundedCommit = click.groundedCommit ∧
    click.enactmentEvidence.artifactRevision = click.observation.artifactRevision
  evidenceBindsArtifact : click.observation.artifactRevision = click.groundedCommit
  decidingEvidenceIndependent : JudgeIndependent click.observation
  costValid : StepCostValid click
  fuelTransition : FuelTransition click
  phaseMove : LegalPhaseMove click.before.phase click.after.phase

/-! Properties to be proved, with negative witnesses, in L3. -/

def AuthorObservationCannotDecide (decides : ResidualObservation → Prop) : Prop :=
  ∀ o, (o.author = o.judge ∨ o.evidence = .authorAssertion) → ¬ decides o

/-- Reachability through a relation which records each step's measured cost. -/
inductive ReachesIn
    (advance : LifecycleState → Tokens → LifecycleState → Prop) :
    Nat → LifecycleState → LifecycleState → Prop where
  | zero (state) : ReachesIn advance 0 state state
  | succ {n before middle after cost} :
      advance before cost middle → ReachesIn advance n middle after →
      ReachesIn advance (n + 1) before after

/-- Positive-cost transitions exhaust or halt within the initial token bound. -/
def StepLoopTerminates
    (advance : LifecycleState → Tokens → LifecycleState → Prop)
    (halts : LifecycleState → Tokens → LifecycleState → LifecycleOutcome → Prop) : Prop :=
  (∀ before cost after, advance before cost after →
    0 < cost ∧ cost ≤ before.fuel.tokens ∧
      after.fuel.tokens = before.fuel.tokens - cost) ∧
  (∀ before cost after outcome, halts before cost after outcome →
    0 < cost ∧
    (outcome = .fuelExhausted after ↔ before.fuel.tokens < cost) ∧
    (outcome = .fuelExhausted after →
      ∀ residual, after.fillBelief residual = before.fillBelief residual)) ∧
  ∀ initial, ∃ n, n ≤ initial.fuel.tokens ∧
    ∃ before cost after outcome, ReachesIn advance n initial before ∧
      halts before cost after outcome

def SplitWithoutObservationPreservesBelief
    (split : LifecycleState → ResidualId → List Residual → LifecycleState) : Prop :=
  ∀ state parent children id,
    (split state parent children).fillBelief id = state.fillBelief id

def RefusesStaleReading (accepted : MissionReading → SourcePin → Prop) : Prop :=
  ∀ reading live, ¬ reading.FreshFor live → ¬ accepted reading live

def OperatorResidualOnlyReturns
    (steps : LifecycleState → LifecycleAction → LifecycleOutcome → Prop) : Prop :=
  ∀ state residual action outcome,
    residual ∈ state.residuals → residual.resolver = .operator →
    (action = .attemptFill residual.id ∨
      ∃ question, action = .returnToOperator residual.id question) →
    (action ≠ .attemptFill residual.id ∧
      (steps state action outcome →
        ∃ question ending, outcome = .operatorReturn residual.id question ending))

def ConformingClickRunsAgainstLiveField
    (conforms : ∀ {S U O nP nS nO nU H},
      LifecycleClickRecord S U O nP nS nO nU H → Prop) : Prop :=
  ∀ {S U O nP nS nO nU H} (click : LifecycleClickRecord S U O nP nS nO nU H),
    conforms click → RunsAgainstLiveField click.publication click.liveClick

end DarkTower.WarMachine.LifecycleTurn
