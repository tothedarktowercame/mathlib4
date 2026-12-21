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

inductive ObservationValue where
  | passingWitness
  | recordedMismatch
  | inconclusive
  deriving DecidableEq, Repr, Fintype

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
  stateCode : S → String
  actionCode : U → String
  observationCode : O → String
  A : S → O → ℝ
  B : U → S → S → ℝ
  C : Nat → O → ℝ
  D : S → ℝ
  E : Policy U H → ℝ
  trial : Trial S O U H
  trialA : trial.gen.model.A = A
  trialB : trial.gen.model.B = B
  trialC : trial.gen.C.mass = C
  trialD : trial.gen.model.q₀ = D
  trialE : ∀ policy, trial.gen.E.weight policy = E policy

/-- Runtime facts retained at the adapter boundary. -/
structure LifecycleClickRecord (nP nS nO nU H : Nat) where
  publication : LiveFieldPublication
  liveClick : LiveField.ClickRecord Unit
  reading : MissionReading
  before : LifecycleState
  action : LifecycleAction
  observation : ResidualObservation
  after : LifecycleState
  outcome : LifecycleOutcome
  enactedAction : LifecycleAction
  enactmentEvidence : ContentHash
  recordedStateCode : String
  recordedActionCode : String
  recordedObservationCode : String
  trialRecord : TrialRecord nP nS nO nU H

/-- A click is an instance only through checked source, carrier, record and enactment facts. -/
structure LifecycleTurnInstance {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU : Nat} (carriers : LifecycleTurnCarriers S U O H)
    (click : LifecycleClickRecord nP nS nO nU H) (ε : ℝ) : Prop where
  sourceFresh : ∃ live, click.liveClick.selectedSource = some live ∧
    click.reading.FreshFor live
  liveField : RunsAgainstLiveField click.publication click.liveClick
  stateCorrespondence : carriers.stateCode (carriers.stateOf click.before) =
    click.recordedStateCode
  actionCorrespondence : carriers.actionCode (carriers.actionOf click.action) =
    click.recordedActionCode
  observationCorrespondence :
    carriers.observationCode (carriers.observationOf click.observation) =
      click.recordedObservationCode
  genericRecordValid : click.trialRecord.Valid ε
  enactmentBound : click.action = click.enactedAction
  evidenceBindsRevision : click.observation.artifactRevision = click.observation.instrument.revision
  decidingEvidenceIndependent : JudgeIndependent click.observation

/-! Properties to be proved, with negative witnesses, in L3. -/

def AuthorObservationCannotDecide (decides : ResidualObservation → Prop) : Prop :=
  ∀ o, (o.author = o.judge ∨ o.evidence = .authorAssertion) → ¬ decides o

def StepLoopTerminates (runs : Fuel → LifecycleOutcome → Prop) : Prop :=
  ∀ fuel, ∃! outcome, runs fuel outcome

def FuelExhaustionIsNotFilled : Prop :=
  ∀ state residual breadcrumb,
    LifecycleOutcome.fuelExhausted state ≠ .residualFilled residual breadcrumb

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
    steps state action outcome →
    ∃ question ending, outcome = .operatorReturn residual.id question ending

def ConformingClickRunsAgainstLiveField
    (conforms : ∀ {nP nS nO nU H}, LifecycleClickRecord nP nS nO nU H → Prop) : Prop :=
  ∀ {nP nS nO nU H} (click : LifecycleClickRecord nP nS nO nU H),
    conforms click → RunsAgainstLiveField click.publication click.liveClick

end DarkTower.WarMachine.LifecycleTurn
