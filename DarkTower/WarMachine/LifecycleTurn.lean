import DarkTower.AIF.RunRecord
import DarkTower.AIF.Stopping
import DarkTower.AIF.LikelihoodPrecision
import DarkTower.WarMachine.LiveField

/-! # The lifecycle-click adapter

The hidden state is whether a claim holds. `LifecycleState` is the agent's
belief record, not hidden state. Cost is a finite observation component.
`ResolutionThreshold` is owned data. The entropy stopping test in `AIF.Stopping`
is the corresponding generic notion; L2 must state their connection.
-/

namespace DarkTower.WarMachine.LifecycleTurn
open DarkTower.AIF DarkTower.WarMachine.LiveField

abbrev Identity := String
abbrev ResidualId := String
abbrev Revision := String
abbrev Tokens := Nat

structure MissionReading where
  source : SourcePin
  contentHash : String
  receiptHash : String
  deriving DecidableEq, Repr

def MissionReading.FreshFor (r : MissionReading) (live : SourcePin) : Prop :=
  r.source = live ∧ r.contentHash = live.sha256

inductive Resolver where | operator | agent (identity : Identity)
  deriving DecidableEq, Repr
inductive LifecyclePhase where | identify | map | derive | argue | verify | instantiate | document
  deriving DecidableEq, Repr, Fintype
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

inductive ResidualKind where
  | executableWitnessOrRecordedMismatch (claim : String)
  deriving DecidableEq, Repr
structure Residual where
  id : ResidualId
  kind : ResidualKind
  resolver : Resolver
  deriving DecidableEq, Repr
structure Fuel where tokens : Tokens deriving DecidableEq, Repr
structure ResolutionThreshold where
  owner : Identity
  value : ℚ
  aboveHalf : 1/2 < value
  belowOne : value < 1
structure LifecycleState where
  reading : MissionReading
  phase : LifecyclePhase
  residuals : List Residual
  claimBelief : ResidualId → ℚ
  threshold : ResolutionThreshold
  breadcrumbs : List String
  fuel : Fuel

structure Reliability where
  probability : ℚ
  informative : 1/2 < probability
  atMostOne : probability ≤ 1
structure Instrument where
  modality : String
  revision : Revision
  codeHash : String
  reliability : Reliability
inductive ClaimTruth where | holds | fails deriving DecidableEq, Repr, Fintype
inductive Probe where | probed | notProbed deriving DecidableEq, Repr, Fintype
inductive ObservationValue where | passingWitness | recordedMismatch
  deriving DecidableEq, Repr, Fintype
inductive CostBucket where | low | medium | high | overBudget
  deriving DecidableEq, Repr, Fintype

def instrumentLikelihood (i : Instrument) : ClaimTruth → ObservationValue → ℝ
  | .holds, .passingWitness => i.reliability.probability
  | .holds, .recordedMismatch => 1-i.reliability.probability
  | .fails, .passingWitness => 1-i.reliability.probability
  | .fails, .recordedMismatch => i.reliability.probability

noncomputable def bayesClaim (i : Instrument) (v : ObservationValue) (prior : ℚ) : ℝ :=
  let yes := instrumentLikelihood i .holds v * prior
  let no := instrumentLikelihood i .fails v * (1-prior)
  yes / (yes+no)

inductive EvidenceProvenance where
  | independentReplay (receipt : String) | externalJudgment (receipt : String) | authorAssertion
  deriving DecidableEq, Repr
structure ResidualObservation where
  residual : ResidualId
  instrument : Instrument
  value : ObservationValue
  cost : CostBucket
  artifactRevision : Revision
  author : Identity
  judge : Identity
  evidence : EvidenceProvenance
def JudgeIndependent (o : ResidualObservation) : Prop :=
  o.author ≠ o.judge ∧ o.evidence ≠ .authorAssertion
inductive ClickReceived where
  | observed (observation : ResidualObservation)
  | nothing (cost : CostBucket)

structure Breadcrumb where
  prior : LifecycleState
  observation : ResidualObservation
  posterior : LifecycleState
  accountHash : String
  hazelReceipt : String

/-- A half-open citation into the pinned mission reading. -/
structure ReadingSpan where
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

/-- One local action actually considered before returning, with the residual
it addressed and the stated reason it cannot settle that residual. -/
structure ConsideredLocalAction where
  residual : ResidualId
  action : String
  insufficientReason : String
  deriving DecidableEq, Repr

inductive OperatorReturnGround where
  | operatorReserved
  | localStepsInsufficient (considered : List ConsideredLocalAction)
  deriving DecidableEq, Repr

/-- The evidence-bearing request delivered to the operator. -/
structure OperatorReturnRequest where
  question : String
  readingHash : String
  citedSpans : List ReadingSpan
  ground : OperatorReturnGround
  deriving DecidableEq, Repr

inductive LifecycleAction where
  | attemptFill (residual : ResidualId)
  | returnToOperator (residual : ResidualId) (request : OperatorReturnRequest)
  deriving DecidableEq, Repr
def LifecycleAction.residual : LifecycleAction → ResidualId
  | .attemptFill id | .returnToOperator id _ => id
structure EnactmentEvidence where
  selected : LifecycleAction
  enacted : LifecycleAction
  groundedCommit : Revision
  artifactRevision : Option Revision
  deriving DecidableEq, Repr
inductive LifecycleOutcome where
  | residualResolved (residual : ResidualId) (breadcrumb : Breadcrumb)
  | residualObserved (residual : ResidualId) (breadcrumb : Breadcrumb)
  | operatorReturn (residual : ResidualId) (request : OperatorReturnRequest) (state : LifecycleState)
  | fuelExhausted (state : LifecycleState)

/-- Adapter-checkable validity of a return.  The adapter checks the nonempty
question and citations, that every half-open citation has `startByte < endByte`,
the pinned-reading hash, resolver agreement for an operator-reserved residual,
and the nonempty residual-specific considered action/reason data for local
insufficiency. `MissionReading` carries no content length, so this predicate
cannot additionally check that a citation ends within the reading. -/
def OperatorReturnValid (reading : MissionReading) (residual : Residual)
    (request : OperatorReturnRequest) : Prop :=
  request.question ≠ "" ∧ request.readingHash = reading.contentHash ∧
  request.citedSpans ≠ [] ∧ (∀ span ∈ request.citedSpans, span.startByte < span.endByte) ∧
  match request.ground with
    | .operatorReserved => residual.resolver = .operator
    | .localStepsInsufficient considered => considered ≠ [] ∧
        ∀ item ∈ considered, item.residual = residual.id ∧
          item.action ≠ "" ∧ item.insufficientReason ≠ ""

/-- Instance-level model obligation, not an adapter attestation: the generic
EFE of returning is no greater than the EFE of each named local attempt. -/
def LocalReturnEFEObligation (request : OperatorReturnRequest) (returnEFE : EReal)
    (attemptEFE : ConsideredLocalAction → EReal) : Prop :=
  match request.ground with
  | .operatorReserved => True
  | .localStepsInsufficient considered => ∀ item ∈ considered, returnEFE ≤ attemptEFE item

def ClaimBeliefsBounded (s : LifecycleState) : Prop :=
  ∀ id, 0 ≤ s.claimBelief id ∧ s.claimBelief id ≤ 1
def Resolved (τ b : ℚ) : Prop := τ ≤ b ∨ b ≤ 1-τ
def BeliefsUnchanged (a b : LifecycleState) : Prop := ∀ id, b.claimBelief id = a.claimBelief id
def ClaimBeliefTransition (a b : LifecycleState) (o : ResidualObservation) : Prop :=
  0 < instrumentLikelihood o.instrument .holds o.value * a.claimBelief o.residual +
      instrumentLikelihood o.instrument .fails o.value * (1-a.claimBelief o.residual) ∧
  (b.claimBelief o.residual : ℝ) = bayesClaim o.instrument o.value (a.claimBelief o.residual) ∧
  ∀ id, id ≠ o.residual → b.claimBelief id = a.claimBelief id
def Breadcrumb.Valid (b : Breadcrumb) : Prop :=
  ClaimBeliefsBounded b.prior ∧ ClaimBeliefsBounded b.posterior ∧
  ClaimBeliefTransition b.prior b.posterior b.observation

structure LifecycleClickFacts where
  publication : LiveFieldPublication
  liveClick : LiveField.ClickRecord Unit
  reading : MissionReading
  before : LifecycleState
  selectedAction : LifecycleAction
  received : ClickReceived
  after : LifecycleState
  outcome : LifecycleOutcome
  enactedAction : LifecycleAction
  enactmentEvidence : EnactmentEvidence
  groundedCommit : Revision
  /-- Measured when the step ran; declared estimate when it did not. -/
  stepTokenCost : Tokens
  authorTokenCost : Tokens
  judgeTokenCost : Tokens
  instrumentTokenCost : Tokens

def StepCostValid (c : LifecycleClickFacts) : Prop :=
  c.stepTokenCost = c.authorTokenCost+c.judgeTokenCost+c.instrumentTokenCost
def BoundaryValid (c : LifecycleClickFacts) : Prop :=
  c.reading = c.before.reading ∧ LegalPhaseMove c.before.phase c.after.phase ∧
  c.selectedAction = c.enactedAction ∧ c.enactmentEvidence.selected = c.selectedAction ∧
  c.enactmentEvidence.enacted = c.enactedAction ∧
  c.enactmentEvidence.groundedCommit = c.groundedCommit ∧
  match c.received with
  | .observed o => c.enactmentEvidence.artifactRevision = some o.artifactRevision ∧
      o.artifactRevision = c.groundedCommit ∧ JudgeIndependent o ∧
      -- an observation is only ever of the residual the click set out to fill,
      -- and that residual is not one reserved to the operator
      c.selectedAction = .attemptFill o.residual ∧
      ∃ r ∈ c.before.residuals, r.id = o.residual ∧ r.resolver ≠ .operator
  | .nothing _ => c.enactmentEvidence.artifactRevision = none

def ObservedObligations (c : LifecycleClickFacts) (id : ResidualId)
    (b : Breadcrumb) : Prop :=
  ∃ o, c.received = .observed o ∧ id = o.residual ∧ b.prior = c.before ∧
    b.posterior = c.after ∧ b.observation = o ∧ b.Valid ∧
    0 < c.stepTokenCost ∧ c.stepTokenCost ≤ c.before.fuel.tokens ∧
    c.after.fuel.tokens = c.before.fuel.tokens-c.stepTokenCost

def OutcomeObligations (c : LifecycleClickFacts) : Prop :=
  match c.outcome with
  | .residualResolved id b => ObservedObligations c id b ∧
      Resolved c.after.threshold.value (c.after.claimBelief id)
  | .residualObserved id b => ObservedObligations c id b ∧
      ¬ Resolved c.after.threshold.value (c.after.claimBelief id)
  | .operatorReturn id request state => (∃ cost, c.received = .nothing cost) ∧ c.after = state ∧
      c.selectedAction = .returnToOperator id request ∧
      (∃ residual ∈ c.before.residuals, residual.id = id ∧
        OperatorReturnValid c.reading residual request) ∧
      BeliefsUnchanged c.before c.after ∧ c.after.fuel.tokens = c.before.fuel.tokens
  | .fuelExhausted state => (∃ cost, c.received = .nothing cost) ∧ c.after = state ∧
      c.before.fuel.tokens < c.stepTokenCost ∧ BeliefsUnchanged c.before c.after ∧
      c.after.fuel.tokens = c.before.fuel.tokens

def AdapterConsistent (c : LifecycleClickFacts) : Prop :=
  (∃ live, c.liveClick.selectedSource = some live ∧ c.reading.FreshFor live) ∧
  RunsAgainstLiveField c.publication c.liveClick ∧ ClaimBeliefsBounded c.before ∧
  ClaimBeliefsBounded c.after ∧ StepCostValid c ∧ BoundaryValid c ∧ OutcomeObligations c

structure LifecycleTurnCarriers (S U O : Type*) [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] (H : Nat) where
  truthState : ClaimTruth → Probe → S
  truthState_injective : Function.Injective fun p : ClaimTruth × Probe => truthState p.1 p.2
  actionOf : LifecycleAction → U
  observedOf : Option ObservationValue → CostBucket → O
  observedOf_injective : Function.Injective fun p : Option ObservationValue × CostBucket =>
    observedOf p.1 p.2
  attemptCostMass : CostBucket → ℚ
  attemptCostMass_nonneg : ∀ c, 0 ≤ attemptCostMass c
  attemptCostMass_sum : ∑ c, attemptCostMass c = 1
  returnCostMass : CostBucket → ℚ
  returnCostMass_nonneg : ∀ c, 0 ≤ returnCostMass c
  returnCostMass_sum : ∑ c, returnCostMass c = 1
  trial : Trial S O U H

def adapterLikelihood (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (truth : ClaimTruth) (probe : Probe) (value : Option ObservationValue)
    (cost : CostBucket) : ℝ :=
  match probe, value with
  | .probed, some observed => instrumentLikelihood instrument truth observed * attemptCostMass cost
  | .probed, none => 0
  | .notProbed, none => returnCostMass cost
  | .notProbed, some _ => 0

def InstrumentLikelihoodCorrespondence {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] {H}
    (x : LifecycleTurnCarriers S U O H) (i : Instrument) : Prop :=
  ∀ truth probe value cost,
    x.trial.gen.model.A (x.truthState truth probe) (x.observedOf value cost) =
      adapterLikelihood i x.attemptCostMass x.returnCostMass truth probe value cost

structure LifecycleClickRecord (S U O : Type*) (nP nS nO nU H : Nat) where
  facts : LifecycleClickFacts
  step : Fin (H+1)
  policy : Fin nP
  stateIndex : S → Fin nS
  actionIndex : U → Fin nU
  observationIndex : O → Fin nO
  policyOf : Fin nP → Policy U H
  trialRecord : TrialRecord nP nS nO nU H

def RecordRepresentsTrial {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (x : LifecycleTurnCarriers S U O H)
    (c : LifecycleClickRecord S U O nP nS nO nU H) : Prop :=
  ∃ r received, Function.Bijective c.stateIndex ∧ Function.Bijective c.actionIndex ∧
    Function.Bijective c.observationIndex ∧ Function.Bijective c.policyOf ∧
    c.trialRecord.step c.step = some r ∧ c.trialRecord.rcv c.step = some received ∧
    r.action = some (c.actionIndex (x.actionOf c.facts.selectedAction)) ∧
    (∀ t probe v k, r.A (c.stateIndex (x.truthState t probe))
      (c.observationIndex (x.observedOf v k)) =
      x.trial.gen.model.A (x.truthState t probe) (x.observedOf v k)) ∧
    (∀ t probe a t' probe', r.B (c.actionIndex (x.actionOf a))
      (c.stateIndex (x.truthState t probe)) (c.stateIndex (x.truthState t' probe')) =
      x.trial.gen.model.B (x.actionOf a) (x.truthState t probe) (x.truthState t' probe')) ∧
    (∀ t probe, r.D (c.stateIndex (x.truthState t probe)) =
      x.trial.gen.model.q₀ (x.truthState t probe)) ∧
    (∀ n v k, r.C n (c.observationIndex (x.observedOf v k)) =
      x.trial.gen.C.mass n.val (x.observedOf v k)) ∧
    (∀ p, (r.E p).value = x.trial.gen.E.weight (c.policyOf p)) ∧
    (∀ p n, r.policy p n = c.actionIndex ((c.policyOf p) n)) ∧
    match c.facts.received with
    | .observed o => r.obs = c.observationIndex (x.observedOf (some o.value) o.cost) ∧
        received = .said r.obs ∧ ∃ prior posterior,
        r.priorUnder c.policy = some prior ∧ r.belief c.policy = some posterior ∧
        prior (c.stateIndex (x.truthState .holds .notProbed)) =
          c.facts.before.claimBelief o.residual ∧
        posterior (c.stateIndex (x.truthState .holds .probed)) =
          c.facts.after.claimBelief o.residual
    | .nothing cost => r.obs = c.observationIndex (x.observedOf none cost) ∧
        received = .said r.obs ∧ ∃ prior posterior,
        r.priorUnder c.policy = some prior ∧ r.belief c.policy = some posterior ∧ prior = posterior ∧
        prior (c.stateIndex (x.truthState .holds .notProbed)) =
          c.facts.before.claimBelief c.facts.selectedAction.residual ∧
        posterior (c.stateIndex (x.truthState .holds .notProbed)) =
          c.facts.after.claimBelief c.facts.selectedAction.residual

structure LifecycleTurnInstance {S U O : Type*} [Fintype S] [DecidableEq S]
    [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O]
    {H nP nS nO nU} (x : LifecycleTurnCarriers S U O H)
    (c : LifecycleClickRecord S U O nP nS nO nU H) (ε : ℝ) : Prop where
  adapter : AdapterConsistent c.facts
  likelihood : ∀ o, c.facts.received = .observed o → InstrumentLikelihoodCorrespondence x o.instrument
  represents : RecordRepresentsTrial x c
  genericValid : c.trialRecord.Valid ε

def SplitWithoutObservationPreservesBelief
    (split : LifecycleState → ResidualId → List Residual → LifecycleState) : Prop :=
  ∀ s parent children id, (split s parent children).claimBelief id = s.claimBelief id
def RefusesStaleReading (accept : MissionReading → SourcePin → Prop) : Prop :=
  ∀ r live, ¬r.FreshFor live → ¬accept r live
def OperatorResidualOnlyReturns
    (step : LifecycleState → LifecycleAction → LifecycleOutcome → Prop) : Prop :=
  (∀ s r out, r ∈ s.residuals → r.resolver = .operator → ¬step s (.attemptFill r.id) out) ∧
  (∀ s r request out, r ∈ s.residuals → r.resolver = .operator →
    step s (.returnToOperator r.id request) out →
      ∃ ending, out = .operatorReturn r.id request ending)
def ConformingClickRunsAgainstLiveField (conforms : LifecycleClickFacts → Prop) : Prop :=
  ∀ c, conforms c → RunsAgainstLiveField c.publication c.liveClick

/-! Properties 1 and 2 of the build plan (stated; to be proved in L3). -/

/-- The author's own observation cannot be the deciding evidence of a conforming click. -/
def AuthorObservationCannotDecide (conforms : LifecycleClickFacts → Prop) : Prop :=
  ∀ c o, conforms c → c.received = .observed o →
    o.author ≠ o.judge ∧ o.evidence ≠ .authorAssertion

/-- A run of conforming clicks, each starting where the last ended. -/
inductive ClickRun (conforms : LifecycleClickFacts → Prop) :
    LifecycleState → List LifecycleClickFacts → Prop where
  | nil (s) : ClickRun conforms s []
  | cons {s c rest} : conforms c → c.before = s → ClickRun conforms c.after rest →
      ClickRun conforms s (c :: rest)

def IsObserved (c : LifecycleClickFacts) : Prop := ∃ o, c.received = .observed o

/-- Fuel bounds the work: a run cannot contain more observing clicks than the tokens
it started with, and an exhausted click leaves every belief as it was. -/
def FuelBoundsTheRun (conforms : LifecycleClickFacts → Prop) : Prop :=
  (∀ s run, ClickRun conforms s run →
    ∀ observing : List LifecycleClickFacts, observing.Sublist run →
      (∀ c ∈ observing, IsObserved c) → observing.length ≤ s.fuel.tokens) ∧
  (∀ c state, conforms c → c.outcome = .fuelExhausted state → BeliefsUnchanged c.before c.after)

namespace Examples
def source : SourcePin := ⟨"mission", "hash"⟩
def reading : MissionReading := ⟨source, "hash", "receipt"⟩
def threshold : ResolutionThreshold := ⟨"joe", 4/5, by norm_num, by norm_num⟩
def operatorResidual : Residual := ⟨"r", .executableWitnessOrRecordedMismatch "claim", .operator⟩
def agentResidual : Residual := ⟨"r", .executableWitnessOrRecordedMismatch "claim", .agent "agent"⟩
def instrument (r : ℚ) (h : 1/2 < r) (h1 : r ≤ 1) : Instrument :=
  ⟨"test", "tool", "code", ⟨r,h,h1⟩⟩
def state (b : ℚ) (fuel : Nat) : LifecycleState :=
  ⟨reading,.verify,[operatorResidual],fun id => if id="r" then b else 0,threshold,[],⟨fuel⟩⟩
def obs (r : ℚ) (h : 1/2 < r) (h1 : r ≤ 1) : ResidualObservation :=
  ⟨"r",instrument r h h1,.passingWitness,.low,"commit","author","judge",.independentReplay "proof"⟩
def crumb (a b : LifecycleState) (o : ResidualObservation) : Breadcrumb := ⟨a,o,b,"a","h"⟩
def base (before after : LifecycleState) (received : ClickReceived) (out : LifecycleOutcome)
    (action : LifecycleAction) (cost : Nat) : LifecycleClickFacts :=
  ⟨LiveField.Examples.publication,LiveField.Examples.good,reading,before,action,received,after,out,action,
   ⟨action,action,"commit",match received with | .observed _ => some "commit" | .nothing _ => none⟩,
   "commit",cost,1,1,cost-2⟩

def resolvedClick : LifecycleClickFacts := by
  let a:=state (1/2) 10; let b:=state (9/10) 7
  let o:=obs (9/10) (by norm_num) (by norm_num)
  exact base a b (.observed o) (.residualResolved "r" (crumb a b o)) (.attemptFill "r") 3
def observedClick : LifecycleClickFacts := by
  let a:=state (1/2) 10; let b:=state (3/5) 7
  let o:=obs (3/5) (by norm_num) (by norm_num)
  exact base a b (.observed o) (.residualObserved "r" (crumb a b o)) (.attemptFill "r") 3
def reservedRequest : OperatorReturnRequest :=
  ⟨"Which external judgment settles r?", reading.contentHash, [⟨0, 4⟩], .operatorReserved⟩
def operatorClick := base (state (1/2) 10) (state (1/2) 10) (.nothing .low)
  (.operatorReturn "r" reservedRequest (state (1/2) 10))
  (.returnToOperator "r" reservedRequest) 3
def exhaustedClick := base (state (1/2) 2) (state (1/2) 2) (.nothing .low)
  (.fuelExhausted (state (1/2) 2)) (.attemptFill "r") 3

theorem example_resolved : OutcomeObligations resolvedClick := by
  simp [OutcomeObligations,resolvedClick,base,ObservedObligations,Breadcrumb.Valid,ClaimBeliefsBounded,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,Resolved,threshold]
  constructor
  · constructor
    · intro id; by_cases h : id = "r" <;> simp [h] <;> norm_num
    · constructor
      · intro id; by_cases h : id = "r" <;> simp [h] <;> norm_num
      · constructor
        · norm_num
        · constructor
          · norm_num
          · intro id h; simp [h]
  · norm_num
theorem example_observed : OutcomeObligations observedClick := by
  simp [OutcomeObligations,observedClick,base,ObservedObligations,Breadcrumb.Valid,ClaimBeliefsBounded,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,Resolved,threshold]
  constructor
  · constructor
    · intro id; by_cases h : id = "r" <;> simp [h] <;> norm_num
    · constructor
      · intro id; by_cases h : id = "r" <;> simp [h] <;> norm_num
      · constructor
        · norm_num
        · constructor
          · norm_num
          · intro id h; simp [h]
  · norm_num
theorem example_operator : OutcomeObligations operatorClick := by
  simp [OutcomeObligations, operatorClick, base, BeliefsUnchanged, state,
    operatorResidual, reservedRequest, OperatorReturnValid, reading]
theorem example_exhausted : OutcomeObligations exhaustedClick := by simp [OutcomeObligations,exhaustedClick,base,BeliefsUnchanged,state]

def badResolved := { resolvedClick with stepTokenCost := 11 }
def badObserved : LifecycleClickFacts := by
  let o := obs (3/5) (by norm_num) (by norm_num)
  exact { observedClick with outcome :=
    (LifecycleOutcome.residualResolved "r" (crumb (state (1/2) 10) (state (3/5) 7) o)) }
def badOperator := { operatorClick with received := .observed (obs (9/10) (by norm_num) (by norm_num)) }
def badExhausted :=
  { exhaustedClick with stepTokenCost := 2 }
theorem example_bad_resolved : ¬OutcomeObligations badResolved := by
  simp [OutcomeObligations,badResolved,resolvedClick,base,ObservedObligations,
    Breadcrumb.Valid,ClaimBeliefTransition,state,obs,instrument,crumb,threshold]
theorem example_bad_observed : ¬OutcomeObligations badObserved := by
  simp [OutcomeObligations,badObserved,observedClick,base,ObservedObligations,Breadcrumb.Valid,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,Resolved,threshold]
  intros
  norm_num
theorem example_bad_operator : ¬OutcomeObligations badOperator := by simp [OutcomeObligations,badOperator,operatorClick,base]
theorem example_bad_exhausted : ¬OutcomeObligations badExhausted := by
  simp [OutcomeObligations,badExhausted,exhaustedClick,base,BeliefsUnchanged,state]

def localRequest : OperatorReturnRequest :=
  ⟨"Which premise is available externally?", reading.contentHash, [⟨5, 9⟩],
    .localStepsInsufficient [⟨"r", "search local declarations", "no declaration proves the premise"⟩]⟩

theorem empty_question_invalid (request : OperatorReturnRequest)
    (h : request.question = "") : ¬OperatorReturnValid reading operatorResidual request := by
  simp [OperatorReturnValid, h]

theorem empty_cited_spans_invalid (request : OperatorReturnRequest)
    (h : request.citedSpans = []) : ¬OperatorReturnValid reading operatorResidual request := by
  simp [OperatorReturnValid, h]

theorem malformed_cited_span_invalid (request : OperatorReturnRequest)
    (span : ReadingSpan) (hmem : span ∈ request.citedSpans)
    (hmalformed : span.endByte ≤ span.startByte) :
    ¬OperatorReturnValid reading operatorResidual request := by
  intro hvalid
  exact Nat.not_lt_of_ge hmalformed (hvalid.2.2.2.1 span hmem)

theorem mismatched_reading_hash_invalid (request : OperatorReturnRequest)
    (h : request.readingHash ≠ reading.contentHash) :
    ¬OperatorReturnValid reading operatorResidual request := by
  simp [OperatorReturnValid, h]

theorem operatorReserved_wrong_resolver_invalid :
    ¬OperatorReturnValid reading agentResidual reservedRequest := by
  simp [OperatorReturnValid, reading, agentResidual, reservedRequest]

theorem localStepsInsufficient_empty_invalid :
    ¬OperatorReturnValid reading agentResidual
      ⟨"question", reading.contentHash, [⟨0, 1⟩], .localStepsInsufficient []⟩ := by
  simp [OperatorReturnValid]

theorem reserved_return_valid : OperatorReturnValid reading operatorResidual reservedRequest := by
  simp [OperatorReturnValid, reading, operatorResidual, reservedRequest]

theorem local_insufficiency_return_valid : OperatorReturnValid reading agentResidual localRequest := by
  simp [OperatorReturnValid, reading, agentResidual, localRequest]
end Examples
end DarkTower.WarMachine.LifecycleTurn
