import DarkTower.WarMachine.LifecycleHoleTypes
import DarkTower.AIF.RunRecord
import DarkTower.AIF.Stopping
import DarkTower.AIF.LikelihoodPrecision
import DarkTower.WarMachine.LiveField

/-! # The lifecycle-click adapter

The hidden state is whether a claim holds. `LifecycleState` is the agent's
belief record, not hidden state. Cost is a finite observation component.
`ResolutionThreshold` is owned data. The entropy stopping test in `AIF.Stopping`
is the corresponding generic notion; L2 must state their connection.

The current acceptance rule is `LifecycleClickModel.ModelAdapterConsistent`.
The former adapter, carrier, correspondence, record-representation, and
instance predicates were removed on 2026-12-21: no stock generic record could
meet them because action selection and the resulting reading occupy consecutive
record steps.
-/

namespace DarkTower.WarMachine.LifecycleClick
inductive Fault where
  | work | statement
  deriving DecidableEq

structure Diagnosis where
  fault : Fault
  judge : String
  receipt : String
  words : String
end DarkTower.WarMachine.LifecycleClick

namespace DarkTower.WarMachine.LifecycleTurn
open DarkTower.AIF DarkTower.WarMachine.LiveField
open DarkTower.WarMachine.LifecycleHole

abbrev HoleId := LifecycleHole.HoleId
abbrev Revision := String
abbrev Tokens := Nat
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

structure ResolutionThreshold where
  owner : Identity
  value : ℚ
  aboveHalf : 1/2 < value
  belowOne : value < 1
structure LifecycleState where
  reading : MissionReading
  phase : LifecyclePhase
  holes : List Hole
  claimBelief : HoleId → ℚ
  typingBelief : HoleId → ℚ
  threshold : ResolutionThreshold
  breadcrumbs : List String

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

structure HoleObservation where
  holeId : HoleId
  instrument : Instrument
  value : ObservationValue
  cost : CostBucket
  artifactRevision : Revision
  author : Identity
  judge : Identity
  evidence : EvidenceProvenance
def JudgeIndependent (o : HoleObservation) : Prop :=
  o.author ≠ o.judge ∧ o.evidence ≠ .authorAssertion
inductive ClickReceived where
  | observed (observation : HoleObservation)
  | nothing (cost : CostBucket)

def ClickReceived.payload : ClickReceived → Option ObservationValue × CostBucket
  | .observed o => (some o.value, o.cost)
  | .nothing cost => (none, cost)

structure Breadcrumb where
  prior : LifecycleState
  observation : HoleObservation
  posterior : LifecycleState
  accountHash : String
  hazelReceipt : String
  /-- A second reading on the final mismatch, kept with that observation. -/
  diagnosis : Option LifecycleClick.Diagnosis := none

/-- One local action actually considered before returning, with the hole
it addressed and the stated reason it cannot settle that hole. -/
structure ConsideredLocalAction where
  holeId : HoleId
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
  | typeHole (holeId : HoleId) (proposal : HoleStatement)
  | attemptFill (holeId : HoleId)
  | returnToOperator (holeId : HoleId) (request : OperatorReturnRequest)
  deriving DecidableEq, Repr
def LifecycleAction.holeId : LifecycleAction → HoleId
  | .typeHole id _ | .attemptFill id | .returnToOperator id _ => id
structure EnactmentEvidence where
  selected : LifecycleAction
  enacted : LifecycleAction
  groundedCommit : Revision
  artifactRevision : Option Revision
  deriving DecidableEq, Repr
inductive LifecycleOutcome where
  | holeTyped (holeId : HoleId) (breadcrumb : Breadcrumb)
  | typingObserved (holeId : HoleId) (breadcrumb : Breadcrumb)
  | holeFilled (holeId : HoleId) (breadcrumb : Breadcrumb)
  | holeObserved (holeId : HoleId) (breadcrumb : Breadcrumb)
  | operatorReturn (holeId : HoleId) (request : OperatorReturnRequest) (state : LifecycleState)

/-- Adapter-checkable validity of a return.  The adapter checks the nonempty
question and citations, that every half-open citation has `startByte < endByte`,
the pinned-reading hash, resolver agreement for an operator-reserved hole,
and the nonempty hole-specific considered action/reason data for local
insufficiency. `MissionReading` carries no content length, so this predicate
cannot additionally check that a citation ends within the reading. -/
def OperatorReturnValid (reading : MissionReading) (hole : Hole)
    (request : OperatorReturnRequest) : Prop :=
  request.question ≠ "" ∧ request.readingHash = reading.contentHash ∧
  request.citedSpans ≠ [] ∧ (∀ span ∈ request.citedSpans, span.startByte < span.endByte) ∧
  match request.ground with
    | .operatorReserved => hole.resolver = .operator
    | .localStepsInsufficient considered => considered ≠ [] ∧
        ∀ item ∈ considered, item.holeId = hole.id ∧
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
def TypingBeliefsBounded (s : LifecycleState) : Prop :=
  ∀ id, 0 ≤ s.typingBelief id ∧ s.typingBelief id ≤ 1
/-- Either end of the belief scale can settle the question. A settled
negative answer is not permission to type or fill a hole. -/
def Resolved (τ b : ℚ) : Prop := τ ≤ b ∨ b ≤ 1-τ
def BeliefsUnchanged (a b : LifecycleState) : Prop := ∀ id, b.claimBelief id = a.claimBelief id
def TypingBeliefsUnchanged (a b : LifecycleState) : Prop :=
  ∀ id, b.typingBelief id = a.typingBelief id
def ClaimBeliefTransition (a b : LifecycleState) (o : HoleObservation) : Prop :=
  0 < instrumentLikelihood o.instrument .holds o.value * a.claimBelief o.holeId +
      instrumentLikelihood o.instrument .fails o.value * (1-a.claimBelief o.holeId) ∧
  (b.claimBelief o.holeId : ℝ) = bayesClaim o.instrument o.value (a.claimBelief o.holeId) ∧
  ∀ id, id ≠ o.holeId → b.claimBelief id = a.claimBelief id
def Breadcrumb.Valid (b : Breadcrumb) : Prop :=
  ClaimBeliefsBounded b.prior ∧ ClaimBeliefsBounded b.posterior ∧
  ClaimBeliefTransition b.prior b.posterior b.observation

def TypingBeliefTransition (a b : LifecycleState) (o : HoleObservation) : Prop :=
  0 < instrumentLikelihood o.instrument .holds o.value * a.typingBelief o.holeId +
      instrumentLikelihood o.instrument .fails o.value * (1-a.typingBelief o.holeId) ∧
  (b.typingBelief o.holeId : ℝ) = bayesClaim o.instrument o.value (a.typingBelief o.holeId) ∧
  (∀ id, id ≠ o.holeId → b.typingBelief id = a.typingBelief id) ∧
  BeliefsUnchanged a b

def Breadcrumb.TypingValid (b : Breadcrumb) : Prop :=
  TypingBeliefsBounded b.prior ∧ TypingBeliefsBounded b.posterior ∧
  TypingBeliefTransition b.prior b.posterior b.observation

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
      ((c.selectedAction = .attemptFill o.holeId ∧
          ∃ r ∈ c.before.holes, r.id = o.holeId ∧ r.resolver ≠ .operator ∧
            ∃ statement, r.typing = .typed statement) ∨
        (∃ proposal, c.selectedAction = .typeHole o.holeId proposal ∧
          ∃ r ∈ c.before.holes, r.id = o.holeId ∧ r.resolver ≠ .operator ∧
            r.typing = .untyped))
  | .nothing _ => c.enactmentEvidence.artifactRevision = none

/-- An observed attempt is refused when every before-state hole with the
selected identity is untyped. -/
theorem untyped_hole_attempt_not_boundaryValid (c : LifecycleClickFacts)
    (id : HoleId) (o : HoleObservation)
    (_hselected : c.selectedAction = .attemptFill id)
    (hreceived : c.received = .observed o) (ho : o.holeId = id)
    (huntyped : ∀ hole ∈ c.before.holes, hole.id = id → hole.typing = .untyped) :
    ¬ BoundaryValid c := by
  intro hboundary
  have hobserved := hboundary.2.2.2.2.2.2
  rw [hreceived] at hobserved
  rcases hobserved with ⟨_, _, _, hattempt | htyping⟩
  · obtain ⟨haction, hole, hmem, hid, _, statement, htyped⟩ := hattempt
    have : hole.typing = .untyped := huntyped hole hmem (hid.trans ho)
    rw [this] at htyped
    cases htyped
  · obtain ⟨proposal, haction, -⟩ := htyping
    rw [_hselected] at haction
    cases haction

/-- Typing is refused when every before-state hole with the selected identity
is already typed or filled. -/
theorem unavailable_hole_typing_not_boundaryValid (c : LifecycleClickFacts)
    (id : HoleId) (proposal : HoleStatement) (o : HoleObservation)
    (hselected : c.selectedAction = .typeHole id proposal)
    (hreceived : c.received = .observed o) (ho : o.holeId = id)
    (hunavailable : ∀ hole ∈ c.before.holes, hole.id = id → hole.typing ≠ .untyped) :
    ¬ BoundaryValid c := by
  intro hboundary
  have hobserved := hboundary.2.2.2.2.2.2
  rw [hreceived] at hobserved
  rcases hobserved with ⟨_, _, _, hattempt | htyping⟩
  · rw [hselected] at hattempt
    cases hattempt.1
  · obtain ⟨other, haction, hole, hmem, hid, _, htyped⟩ := htyping
    rw [hselected] at haction
    injection haction
    exact hunavailable hole hmem (hid.trans ho) htyped

def ObservedObligations (c : LifecycleClickFacts) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, c.received = .observed o ∧ id = o.holeId ∧ b.prior = c.before ∧
    b.posterior = c.after ∧ b.observation = o ∧ b.Valid ∧
    0 < c.stepTokenCost ∧ c.selectedAction = .attemptFill id

def TypingObligations (c : LifecycleClickFacts) (id : HoleId)
    (b : Breadcrumb) : Prop :=
  ∃ o, c.received = .observed o ∧ id = o.holeId ∧ b.prior = c.before ∧
    b.posterior = c.after ∧ b.observation = o ∧ b.TypingValid ∧
    0 < c.stepTokenCost

/-- The fault note belongs to the judge of the final mismatch. -/
def _root_.DarkTower.WarMachine.LifecycleClick.Diagnosis.Valid
    (d : LifecycleClick.Diagnosis) (o : HoleObservation) : Prop :=
  o.value = .recordedMismatch ∧ d.judge = o.judge ∧ d.judge ≠ o.author ∧ d.receipt ≠ ""

-- Only statement fault supplies an additional reading. The same instrument
-- reads a mismatch on the typing, and the claim has its own single update.
def FillTyping (a b : HoleId → ℚ) (o : HoleObservation)
    (note : Option LifecycleClick.Diagnosis) : Prop :=
  (∀ d, note = some d → d.Valid o) ∧
  ∀ i, (b i : ℝ) = if i = o.holeId ∧ note.map (·.fault) = some .statement
    then bayesClaim o.instrument .recordedMismatch (a i) else (a i : ℝ)

/-- The row part of a successful attempt. The unsuccessful branch
keeps the previous holes verbatim. -/
def FilledRows (before after : List Hole) (id : HoleId) : Prop :=
  ∃ hole ∈ before, hole.id = id ∧ ∃ statement,
    hole.typing = .typed statement ∧
    after = before.map (fun current =>
      if current.id = id then { current with typing := .filled statement } else current)

def OutcomeObligations (c : LifecycleClickFacts) : Prop :=
  match c.outcome with
  | .holeTyped id b => TypingObligations c id b ∧
      b.observation.value = .passingWitness ∧
      ∃ proposal, c.selectedAction = .typeHole id proposal ∧
        ∃ hole ∈ c.before.holes, hole.id = id ∧ hole.typing = .untyped ∧
          c.after.holes = c.before.holes.map (fun current =>
            if current.id = id then { current with typing := .typed proposal } else current)
  | .typingObserved id b => TypingObligations c id b ∧
      b.observation.value = .recordedMismatch ∧
      (∃ proposal, c.selectedAction = .typeHole id proposal) ∧
      c.after.holes = c.before.holes
  | .holeFilled id b => ObservedObligations c id b ∧
      b.observation.value = .passingWitness ∧ FilledRows c.before.holes c.after.holes id ∧
      FillTyping c.before.typingBelief c.after.typingBelief b.observation b.diagnosis
  | .holeObserved id b => ObservedObligations c id b ∧
      b.observation.value = .recordedMismatch ∧ c.after.holes = c.before.holes ∧
      FillTyping c.before.typingBelief c.after.typingBelief b.observation b.diagnosis
  | .operatorReturn id request state => c.after = state ∧
      c.selectedAction = .returnToOperator id request ∧
      (∃ hole ∈ c.before.holes, hole.id = id ∧
        OperatorReturnValid c.reading hole request) ∧
      c.after.phase = c.before.phase ∧ c.after.holes = c.before.holes ∧
      (∃ cost, c.received = .nothing cost) ∧ TypingBeliefsUnchanged c.before c.after

theorem typing_outcome_claimBelief_unchanged (c : LifecycleClickFacts) (id : HoleId)
    (b : Breadcrumb)
    (houtcome : c.outcome = .holeTyped id b ∨ c.outcome = .typingObserved id b)
    (hvalid : OutcomeObligations c) : BeliefsUnchanged c.before c.after := by
  unfold OutcomeObligations at hvalid
  rcases houtcome with h | h <;> rw [h] at hvalid
  · obtain ⟨o, _, _, hp, hq, _, hv, _⟩ := hvalid.1
    rw [← hp, ← hq]
    exact hv.2.2.2.2.2
  · obtain ⟨o, _, _, hp, hq, _, hv, _⟩ := hvalid.1
    rw [← hp, ← hq]
    exact hv.2.2.2.2.2

theorem fill_outcome_typingBelief_unchanged (c : LifecycleClickFacts) (id : HoleId)
    (b : Breadcrumb)
    (houtcome : c.outcome = .holeFilled id b ∨ c.outcome = .holeObserved id b)
    (hvalid : OutcomeObligations c) (ordinary : b.diagnosis.map (·.fault) ≠ some .statement) :
    TypingBeliefsUnchanged c.before c.after := by
  unfold OutcomeObligations at hvalid
  rcases houtcome with h | h <;> rw [h] at hvalid
  all_goals
    intro i
    have eq := hvalid.2.2.2.2 i
    simp [ordinary] at eq
    exact_mod_cast eq

theorem fill_outcome_statementFault (c : LifecycleClickFacts) (id : HoleId)
    (b : Breadcrumb) (houtcome : c.outcome = .holeObserved id b)
    (hvalid : OutcomeObligations c) (fault : b.diagnosis.map (·.fault) = some .statement) :
    (c.after.typingBelief id : ℝ) =
      bayesClaim b.observation.instrument .recordedMismatch (c.before.typingBelief id) ∧
    ∀ j, j ≠ id → c.after.typingBelief j = c.before.typingBelief j := by
  unfold OutcomeObligations at hvalid
  rw [houtcome] at hvalid
  obtain ⟨o, _, hid, _, _, obs, _⟩ := hvalid.1
  have eq := hvalid.2.2.2.2
  rw [obs,← hid] at eq
  refine ⟨by simpa [fault,obs] using eq id, fun j ne => ?_⟩
  have same := eq j
  simp [ne] at same
  exact_mod_cast same

def adapterLikelihood (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (truth : ClaimTruth) (probe : Probe) (value : Option ObservationValue)
    (cost : CostBucket) : ℝ :=
  match probe, value with
  | .probed, some observed => instrumentLikelihood instrument truth observed * attemptCostMass cost
  | .probed, none => 0
  | .notProbed, none => returnCostMass cost
  | .notProbed, some _ => 0

structure LifecycleClickRecord (S U O : Type*) (nP nS nO nU H : Nat) where
  facts : LifecycleClickFacts
  step : Fin (H+1)
  policy : Fin nP
  stateIndex : S → Fin nS
  actionIndex : U → Fin nU
  observationIndex : O → Fin nO
  policyOf : Fin nP → Policy U H
  trialRecord : TrialRecord nP nS nO nU H

def SplitWithoutObservationPreservesBelief
    (split : LifecycleState → HoleId → List Hole → LifecycleState) : Prop :=
  ∀ s parent children id, (split s parent children).claimBelief id = s.claimBelief id
def RefusesStaleReading (accept : MissionReading → SourcePin → Prop) : Prop :=
  ∀ r live, ¬r.FreshFor live → ¬accept r live
def OperatorHoleOnlyReturns
    (step : LifecycleState → LifecycleAction → LifecycleOutcome → Prop) : Prop :=
  (∀ s r out, r ∈ s.holes → r.resolver = .operator → ¬step s (.attemptFill r.id) out) ∧
  (∀ s r request out, r ∈ s.holes → r.resolver = .operator →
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

def IsObservedAttempt (c : LifecycleClickFacts) : Prop :=
  IsObserved c ∧ ∃ id, c.selectedAction = .attemptFill id

namespace Examples
def source : SourcePin := ⟨"mission", "hash"⟩
def reading : MissionReading := ⟨source, "hash", "receipt"⟩
def threshold : ResolutionThreshold := ⟨"joe", 4/5, by norm_num, by norm_num⟩
def holePlace : HolePlace := ⟨reading, ⟨0, 4⟩⟩
def operatorHole : Hole := ⟨"r", holePlace, .operator, .typed "claim"⟩
def agentHole : Hole := ⟨"r", holePlace, .agent "agent", .typed "claim"⟩
def instrument (r : ℚ) (h : 1/2 < r) (h1 : r ≤ 1) : Instrument :=
  ⟨"test", "tool", "code", ⟨r,h,h1⟩⟩
def state (b : ℚ) : LifecycleState :=
  ⟨reading,.verify,[operatorHole],fun id => if id="r" then b else 0,
    fun _ => 0,threshold,[]⟩
def obs (r : ℚ) (h : 1/2 < r) (h1 : r ≤ 1) : HoleObservation :=
  ⟨"r",instrument r h h1,.passingWitness,.low,"commit","author","judge",.independentReplay "proof"⟩
def crumb (a b : LifecycleState) (o : HoleObservation) : Breadcrumb := ⟨a,o,b,"a","h",none⟩
def base (before after : LifecycleState) (received : ClickReceived) (out : LifecycleOutcome)
    (action : LifecycleAction) (cost : Nat) : LifecycleClickFacts :=
  ⟨LiveField.Examples.publication,LiveField.Examples.good,reading,before,action,received,after,out,action,
   ⟨action,action,"commit",match received with | .observed _ => some "commit" | .nothing _ => none⟩,
   "commit",cost,1,1,cost-2⟩

def resolvedClick : LifecycleClickFacts := by
  let a:=state (1/2)
  let b: LifecycleState := { state (9/10) with
    holes := [{ operatorHole with typing := .filled "claim" }] }
  let o:=obs (9/10) (by norm_num) (by norm_num)
  exact base a b (.observed o) (.holeFilled "r" (crumb a b o)) (.attemptFill "r") 3
def observedClick : LifecycleClickFacts := by
  let a := state (1/2)
  let b := state (1/10)
  let o := {obs (9/10) (by norm_num) (by norm_num) with value := .recordedMismatch}
  exact base a b (.observed o) (.holeObserved "r" (crumb a b o)) (.attemptFill "r") 3

def lowPass : LifecycleClickFacts := by
  let a := state (1/2)
  let b := {state (3/5) with holes := [{operatorHole with typing := .filled "claim"}]}
  let o := obs (3/5) (by norm_num) (by norm_num)
  exact base a b (.observed o) (.holeFilled "r" (crumb a b o)) (.attemptFill "r") 3

def reservedRequest : OperatorReturnRequest :=
  ⟨"Which external judgment settles r?", reading.contentHash, [⟨0, 4⟩], .operatorReserved⟩
def operatorClick := base (state (1/2)) (state (1/2)) (.nothing .low)
  (.operatorReturn "r" reservedRequest (state (1/2)))
  (.returnToOperator "r" reservedRequest) 3

theorem example_resolved : OutcomeObligations resolvedClick := by
  simp [OutcomeObligations,resolvedClick,base,ObservedObligations,Breadcrumb.Valid,ClaimBeliefsBounded,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,FilledRows,FillTyping,
    operatorHole,holePlace]
  norm_num
  refine ⟨?_,?_,?_⟩
  · intro id; split <;> norm_num
  · intro id; split <;> norm_num
  · intro id ne; simp [ne]

theorem example_observed : OutcomeObligations observedClick := by
  simp [OutcomeObligations,observedClick,base,ObservedObligations,Breadcrumb.Valid,ClaimBeliefsBounded,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,FillTyping]
  norm_num
  refine ⟨?_,?_,?_⟩
  · intro id; split <;> norm_num
  · intro id; split <;> norm_num
  · intro id ne; simp [ne]

/-- The old observed branch required the negation of this two-sided test.
It rejected a valid failure while the old filled branch demanded a fill. -/
theorem oldFailure : Resolved threshold.value (observedClick.after.claimBelief "r") ∧
    observedClick.after.holes = observedClick.before.holes ∧ OutcomeObligations observedClick := by
  refine ⟨?_,rfl,example_observed⟩
  norm_num [Resolved,threshold,observedClick,base,state]

theorem lowPassFills : ¬ Resolved threshold.value (lowPass.after.claimBelief "r") ∧
    OutcomeObligations lowPass := by
  refine ⟨by norm_num [Resolved,threshold,lowPass,base,state],?_⟩
  simp [OutcomeObligations,lowPass,base,ObservedObligations,Breadcrumb.Valid,ClaimBeliefsBounded,
    ClaimBeliefTransition,bayesClaim,instrumentLikelihood,state,obs,instrument,crumb,FilledRows,FillTyping,
    operatorHole,holePlace]
  norm_num
  refine ⟨?_,?_,?_⟩
  · intro id; split <;> norm_num
  · intro id; split <;> norm_num
  · intro id ne; simp [ne]

theorem example_operator : OutcomeObligations operatorClick := by
  simp [OutcomeObligations, operatorClick, base, state,
    operatorHole, reservedRequest, OperatorReturnValid, TypingBeliefsUnchanged, reading]

def badResolved := { resolvedClick with stepTokenCost := 0 }
def badObserved : LifecycleClickFacts := by
  let o := {obs (9/10) (by norm_num) (by norm_num) with value := .recordedMismatch}
  exact { observedClick with outcome := .holeFilled "r" (crumb (state (1/2)) (state (1/10)) o) }
def badOperator := base operatorClick.before operatorClick.after
  (.observed (obs (9/10) (by norm_num) (by norm_num)))
  operatorClick.outcome operatorClick.selectedAction operatorClick.stepTokenCost
theorem example_bad_resolved : ¬OutcomeObligations badResolved := by
  simp [OutcomeObligations,badResolved,resolvedClick,base,ObservedObligations,
    Breadcrumb.Valid,ClaimBeliefTransition,state,obs,instrument,crumb,threshold]
theorem example_bad_observed : ¬OutcomeObligations badObserved := by
  intro h
  simp [OutcomeObligations,badObserved,crumb,obs] at h

theorem example_bad_operator : ¬BoundaryValid badOperator := by
  simp [BoundaryValid, badOperator, operatorClick, base]

def untypedAttempt : LifecycleClickFacts :=
  { resolvedClick with before := { resolvedClick.before with
      holes := [{ agentHole with typing := .untyped }] } }

theorem example_untyped_hole_attempt_refused : ¬BoundaryValid untypedAttempt := by
  apply untyped_hole_attempt_not_boundaryValid untypedAttempt "r"
    (obs (9/10) (by norm_num) (by norm_num))
  · rfl
  · rfl
  · rfl
  · intro hole hmem hid
    simp [untypedAttempt] at hmem
    subst hole
    rfl

def typingBefore : LifecycleState :=
  { state (1/2) with
      holes := [{ agentHole with typing := .untyped }]
      typingBelief := fun id => if id = "r" then 1/2 else 0 }

def typingAfter : LifecycleState :=
  { state (1/2) with
      holes := [agentHole]
      typingBelief := fun id => if id = "r" then 9/10 else 0 }

def typingObservation : HoleObservation := obs (9/10) (by norm_num) (by norm_num)
def typingBreadcrumb : Breadcrumb := crumb typingBefore typingAfter typingObservation
def typingClick : LifecycleClickFacts :=
  base typingBefore typingAfter (.observed typingObservation)
    (.holeTyped "r" typingBreadcrumb) (.typeHole "r" "claim") 3

theorem example_typing_resolved : OutcomeObligations typingClick := by
  simp [OutcomeObligations, typingClick, TypingObligations, typingBreadcrumb,
    Breadcrumb.TypingValid, TypingBeliefsBounded, TypingBeliefTransition,
    BeliefsUnchanged, typingBefore, typingAfter, typingObservation, base, state,
    obs, instrument, crumb, bayesClaim, instrumentLikelihood,
    agentHole, operatorHole, holePlace]
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro id; split <;> norm_num
  · intro id; split <;> norm_num
  · intro id h; simp [h]

def typedTypingAttempt : LifecycleClickFacts :=
  { typingClick with before := typingAfter }

theorem example_typing_typed_hole_refused : ¬ BoundaryValid typedTypingAttempt := by
  apply unavailable_hole_typing_not_boundaryValid typedTypingAttempt "r" "claim"
    typingObservation rfl rfl rfl
  intro hole hmem hid htyping
  simp [typedTypingAttempt, typingAfter] at hmem
  subst hole
  simp [agentHole] at htyping

def localRequest : OperatorReturnRequest :=
  ⟨"Which premise is available externally?", reading.contentHash, [⟨5, 9⟩],
    .localStepsInsufficient [⟨"r", "search local declarations", "no declaration proves the premise"⟩]⟩

theorem empty_question_invalid (request : OperatorReturnRequest)
    (h : request.question = "") : ¬OperatorReturnValid reading operatorHole request := by
  simp [OperatorReturnValid, h]

theorem empty_cited_spans_invalid (request : OperatorReturnRequest)
    (h : request.citedSpans = []) : ¬OperatorReturnValid reading operatorHole request := by
  simp [OperatorReturnValid, h]

theorem malformed_cited_span_invalid (request : OperatorReturnRequest)
    (span : ReadingSpan) (hmem : span ∈ request.citedSpans)
    (hmalformed : span.endByte ≤ span.startByte) :
    ¬OperatorReturnValid reading operatorHole request := by
  intro hvalid
  exact Nat.not_lt_of_ge hmalformed (hvalid.2.2.2.1 span hmem)

theorem mismatched_reading_hash_invalid (request : OperatorReturnRequest)
    (h : request.readingHash ≠ reading.contentHash) :
    ¬OperatorReturnValid reading operatorHole request := by
  simp [OperatorReturnValid, h]

theorem operatorReserved_wrong_resolver_invalid :
    ¬OperatorReturnValid reading agentHole reservedRequest := by
  simp [OperatorReturnValid, reading, agentHole, reservedRequest]

theorem localStepsInsufficient_empty_invalid :
    ¬OperatorReturnValid reading agentHole
      ⟨"question", reading.contentHash, [⟨0, 1⟩], .localStepsInsufficient []⟩ := by
  simp [OperatorReturnValid]

theorem reserved_return_valid : OperatorReturnValid reading operatorHole reservedRequest := by
  simp [OperatorReturnValid, reading, operatorHole, reservedRequest]

theorem local_insufficiency_return_valid : OperatorReturnValid reading agentHole localRequest := by
  simp [OperatorReturnValid, reading, agentHole, localRequest]
end Examples
end DarkTower.WarMachine.LifecycleTurn
