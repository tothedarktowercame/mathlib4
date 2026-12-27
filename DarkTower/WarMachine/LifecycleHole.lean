import DarkTower.WarMachine.LifecycleTurnModel

/-! # Hole states and typing clicks

A breadcrumb records one judged proposal, not a phase boundary. This layer
states the typing and fill rules without changing the existing click model.
-/

namespace DarkTower.WarMachine.LifecycleHole

open DarkTower.WarMachine.LifecycleTurn

abbrev HoleId := ResidualId
abbrev HoleStatement := String

structure HolePlace where
  reading : MissionReading
  span : ReadingSpan
  deriving DecidableEq, Repr

inductive HoleTyping where
  | untyped
  | typed (statement : HoleStatement)
  | filled (statement : HoleStatement)
  deriving DecidableEq, Repr

/-- The place, identity and routing information are not a fill claim. -/
structure Hole where
  id : HoleId
  place : HolePlace
  resolver : Resolver
  typing : HoleTyping
  deriving DecidableEq, Repr

def Hole.fillClaim (h : Hole) : Option HoleStatement :=
  match h.typing with
  | .typed statement => some statement
  | _ => none

/-- Project to the existing item only when a fill claim exists. -/
def Hole.asFillItem (h : Hole) : Option Residual :=
  h.fillClaim.map fun statement => ⟨h.id, .executableWitnessOrRecordedMismatch statement, h.resolver⟩

/-- Interpret an already typed item for comparison, not as a starting hole. -/
def Hole.ofFillItem (place : HolePlace) (item : Residual) : Hole :=
  match item.kind with
  | .executableWitnessOrRecordedMismatch statement =>
      ⟨item.id, place, item.resolver, .typed statement⟩

inductive HoleAction where
  | typeHole (id : HoleId) (proposal : HoleStatement)
  | attemptFill (id : HoleId)
  | returnToOperator (id : HoleId) (request : OperatorReturnRequest)
  deriving DecidableEq, Repr

/-- Hidden truth for one proposed statement about one hole. -/
inductive TypingTruth where
  | adequate
  | inadequate
  deriving DecidableEq, Repr

inductive TypingVerdict where
  | adequate
  | inadequate
  deriving DecidableEq, Repr

def TypingTruth.asClaimTruth : TypingTruth → ClaimTruth
  | .adequate => .holds
  | .inadequate => .fails

def TypingVerdict.asObservationValue : TypingVerdict → ObservationValue
  | .adequate => .passingWitness
  | .inadequate => .recordedMismatch

noncomputable def typingLikelihood (i : Instrument) (truth : TypingTruth)
    (verdict : TypingVerdict) : ℝ :=
  instrumentLikelihood i truth.asClaimTruth verdict.asObservationValue

structure TypingObservation where
  proposal : HoleStatement
  verdict : TypingVerdict
  evidence : ResidualObservation

def TypingObservation.ValidFor (o : TypingObservation) (h : Hole) : Prop :=
  JudgeIndependent o.evidence ∧ o.evidence.residual = h.id ∧
    o.evidence.value = o.verdict.asObservationValue

/-- Use the existing binary Bayes update with adequacy as the positive truth. -/
def TypingBeliefUpdate (o : TypingObservation) (prior posterior : ℚ) : Prop :=
  (0 ≤ prior ∧ prior ≤ 1) ∧ (0 ≤ posterior ∧ posterior ≤ 1) ∧
  0 < typingLikelihood o.evidence.instrument .adequate o.verdict * (prior : ℝ) +
    typingLikelihood o.evidence.instrument .inadequate o.verdict * (1 - (prior : ℝ)) ∧
  (posterior : ℝ) = bayesClaim o.evidence.instrument o.verdict.asObservationValue prior

structure TypingBreadcrumb where
  before : Hole
  observation : TypingObservation
  priorAdequate : ℚ
  posteriorAdequate : ℚ
  threshold : ResolutionThreshold
  after : Hole

/-- A filled hole cannot be retyped here. Below threshold, keep the former
hole even though the click still has a new breadcrumb. -/
def TypingBreadcrumb.Valid (b : TypingBreadcrumb) : Prop :=
  b.observation.ValidFor b.before ∧
  (∀ claim, b.before.typing ≠ .filled claim) ∧
  TypingBeliefUpdate b.observation b.priorAdequate b.posteriorAdequate ∧
  b.after = (if b.threshold.value ≤ b.posteriorAdequate then
    { b.before with typing := .typed b.observation.proposal } else b.before)

structure FillClick where
  before : Hole
  checkedStatement : HoleStatement
  facts : LifecycleClickFacts
  after : Hole

/-- The fill evidence is checked against the statement selected by typing,
not against an alternative supplied by the fill. -/
def FillClick.Valid (c : FillClick) : Prop :=
  c.before.typing = .typed c.checkedStatement ∧
  (∃ item ∈ c.facts.before.residuals, c.before.asFillItem = some item) ∧
  c.facts.selectedAction = .attemptFill c.before.id ∧
  BoundaryValid c.facts ∧ StepCostValid c.facts ∧ OutcomeObligations c.facts ∧
  match c.facts.outcome with
  | .residualResolved id _ => id = c.before.id ∧
      c.after = { c.before with typing := .filled c.checkedStatement }
  | .residualObserved id _ => id = c.before.id ∧ c.after = c.before
  | _ => False

/-- Only the typing and fill transitions are covered here; the return action
is named above without specifying a new routing rule. -/
inductive HoleStep : HoleAction → Hole → Hole → Option TypingBreadcrumb → Prop where
  | typing (b : TypingBreadcrumb) : b.Valid →
      HoleStep (.typeHole b.before.id b.observation.proposal) b.before b.after (some b)
  | fill (c : FillClick) : c.Valid →
      HoleStep (.attemptFill c.before.id) c.before c.after none

/-- Track the ordered typing breadcrumbs, including below-threshold ones. -/
inductive HoleHistory : Hole → List TypingBreadcrumb → Hole → Prop where
  | start (h : Hole) : HoleHistory h [] h
  | next {start before after : Hole} {trail : List TypingBreadcrumb}
      {action : HoleAction} {entry : Option TypingBreadcrumb} :
      HoleHistory start trail before → HoleStep action before after entry →
      HoleHistory start (trail ++ entry.toList) after

def WellFormedStart (h : Hole) : Prop :=
  h.typing = .untyped ∧ h.place.span.startByte < h.place.span.endByte

def NoAdvanceFillClaim : Prop :=
  ∀ h : Hole, WellFormedStart h → h.fillClaim = none

theorem noAdvanceFillClaim : NoAdvanceFillClaim := by
  intro h hh
  simp [Hole.fillClaim, hh.1]

/-- In a history from an untyped start, a current fill claim has a retained
successful typing for that exact statement and hole. -/
def FillClaimComesFromTyping : Prop :=
  ∀ (start now : Hole) (trail : List TypingBreadcrumb) (claim : HoleStatement),
    WellFormedStart start → HoleHistory start trail now → now.fillClaim = some claim →
    ∃ b ∈ trail, b.after = now ∧ b.observation.proposal = claim ∧
      b.threshold.value ≤ b.posteriorAdequate

theorem fillClaimComesFromTyping : FillClaimComesFromTyping := by
  intro start now trail claim hstart history
  induction history with
  | start =>
      intro hclaim
      have : start.fillClaim = none := noAdvanceFillClaim start hstart
      rw [this] at hclaim
      contradiction
  | next history step ih =>
      intro hclaim
      cases step with
      | typing b hvalid =>
          simp only [Option.toList_some, List.mem_append, List.mem_singleton]
          by_cases hthreshold : b.threshold.value ≤ b.posteriorAdequate
          · refine ⟨b, Or.inr rfl, ?_, ?_, hthreshold⟩
            · rfl
            · have htyped : b.after.typing = .typed b.observation.proposal := by
                rw [hvalid.2.2.2, if_pos hthreshold]
              have hs : some b.observation.proposal = some claim := by
                simpa [Hole.fillClaim, htyped] using hclaim
              exact Option.some.inj hs
          · have hafter : b.after = b.before := hvalid.2.2.2.trans (if_neg hthreshold)
            rw [hafter] at hclaim ⊢
            obtain ⟨old, hold, hnow, hproposal, haccepted⟩ := ih hclaim
            exact ⟨old, Or.inl hold, hnow, hproposal, haccepted⟩
      | fill c hvalid =>
          simp only [Option.toList_none, List.append_nil]
          rcases hvalid with ⟨htyped, hitem, haction, hboundary, hcost, houtcome, hresult⟩
          cases hfo : c.facts.outcome <;> simp [hfo] at hresult
          · rw [hresult.2, Hole.fillClaim] at hclaim
            contradiction
          · rw [hresult.2] at hclaim ⊢
            exact ih hclaim

/-- Existing structurally valid fill clicks have the stated typed-hole
interpretation, without changing their cost, observation, or belief rules. -/
def ExistingFillFits : Prop :=
  ∀ (place : HolePlace) (item : Residual) (claim : HoleStatement) (facts : LifecycleClickFacts),
    item.kind = .executableWitnessOrRecordedMismatch claim →
    item ∈ facts.before.residuals → facts.selectedAction = .attemptFill item.id →
    BoundaryValid facts → StepCostValid facts → OutcomeObligations facts →
    ∃ after : Hole, FillClick.Valid ⟨Hole.ofFillItem place item, claim, facts, after⟩

/-- The observed item of a valid click is the one the attempted fill named. -/
private theorem observedIsAttempted (facts : LifecycleClickFacts) (id target : ResidualId)
    (b : Breadcrumb) (hboundary : BoundaryValid facts)
    (haction : facts.selectedAction = .attemptFill target)
    (hobs : ObservedObligations facts id b) : id = target := by
  obtain ⟨o, hreceived, hid, -⟩ := hobs
  have hsel : facts.selectedAction = .attemptFill o.residual := by
    have h := hboundary.2.2.2.2.2.2
    rw [hreceived] at h
    exact h.2.2.2.1
  rw [haction] at hsel
  injection hsel with hsame
  rw [hid, hsame]

theorem existingFillFits : ExistingFillFits := by
  intro place item claim facts hkind hmem haction hboundary hcost houtcome
  obtain ⟨id, kind, resolver⟩ := item
  simp only at hkind
  subst hkind
  have hfacts := houtcome
  unfold OutcomeObligations at houtcome
  cases hfo : facts.outcome with
  | residualResolved id' b =>
      rw [hfo] at houtcome
      have hid := observedIsAttempted facts id' id b hboundary haction houtcome.1
      refine ⟨{ Hole.ofFillItem place ⟨id, .executableWitnessOrRecordedMismatch claim, resolver⟩
                  with typing := .filled claim }, rfl, ⟨_, hmem, rfl⟩, haction, hboundary, hcost,
              hfacts, ?_⟩
      simp only [hfo]
      exact ⟨hid, trivial⟩
  | residualObserved id' b =>
      rw [hfo] at houtcome
      have hid := observedIsAttempted facts id' id b hboundary haction houtcome.1
      refine ⟨Hole.ofFillItem place ⟨id, .executableWitnessOrRecordedMismatch claim, resolver⟩,
              rfl, ⟨_, hmem, rfl⟩, haction, hboundary, hcost, hfacts, ?_⟩
      simp only [hfo]
      exact ⟨hid, trivial⟩
  | operatorReturn id' request state =>
      rw [hfo] at houtcome
      have hsel := houtcome.2.1
      rw [haction] at hsel
      cases hsel

theorem selfJudgedTypingRefused (b : TypingBreadcrumb)
    (same : b.observation.evidence.author = b.observation.evidence.judge) : ¬ b.Valid := by
  intro valid
  exact valid.1.1.1 same

theorem untypedFillRefused (c : FillClick) (h : c.before.typing = .untyped) : ¬ c.Valid := by
  intro valid
  have bad := h.symm.trans valid.1
  cases bad

theorem differentStatementFillRefused (c : FillClick) (claim : HoleStatement)
    (h : c.before.typing = .typed claim) (different : claim ≠ c.checkedStatement) : ¬ c.Valid := by
  intro valid
  exact different (HoleTyping.typed.inj (h.symm.trans valid.1))

namespace Examples

open DarkTower.WarMachine.LifecycleTurn.Examples (reading threshold obs resolvedClick)

def initialHole : Hole := ⟨"r", ⟨reading, ⟨0, 4⟩⟩, .agent "builder", .untyped⟩

def firstTyping : TypingBreadcrumb :=
  let proposal := "Give a derivation of the stated identity."
  ⟨initialHole, ⟨proposal, .adequate, obs (9/10) (by norm_num) (by norm_num)⟩,
    1/2, 9/10, threshold, { initialHole with typing := .typed proposal }⟩

def exampleTypingAccepted : Prop :=
  firstTyping.Valid ∧ firstTyping.before = initialHole ∧
    firstTyping.after.fillClaim = some firstTyping.observation.proposal

theorem exampleTypingAccepted_proved : exampleTypingAccepted := by
  simp [exampleTypingAccepted, firstTyping, TypingBreadcrumb.Valid,
    TypingObservation.ValidFor, JudgeIndependent, TypingBeliefUpdate, initialHole, Hole.fillClaim,
    LifecycleTurn.Examples.obs, LifecycleTurn.Examples.instrument,
    typingLikelihood, TypingTruth.asClaimTruth, TypingVerdict.asObservationValue,
    instrumentLikelihood, bayesClaim, LifecycleTurn.Examples.threshold]
  norm_num

def selfJudgedTyping : TypingBreadcrumb :=
  { firstTyping with observation := { firstTyping.observation with evidence :=
    { firstTyping.observation.evidence with judge := firstTyping.observation.evidence.author } } }

theorem exampleSelfJudgedRefused : ¬ selfJudgedTyping.Valid :=
  selfJudgedTypingRefused _ rfl

def untypedFill : FillClick :=
  ⟨initialHole, firstTyping.observation.proposal, resolvedClick, firstTyping.after⟩

theorem exampleUntypedFillRefused : ¬ untypedFill.Valid :=
  untypedFillRefused _ rfl

def wrongStatementFill : FillClick :=
  ⟨firstTyping.after, "State an unrelated identity.", resolvedClick, firstTyping.after⟩

theorem exampleWrongStatementRefused : ¬ wrongStatementFill.Valid :=
  differentStatementFillRefused _ firstTyping.observation.proposal rfl (by decide)

def secondTyping : TypingBreadcrumb :=
  let proposal := "Derive (x + y)^2 = x^2 + 2*x*y + y^2 by distributivity."
  { firstTyping with
    before := firstTyping.after
    observation := { firstTyping.observation with proposal := proposal }
    after := { firstTyping.after with typing := .typed proposal } }

def exampleTwoTypings : Prop :=
  HoleHistory initialHole [firstTyping, secondTyping] secondTyping.after ∧
    secondTyping.after.fillClaim = some secondTyping.observation.proposal

theorem exampleTwoTypings_proved : exampleTwoTypings := by
  have firstValid : firstTyping.Valid := exampleTypingAccepted_proved.1
  have secondValid : secondTyping.Valid := by
    simp [secondTyping, firstTyping, TypingBreadcrumb.Valid,
      TypingObservation.ValidFor, JudgeIndependent, TypingBeliefUpdate, initialHole,
      LifecycleTurn.Examples.obs, LifecycleTurn.Examples.instrument,
      typingLikelihood, TypingTruth.asClaimTruth, TypingVerdict.asObservationValue,
      instrumentLikelihood, bayesClaim, LifecycleTurn.Examples.threshold]
    norm_num
  have firstHistory : HoleHistory initialHole [firstTyping] firstTyping.after := by
    simpa using HoleHistory.next (HoleHistory.start initialHole)
      (HoleStep.typing firstTyping firstValid)
  have secondHistory : HoleHistory initialHole [firstTyping, secondTyping] secondTyping.after := by
    simpa using HoleHistory.next firstHistory (HoleStep.typing secondTyping secondValid)
  constructor
  · exact secondHistory
  · simp [secondTyping, firstTyping, Hole.fillClaim]

end Examples
end DarkTower.WarMachine.LifecycleHole
