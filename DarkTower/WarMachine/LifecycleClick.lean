import DarkTower.WarMachine.LifecycleCostTable
import DarkTower.WarMachine.LifecyclePreferenceTable
import DarkTower.WarMachine.LifecycleFirstFit
import DarkTower.WarMachine.SelectionSkim
import DarkTower.WarMachine.SituatedTypingChoice

/-!
One click on a chosen mission. A fitted entry records the comparison
of outstanding facts with THEN before the fit is saved. None means
not compared (older saves); some ∅ means nothing was left out.
Offers use the current goal and facts, not the historical comparison.
A fill can carry a judge's diagnosis
and one worker argument with a second verdict. The final verdict replaces
the first before the single update. The trail preserves both, with no
learning of reliability yet. LifecycleTurn.OutcomeObligations reads the
same final verdict and the optional fault note on the breadcrumb.
A failed attempt with an unusable note keeps the failure. The audit
keeps that note and the reason in omitted. Only the effective diagnosis
can change the typing belief, supply a citation or open a split.
A diagnosed split part
without a typing entry starts at the same provisional adequacy prior.
Work and its revision arrive after choice,
so the repeat guard runs on the answer. It checks all saved results, including
those before an operator reset or a change of text. Rejected replies remain
in the trail but do not update a belief or close a row.
Each eligible work action gets the direct
lifecycle trial's forecast at its own prior. Handover here is a fill attempt.
A fitter returns all the patterns found for one row or says none fits.
Nobody judges none fits. A write consumes that answer and reopens fitting.
A listed positive judgment stays on the trail while typing is ineligible.
The note keeps the reading, the three separate sets of cited facts with
their spans, the THEN and its statement. The adequacy judge can differ from
the fit judge. The caller still supplies tension, ground and result. The
note cannot recover those predicates, spoiledBy or inEffect.
The fit judge's words and three answers travel with the stated verdict.
The reading records disagreement and requires three yes answers for a fit.
Provisionally, a negative or uncertain verdict with three yes answers
keeps its stated outcome and shows disagreement.
An adequate answer cannot discharge something still owed but absent from
the proposed THEN. It reads as inadequate when there are omissions. A
refusal can supply a part for a later split only if it covers something
still owed. The same comparison on a judged fit in hand opens a split
question without spending a typing or changing the belief. This widens
47(e) by item 57. At the start no judged fit is in hand.
A missing library entry can be asked about once it is listed.
Only complete fits in hand offer typing, one action per named pattern. The library
is what the caller read, and the record names what was cited. There is no
cap on fits returned or on repeated writes and refusals except run length.
Fit, type and write use the same prior and score. Two typings for one row
tie here. There is no draw. Entry 13 compares their THENs in the plan and
reports a remaining tie by name. WholeClick does not use this one-list
chooser. The standalone click, its proofs and examples retain it.

A need is met by a settled row. An earlier in-scope typed statement can be assumed only
when its attempt beats stop. A filled statement awaiting credit can be assumed. The click keeps a fill idle while
its credit waits for the least closure of its needs. Only settlement counts
toward delivery. The answer names the assumptions in Needs order. The
record checks that list, not the wording of the free-form statement.
-/
namespace DarkTower.WarMachine.LifecycleSplit
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleHoleContext
open LifecyclePatternInput (FittedPattern)
structure Part (V : Type) where
  id : LifecycleHole.HoleId
  statement : HoleStatement
  resolver : Resolver
  goal : Finset V
  share : ℚ
  /-- Review of this statement. The assembly carries the single parent fit. -/
  vote : Option TypingObservation
  /-- Can this part be done as stated? -/
  feasibility : Option HoleObservation
  /-- A separate fill of this exact statement, kept in the split record. -/
  built : Option (HoleStatement × HoleObservation)
  needs : List LifecycleHole.HoleId := []

/-- Places in the saved trail are zero-based. The condition index is
relative to the judged list at the given trail entry. -/
inductive SplitSource where
  | mission
  | statement (entry : Nat)
  | words (entry : Nat)
  | condition (entry item : Nat)
  | reason (entry : Nat)
  deriving DecidableEq

structure Proposal (V : Type) [Fintype V] [DecidableEq V] where
  parent : Row
  proposer : Identity
  assembly : String
  review : Option TypingObservation
  parts : List (Part V)
  text : String
  fit : Option (FittedPattern V × DarkTower.AIF.CascadeBuild.Verdict)
  source : V → SplitSource := fun _ => .mission
  /-- The name on the row's draft. Earlier split records predate named drafts. -/
  name : String := ""
  /-- Reading supplied with the question and the judge's words about it.
  Neither affects the trial or acceptance. -/
  blueprints : List String := []
  failures : String := ""

end DarkTower.WarMachine.LifecycleSplit

namespace DarkTower.WarMachine.LifecycleClick
open DarkTower.AIF PolicyRollout PolicyHorizon
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (Defaults base obs typeG stopG)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue Index EligibleIndex factsHeld)
open LifecyclePlanBoundary (credited creditFilled creditRule supports creditedRows freeCredit freeFacts)
open LifecyclePatternInput (FittedPattern)
noncomputable section
open scoped Classical

inductive Action where
  | fitRow (i : String)
  | typeHole (i : String) (key : String × String)
  | writePattern (i : String)
  | attemptFill (i : String)
  | askSplit (i : String)
  | splitBy (i name : String)
  | stop
  | done
  deriving DecidableEq

/-- The four literal parts of the library entry, before fitting them to
a mission. The caller supplies the complete listing and each draft's own
parts. The save keeps citations, not the library text. -/
structure PatternParts where
  ifText : String
  howeverText : String
  becauseText : String
  thenText : String
  deriving DecidableEq

structure Listing where
  key : String × String
  parts : PatternParts
  writer : Option String

structure ViewOn (V : Type) [Fintype V] [DecidableEq V] where
  text : String
  textHash : String
  entries : List Listing

@[simp] def ViewOn.library {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) :=
  c.entries.map Listing.key

abbrev View := ViewOn Unit

structure Draft (V : Type) [Fintype V] [DecidableEq V] where
  pattern : FittedPattern V
  parts : PatternParts
  writer : String

abbrev MoveFor (V : Type) [Fintype V] [DecidableEq V] :=
  StructuralMove Unit Unit Unit Unit (Draft V)

structure FitReply where
  tension : Bool
  ground : Bool
  result : Bool
  words : String
  said : CascadeBuild.Verdict
  deriving DecidableEq

/-- Only this reading interprets the stated verdict. Return the judgment
and whether the verdict disagrees with the three answers. -/
def FitReply.read (d : FitReply) : CascadeBuild.Verdict × Bool :=
  let yes := d.tension && d.ground && d.result
  match d.said with
  | .fits => if yes then (.fits,false) else (.doesNot,true)
  | .doesNot => (.doesNot,yes)
  | .couldNotSay => (.couldNotSay,yes)

def FitReply.fits : FitReply := ⟨true,true,true,"",.fits⟩
def FitReply.doesNot : FitReply := ⟨false,false,false,"",.doesNot⟩

theorem FitReply.yes (d : FitReply) :
    d.read.1 = .fits → d.tension = true ∧ d.ground = true ∧ d.result = true := by
  cases d with
  | mk t g r w v =>
    cases v <;> simp [read]
    grind

theorem FitReply.cautious (words : String) :
    (FitReply.mk true true true words .doesNot).read = (.doesNot,true) ∧
    (FitReply.mk true true true words .couldNotSay).read = (.couldNotSay,true) := ⟨rfl,rfl⟩

@[simp] theorem FitReply.readFits : FitReply.fits.read.1 = .fits := rfl

inductive Request where
  | write | split
  deriving DecidableEq, Repr

/-- The worker's argument is not an observation. A second verdict is
optional, but can appear only with an argument. -/
structure FillReview where
  rebuttal : Option (String × Option HoleObservation) := none
  diagnosis : Option Diagnosis := none

structure FillAudit where
  first : HoleObservation
  review : FillReview
  textHash : String
  typingAfter : Option ℚ
  /-- A fault left out of the effective review, with the reason. -/
  omitted : Option (Diagnosis × String) := none

inductive VerdictOn (V : Type) [Fintype V] [DecidableEq V] where
  /-- The caller supplies the judge's words with the receipt. An outside
  check compares them with that receipt. The words do not enter a score. -/
  | typing (p : FittedPattern V) (statement receipt : String) (d : TypingVerdict) (omitted : Finset V := ∅) (words : String := "")
      (typingJudge : Option String := none)
  | fit (answers : List (FittedPattern V × String × FitReply))
  | noAnswer (who words : String)
  | noneFits (tension fitter textHash : String)
  | supply (moves : List (MoveFor V))
  | fill (statement : HoleStatement) (o : HoleObservation) (assumptions : List String := [])
      (review : Option FillReview := none)
  | notDone (row : String) (statement : HoleStatement) (worker reason receipt : String) (assumptions : List String := [])
  | proposals (drafts : List (LifecycleSplit.Proposal V))
  | review (proposal : LifecycleSplit.Proposal V)
  | withReading (reply : VerdictOn V) (index : ℕ) (reading : HoleObservation)
  | nothing

/-- Only the rendered answer survives a rejection. -/
structure Citation where
  row : String
  name : String
  hash : String
  textHash : String

def citation {V : Type} [Fintype V] [DecidableEq V] (p : FittedPattern V) : Citation :=
  ⟨p.rowId,p.patternId,p.patternHash,p.reading.contentHash⟩

/-- Which keys were still unjudged when the request went out, and
the most recent statement fault on this row and text, if any.
Absence in an old save is unknown, never an empty set of keys. -/
abbrev FitQuestion := Finset (String × String) × Option ℕ

structure FitNote (V : Type) [Fintype V] [DecidableEq V] where
  cited : Citation
  reading : MissionReading
  fitter : String
  judge : String
  ifSpans : Finset (V × ℕ × ℕ)
  howeverSpans : Finset (V × ℕ × ℕ)
  becauseSpans : Finset (V × ℕ × ℕ)
  thenFacts : Finset V
  statement : String
  judgment : FitReply
  asked : Option FitQuestion := none

variable {V : Type} [Fintype V] [DecidableEq V]

@[simp] def independentSeats (reader judge : String) : Bool :=
  reader != "" && judge != "" && judge != reader

@[simp] def FitNote.independent (f : FitNote V) : Bool := independentSeats f.fitter f.judge

@[simp] abbrev FitNote.positive (f : FitNote V) :=
  f.independent ∧ f.judgment.read.1 = .fits

def spansFor (p : FittedPattern V) (s : Finset V)
    (h : s ⊆ p.square.ifHolds ∪ p.square.howeverHolds ∪ p.square.becauseHolds) :=
  s.attach.image fun v => (v.val,(p.cite v.val (h v.property)).startByte,(p.cite v.val (h v.property)).endByte)

def note (p : FittedPattern V) (q : String) (judge : String := p.judge)
    (judgment : FitReply := .fits) : FitNote V :=
  ⟨citation p,p.reading,p.fitter,judge,
    spansFor p p.square.ifHolds (by intro v hv; simp [hv]),
    spansFor p p.square.howeverHolds (by intro v hv; simp [hv]),
    spansFor p p.square.becauseHolds (by intro v hv; simp [hv]),
    p.square.thenYields,q,judgment,none⟩

@[simp] theorem defaultFits (p : FittedPattern V) (q j : String) :
    (note p q j).judgment.read.1 = .fits := rfl

theorem spanFacts (p : FittedPattern V) (s : Finset V) (h) :
    (spansFor p s h).image Prod.fst = s := by
  simp [spansFor,Finset.image_image,Function.comp_def]

theorem sameFacts {p u : FittedPattern V} {q z : String} (eq : note p q = note u z) :
    p.square.ifHolds = u.square.ifHolds ∧ p.square.howeverHolds = u.square.howeverHolds ∧
    p.square.becauseHolds = u.square.becauseHolds ∧ p.square.thenYields = u.square.thenYields := by
  refine ⟨?_,?_,?_,congrArg FitNote.thenFacts eq⟩
  · simpa only [note,spanFacts] using congrArg (fun f => f.ifSpans.image Prod.fst) eq
  · simpa only [note,spanFacts] using congrArg (fun f => f.howeverSpans.image Prod.fst) eq
  · simpa only [note,spanFacts] using congrArg (fun f => f.becauseSpans.image Prod.fst) eq


def key (p : FittedPattern V) :=
  (p.patternId,p.patternHash)

inductive Rejection where
  | wrongAction | outsideLibrary | copy | noUsablePattern | wrongRow | invalidFill | reusedRevision | reusedReceipt
  | tooManyNames | usedName
  | invalidDrafts | sharedPartIds | wrongDraft | noDraft | invalidSplit | splitReview | noRise
  | refusedBefore | invalidReading | noFitInHand | emptyFit | invalidFitJudge | writerJudged | invalidOmission
  | wrongTypingReviewer

inductive Answer (V : Type) [Fintype V] [DecidableEq V] where
  | typing (cited : Citation) (statement fitter judge receipt : String) (d : TypingVerdict) (omitted : Finset V := ∅) (words : String := "")
  | fit (data : FitNote V) (verdict : CascadeBuild.Verdict)
  | batch (data : List (FitNote V × CascadeBuild.Verdict))
  | unjudged (cited : Citation) (fitter : String) (asked : Option FitQuestion := none)
  | noAnswer (who words : String)
  | noneFits (tension fitter textHash : String)
  | supply (cited : List Citation)
  | fill (statement : String) (o : HoleObservation) (assumptions : List String := [])
      (review : Option FillReview := none)
  | notDone (row : String) (statement : HoleStatement) (worker reason receipt : String) (assumptions : List String := [])
  | proposals (drafts : List (LifecycleSplit.Proposal V))
  | review (proposal : LifecycleSplit.Proposal V)
  | withReading (reply : Answer V) (index : ℕ) (reading : HoleObservation)
  | nothing

structure QuotedCondition (V : Type) where
  words : String
  place : ReadingSpan
  /-- Ticked in the file, not checked by us. -/
  ticked : Bool
  fact : V

structure JudgedList (V : Type) where
  textHash : String
  lister : Identity
  judge : Identity
  receipt : String
  conditions : List (QuotedCondition V)

inductive ListIssue where
  | noList | alreadySaved | wrongText | unnamedLister | unnamedJudge
  | sameSeat | duplicateFact | noOpenCondition
  deriving DecidableEq

def JudgedList.goals (l : JudgedList V) : Finset V :=
  ((l.conditions.filter fun q => !q.ticked).map QuotedCondition.fact).toFinset

def JudgedList.issue (l : JudgedList V) (textHash : String) : Option ListIssue :=
  if l.textHash ≠ textHash then some .wrongText
  else if l.lister = "" then some .unnamedLister
  else if l.judge = "" then some .unnamedJudge
  else if l.lister = l.judge then some .sameSeat
  else if ¬ (l.conditions.map QuotedCondition.fact).Nodup then some .duplicateFact
  else if l.goals.card < 1 then some .noOpenCondition
  else none

omit [Fintype V] in
theorem JudgedList.enough (l : JudgedList V) {hash : String} (ok : l.issue hash = none) :
    1 ≤ l.goals.card := by
  by_contra h
  simp only [issue,if_pos (not_le.mp h)] at ok
  split_ifs at ok

inductive Cause where
  | operator
  | waiting (need : String)
  | notBetter
  | noJudgedList
  | noAnswer (request : Request) (textHash who words : String)
  | nothingToAsk
  | purpose (question : String)
  deriving DecidableEq, Repr

abbrev ReturnReasons := List (String × List Cause)

/-- Work left at the end of this click. The text is the hash, so moving
the file does not discard the work. For a draft the name is local to the row. -/
inductive LengthWork where
  | written (row textHash : String) (key : String × String)
  | fitted (row textHash : String) (key : String × String)
  | draft (row textHash name : String)
  | naming (textHash name : String)
  deriving DecidableEq

/-- Provisional: one such ending in a row is free. The earlier ending
counts for this test whether or not it supplied a failing reading. -/
def oneLengthGrace (left : List LengthWork) (previous : Bool) :=
  !left.isEmpty && !previous

/-- What the seats return, including answers that fail validation.
The question and the earlier failure are supplied by the machine. -/
structure SkimReply where
  answer : SelectionSkim.Answer
  textHash : String
  passage : LifecycleTurn.ReadingSpan
  reader : String
  judge : String
  receipt : String
  row : Option String
  words : String

inductive SkimRefusal where
  | wrongHash | outsideText | notIndependent | missingReceipt | alreadyRead | missingExplanation
  deriving DecidableEq

/-- Stable names, rather than a candidate number that can change after
another mission is delivered. The failure is a zero-based citation of
the original entry in this same trail, including its reason and receipt. -/
structure SkimNote where
  key : String × (SelectionGOverCascades.SelectionPattern × String) × String
  failure : Option ℕ
  reply : SkimReply
  refusal : Option SkimRefusal
  before : ℝ
  ifYes : ℝ
  ifNo : ℝ
  price : ℝ
  tied : List (String × ℕ)
  rank : ℕ
  /-- The failed row's trail position, old belief and updated belief.
  It is computed on the save before writing, never set by the reader. -/
  raised : Option (ℕ × ℚ × ℚ) := none

def SkimNote.observed (n : SkimNote) :=
  if n.refusal.isNone then SelectionSkim.observe n.reply.answer else []

def SkimNote.used (n : SkimNote) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String)
    (afterFailure : Bool) :=
  n.refusal.isNone ∧ n.key = k ∧ n.failure.isSome = afterFailure


namespace Refuted

inductive Refusal where
  | noStandingSplit | notOpen | notIndependent | notMismatch | usedRevision
  deriving DecidableEq

/-- A trail item contains positions in the split ledger, never a copy of
the original saves. A missing parent denotes a refused reading. -/
structure Note (V : Type) [Fintype V] [DecidableEq V] where
  index : ℕ
  reading : HoleObservation
  reason : Option Refusal
  parent : Option String
  stayed : List String
  removed : List String
  withdrawn : List (Row × List (String × Finset V))
  ended : List ℕ
  discharged : List (Row × String × Finset V)
  redirected : List (String × Option (List String) × Option (List String))
  reopened : List String
  credited : List String

end Refuted

inductive NamingVerdict where
  | stated
  | notStated
  deriving DecidableEq

/-- The passage is a byte span in the pinned reading, as in LifecycleFirstFit.Cited. -/
structure NamingJudgment where
  benefit : String
  passage : LifecycleHole.HolePlace
  proposer : String
  judge : String
  receipt : String
  verdict : NamingVerdict

/-- The same seat test as LifecycleClick.FitNote.independent. -/
def NamingJudgment.independent (a : NamingJudgment) : Bool :=
  independentSeats a.proposer a.judge

/-- The proposer can report that the text names no benefit. This is
distinct from a judge refusing a particular proposed name. -/
inductive NamingProposal where
  | propose (answer : NamingJudgment)
  | noneStated (reading : LifecycleTurn.MissionReading) (proposer receipt : String)

instance : Coe NamingJudgment NamingProposal := ⟨.propose⟩

/-- Acceptance records the click's checks as well as the judge's verdict.
A stated verdict can still fail, for instance on a wrong reading. -/
inductive NamingAnswer where
  | judged (answer : NamingJudgment) (accepted : Bool) (askedHash : String := answer.passage.reading.contentHash)
      (reviewed : Bool := true)
  | noneStated (reading : LifecycleTurn.MissionReading) (proposer receipt : String)

inductive EntryOn (V : Type) [Fintype V] [DecidableEq V] where
  | returned (reasons : ReturnReasons) (heldResult : Bool)
  | lengthReached (n : ℕ) (typed heldResult : Bool) (left : List LengthWork := []) (previous : Bool := false)
  | operatorAnswer (index : ℕ) (words receipt : String) (canNow : Bool) (restored : List String)
  | conditions (list : JudgedList V)
  | proposals (row textHash : String) (drafts : List (LifecycleSplit.Proposal V))
  | typing (b : TypingBreadcrumb) (omitted : Finset V := ∅) (said : TypingVerdict := b.observation.verdict)
      (found covered : Finset V := ∅) (words : String := "")
      (reviewer : Option (String × String) := none)
  | fill (statement : HoleStatement) (o : HoleObservation) (prior posterior : ℚ) (assumptions : List String := [])
      (audit : Option FillAudit := none)
  | notDone (row : String) (statement : HoleStatement) (worker reason receipt : String)
      (prior posterior : ℚ) (assumptions : List String := []) (textHash : String := "")
  | noAnswer (request : Request) (row textHash who words : String)
  | noneFits (row textHash fitter tension : String) (asked : Option FitQuestion := none)
  | written (row textHash : String) (patterns : List ((String × String) × String))
  | fitted (data : FitNote V) (verdict : CascadeBuild.Verdict)
      (comparison : Option (Finset V) := none)
  | rejected (a : Action) (reason : Rejection) (answer : Answer V)
  | skim (note : SkimNote)
  | partRefuted (note : Refuted.Note V)
  | naming (answer : NamingAnswer)

end
end DarkTower.WarMachine.LifecycleClick

namespace DarkTower.WarMachine.LifecycleClick
open DarkTower.AIF PolicyRollout PolicyHorizon
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (Defaults base obs typeG stopG)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue Index EligibleIndex factsHeld)
open LifecyclePlanBoundary (credited creditFilled creditRule supports creditedRows freeCredit freeFacts)
open LifecyclePatternInput (FittedPattern)
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

mutual
structure SavedOn (V : Type) [Fintype V] [DecidableEq V] where
  mission : LifecyclePlanBoundary.Mission V (SelectionMissionReading.Key String)
  trail : List (EntryOn V)
  splits : List (SplitEntry V) := []
  /-- Read-only counts for a working copy. Cleared before storage. -/
  current : Option LifecyclePreferenceTable.Readout := none
structure SplitEntry (V : Type) [Fintype V] [DecidableEq V] where
  original : SavedOn V
  proposal : LifecycleSplit.Proposal V
  accepted : Bool
  posteriors : List ℚ
  /-- A withdrawal ends the active division. Acceptance and the original stay as history. -/
  ended : Bool := false

end

def SplitEntry.active (e : SplitEntry V) := e.accepted && !e.ended

@[simp] theorem activeNew (a : SavedOn V) (p : LifecycleSplit.Proposal V) (b : Bool) (xs : List ℚ) :
    (⟨a,p,b,xs,false⟩ : SplitEntry V).active = b := by simp [SplitEntry.active]

/-- Each return records what was left open and whether this click saved
an attempt result. A rejected reply is not a result. -/
def appendReturn (s : SavedOn V) (ds : ReturnReasons) (heldResult : Bool) : SavedOn V :=
  {s with trail := s.trail ++ [.returned ds heldResult]}

/-- End-of-click bookkeeping is visible to selection, not to the plan or hole trial. -/
def Passive (e : EntryOn V) : Prop :=
  (∃ ds held, e = .returned ds held) ∨
  (∃ n typed held left prev, e = .lengthReached n typed held left prev) ∨ (∃ i w r b ids, e = .operatorAnswer i w r b ids) ∨ (∃ n, e = .skim n) ∨ ∃ a, e = .naming a

def appendPassive (s : SavedOn V) (e : EntryOn V) : SavedOn V :=
  {s with trail := s.trail ++ [e]}

abbrev Verdict := VerdictOn Unit
abbrev Entry := EntryOn Unit
abbrev Saved := SavedOn Unit

/-- The first component goes to the ordinary belief update. The second
reports a disagreement with the judge's stated verdict. -/
def typingRead (said : TypingVerdict) (omitted : Finset V) : TypingVerdict × Bool :=
  if omitted = ∅ then (said,false) else (.inadequate, decide (said = .adequate))

omit [Fintype V] in
theorem contradictionRead (omitted : Finset V) (h : omitted.Nonempty) :
    typingRead .adequate omitted = (.inadequate,true) := by simp [typingRead,h.ne_empty]

def leavesOut (b : TypingBreadcrumb) (omitted covered : Finset V) :=
  b.observation.verdict = .inadequate ∧ omitted.Nonempty ∧ Disjoint omitted covered

def judgments (trail : List (EntryOn V)) : List TypingBreadcrumb :=
  trail.filterMap fun
    | .typing b .. => some b
    | .naming _ => none
    | _ => none

/-- Read the last typing of the row on its present text. A row absent
from the mission has only the prior. The record can show a text change by
comparing the old typing's observation.evidence.artifactRevision with
hole.place.reading.contentHash on the resumed row. -/
def typingBelief (s : SavedOn V) (i : String) : ℚ :=
  (s.trail.reverse.findSome? fun
    | .typing b .. =>
      if b.before.id = i ∧ s.mission.rows.any (fun r => r.hole.id == i &&
          b.observation.evidence.artifactRevision == r.hole.place.reading.contentHash) then
        some b.posteriorAdequate else none
    | .fill q o _ _ _ (some audit) =>
      if o.holeId = i ∧ s.mission.rows.any (fun r => r.hole.id == i &&
          audit.textHash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) then
        audit.typingAfter else none
    | _ => none).getD provisional.adequacy

/-- On one reading the original row-only lookup gives the same answer. -/
theorem oneReading (s : SavedOn V) (i : String)
    (ordinary : ∀ q o p b ids audit, EntryOn.fill q o p b ids (some audit) ∉ s.trail)
    (same : ∀ b ∈ judgments s.trail, b.before.id = i →
      ∃ r ∈ s.mission.rows, r.hole.id = i ∧ r.hole.place.reading.contentHash = b.observation.evidence.artifactRevision) :
    typingBelief s i = (s.trail.reverse.findSome? fun
      | .typing b .. => if b.before.id = i then some b.posteriorAdequate else none
      | _ => none).getD provisional.adequacy := by
  unfold typingBelief
  have eq (l : List (EntryOn V)) (seen : ∀ e ∈ l, e ∈ s.trail) :
      (l.findSome? fun
        | .typing b .. =>
          if b.before.id = i ∧ s.mission.rows.any (fun r => r.hole.id == i &&
              b.observation.evidence.artifactRevision == r.hole.place.reading.contentHash) then
            some b.posteriorAdequate else none
        | .fill q o _ _ _ (some audit) =>
          if o.holeId = i ∧ s.mission.rows.any (fun r => r.hole.id == i &&
              audit.textHash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) then
            audit.typingAfter else none
        | _ => none) = (l.findSome? fun
        | .typing b .. => if b.before.id = i then some b.posteriorAdequate else none
        | _ => none) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have tail := ih fun a ha => seen a (List.mem_cons_of_mem _ ha)
      have mem := seen e (List.mem_cons_self)
      cases e <;> try exact tail
      case typing =>
        rename_i b omitted said found covered words reviewer
        by_cases id : b.before.id = i
        · obtain ⟨r,hr,ri,hash⟩ := same b (List.mem_filterMap.mpr ⟨_,mem,rfl⟩) id
          have hit : s.mission.rows.any (fun r => r.hole.id == i &&
              b.observation.evidence.artifactRevision == r.hole.place.reading.contentHash) = true :=
            List.any_eq_true.mpr ⟨r,hr,by simp [ri,hash]⟩
          simp only [List.findSome?_cons,id,hit,and_self,if_true]
        · simp only [List.findSome?_cons,id,false_and,if_false,tail]
      case fill =>
        rename_i q o p b ids audit
        cases audit with
        | none => exact tail
        | some a => exact (ordinary _ _ _ _ _ _ mem).elim
  rw [eq _ (fun _ h => List.mem_reverse.mp h)]

theorem typingByHoles (s t : SavedOn V)
    (perm : (s.mission.rows.map (·.hole)).Perm (t.mission.rows.map (·.hole)))
    (trail : s.trail = t.trail) : typingBelief s = typingBelief t := by
  funext i
  have rows (hash : String) :
      s.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash) =
      t.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash) := by
    have h := perm.any_eq (f := fun r => r.id == i && hash == r.place.reading.contentHash)
    simpa only [List.any_map,Function.comp_def] using h
  have typedRows (hash q : String) :
      s.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) =
      t.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) := by
    have h := perm.any_eq (f := fun r => r.id == i && hash == r.place.reading.contentHash && r.typing == .typed q)
    simpa only [List.any_map,Function.comp_def] using h
  simp only [typingBelief,trail,rows,typedRows]

theorem typingOrder (s t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (trail : s.trail = t.trail) : typingBelief s = typingBelief t :=
  typingByHoles s t (perm.map _) trail

/-- The selected mission starts with one row and no held facts. -/
abbrev freshFor (x : StartInput) (goal : Finset V) : SavedOn V :=
  ⟨⟨(start x).entry,(start x).rows,⟨∅,fun _ h => (Finset.notMem_empty _ h).elim⟩,
    fun id => if id = (row x).hole.id then goal else ∅⟩,[],[],none⟩

def fresh (x : StartInput) (fact : V) := freshFor x {fact}

theorem freshGoal (x : StartInput) (fact : V) :
    (fresh x fact).mission.wantOf (row x).hole.id = {fact} ∧
    LifecycleFirstFit.DistinctGoals (fresh x fact).mission := by
  simp [fresh,LifecycleFirstFit.DistinctGoals,start]

/-- Re-anchor only an untyped row. On a new hash use the starting
hole's empty span. A move of the same bytes keeps the span and earlier
answers, but takes the new path and receipt. A typed or
filled row retains its statement and its reading. -/
def reanchor (x : StartInput) (r : Row) : Row :=
  if r.hole.typing = .untyped ∧ r.hole.place.reading.contentHash ≠ x.text.contentHash then
    {r with hole := {r.hole with place := (row x).hole.place}}
  else if r.hole.typing = .untyped ∧ r.hole.place.reading.source.path ≠ x.text.source.path then
    {r with hole := {r.hole with place := {r.hole.place with reading := x.text}}}
  else r

def refresh (x : StartInput) (s : SavedOn V) : SavedOn V :=
  {s with mission := {s.mission with rows := s.mission.rows.map (reanchor x)}}

theorem reanchorSame (x : StartInput) (r : Row)
    (h : r.hole.place.reading.contentHash = x.text.contentHash)
    (path : r.hole.place.reading.source.path = x.text.source.path) :
    reanchor x r = r := by simp [reanchor,h,path]

theorem reanchorMoved (x : StartInput) (r : Row) (h : r.hole.typing = .untyped)
    (same : r.hole.place.reading.contentHash = x.text.contentHash)
    (moved : r.hole.place.reading.source.path ≠ x.text.source.path) :
    (reanchor x r).hole.place = {r.hole.place with reading := x.text} := by
  simp [reanchor,h,same,moved]

theorem reanchorHash (x : StartInput) (r : Row)
    (h : r.hole.place.reading.contentHash = x.text.contentHash) :
    (reanchor x r).hole.place.reading.contentHash = r.hole.place.reading.contentHash := by
  simp [reanchor,h]
  split <;> simp [h]

theorem reanchorTyped (x : StartInput) (r : Row) (h : r.hole.typing ≠ .untyped) :
    reanchor x r = r := by simp [reanchor,h]

theorem reanchorChanged (x : StartInput) (r : Row) (h : r.hole.typing = .untyped)
    (new : r.hole.place.reading.contentHash ≠ x.text.contentHash) :
    (reanchor x r).hole.place = (row x).hole.place := by simp [reanchor,h,new]

theorem reanchorFields (x : StartInput) (r : Row) :
    (reanchor x r).hole.id = r.hole.id ∧ (reanchor x r).hole.typing = r.hole.typing ∧
    (reanchor x r).hole.resolver = r.hole.resolver ∧ (reanchor x r).scope = r.scope ∧
    (reanchor x r).needs = r.needs ∧ (reanchor x r).belief = r.belief := by
  unfold reanchor
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refreshSame (x : StartInput) (s : SavedOn V)
    (h : ∀ r ∈ s.mission.rows, r.hole.place.reading.contentHash = x.text.contentHash ∧
      r.hole.place.reading.source.path = x.text.source.path) :
    refresh x s = s := by
  have eq := List.map_congr_left (g := id) fun r hr => reanchorSame x r (h r hr).1 (h r hr).2
  unfold refresh
  rw [eq,List.map_id]
  cases s; rfl

theorem refreshIdem (x : StartInput) (s : SavedOn V) : refresh x (refresh x s) = refresh x s := by
  unfold refresh
  simp only [List.map_map]
  have eq : reanchor x ∘ reanchor x = reanchor x := by
    funext r
    simp only [Function.comp_apply]
    unfold reanchor
    split
    · simp [row]
    · split <;> simp
  rw [eq]

def purpose : ReturnReasons := [("initial", [.purpose "what is this mission for?"])]

/-- The trail keeps the old judgment. An untyped row starts at the prior
on a new hash with no judgment. Returning to a former hash reads the last
typing there again. A new list cannot replace the original goal. Old
quotations no longer give the new parent's statement.
Leading readings and naming turns reserve a place in the store, not a start. A pre-existing
save with an empty trail retains its original meaning.
The suffix after the first readings. A naming turn lasts one move.
An ordinary click runs to its planned length. An unusable first reply
can leave a one-move empty ending alone. It still belongs here. A
purpose return still requires a preceding naming. -/
@[simp] def preamble : List (EntryOn V) → Bool → List (EntryOn V)
  | [], _ => []
  | .skim _ :: es, named | .operatorAnswer .. :: es, named => preamble es named
  | .naming _ :: es, _ => preamble es true
  | .lengthReached n typed held left prev :: es, named =>
    if n = 1 ∧ typed = false ∧ held = false ∧ left = [] then preamble es named
    else .lengthReached n typed held left prev :: es
  | .returned ds held :: es, named =>
    if named ∧ ds = purpose ∧ held = false then preamble es named else .returned ds held :: es
  | e :: es, _ => e :: es

def skimOnly (s : SavedOn V) :=
  !s.trail.isEmpty && (preamble s.trail false).isEmpty

theorem preambleSuffix (es : List (EntryOn V)) (named : Bool) :
    (preamble es named).IsSuffix es := by
  induction es generalizing named with
  | nil => exact List.suffix_refl _
  | cons e es ih =>
    cases e <;> simp only [preamble] <;> try exact List.suffix_refl _
    all_goals try split
    all_goals first | exact List.suffix_refl _ | exact (ih _).trans (List.suffix_cons _ _)

theorem preambleList (es : List (EntryOn V)) (named : Bool) (l : JudgedList V)
    (tail : List (EntryOn V)) (h : preamble es named = []) :
    preamble (es ++ .conditions l :: tail) named = .conditions l :: tail := by
  induction es generalizing named with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.cons_append,preamble] at h ⊢
    all_goals try split_ifs at h ⊢
    all_goals first | contradiction | exact ih _ h

theorem preamblePassive (es : List (EntryOn V)) (named : Bool) (h : preamble es named = []) :
    ∀ e ∈ es, Passive e := by
  induction es generalizing named with
  | nil => simp
  | cons a es ih =>
    intro e mem
    cases a <;> simp only [preamble] at h
    all_goals try split at h
    all_goals try contradiction
    all_goals rcases List.mem_cons.mp mem with rfl | rest
    all_goals try exact ih _ h _ rest
    all_goals simp [Passive]

/-- The exception to the old test is an empty one-move ending, even
with no naming entry. A save containing just that ending, with or
without leading skims or answers, can still open a list. -/
theorem withoutNaming (s : SavedOn V) (h : ∀ a, EntryOn.naming a ∉ s.trail)
    (ends : ∀ prev, EntryOn.lengthReached 1 false false [] prev ∉ s.trail) :
    skimOnly s = (!s.trail.isEmpty && s.trail.all fun e => match e with
      | .skim _ | .operatorAnswer .. => true
      | _ => false) := by
  have eq (es : List (EntryOn V)) (no : ∀ a, EntryOn.naming a ∉ es)
      (clean : ∀ prev, EntryOn.lengthReached 1 false false [] prev ∉ es) :
      (preamble es false).isEmpty = (es.all fun e => match e with
        | .skim _ | .operatorAnswer .. => true
        | _ => false) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have tail := ih (fun a mem => no a (List.mem_cons_of_mem _ mem))
        (fun p mem => clean p (List.mem_cons_of_mem _ mem))
      cases e
      case lengthReached n typed held left prev =>
        rw [preamble]
        split
        · rename_i matchEnd
          rcases matchEnd with ⟨rfl,rfl,rfl,rfl⟩
          exact (clean prev List.mem_cons_self).elim
        · rfl
      case naming a => exact (no a List.mem_cons_self).elim
      all_goals simp [preamble,tail]
  rw [skimOnly,eq _ h ends]

def begun (s : Option (SavedOn V)) := s.any fun u => !skimOnly u

theorem endingAlone (s : SavedOn V) (prev : Bool)
    (h : s.trail = [.lengthReached 1 false false [] prev]) :
    begun (some s) = false := by
  simp [begun,skimOnly,h]

def resumeOn (x : StartInput) (fact : V) (saved : Option (SavedOn V))
    (list : Option (JudgedList V) := none) : SavedOn V :=
  match saved, list with
  | some s, none => refresh x s
  | some s, some l =>
    if skimOnly s && decide (l.issue x.text.contentHash = none) then
      {freshFor x l.goals with trail := s.trail ++ [.conditions l]}
    else refresh x s
  | none, none => fresh x fact
  | none, some l =>
    if l.issue x.text.contentHash = none then
      {freshFor x l.goals with trail := [.conditions l]}
    else fresh x fact

abbrev resume (x : StartInput) := resumeOn x ()

/-- A credited fill settles a row. Otherwise its goal must be nonempty and held.
An empty goal says nothing was stated. It cannot deliver an untouched mission. -/
def settled (s : SavedOn V) (r : Row) : Prop :=
  credited s.mission r ∨
    (s.mission.wantOf r.hole.id).Nonempty ∧
    s.mission.wantOf r.hole.id ⊆ (LifecycleFirstFit.facts s.mission).holds

def delivered (s : SavedOn V) : Bool :=
  s.mission.rows.all fun r => decide (r.scope = .inScope → settled s r)

/-- Credit the facts actually held, including those owed by several rows. -/
def finish (s : SavedOn V) := (LifecycleFirstFit.facts s.mission).holds

/-- Compare against the goal and held facts at judgment time. Keep the
judge's omissions separate from the comparison, including any overlap. -/
def missing (s : SavedOn V) (id : String) (p : FittedPattern V) :=
  (s.mission.wantOf id \ finish s) \ p.square.thenYields

def partFacts (s : SavedOn V) (id : String) (p : FittedPattern V) (omitted : Finset V) :=
  if omitted ∪ missing s id p = ∅ then ∅
  else (s.mission.wantOf id ∩ p.square.thenYields) \ omitted

omit [Fintype V] in
theorem oneValue [Subsingleton V] (want held yields : Finset V) (outstanding : ¬ yields ⊆ held) :
    (want \ held) \ yields = ∅ := by
  obtain ⟨v,hv,_⟩ := Finset.not_subset.mp outstanding
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact (Finset.mem_sdiff.mp hu).2 (Subsingleton.elim v u ▸ hv)

theorem coversRead (s : SavedOn V) (id : String) (p : FittedPattern V) (d : TypingVerdict)
    (omitted : Finset V) (full : s.mission.wantOf id \ finish s ⊆ p.square.thenYields) :
    typingRead d (omitted ∪ missing s id p) = typingRead d omitted := by
  rw [missing,Finset.sdiff_eq_empty_iff_subset.mpr full,Finset.union_empty]

theorem partGiven (s : SavedOn V) (id : String) (p : FittedPattern V) (omitted : Finset V)
    {v : V} (h : v ∈ partFacts s id p omitted) :
    v ∈ p.square.thenYields ∧ v ∈ s.mission.wantOf id ∧ v ∉ omitted := by
  unfold partFacts at h
  split at h
  · simp at h
  · exact ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2,
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).1,(Finset.mem_sdiff.mp h).2⟩

theorem sources (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows) (done : settled s r)
    {v : V} (wanted : v ∈ s.mission.wantOf r.hole.id) :
    v ∈ s.mission.stated.holds ∨ ∃ t ∈ s.mission.rows, credited s.mission t ∧
      v ∈ s.mission.wantOf t.hole.id := by
  rcases done with filled | covered
  · exact .inr ⟨r,listed,filled,wanted⟩
  · exact factsHeld.mp (covered.2 wanted)

theorem agrees (s : SavedOn V) (h : ∀ r ∈ s.mission.rows, r.scope = .inScope →
    (s.mission.wantOf r.hole.id).Nonempty) :
    delivered s = true ↔ LifecyclePlanBoundary.report (fun _ : Unit => s.mission) ()
      (finish s) = .delivered := by
  simp [delivered, LifecyclePlanBoundary.report, LifecyclePlanBoundary.missing, finish,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro done r hr sc v hv
    exact factsHeld.mpr (sources s r hr ((done r hr).resolve_left (not_not.mpr sc)) hv)
  · intro done r hr
    by_cases sc : r.scope = .inScope
    · exact .inr (.inr ⟨h r hr sc, done r hr sc⟩)
    · exact .inl sc

theorem freshOpen (x : StartInput) (v : V) : delivered (fresh x v) = false := by
  simp [delivered,settled,fresh,start,row,LifecycleFirstFit.facts,creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]

theorem resumeOpen (x : StartInput) (v : V) (list : Option (JudgedList V)) :
    delivered (resumeOn x v none list) = false := by
  cases list with
  | none => exact freshOpen x v
  | some l =>
    simp only [resumeOn]
    split
    · rename_i ok
      have ne : l.goals.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) (l.enough ok))
      simp [delivered,settled,start,row,LifecycleFirstFit.facts,creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,ne,Finset.subset_iff]
      exact ne
    · exact freshOpen x v

def met (s : SavedOn V) (i : String) :=
  ∃ t ∈ s.mission.rows, t.hole.id = i ∧ settled s t

theorem filledDone (s : SavedOn V) (r : Row) (h : LifecycleHoleContext.Filled r)
    (ready : ∀ i ∈ r.needs.getD [], met s i) : settled s r := by
  apply Or.inl
  apply creditRule _ _ h
  intro i hi
  obtain ⟨t,ht,rfl,d⟩ := ready i hi
  exact ⟨t,ht,rfl,d.imp id (fun e => ⟨e.1,fun v hv => factsHeld.mp (e.2 hv)⟩)⟩

/-- A later fill releases every dependent reached by the same rule, without
a second attempt or a separate write of the dependent's facts. -/
theorem released (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (h : LifecycleHoleContext.Filled r) (ready : ∀ i ∈ r.needs.getD [], met s i) :
    s.mission.wantOf r.hole.id ⊆ finish s :=
  fun _ hv => factsHeld.mpr (sources s r listed (filledDone s r h ready) hv)

/-- The row's recorded belief, before any comparison reading. Split
shares account for this saved belief. -/
@[simp] def storedPrior (s : SavedOn V) (i : String) : ℚ :=
  ((s.mission.rows.find? (fun r => r.hole.id == i)).bind Row.belief).getD provisional.adequacy

@[simp] def chanceReading (s : SavedOn V) := s.current.bind (·.chances)

/-- The single attempt reading during comparison and work. Off the
comparison path the saved or provisional belief is the same as before. -/
def prior (s : SavedOn V) : Action → ℚ
  | .attemptFill i => (chanceReading s).elim (storedPrior s i) (fun read => read.attempt i)
  | _ => provisional.adequacy

theorem priorWithoutReading (s : SavedOn V) (i : String) (plain : chanceReading s = none) :
    prior s (.attemptFill i) = storedPrior s i := by
  simp only [prior,plain,Option.elim_none]

theorem priorWithReading (s : SavedOn V) (i : String) (read : LifecyclePreferenceTable.ChanceReadout)
    (active : chanceReading s = some read) : prior s (.attemptFill i) = read.attempt i := by
  simp only [prior,active,Option.elim_some]

section Resume
variable (x : StartInput) (s : SavedOn V)

theorem refreshFields :
    (refresh x s).mission.entry = s.mission.entry ∧
    (refresh x s).mission.wantOf = s.mission.wantOf ∧
    (refresh x s).mission.stated = s.mission.stated ∧
    (refresh x s).trail = s.trail ∧
    ∀ i, (∀ r ∈ s.mission.rows, r.hole.id = i →
        r.hole.typing ≠ .untyped ∨ r.hole.place.reading.contentHash = x.text.contentHash) →
      typingBelief (refresh x s) i = typingBelief s i := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i same
  have rows (hash : String) :
      (refresh x s).mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash) =
      s.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash) := by
    apply Bool.eq_iff_iff.mpr
    simp only [refresh,List.any_eq_true,List.mem_map,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨r,hr,rfl⟩,id,eq⟩
      rw [(reanchorFields x r).1] at id
      rcases same r hr id with h|h
      · rw [reanchorTyped _ _ h] at eq
        exact ⟨r,hr,id,eq⟩
      · rw [reanchorHash _ _ h] at eq
        exact ⟨r,hr,id,eq⟩
    · rintro ⟨r,hr,id,eq⟩
      refine ⟨reanchor x r,⟨r,hr,rfl⟩,?_⟩
      rcases same r hr id with h|h
      · rw [reanchorTyped _ _ h]; exact ⟨id,eq⟩
      · rw [reanchorHash _ _ h]; exact ⟨(reanchorFields x r).1.trans id,eq⟩
  have typedRows (hash q : String) :
      (refresh x s).mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) =
      s.mission.rows.any (fun r => r.hole.id == i && hash == r.hole.place.reading.contentHash && r.hole.typing == .typed q) := by
    apply Bool.eq_iff_iff.mpr
    simp only [refresh,List.any_eq_true,List.mem_map,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨r,hr,rfl⟩,⟨id,eq⟩,typed⟩
      rw [(reanchorFields x r).1] at id
      rw [(reanchorFields x r).2.1] at typed
      rcases same r hr id with h|h
      · rw [reanchorTyped _ _ h] at eq
        exact ⟨r,hr,⟨id,eq⟩,typed⟩
      · rw [reanchorHash _ _ h] at eq
        exact ⟨r,hr,⟨id,eq⟩,typed⟩
    · rintro ⟨r,hr,⟨id,eq⟩,typed⟩
      refine ⟨reanchor x r,⟨r,hr,rfl⟩,?_⟩
      rcases same r hr id with h|h
      · rw [reanchorTyped _ _ h]; exact ⟨⟨id,eq⟩,typed⟩
      · rw [reanchorHash _ _ h]; exact ⟨⟨(reanchorFields x r).1.trans id,eq⟩,(reanchorFields x r).2.1.trans typed⟩
  simp only [typingBelief,show (refresh x s).trail = s.trail from rfl,rows,typedRows]

theorem refreshTyped (h : ∀ r ∈ s.mission.rows, r.hole.typing ≠ .untyped) :
    refresh x s = s := by
  have eq := List.map_congr_left (g := id) fun r hr => reanchorTyped x r (h r hr)
  unfold refresh
  rw [eq,List.map_id]
  cases s; rfl

theorem mappedExists (rs : List Row) (p : Row → Prop) :
    (∃ t ∈ rs.map (reanchor x), p t) ↔ ∃ t ∈ rs, p (reanchor x t) := by
  constructor
  · rintro ⟨t,ht,ok⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact ⟨u,hu,ok⟩
  · rintro ⟨t,ht,ok⟩
    exact ⟨_,List.mem_map_of_mem ht,ok⟩

theorem refreshCredit (r : Row) : credited (refresh x s).mission r ↔ credited s.mission r := by
  have keep (u : Row) (h : LifecycleHoleContext.Filled u) : reanchor x u = u := by
    obtain ⟨_,q,e⟩ := h
    exact reanchorTyped _ _ (by simp [e])
  have supportsEq (p : Row → Prop) (closed : ∀ u, p u → LifecycleHoleContext.Filled u)
      (u : Row) : supports (refresh x s).mission p u ↔ supports s.mission p u := by
    have same (t : Row) : p (reanchor x t) ↔ p t := by
      by_cases h : reanchor x t = t
      · rw [h]
      have f : ¬ LifecycleHoleContext.Filled t := fun v => h (keep t v)
      have g : ¬ LifecycleHoleContext.Filled (reanchor x t) := by
        simpa [LifecycleHoleContext.Filled,(reanchorFields x t).2.2.2.1,(reanchorFields x t).2.1] using f
      exact iff_of_false (fun z => g (closed _ z)) (fun z => f (closed _ z))
    simp only [supports,refresh,mappedExists,
      (reanchorFields x _).1,same]
  constructor
  · intro h
    apply h (credited s.mission)
    intro u f supp
    exact creditRule _ _ f ((supportsEq _ (creditFilled _) u).mp supp)
  · intro h
    apply h (credited (refresh x s).mission)
    intro u f supp
    exact creditRule _ _ f ((supportsEq _ (creditFilled _) u).mpr supp)

theorem refreshFacts : finish (refresh x s) = finish s := by
  ext v
  rw [finish,finish,factsHeld,factsHeld]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,hu,ok,goal⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    have id := (reanchorFields x t).1
    rw [id] at goal
    have filled := creditFilled _ _ ok
    have keep := reanchorTyped x t (by
      obtain ⟨_,q,e⟩ := filled
      rw [(reanchorFields x t).2.1] at e
      simp [e])
    rw [keep] at ok
    exact ⟨t,ht,(refreshCredit x s t).mp ok,goal⟩
  · rintro ⟨u,hu,ok,goal⟩
    have filled := creditFilled _ _ ok
    have keep := reanchorTyped x u (by obtain ⟨_,q,e⟩ := filled; simp [e])
    exact ⟨u,List.mem_map.mpr ⟨u,hu,keep⟩,(refreshCredit x s u).mpr ok,goal⟩

theorem refreshSettled (r : Row) : settled (refresh x s) (reanchor x r) ↔ settled s r := by
  have eq : credited (refresh x s).mission (reanchor x r) ↔ credited s.mission r := by
    rw [refreshCredit]
    by_cases h : reanchor x r = r
    · rw [h]
    have f : ¬ LifecycleHoleContext.Filled r := by
      rintro ⟨_,q,e⟩
      exact h (reanchorTyped _ _ (by simp [e]))
    have g : ¬ LifecycleHoleContext.Filled (reanchor x r) := by
      simpa [LifecycleHoleContext.Filled,(reanchorFields x r).2.2.2.1,(reanchorFields x r).2.1] using f
    exact iff_of_false (fun z => g (creditFilled _ _ z)) (fun z => f (creditFilled _ _ z))
  unfold settled
  rw [eq,(reanchorFields x r).1,show (LifecycleFirstFit.facts (refresh x s).mission).holds =
    (LifecycleFirstFit.facts s.mission).holds from refreshFacts x s]
  rfl

theorem refreshDelivered : delivered (refresh x s) = delivered s := by
  apply Bool.eq_iff_iff.mpr
  simp only [delivered,List.all_eq_true,decide_eq_true_eq,show (refresh x s).mission.rows =
    s.mission.rows.map (reanchor x) from rfl,List.forall_mem_map,(reanchorFields x _).2.2.2.1,refreshSettled]

theorem refreshMet (i : String) : met (refresh x s) i ↔ met s i := by
  simp only [met,show (refresh x s).mission.rows = s.mission.rows.map (reanchor x) from rfl,
    mappedExists,(reanchorFields x _).1,refreshSettled]

theorem refreshPrior (a : Action) : prior (refresh x s) a = prior s a := by
  cases a <;> try rfl
  simp only [prior,chanceReading,storedPrior,refresh,List.find?_map,Function.comp_def,(reanchorFields x _).1,Option.bind_map]
  rename_i i
  cases s.mission.rows.find? (fun r => r.hole.id == i) with
  | none => rfl
  | some r => simp [(reanchorFields x r).2.2.2.2.2]

end Resume

def direct (b : ℚ) := LifecycleCostLearning.fixedDirect b

def wins (b : ℚ) :=
  (direct b).expectedFreeEnergy obs attemptPolicy 0 <
    (direct provisional.adequacy).expectedFreeEnergy obs returnPolicy 0

theorem half : direct (1/2) = base provisional := LifecycleCostLearning.fixedHalf

set_option maxHeartbeats 600000 in
@[simp] theorem winsHalf : wins (1/2) := by
  have h := LifecycleFirstStep.scores LifecycleStart.Example.single
  rw [LifecycleFirstStep.projection] at h
  change (base provisional).expectedFreeEnergy obs attemptPolicy 0 = _ ∧
    (base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at h
  rw [wins,half,show direct provisional.adequacy = base provisional from half,h.1,h.2,EReal.coe_lt_coe_iff]
  exact LifecycleFirstStep.order

@[simp] theorem winsHalfInv : wins 2⁻¹ := by simpa [one_div] using winsHalf

/-- The standalone one-list comparison keeps the original fixed trial.
The whole click uses this cost-aware comparison at every hand-over. -/
def liveWins (current : Option LifecyclePreferenceTable.Readout) (b : ℚ) :=
  match current with
  | none => wins b
  | some t => LifecycleCostLearning.wins t.costs b t.preference

def beats (s : SavedOn V) (i : String) := liveWins s.current (prior s (.attemptFill i))

@[simp] theorem fixedWins (b : ℚ) : liveWins none b = wins b := rfl

theorem startWin (b : ℚ) : liveWins (some LifecyclePreferenceTable.startReadout) b ↔ wins b :=
  LifecycleCostLearning.startWins b

/-- With no learned pass, the half-belief attempt wins for every cost table. -/
theorem liveHalf (t : Option LifecyclePreferenceTable.Readout)
    (base : (t.getD LifecyclePreferenceTable.startReadout).learned = none) : liveWins t (1/2) := by
  cases t with
  | none => exact winsHalf
  | some c =>
    change c.learned = none at base
    rw [liveWins,LifecyclePreferenceTable.Readout.preference,base]
    exact LifecycleCostLearning.halfWins c.costs

theorem liveRetry (t : Option LifecyclePreferenceTable.Readout) (h : t = none) :
    liveWins t (1/10) ↔ wins (1/10) := by rw [h]; rfl

def assumed (s : SavedOn V) (r : Row) : List String :=
  let ids := s.mission.rows.map (·.hole.id)
  (r.needs.getD []).filter fun i => decide (¬ met s i ∧ ids.idxOf i < ids.idxOf r.hole.id ∧
    ∃ t ∈ s.mission.rows, t.hole.id = i ∧ t.scope = .inScope ∧ t.hole.typing ≠ .untyped ∧
      (LifecycleHoleContext.Filled t ∨ beats s i))

@[simp] theorem assumedEmpty (s : SavedOn V) (r : Row) (free : r.needs.getD [] = []) :
    assumed s r = [] := by simp [assumed,free]

def waitingNeed (s : SavedOn V) (r : Row) :=
  ∃ i ∈ r.needs.getD [], ¬ met s i ∧ i ∉ assumed s r

/-- A settled row has no outstanding work to wait for. -/
def waits (s : SavedOn V) (r : Row) := ¬ settled s r ∧ waitingNeed s r

/-- An available typed row may be attempted when it has no need left waiting. -/
def canFill (s : SavedOn V) (r : Row) (i : String) : Prop :=
  Available s.mission.rows r ∧ r.hole.resolver ≠ .operator ∧ i = r.hole.id ∧
    (∃ q, r.hole.typing = .typed q) ∧ ¬ waitingNeed s r

/-- A restored row receives the words, as does a row handed back
by the operator on a return. A length or other last entry can only
restore beliefs. The caller supplies the trail position, never the ids. -/
def answerFor (s : SavedOn V) (id : String) : EntryOn V → Bool
  | .naming _ => false
  | .skim n => n.raised.isSome && n.reply.row == some id
  | .operatorAnswer i _ _ true ids =>
    ids.contains id || match s.trail[i]? with
    | some (.returned ds _) => ds.any fun item => item.1 == id && item.2.contains .operator
    | _ => false
  | _ => false

/-- The worker sees the failed attempts on this statement since the last
accepted typing of the row. The original entries distinguish the worker's
words from a judge's evidence, including its receipt. -/
def workerHistory (s : SavedOn V) (r : Row) : List (EntryOn V) :=
  match r.hole.typing with
  | .typed q =>
    let recent := s.trail.reverse.takeWhile fun
      | .typing b .. => !(b.before.id == r.hole.id && b.observation.verdict == .adequate)
      | _ => true
    recent.reverse.filter fun
      | .notDone id statement .. => id == r.hole.id && statement == q
      | .fill statement o _ _ _ audit => o.holeId == r.hole.id && statement == q &&
          (o.value == .recordedMismatch || audit.isSome)
      | e => answerFor s r.hole.id e
  | _ => s.trail.filter (answerFor s r.hole.id)

def reported (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  (∃ id q w reason receipt b next ids,
    EntryOn.notDone id q w reason receipt b next ids c.textHash ∈ workerHistory s r) ∨
    ∃ q o b next ids audit d,
      EntryOn.fill q o b next ids (some audit) ∈ workerHistory s r ∧
        o.value = .recordedMismatch ∧ audit.textHash = c.textHash ∧
        audit.review.diagnosis = some d ∧ d.fault = .statement

/-- A worker's report opens the split question on this version only.
The typed parent supplies its own statement and current belief. A single
outstanding fact suffices for a lemma question after a worker report or
a judgment that the statement was at fault. -/
def workerReady (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  canFill s r r.hole.id ∧ ¬ settled s r ∧ r.hole.place.reading.contentHash = c.textHash ∧
  1 ≤ (s.mission.wantOf r.hole.id \ finish s).card ∧ reported c s r

theorem refreshAssumed (x : StartInput) (s : SavedOn V) (r : Row) :
    assumed (refresh x s) (reanchor x r) = assumed s r := by
  unfold assumed
  dsimp only
  rw [show (refresh x s).mission.rows = s.mission.rows.map (reanchor x) from rfl,
    List.map_map,(reanchorFields x r).1,(reanchorFields x r).2.2.2.2.1]
  rw [show (fun t : Row => t.hole.id) ∘ reanchor x = fun t => t.hole.id from
    funext fun t => (reanchorFields x t).1]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,refreshMet,(reanchorFields x _).1,
    mappedExists,(reanchorFields x _).2.2.2.1,
    (reanchorFields x _).2.1,LifecycleHoleContext.Filled,beats,refreshPrior,show (refresh x s).current = s.current from rfl]

theorem refreshCanFill (x : StartInput) (s : SavedOn V) (r : Row) (i : String)
    (ht : r.hole.typing ≠ .untyped) :
    canFill (refresh x s) r i ↔ canFill s r i := by
  have mem : r ∈ (refresh x s).mission.rows ↔ r ∈ s.mission.rows := by
    constructor
    · intro h
      obtain ⟨t,ht',e⟩ := List.mem_map.mp h
      have typed : t.hole.typing ≠ .untyped := by
        rw [← e,(reanchorFields x t).2.1] at ht
        exact ht
      rw [reanchorTyped x t typed] at e
      exact e ▸ ht'
    · exact fun h => List.mem_map.mpr ⟨r,h,reanchorTyped x r ht⟩
  have ids := refreshAssumed x s r
  rw [reanchorTyped x r ht] at ids
  simp only [canFill,Available,mem,waitingNeed,refreshMet,ids]

@[simp] theorem noNeeds (s : SavedOn V) (r : Row) (h : r.needs.getD [] = []) :
    ¬ waitingNeed s r := by simp [waitingNeed,h]

theorem waitsOld (s : SavedOn V) (r : Row) {table} (ok : TableOK table s.mission.rows)
    (hr : r ∈ s.mission.rows) (w : waits s r)
    (free : ∀ t ∈ s.mission.rows, LifecycleHoleContext.Filled t → t.needs.getD [] = []) : LifecycleHoleContext.Waiting s.mission.rows r := by
  obtain ⟨i,hi,missing,_⟩ := w.2
  cases h : r.needs with
  | none => simp [h] at hi
  | some ids =>
    rw [h] at hi
    obtain ⟨t,ht,eq⟩ := (ok.2.2 r hr).2.1 ids h i hi
    exact ⟨i,⟨ids,h,hi⟩,t,ht,eq,fun f => missing ⟨t,ht,eq,.inl ((freeCredit _ _ (free t ht f)).mpr f)⟩⟩

theorem sameWaiting (s t : SavedOn V) (_perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
    (free : ∀ r ∈ s.mission.rows, r.needs.getD [] = []) :
    ∀ r ∈ s.mission.rows, waits s r ↔ waits t r := by
  intro r hr
  have done : settled s r ↔ settled t r := by
    unfold settled
    unfold finish at held
    rw [same,held,freeCredit _ _ (free r hr),freeCredit _ _ (free r hr)]
  by_cases h : settled s r
  · simp [waits,h,done.mp h]
  · simp [waits,waitingNeed,free r hr]

theorem blocked (s : SavedOn V) (r : Row) (i : String) (need : i ∈ r.needs.getD [])
    (missing : ¬ met s i) (notAssumed : i ∉ assumed s r) : ¬ canFill s r r.hole.id :=
  fun h => h.2.2.2.2 ⟨i,need,missing,notAssumed⟩

theorem unavailableNeed (s : SavedOn V) (r t : Row) (ht : t ∈ s.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (need : t.hole.id ∈ r.needs.getD []) (missing : ¬ settled s t)
    (bad : t.scope ≠ .inScope ∨ t.hole.typing = .untyped) : ¬ canFill s r r.hole.id := by
  have eq (u : Row) (hu : u ∈ s.mission.rows) (id : u.hole.id = t.hole.id) :=
    List.inj_on_of_nodup_map unique hu ht id
  apply blocked s r _ need
  · rintro ⟨u,hu,id,done⟩
    exact missing (eq u hu id ▸ done)
  · simp only [assumed,List.mem_filter,decide_eq_true_eq]
    rintro ⟨_,_,_,u,hu,id,scope,typed,_⟩
    have same := eq u hu id
    subst u
    rcases bad with aside|untyped
    · exact aside scope
    · exact typed untyped

theorem laterNeed (s : SavedOn V) (r : Row) (i : String) (need : i ∈ r.needs.getD [])
    (missing : ¬ met s i)
    (later : (s.mission.rows.map (·.hole.id)).idxOf r.hole.id ≤
      (s.mission.rows.map (·.hole.id)).idxOf i) : ¬ canFill s r r.hole.id := by
  apply blocked s r i need missing
  simp [assumed,not_lt_of_ge later]

theorem mutualNeeds (s : SavedOn V) (r t : Row) (hr : t.hole.id ∈ r.needs.getD [])
    (ht : r.hole.id ∈ t.needs.getD []) (mr : ¬ met s r.hole.id) (mt : ¬ met s t.hole.id) :
    ¬ (canFill s r r.hole.id ∧ canFill s t t.hole.id) := by
  rintro ⟨a,b⟩
  rcases le_total ((s.mission.rows.map (·.hole.id)).idxOf r.hole.id)
      ((s.mission.rows.map (·.hole.id)).idxOf t.hole.id) with h|h
  · exact laterNeed s r _ hr mt h a
  · exact laterNeed s t _ ht mr h b

/-- The latest relevant answer decides. A write consumes the request, even
when a later fit of the written pattern is refused. -/
def needsWrite (id hash : String) : List (EntryOn V) → Bool
  | [] => false
  | .noAnswer k i h _ _ :: rest => if k = .write ∧ i = id ∧ h = hash then false else needsWrite id hash rest
  | .noneFits i h _ _ _ :: rest => if i = id ∧ h = hash then true else needsWrite id hash rest
  | .written i h _ :: rest => if i = id ∧ h = hash then false else needsWrite id hash rest
  | _ :: rest => needsWrite id hash rest

/-- A negative answer closes just its request on this row and text. A
writer's answer consumes the outstanding write. The ordinary fit question
is exhausted, but a separately earned split is still available. -/
@[simp] def closed (s : SavedOn V) (id hash : String) (request : Request) :=
  ∃ who words, EntryOn.noAnswer request id hash who words ∈ s.trail

variable (c : ViewOn V)
/-- An adequate typing can replace this row's goal. Read only the suffix
after its last adequate typing, even if the new goal equals the old one.
Earlier refusals remain in the trail. Nothing is saved twice. -/
def narrow (s : SavedOn V) (r : Row) : List (HoleStatement × Citation × String × Finset V) :=
  let recent := s.trail.reverse.takeWhile fun
    | .typing b .. => !(b.before.id == r.hole.id && b.observation.verdict == .adequate)
    | _ => true
  recent.reverse.filterMap fun
    | .typing b omitted _ found covered .. =>
      let o := b.observation
      if b.before.id = r.hole.id ∧ o.evidence.artifactRevision = c.textHash ∧
          leavesOut b (omitted ∪ found) covered ∧ (covered \ finish s).Nonempty then
        o.pattern.map fun (name,hash) =>
          (o.proposal,⟨b.before.id,name,hash,o.evidence.artifactRevision⟩,o.evidence.judge,covered \ finish s)
      else none
    | _ => none

theorem narrowAfterAdequate (s : SavedOn V) (r : Row) (b : TypingBreadcrumb)
    (omitted : Finset V) (said : TypingVerdict)
    (id : b.before.id = r.hole.id) (yes : b.observation.verdict = .adequate) :
    narrow c {s with trail := s.trail ++ [.typing b omitted said]} r = [] := by
  simp [narrow,id,yes]

theorem narrowAfterRefusal (s : SavedOn V) (r : Row) (b : TypingBreadcrumb)
    (omitted : Finset V) (said : TypingVerdict) (found covered : Finset V) (name hash : String)
    (id : b.before.id = r.hole.id) (text : b.observation.evidence.artifactRevision = c.textHash)
    (pattern : b.observation.pattern = some (name,hash))
    (left : leavesOut b (omitted ∪ found) covered) (part : (covered \ finish s).Nonempty) :
    narrow c {s with trail := s.trail ++ [.typing b omitted said found covered]} r =
      narrow c s r ++ [(b.observation.proposal,⟨b.before.id,name,hash,c.textHash⟩,
        b.observation.evidence.judge,covered \ finish s)] := by
  simp [narrow,id,text,pattern,left,left.1,finish, show (covered \ (LifecycleFirstFit.facts s.mission).holds).Nonempty from part]

/-- The singleton test belongs to the judgment, not today's goal. -/
def singleHistory (s : SavedOn V) (id : String) (v : V) :=
  ∀ b named said found covered words reviewer, EntryOn.typing b named said found covered words reviewer ∈ s.trail →
    b.before.id = id → named ∪ found ⊆ {v} ∧ covered ⊆ {v}

theorem noSinglePart (s : SavedOn V) (r : Row) (v : V)
    (one : singleHistory s r.hole.id v) : narrow c s r = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e mem
  have old := List.mem_reverse.mp ((List.takeWhile_prefix _).subset (List.mem_reverse.mp mem))
  cases e <;> try rfl
  rename_i b named said found covered words reviewer
  dsimp only
  rw [if_neg]
  rintro ⟨id,_,⟨_,⟨x,hx⟩,disjoint⟩,y,hy⟩
  have hy := (Finset.mem_sdiff.mp hy).1
  have sub := one b named said found covered words reviewer old id
  have eq := (Finset.mem_singleton.mp (sub.1 hx)).trans (Finset.mem_singleton.mp (sub.2 hy)).symm
  exact Finset.disjoint_left.mp disjoint hx (eq.symm ▸ hy)

def refused (id textHash : String) (s : SavedOn V) : List String :=
  s.trail.filterMap fun
    | .typing b .. =>
      if b.before.id = id ∧ b.observation.evidence.artifactRevision = textHash ∧
          b.observation.verdict = .inadequate then b.observation.pattern.map Prod.snd else none
    | .fitted f verdict _ =>
      if f.cited.row = id ∧ f.cited.textHash = textHash ∧ f.independent ∧ (verdict ≠ .fits ∨ f.judgment.read.1 ≠ .fits) then some f.cited.hash else none
    | _ => none

def listedPattern (id : String) (p : FittedPattern V) :=
  p.rowId = id ∧ p.reading.contentHash = c.textHash ∧
    (p.patternId,p.patternHash) ∈ c.library

def answered (id textHash : String) (s : SavedOn V) : List String :=
  refused id textHash s ++ s.trail.filterMap fun
    | .fitted f .fits _ =>
      if f.cited.row = id ∧ f.cited.textHash = textHash ∧ f.positive then some f.cited.hash else none
    | _ => none

/-- A written pattern is identified by its hash across rows, readings and names.
The caller supplies known authors in the view, including work on other missions.
The mission's own writes still count if the view has lost an author. -/
@[simp] def writtenBy (hash judge : String) (trail : List (EntryOn V)) :=
  trail.any fun
    | .written _ _ entries => entries.any fun e => e.1.2 == hash && e.2 == judge
    | _ => false

@[simp] def listedWriter (hash judge : String) :=
  c.entries.any fun l => l.key.2 == hash && l.writer == some judge

@[simp] def mayJudge (s : SavedOn V) (hash judge : String) :=
  !listedWriter c hash judge && !writtenBy hash judge s.trail

def askable (s : SavedOn V) (id : String) (p : FittedPattern V) :=
  listedPattern c id p ∧ p.patternHash ∉ answered id c.textHash s

def single (p : FittedPattern V) : Catalogue V := [(p,.fits)]
def only (p : FittedPattern V) : Index (single p) := ⟨0,by simp [single]⟩

theorem oneComparison [Subsingleton V] {s : SavedOn V} {p : FittedPattern V} {r : Row}
    {text : String} (ok : EligibleIndex text s.mission (judgments s.trail) (single p) (only p) r) :
    missing s r.hole.id p = ∅ := oneValue _ _ _ ok.outstanding


/-- A positive entry records the fit verdict. Check the present row and
the named square with the existing eligibility test. The square itself
comes from the caller, never from a saved function. Supply the original
pattern with its original reading after a move. Its note still matches,
and Cited compares the current row to the cited content hash. -/
def fitsInHand (s : SavedOn V) (r : Row) : List (String × String) :=
  s.trail.filterMap fun
    | .fitted f .fits _ =>
      if ∃ p : FittedPattern V, note p f.statement f.judge f.judgment = f ∧ listedPattern c r.hole.id p ∧
          p.patternHash ∉ refused r.hole.id c.textHash s ∧
          EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r then
        (if f.positive ∧ mayJudge c s f.cited.hash f.judge then some (f.cited.name,f.cited.hash) else none) else none
    | _ => none

/-- The caller still supplies the judgment predicates. The saved fields
determine every other eligibility test. Neither spoiledBy nor inEffect
enters this test. -/
theorem sameEligibility (s : SavedOn V) (r : Row) {p u : FittedPattern V} {q z : String}
    (eq : note p q = note u z)
    (joint : JointFit p.tension p.ground p.result r.hole p.square ↔
      JointFit u.tension u.ground u.result r.hole u.square) :
    EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r ↔
    EligibleIndex c.text s.mission (judgments s.trail) (single u) (only u) r := by
  have move {p u : FittedPattern V} {q z : String} (eq : note p q = note u z)
      (joint : JointFit p.tension p.ground p.result r.hole p.square →
        JointFit u.tension u.ground u.result r.hole u.square)
      (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r) :
      EligibleIndex c.text s.mission (judgments s.trail) (single u) (only u) r := by
    have facts := sameFacts eq
    have reading : p.reading = u.reading := congrArg FitNote.reading eq
    have row : p.rowId = u.rowId := congrArg (fun f => f.cited.row) eq
    have author : p.fitter = u.fitter := congrArg FitNote.fitter eq
    have judge : p.judge = u.judge := congrArg FitNote.judge eq
    have question : LifecycleFirstFit.question p = LifecycleFirstFit.question u :=
      congrArg (fun f => (f.cited.row,some (f.cited.name,f.cited.hash),f.cited.textHash)) eq
    have cited : LifecycleFirstFit.Cited c.text r p := ok.fit.2.2.1
    have bounds (a b : Finset V) (ap) (bu) (same : spansFor p a ap = spansFor u b bu)
        (v : V) (hv : v ∈ b) :
        (u.cite v (bu hv)).startByte < (u.cite v (bu hv)).endByte ∧
        (u.cite v (bu hv)).endByte ≤ c.text.utf8ByteSize := by
      have mem : (v,(u.cite v (bu hv)).startByte,(u.cite v (bu hv)).endByte) ∈ spansFor p a ap :=
        same.symm ▸ Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩
      obtain ⟨w,_,e⟩ := Finset.mem_image.mp mem
      have h := cited.2.2.1 w.val (ap w.property)
      exact ⟨by rw [← (Prod.mk.inj (Prod.mk.inj e).2).1,← (Prod.mk.inj (Prod.mk.inj e).2).2]; exact h.1,
        by rw [← (Prod.mk.inj (Prod.mk.inj e).2).2]; exact h.2⟩
    refine ⟨ok.listed,ok.unique,ok.untyped,⟨ok.fit.1,ok.fit.2.1,⟨cited.1.trans (congrArg (·.contentHash) reading),
      cited.2.1.trans row,?_,author ▸ cited.2.2.2.1,judge ▸ cited.2.2.2.2.1,
      by change u.judge ≠ u.fitter; rw [← judge,← author]; exact cited.2.2.2.2.2⟩,rfl,ok.fit.2.2.2.2.1,
      joint ok.fit.2.2.2.2.2⟩,ok.work,?_,?_,?_⟩
    · intro v hv
      change (u.cite v hv).startByte < (u.cite v hv).endByte ∧ (u.cite v hv).endByte ≤ c.text.utf8ByteSize
      rcases Finset.mem_union.mp hv with h|h
      · rcases Finset.mem_union.mp h with h|h
        · exact bounds _ _ (by intro v hv; simp [hv]) (by intro v hv; simp [hv]) (congrArg FitNote.ifSpans eq) v h
        · exact bounds _ _ (by intro v hv; simp [hv]) (by intro v hv; simp [hv]) (congrArg FitNote.howeverSpans eq) v h
      · exact bounds _ _ (by intro v hv; simp [hv]) (by intro v hv; simp [hv]) (congrArg FitNote.becauseSpans eq) v h
    · change ¬ u.square.thenYields ⊆ _
      rw [← facts.2.2.2]
      exact ok.outstanding
    · change LifecycleFirstFit.openQuestion u _
      unfold LifecycleFirstFit.openQuestion
      rw [← question]
      exact ok.fresh
    · intro t ht sc ne
      change u.square.thenYields ≠ _
      rw [← facts.2.2.2]
      exact ok.distinct t ht sc ne
  exact ⟨move eq joint.mp,move eq.symm joint.mpr⟩


def owed (s : SavedOn V) (r : Row) := s.mission.wantOf r.hole.id \ finish s

/-- A positive, eligible fit is already on the trail. The comparison
is made against what is still owed. The judge named by the note judged
the fit. The finding of an omission here is the click's own comparison. -/
def inHandParts (s : SavedOn V) (r : Row) : List (FitNote V × Finset V) :=
  s.trail.filterMap fun
    | .fitted f .fits _ =>
      if (f.cited.name,f.cited.hash) ∈ fitsInHand c s r ∧ f.cited.row = r.hole.id ∧
          f.cited.textHash = c.textHash ∧ f.positive ∧ (owed s r \ f.thenFacts).Nonempty ∧
          (owed s r ∩ f.thenFacts).Nonempty then some (f,owed s r ∩ f.thenFacts)
      else none
    | _ => none

def fullInHand (s : SavedOn V) (r : Row) :=
  ∃ f comparison, EntryOn.fitted f .fits comparison ∈ s.trail ∧ (f.cited.name,f.cited.hash) ∈ fitsInHand c s r ∧
    f.cited.row = r.hole.id ∧ f.cited.textHash = c.textHash ∧ f.positive ∧ owed s r ⊆ f.thenFacts

/-- A note stays in hand while its THEN is incomplete. Only its own
coverage of the current outstanding goal authorizes typing its key. -/
def coversKey (s : SavedOn V) (r : Row) (k : String × String) :=
  ∃ f comparison, EntryOn.fitted f .fits comparison ∈ s.trail ∧ (f.cited.name,f.cited.hash) = k ∧
    f.cited.row = r.hole.id ∧ f.cited.textHash = c.textHash ∧ f.positive ∧ owed s r ⊆ f.thenFacts

def typingKeys (s : SavedOn V) (r : Row) :=
  (fitsInHand c s r).filter fun k => decide (coversKey c s r k)

@[simp] theorem typingKeysEmpty (s : SavedOn V) (r : Row) :
    typingKeys c s r = [] ↔ ¬fullInHand c s r := by
  constructor
  · intro empty
    rintro ⟨f,comparison,mem,key,row,pin,good,full⟩
    have m : (f.cited.name,f.cited.hash) ∈ typingKeys c s r :=
      List.mem_filter.mpr ⟨key,decide_eq_true ⟨f,comparison,mem,rfl,row,pin,good,full⟩⟩
    simp [empty] at m
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k h
    obtain ⟨key,ok⟩ := List.mem_filter.mp h
    obtain ⟨f,comparison,mem,rfl,row,pin,good,full⟩ := of_decide_eq_true ok
    exact no ⟨f,comparison,mem,key,row,pin,good,full⟩

theorem typedKeys (s : SavedOn V) (r : Row)
    (all : ∀ k ∈ fitsInHand c s r, coversKey c s r k) :
    typingKeys c s r = fitsInHand c s r := by
  apply List.filter_eq_self.mpr
  exact fun k h => decide_eq_true (all k h)

theorem oneKey (s : SavedOn V) (r : Row) (k : String × String)
    (one : fitsInHand c s r = [k]) (full : fullInHand c s r) :
    typingKeys c s r = [k] := by
  obtain ⟨f,comparison,mem,named,row,pin,good,ok⟩ := full
  rw [one] at named
  have eq := List.mem_singleton.mp named
  simp [typingKeys,one,show coversKey c s r k from ⟨f,comparison,mem,eq,row,pin,good,ok⟩]

def maySplit (s : SavedOn V) (r : Row) :=
  r ∈ s.mission.rows ∧ r.hole.place.reading.contentHash = c.textHash ∧
    r.hole.typing = .untyped ∧ ¬ settled s r ∧ (narrow c s r ≠ [] ∨ inHandParts c s r ≠ [])

theorem noSplitAtStart (x : StartInput) (v : V) (r : Row) :
    ¬ maySplit c (fresh x v) r := by simp [maySplit,narrow,inHandParts,fresh]

theorem noFull (s : SavedOn V) (r : Row) (h : fitsInHand c s r = []) :
    ¬ fullInHand c s r := by simp [fullInHand,h]

theorem noSingleFit (s : SavedOn V) (r : Row) (v : V)
    (one : s.mission.wantOf r.hole.id = {v}) : inHandParts c s r = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  clear he
  cases e <;> try rfl
  rename_i f verdict comparison
  cases verdict <;> try rfl
  dsimp only
  rw [if_neg]
  rintro ⟨_,_,_,_,⟨a,ha⟩,⟨b,hb⟩⟩
  simp [owed,one] at ha hb
  grind

def offer (s : SavedOn V) (r : Row) : List Action :=
  let ids := typingKeys c s r
  ids.map (Action.typeHole r.hole.id) ++
    if fullInHand c s r then [] else
    if closed s r.hole.id c.textHash .write then [] else
      [if needsWrite r.hole.id c.textHash s.trail.reverse then
        .writePattern r.hole.id else .fitRow r.hole.id]

theorem emptyOffer (s : SavedOn V) (r : Row) (no : fitsInHand c s r = []) :
    offer c s r = if closed s r.hole.id c.textHash .write then [] else
      [if needsWrite r.hole.id c.textHash s.trail.reverse then .writePattern r.hole.id else .fitRow r.hole.id] := by
  simp [offer,typingKeys,no,noFull c s r no]

@[simp] theorem offersTyping (s : SavedOn V) (r : Row) (i : String) (k : String × String) :
    Action.typeHole i k ∈ offer c s r ↔ i = r.hole.id ∧ k ∈ typingKeys c s r := by
  unfold offer
  dsimp only
  split_ifs <;> simp <;> grind

@[simp] theorem offersWriting (s : SavedOn V) (r : Row) (i : String) :
    Action.writePattern i ∈ offer c s r ↔ i = r.hole.id ∧ ¬fullInHand c s r ∧
      needsWrite r.hole.id c.textHash s.trail.reverse = true ∧ ¬ closed s r.hole.id c.textHash .write := by
  unfold offer
  dsimp only
  split_ifs <;> simp [-closed] <;> grind

@[simp] theorem offersFitting (s : SavedOn V) (r : Row) (i : String) :
    Action.fitRow i ∈ offer c s r ↔ i = r.hole.id ∧ ¬fullInHand c s r ∧
      needsWrite r.hole.id c.textHash s.trail.reverse = false ∧ ¬ closed s r.hole.id c.textHash .write := by
  unfold offer
  dsimp only
  split_ifs <;> simp [-closed] <;> grind

@[simp] theorem noAttemptOffer (s : SavedOn V) (r : Row) (i : String) :
    Action.attemptFill i ∉ offer c s r := by
  unfold offer
  dsimp only
  split_ifs <;> simp

def menu (s : SavedOn V) (skip : Row → Prop) (ask : Row → List Action := fun r => [.fitRow r.hole.id]) : Finset Action :=
  insert .stop (s.mission.rows.flatMap fun r =>
    if skip r then [] else
      (if CanWork s.mission.rows r (.typeHole r.hole.id "") then ask r else []) ++
      (if canFill s r r.hole.id then [Action.attemptFill r.hole.id] else [])).toFinset

def actions (s : SavedOn V) := menu s (settled s) (offer c s)

theorem workerOffer (c : ViewOn V) (s : SavedOn V) (r : Row) (h : workerReady c s r) :
    Action.attemptFill r.hole.id ∈ actions c s := by
  simp only [actions,menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
  exact .inr ⟨r,h.1.1.1,by simp [h.2.1,h.1]⟩

theorem refreshAttempts (x : StartInput) (s : SavedOn V) (i : String) :
    Action.attemptFill i ∈ actions c (refresh x s) ↔ Action.attemptFill i ∈ actions c s := by
  have shape (t : SavedOn V) : Action.attemptFill i ∈ actions c t ↔
      ∃ r ∈ t.mission.rows, ¬ settled t r ∧ canFill t r i := by
    simp only [actions,menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
    have noAsk (r : Row) : Action.attemptFill i ∉ offer c t r := by
      exact noAttemptOffer c t r i
    simp only [reduceCtorEq,false_or]
    apply exists_congr
    intro r
    by_cases done : settled t r
    · simp [done]
    by_cases work : CanWork t.mission.rows r (.typeHole r.hole.id "")
    · simp [done,work,noAsk,canFill]
      grind
    · simp [done,work,canFill]
      grind
  rw [shape,shape,show (refresh x s).mission.rows = s.mission.rows.map (reanchor x) from rfl,
    mappedExists]
  apply exists_congr
  intro r
  rw [refreshSettled]
  by_cases u : r.hole.typing = .untyped
  · simp [canFill,(reanchorFields x r).2.1,u]
  · rw [reanchorTyped x r u,refreshCanFill x s r i u]

theorem freshMenu (x : StartInput) (v : V) :
    actions c (fresh x v) = {.stop,.fitRow "initial"} := by
  simp [actions,menu,offer,fresh,start,row,CanWork,canFill,Available,settled,needsWrite,
    typingKeys,fullInHand,fitsInHand,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff]

namespace NeedsExample
open LifecycleHoleRows.Apparatus LifecycleHoleContext.Example

def startState (k : String) : SavedOn (Fin 3) :=
  ⟨{LifecycleFirstFit.Example.two with rows := rows k, wantOf := wants, stated := statedFacts},[],[],none⟩

@[local simp] theorem noCredit (m : LifecyclePlanBoundary.Mission (Fin 3) (SelectionMissionReading.Key String))
    (k : String) : ¬ credited m (a9 k) :=
  fun h => by simpa [LifecycleHoleContext.Filled,a9] using creditFilled _ _ h

theorem orderConflict (view : ViewOn (Fin 3)) (k : String) :
    let s := startState k
    let t := {s with mission := {s.mission with rows := [a9 k,a5 k,a1 k]}}
    s.mission.rows.Perm t.mission.rows ∧
    assumed s (a9 k) = ["A1"] ∧
    Action.attemptFill "A9" ∈ actions view s ∧ Action.attemptFill "A9" ∉ actions view t := by
  dsimp only
  simp [actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,met,assumed,waitingNeed,canFill,Available,CanWork,
    startState,rows,a1,a5,statedFacts,wants,Finset.subset_iff,List.idxOf_cons]
  simp [a9,beats,prior]
  exact List.perm_reverse.mpr (.refl _)

theorem untypedA1 (view : ViewOn (Fin 3)) (k : String) :
    let s := startState k
    let r := {a1 k with hole := {(a1 k).hole with typing := .untyped}}
    let t := {s with mission := {s.mission with rows := [r,a5 k,a9 k]}}
    Action.attemptFill "A9" ∉ actions view t := by
  simp [actions,menu,offer,typingKeys,fullInHand,fitsInHand,needsWrite,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,met,assumed,waitingNeed,canFill,Available,CanWork,
    startState,rows,a1,a5,a9,statedFacts,wants,Finset.subset_iff]

end NeedsExample

theorem oldOffer (s : SavedOn V) (r : Row)
    (h : ¬ closed s r.hole.id c.textHash .write)
    (full : ∀ k ∈ fitsInHand c s r, coversKey c s r k) :
    offer c s r =
      if (fitsInHand c s r).isEmpty then
        [if needsWrite r.hole.id c.textHash s.trail.reverse then
           .writePattern r.hole.id else .fitRow r.hole.id]
      else (fitsInHand c s r).map (Action.typeHole r.hole.id) := by
  have eq := typedKeys c s r full
  by_cases empty : fitsInHand c s r = []
  · simp [offer,-closed,h,eq,empty,noFull c s r empty]
  · have yes : fullInHand c s r := by
      by_contra no
      exact empty (eq.symm.trans ((typingKeysEmpty c s r).mpr no))
    simp [offer,eq,yes,empty,List.isEmpty_iff]

theorem offers (s : SavedOn V) (r : Row) (work : CanWork s.mission.rows r (.typeHole r.hole.id ""))
    (openRow : ¬ settled s r) (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    (∀ k, Action.typeHole r.hole.id k ∈ actions c s ↔ k ∈ typingKeys c s r) ∧
    (Action.writePattern r.hole.id ∈ actions c s ↔ ¬fullInHand c s r ∧
      needsWrite r.hole.id c.textHash s.trail.reverse = true ∧ ¬ closed s r.hole.id c.textHash .write) ∧
    (Action.fitRow r.hole.id ∈ actions c s ↔ ¬fullInHand c s r ∧
      needsWrite r.hole.id c.textHash s.trail.reverse = false ∧ ¬ closed s r.hole.id c.textHash .write) := by
  have same (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht work.1.1 eq
  have listed := work.1.1
  simp [actions,menu,-closed]
  grind

theorem noWork (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) (h : settled s r) :
    (∀ k, Action.typeHole r.hole.id k ∉ actions c s) ∧ Action.attemptFill r.hole.id ∉ actions c s ∧
    Action.writePattern r.hole.id ∉ actions c s ∧ Action.fitRow r.hole.id ∉ actions c s := by
  have same (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht listed eq
  simp [actions,menu,-closed]
  grind

theorem filledIdle (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) (h : LifecycleHoleContext.Filled r) :
    (∀ k, Action.typeHole r.hole.id k ∉ actions c s) ∧ Action.attemptFill r.hole.id ∉ actions c s ∧
    Action.writePattern r.hole.id ∉ actions c s ∧ Action.fitRow r.hole.id ∉ actions c s := by
  have same (t : Row) (ht : t ∈ s.mission.rows) (eq : t.hole.id = r.hole.id) :=
    List.inj_on_of_nodup_map unique ht listed eq
  obtain ⟨_,q,e⟩ := h
  simp [actions,menu,CanWork,canFill,-closed]
  grind

abbrev Work (s : SavedOn V) := ↥(actions c s)
def idle (s : SavedOn V) : Work c s := ⟨.stop, by simp [actions,menu]⟩

def channel : Action → SliceAction
  | .fitRow _ | .typeHole _ _ | .writePattern _ | .attemptFill _ => .attempt
  | _ => .returnToOperator

def forecast (s : SavedOn V) {m : Finset Action} (a : ↥m) :=
  rolloutState (direct (prior s a.val)).gen.model (fun _ => channel a.val) 1

def trialOn (s : SavedOn V) (m : Finset Action) : Trial SliceState SliceObservation ↥m 1 :=
  let t := base provisional
  let m := t.gen.model
  { gen := ⟨{ B := fun a _ => forecast s a
              B_nonneg := fun _ _ => rolloutState_nonneg _ _ _
              B_rowsum := fun _ _ => rolloutState_sum _ _ _
              A := m.A, A_nonneg := m.A_nonneg, A_colsum := m.A_colsum
              q₀ := m.q₀, q₀_nonneg := m.q₀_nonneg, q₀_sum := m.q₀_sum },
            t.gen.C, Habit.uniform _⟩
    betaPrior := t.betaPrior
    horizon_pos := t.horizon_pos }

def trial (s : SavedOn V) := trialOn s (actions c s)
def scoreOn (s : SavedOn V) (m : Finset Action) (a : ↥m) :=
  (trialOn s m).expectedFreeEnergy obs (fun _ => a) 0
def G (s : SavedOn V) (a : Work c s) := scoreOn s (actions c s) a

/-- Each action gets the instrument with its own cost column. Only this
pair of readings goes to the hole comparison. The old trialOn, scoreOn
and choose remain the separate one-list comparison. -/
def holeScore (s : SavedOn V) (m : Finset Action) (a : ↥m) :=
  let t := s.current.getD LifecyclePreferenceTable.startReadout
  match a.val with
  | .attemptFill id => LifecycleCostLearning.score t.costs .attemptFill (prior s (.attemptFill id)) .attempt t.preference
  | _ => LifecycleCostLearning.score t.costs .stop provisional.adequacy .returnToOperator t.preference

theorem holeComparison (s : SavedOn V) (i : String) (m : Finset Action)
    (a : ↥m) (b : ↥m) (ha : a.val = .attemptFill i) (hb : b.val = .stop) :
    beats s i ↔ holeScore s m a < holeScore s m b := by
  rw [holeScore,holeScore,ha,hb,beats]
  cases h : s.current with
  | none => exact (LifecycleCostLearning.startWins _).symm
  | some _ => exact Iff.rfl

theorem directG (s : SavedOn V) (a : Work c s) :
    G c s a = (direct (prior s a.val)).expectedFreeEnergy obs (fun _ => channel a.val) 0 := by
  let d := provisional.cost
  have hb (b : ℚ) : (direct b).beliefUnder obs (fun _ => channel a.val) 0 =
      some (initialBeliefAsBelief (direct b).gen.model) := by
    rw [Trial.beliefUnder_zero _ _ _ attemptPolicy]
    exact step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one (max 0 (min 1 b))
      (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  have h : (trial c s).beliefUnder obs (fun _ => a) 0 =
      some (initialBeliefAsBelief (trial c s).gen.model) :=
    step_zero_belief_eq_initial provisional.instrument d.mass d.mass d.nonneg d.sum_one d.nonneg d.sum_one _
      provisional.lo provisional.hi provisional.preference .low (by norm_num [d, provisional, LifecycleHoleAttemptCost.lowPoint])
  unfold G scoreOn Trial.expectedFreeEnergy
  unfold trial at h
  rw [h, hb]
  simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, Trial.noveltyFrom,
    Trial.noveltyStep, trialOn, stepRisk, stepAmbiguity, predictedOutcome, rolloutState,
    policySeq, restOfPolicy, planningModel, rowEntropy, forecast, initialBeliefAsBelief,
    show (direct (prior s a.val)).gen.model.A = (base provisional).gen.model.A from rfl,
    show (direct (prior s a.val)).gen.C = (base provisional).gen.C from rfl,
    show (direct (prior s a.val)).novelty = fun _ _ => 0 from rfl]
  have total (c : ℝ) : (∑ z, c * (base provisional).gen.model.q₀ z) = c := by
    rw [← Finset.mul_sum, (base provisional).gen.model.q₀_sum, mul_one]
  simp only [total]

/-- With common initial F, uniform habit and precision one, minimise G.
A tie admits any minimiser. -/
theorem sameScore (s : SavedOn V) (a b : Work c s) (i j : String)
    (k : String × String) (ha : a.val = .writePattern i) (hb : b.val = .typeHole j k) : G c s a = G c s b := by
  rw [directG,directG,ha,hb]
  rfl

theorem fitScore (s : SavedOn V) (a b : Work c s) (i j : String) (k : String × String)
    (ha : a.val = .fitRow i) (hb : b.val = .typeHole j k) : G c s a = G c s b := by
  rw [directG,directG,ha,hb]
  rfl

theorem tiedTyping (s : SavedOn V) (a b : Work c s) (i : String) (k l : String × String)
    (ha : a.val = .typeHole i k) (hb : b.val = .typeHole i l) : G c s a = G c s b := by
  rw [directG,directG,ha,hb]
  rfl

theorem minimum (s : SavedOn V) : ∃ a : Work c s, ∀ b : Work c s, G c s a ≤ G c s b := by
  letI : Nonempty (Work c s) := ⟨idle c s⟩
  obtain ⟨a, _, h⟩ := Finset.exists_min_image Finset.univ (G c s) Finset.univ_nonempty
  exact ⟨a, fun b => h b (Finset.mem_univ _)⟩

def best (s : SavedOn V) : Work c s := (minimum c s).choose

def decision (d : Bool) (m : Finset Action) (g : ↥m → EReal)
    (existsMin : ∃ a, ∀ b, g a ≤ g b) : Action :=
  if d then Action.done else existsMin.choose.val

def choose (s : SavedOn V) : Action := decision (delivered s) (actions c s) (G c s) (minimum c s)

theorem choose_eq (s : SavedOn V) : choose c s = if delivered s then .done else (best c s).val := rfl

def ready (s : SavedOn V) :=
  ∀ r ∈ s.mission.rows, ¬ settled s r → CanWork s.mission.rows r (.typeHole r.hole.id "") →
    fitsInHand c s r = [] ∧ needsWrite r.hole.id c.textHash s.trail.reverse = false ∧
      ¬ closed s r.hole.id c.textHash .write

theorem sameActions (s : SavedOn V) (ok : ready c s) :
    actions c s = menu s (settled s) := by
  unfold actions menu
  congr 2
  apply List.flatMap_congr
  intro r hr
  by_cases done : settled s r
  · simp [done]
  by_cases work : CanWork s.mission.rows r (.typeHole r.hole.id "")
  · simp [done,work,offer,typingKeys,fullInHand,-closed,(ok r hr done work).1,(ok r hr done work).2.1,(ok r hr done work).2.2]
  · simp [done,work]

theorem unchanged (s : SavedOn V) (ok : ready c s) :
    let m := menu s (settled s)
    actions c s = m ∧
    (∀ a : Work c s, ∀ b : ↥m, a.val = b.val → G c s a = scoreOn s m b) ∧
    ∀ e, choose c s = decision (delivered s) m (scoreOn s m) e := by
  have act := sameActions c s ok
  generalize menu s (settled s) = m at act ⊢
  subst m
  exact ⟨rfl,fun _ _ eq => congrArg _ (Subtype.ext eq),fun _ => rfl⟩

theorem previous (s : SavedOn V) (ok : ready c s)
    (free : ∀ r ∈ s.mission.rows, r.needs.getD [] = [])
    (h : ∀ r ∈ s.mission.rows, settled s r → LifecycleHoleContext.Filled r) :
    let m := menu s (fun _ => False)
    let d := s.mission.rows.all fun r => decide (r.scope = .inScope → ∃ q, r.hole.typing = .filled q)
    delivered s = d ∧ actions c s = m ∧
    (∀ a : Work c s, ∀ b : ↥m, a.val = b.val → G c s a = scoreOn s m b) ∧
    ∀ e, choose c s = decision d m (scoreOn s m) e := by
  have act : actions c s = menu s (fun _ => False) := by
    rw [sameActions c s ok]
    unfold menu
    congr 2
    apply List.flatMap_congr
    intro r hr
    by_cases done : settled s r
    · obtain ⟨_,q,hq⟩ := h r hr done
      simp [done,CanWork,canFill,hq]
    · simp [done]
  have del : delivered s = s.mission.rows.all
      (fun r => decide (r.scope = .inScope → ∃ q, r.hole.typing = .filled q)) := by
    simp only [delivered, List.all_eq, decide_eq_decide, decide_eq_true_eq]
    refine forall_congr' fun r => imp_congr_ctx Iff.rfl fun hr => ?_
    exact ⟨fun f sc => (h r hr (f sc)).2,fun f sc => .inl ((freeCredit _ _ (free r hr)).mpr ⟨sc,f sc⟩)⟩
  refine ⟨del,act,?_,?_⟩
  · generalize menu s (fun _ => False) = m at act ⊢
    subst m
    exact fun _ _ eq => congrArg _ (Subtype.ext eq)
  · generalize menu s (fun _ => False) = m at act ⊢
    subst m
    rw [choose, del]
    intro e
    rfl


theorem selected (s : SavedOn V) :
    (trial c s).Selects obs (trial c s).betaPrior 0 Nat.one_pos (best c s) := by
  intro u
  have mass (v : Work c s) :
      (trial c s).actionMass obs (trial c s).betaPrior 0 Nat.one_pos v =
        (trial c s).policyPosterior obs (trial c s).betaPrior 0 (fun _ => v) := by
    rw [Trial.actionMass, Finset.sum_eq_single (fun _ => v)]
    · simp
    · intro p _ h
      exact if_neg fun e => h (by funext i; fin_cases i; exact e)
    · simp
  rw [mass, mass]
  unfold Trial.policyPosterior extendedPolicyPosterior
  apply ENNReal.div_le_div_right
  unfold extendedPolicyWeight
  apply mul_le_mul_right
  apply EReal.exp_monotone
  dsimp only
  rw [Trial.freeEnergy_zero _ _ _ (fun _ => best c s)]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_le_add_left
  apply EReal.neg_le_neg_iff.mpr
  exact mul_le_mul_of_nonneg_left ((minimum c s).choose_spec u)
    (EReal.coe_nonneg.mpr (PolicyPrecision.policyPrecision_pos _).le)

theorem chooses (s : SavedOn V) (h : delivered s = false) (a : Work c s)
    (lt : ∀ b : Work c s, b ≠ a → G c s a < G c s b) : choose c s = a.val := by
  have le : G c s (best c s) ≤ G c s a :=
    (minimum c s).choose_spec a
  have eq : best c s = a := by_contra fun ne => (lt _ ne).not_ge le
  simp [choose_eq, h, eq]

def update (b : ℚ) (v : ObservationValue) : ℚ :=
  let p := provisional.instrument.reliability.probability
  let k := if v = .passingWitness then p else 1 - p
  k * b / (k * b + (1 - k) * (1 - b))

theorem marginal (b : ℚ) (v : ObservationValue) :
    (update b v : ℝ) = bayesClaim provisional.instrument v b := by
  cases v <;> simp [update, bayesClaim, instrumentLikelihood, provisional, LifecycleTurn.Examples.instrument]

end
end DarkTower.WarMachine.LifecycleClick

namespace DarkTower.WarMachine.LifecycleSplit
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleClick LifecycleHoleContext
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A restored parent uses the beliefs written on its parts, including the
part just filled. The comparison projection still describes the old rows. -/
def belief (s : SavedOn V) (p : Proposal V) :=
  (p.parts.map fun a => storedPrior s a.id).prod

def complete (s : SavedOn V) (p : Proposal V) :=
  ∀ a ∈ p.parts, ∃ r ∈ s.mission.rows, r.hole.id = a.id ∧ r.scope = .inScope ∧ settled s r

def route (p : Proposal V) (r : Row) : Row :=
  {r with needs := r.needs.map fun ids => ids.flatMap fun i =>
    if i = p.parent.hole.id then p.parts.map Part.id else [i]}

def absent (s : SavedOn V) (p : Proposal V) :=
  ∀ r ∈ s.mission.rows, r.hole.id ≠ p.parent.hole.id

def redirectNames (parent : String) (parts : List String) (r : Row) : Row :=
  if ∃ i ∈ r.needs.getD [], i ∈ parts then
    {r with needs := r.needs.map fun ids =>
      (ids.map fun i => if i ∈ parts then parent else i).eraseDups}
  else r

/-- The saved copy may still name a part that left. Read ended divisions
latest first so a departed grandchild reaches the returning ancestor.
A part keeps its name if it is on the table when the row returns.
A part that stayed but has since been divided is off the table, so its
name is turned back to the parent. -/
def turnBack (s : SavedOn V) (e : SplitEntry V) (r : Row) :=
  if e.accepted && e.ended then
    redirectNames e.proposal.parent.hole.id
      ((e.proposal.parts.map Part.id).filter fun i => !s.mission.rows.any (fun t => t.hole.id == i)) r
  else r

/-- At return, apply the same substitution as installation. Only a
currently absent accepted parent is expanded. Earlier entries come
first so that a nested part takes the names of its own parts in turn. -/
def returnNeeds (s : SavedOn V) (r : Row) :=
  if r.needs.getD [] = [] then r else
  if ∀ i ∈ r.needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i then r else
  s.splits.foldl (fun u e => if e.active = true ∧ absent s e.proposal ∧
      (s.splits.reverse.find? fun a => a.active && a.proposal.parent.hole.id == e.proposal.parent.hole.id) = some e
    then route e.proposal u else u) (s.splits.foldr (turnBack s) r)

theorem returnWithoutEnds (s : SavedOn V) (r : Row)
    (old : ∀ e ∈ s.splits, e.ended = false) :
    returnNeeds s r =
      if r.needs.getD [] = [] then r else
      if ∀ i ∈ r.needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i then r else
      s.splits.foldl (fun u e => if e.active = true ∧ absent s e.proposal ∧
        (s.splits.reverse.find? fun a => a.active && a.proposal.parent.hole.id == e.proposal.parent.hole.id) = some e
        then route e.proposal u else u) r := by
  have same (es : List (SplitEntry V)) (h : ∀ e ∈ es, e.ended = false) :
      es.foldr (turnBack s) r = r := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
      simp [turnBack,h e List.mem_cons_self]
  rw [returnNeeds,same _ old]

theorem returnKnown (s : SavedOn V) (r : Row)
    (h : ∀ i ∈ r.needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i) :
    returnNeeds s r = r := by unfold returnNeeds; rw [if_pos h]; simp

@[simp] theorem returnFree (s : SavedOn V) (r : Row) (h : r.needs.getD [] = []) :
    returnNeeds s r = r := if_pos h

theorem returnFields (s : SavedOn V) (r : Row) :
    (returnNeeds s r).hole = r.hole ∧ (returnNeeds s r).scope = r.scope ∧
    (returnNeeds s r).belief = r.belief := by
  unfold returnNeeds
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact ⟨rfl,rfl,rfl⟩
  let step := fun (u : Row) (e : SplitEntry V) => if e.active = true ∧ absent s e.proposal ∧
      (s.splits.reverse.find? fun a => a.active && a.proposal.parent.hole.id == e.proposal.parent.hole.id) = some e
    then route e.proposal u else u
  have keep (es : List (SplitEntry V)) (v : Row) : (es.foldl step v).hole = v.hole ∧
      (es.foldl step v).scope = v.scope ∧ (es.foldl step v).belief = v.belief := by
    induction es generalizing v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldl_cons]
      unfold step
      split <;> exact ih _
  have earlier (es : List (SplitEntry V)) :
      (es.foldr (turnBack s) r).hole = r.hole ∧ (es.foldr (turnBack s) r).scope = r.scope ∧
        (es.foldr (turnBack s) r).belief = r.belief := by
    induction es with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldr_cons]
      unfold turnBack redirectNames
      split_ifs <;> exact ih
  have f := keep s.splits (s.splits.foldr (turnBack s) r)
  have g := earlier s.splits
  exact ⟨f.1.trans g.1,f.2.1.trans g.2.1,f.2.2.trans g.2.2⟩

@[simp] theorem returnHole (s : SavedOn V) (r : Row) : (returnNeeds s r).hole = r.hole :=
  (returnFields s r).1

@[simp] theorem returnScope (s : SavedOn V) (r : Row) : (returnNeeds s r).scope = r.scope :=
  (returnFields s r).2.1

@[simp] theorem returnBelief (s : SavedOn V) (r : Row) : (returnNeeds s r).belief = r.belief :=
  (returnFields s r).2.2

def parentNow (s : SavedOn V) (p : Proposal V) :=
  if complete s p then returnNeeds s {fill p.parent with belief := some (belief s p)} else p.parent

/-- Read the parent back into the completed table. Keep the underlying
part rows in the ledger for the product and the fill evidence. -/
def back (p : Proposal V) (r : Row) : Row :=
  {r with needs := r.needs.map fun ids =>
    (ids.map fun i => if i ∈ p.parts.map Part.id then p.parent.hole.id else i).eraseDups}

/-- A part keeps its own dependencies. An outside row that needed the parent
has the whole list of part names. Rejoin it only when these names support
the parent's goal, including on an independently supplied table. -/
def canRejoin (s : SavedOn V) (p : Proposal V) :=
  (s.mission.wantOf p.parent.hole.id).Nonempty ∧
  ∀ v ∈ s.mission.wantOf p.parent.hole.id,
    ∃ i ∈ p.parts.map Part.id, v ∈ s.mission.wantOf i

def joined (s : SavedOn V) (p : Proposal V) (r : Row) :=
  if r.hole.id ∉ p.parts.map Part.id ∧ p.parts.map Part.id ⊆ r.needs.getD [] ∧ canRejoin s p
  then back p r else r

/-- Restore the parent once. The parts remain the sources of their facts. -/
def restoreRows (s : SavedOn V) (p : Proposal V) :=
  if complete s p ∧ absent s p then
    {s with mission := {s.mission with rows := parentNow s p :: s.mission.rows.map (joined s p)}}
  else s

/-- The direct reader also respects an ended entry. The fold checks the
entry itself, since it already knows its position. -/
def restored (s : SavedOn V) (p : Proposal V) :=
  if ∃ e ∈ s.splits, e.ended = true ∧ e.proposal = p then s else restoreRows s p

theorem endedRestored (s : SavedOn V) (e : LifecycleClick.SplitEntry V) (mem : e ∈ s.splits)
    (ended : e.ended = true) : restored s e.proposal = s :=
  if_pos ⟨e,mem,ended,rfl⟩

/-- Only the accepted entry for this part can rule out a revision.
A sibling may use the same revision. Neither refusal nor a failed fill
can turn feasibility evidence into a second observation. -/
def roll (e : LifecycleClick.SplitEntry V) (s : SavedOn V) :=
  if e.active = true ∧ absent s e.proposal then
    if complete s e.proposal then restoreRows s e.proposal
    else {s with mission := {s.mission with rows :=
      {e.proposal.parent with belief := some (belief s e.proposal)} :: s.mission.rows}}
  else s

def repeatedRevision (s : SavedOn V) (id : String) (o : HoleObservation) :=
  ∃ e ∈ s.splits, e.accepted = true ∧ ∃ a ∈ e.proposal.parts, a.id = id ∧
    ((∃ f, a.feasibility = some f ∧ f.artifactRevision = o.artifactRevision) ∨
     (∃ q f, a.built = some (q,f) ∧ f.artifactRevision = o.artifactRevision))

/-- An accepted split or a passing fill restores completed parents, latest first. Open parents
are read by roll, but stay out of the action table. -/
def restoreCompleted (s : SavedOn V) :=
  s.splits.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s

@[simp] theorem restoreTrail (s : SavedOn V) :
    (restoreCompleted s).trail = s.trail := by
  have preserve (es : List (SplitEntry V)) :
      (es.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s).trail = s.trail := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold restoreRows
        split <;> exact ih
      · exact ih
  exact preserve _

@[simp] theorem restoreSplits (s : SavedOn V) :
    (restoreCompleted s).splits = s.splits := by
  have preserve (es : List (SplitEntry V)) :
      (es.foldr (fun e t => if e.active then restoreRows t e.proposal else t) s).splits = s.splits := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold restoreRows
        split <;> exact ih
      · exact ih
  exact preserve _

@[simp] theorem restoreEmpty (s : SavedOn V) (h : s.splits = []) :
    restoreCompleted s = s := by simp [restoreCompleted,h]

@[simp] theorem noRepeated (s : SavedOn V) (i : String) (o : HoleObservation) (h : s.splits = []) :
    ¬ repeatedRevision s i o := by simp [repeatedRevision,h]

open LifecycleFirstFit (CitedFit)
open LifecyclePatternInput (FittedPattern)
open LifecycleFirstStep.Defaults (provisional)

def Part.posterior (a : Part V) : ℚ :=
  match a.feasibility with
  | none => a.share
  | some v => update a.share v.value

/-- The points from one to the parent belief, in equal steps. -/
def cut (b : ℚ) (n i : ℕ) := 1 - (i:ℚ) * (1-b) / n

def ratios (b : ℚ) (n : ℕ) : ℕ → List ℚ
  | 0 => []
  | i+1 => ratios b n i ++ [cut b n (i+1) / cut b n i]

/-- Equal rational shares when exact, otherwise consecutive ratios of the cuts.
Negative inputs are outside Valid and retain their product by convention. -/
def shares (b : ℚ) (n : ℕ) : List ℚ :=
  if n = 0 then [] else
  if h : ∃ q : ℚ, 0 ≤ q ∧ q ^ n = b then List.replicate n h.choose
  else if b < 0 then b :: List.replicate (n - 1) 1 else ratios b n n

def before (p : Proposal V) := (p.parts.map Part.share).prod
def after (p : Proposal V) :=
  if p.review.isSome then (p.parts.map Part.posterior).prod else before p

/-- Only feasibility enters the rise test. The separate fill updates the installed
belief once, from the feasibility posterior, and never enters that test again. -/
def child (p : Proposal V) (a : Part V) : Row :=
  let t : Row := ⟨⟨a.id, p.parent.hole.place, a.resolver, .typed a.statement⟩,
    .inScope, some (p.parent.needs.getD [] ++ a.needs), some a.posterior⟩
  {t with
    hole := {t.hole with typing := if a.built.isSome then (fill t).hole.typing else t.hole.typing}
    belief := some (a.built.elim a.posterior fun e => update a.posterior e.2.value)}

def BuiltOK (a : Part V) :=
  ∀ q o, a.built = some (q,o) → a.resolver ≠ .operator ∧ q = a.statement ∧
    o.holeId = a.id ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument ∧
    o.value = .passingWitness ∧
    ∀ v, a.feasibility = some v → v.artifactRevision ≠ o.artifactRevision

def replace (p : Proposal V) (r : Row) :=
  if r.hole.id = p.parent.hole.id then p.parts.map (child p) else [route p r]

def goals (p : Proposal V) (s : SavedOn V) (i : LifecycleHole.HoleId) :=
  ((p.parts.find? fun a => a.id == i).map Part.goal).getD (s.mission.wantOf i)

def install (s : SavedOn V) (p : Proposal V) : SavedOn V :=
  {s with mission := {s.mission with rows := s.mission.rows.flatMap (replace p), wantOf := goals p s}}

abbrev Entry := LifecycleClick.SplitEntry

structure Ledger (V : Type) [Fintype V] [DecidableEq V] where
  saved : SavedOn V

abbrev Ledger.splits (l : Ledger V) := l.saved.splits

def mentioned : EntryOn V → List LifecycleHole.HoleId
  | .returned _ _ | .lengthReached .. | .operatorAnswer .. | .skim _ | .naming _ => []
  | .conditions _ => []
  | .partRefuted n => n.reading.holeId :: n.parent.toList ++ n.removed ++ n.reopened
  | .proposals id _ _ => [id]
  | .typing b .. => [b.before.id, b.after.id, b.observation.evidence.holeId]
  | .fill _ o _ _ ids _ => o.holeId :: ids
  | .notDone id _ _ _ _ _ _ ids _ => id :: ids
  | .noAnswer _ id .. | .noneFits id .. | .written id .. => [id]
  | .fitted f _ _ => [f.cited.row]
  | .rejected a _ v =>
    (match a with | .fitRow i | .typeHole i _ | .writePattern i | .attemptFill i | .askSplit i | .splitBy i _ => [i] | _ => []) ++
    (match v with
     | .typing p .. | .unjudged p .. => [p.row]
     | .fit f .. => [f.cited.row]
     | .batch fs => fs.map fun z => z.1.cited.row
     | .fill _ o ids _ => o.holeId :: ids
     | .notDone id _ _ _ _ ids => id :: ids
     | .supply ps => ps.map Citation.row
     | _ => [])

/-- The initial parent's statement is the judged list in the first
entry after the preamble. A citation into it uses the original place, including the tick. -/
def parentStatement (s : SavedOn V) (r : Row) : Option (JudgedList V) :=
  match (preamble s.trail false).head? with
  | some (.conditions l) =>
    if r.hole.id = "initial" ∧ r.hole.place.reading.contentHash = l.textHash then some l else none
  | _ => none

def parentQuote (s : SavedOn V) (r : Row) (place : ReadingSpan) : Option (QuotedCondition V) :=
  (parentStatement s r).bind fun l => l.conditions.find? fun q => q.place == place

def used (l : Ledger V) :=
  l.saved.mission.rows.map (·.hole.id) ++ l.saved.trail.flatMap mentioned ++
    l.splits.flatMap fun e => e.proposal.parent.hole.id :: e.proposal.parts.map Part.id

def ancestor (l : Ledger V) (i j : LifecycleHole.HoleId) :=
  Relation.TransGen (fun x y => ∃ e ∈ l.splits, e.active = true ∧
    e.proposal.parent.hole.id = x ∧ y ∈ e.proposal.parts.map Part.id) i j

def refusalText (s : SavedOn V) (r : Row) (i : Nat) (explanation : Bool) : Option String :=
  match s.trail[i]? with
  | some (.typing b omitted _ found covered words _) =>
    if b.before.id = r.hole.id ∧ b.observation.evidence.artifactRevision = r.hole.place.reading.contentHash ∧
        leavesOut b (omitted ∪ found) covered then
      some (if explanation then words else b.observation.proposal)
    else none
  | _ => none

/-- The caller supplies the mission text named by the pin. A refusal
or a worker's report must belong to this row and this reading. A list is
the initial row's own list. Rejected answers have no citable text. -/
def sourceText (s : SavedOn V) (r : Row) (text : String) : SplitSource → Option String
  | .mission => some text
  | .statement i => refusalText s r i false
  | .words i => refusalText s r i true
  | .condition i j =>
    match s.trail[i]? with
    | some (.conditions l) =>
      if preamble (s.trail.take i) false = [] ∧ r.hole.id = "initial" ∧ l.textHash = r.hole.place.reading.contentHash then
        l.conditions[j]?.map (·.words)
      else none
    | _ => none
  | .reason i =>
    match s.trail[i]? with
    | some (.fill q o _ _ _ (some audit)) =>
      if o.holeId = r.hole.id ∧ r.hole.typing = .typed q ∧ o.value = .recordedMismatch ∧
          audit.textHash = r.hole.place.reading.contentHash then
        audit.review.diagnosis.bind fun d => if d.fault = .statement then some d.words else none
      else none
    | some (.notDone id _ _ reason _ _ _ _ pin) =>
      if id = r.hole.id ∧ pin ≠ "" ∧ pin = r.hole.place.reading.contentHash then some reason else none
    | _ => none

/-- A condition uses the original trail position, including leading skims
and answers. An intervening work entry ends the search for the first list. -/
theorem conditionSource (s : SavedOn V) (r : Row) (text : String) (i j : ℕ) (quote : String) :
    sourceText s r text (.condition i j) = some quote ↔
      preamble (s.trail.take i) false = [] ∧
      ∃ l q, s.trail[i]? = some (.conditions l) ∧ r.hole.id = "initial" ∧
        l.textHash = r.hole.place.reading.contentHash ∧ l.conditions[j]? = some q ∧ q.words = quote := by
  cases h : s.trail[i]? with
  | none => simp [sourceText,h]
  | some e =>
    cases e <;> simp [sourceText,h,and_assoc]

theorem citedList (s : SavedOn V) (r : Row) (text : String) (i j : ℕ) (quote : String)
    (read : sourceText s r text (.condition i j) = some quote) :
    ∃ l, s.trail[i]? = some (.conditions l) ∧ parentStatement s r = some l := by
  obtain ⟨before,l,_,atList,id,hash,_⟩ := (conditionSource s r text i j quote).mp read
  obtain ⟨lt,atList'⟩ := List.getElem?_eq_some_iff.mp atList
  have first : (preamble s.trail false).head? = some (.conditions l) := by
    rw [← List.take_append_drop i s.trail,List.drop_eq_getElem_cons lt,atList',
      preambleList _ _ _ _ before]
    rfl
  exact ⟨l,atList,by simp [parentStatement,first,id,hash]⟩

/-- Check each citation with the ordinary fit on its own source. The
square and all three judgments stay the same. Repeating the one span
inside this check lets Cited check precisely that span against that text. -/
def citedAt (l : Ledger V) (p : Proposal V) (q : FittedPattern V) (v : DarkTower.AIF.CascadeBuild.Verdict)
    (x : V) (hx : x ∈ q.square.ifHolds ∪ q.square.howeverHolds ∪ q.square.becauseHolds) :=
  ∃ text, sourceText l.saved p.parent p.text (p.source x) = some text ∧
    CitedFit text (LifecycleFirstFit.facts l.saved.mission)
      (l.saved.mission.wantOf p.parent.hole.id) p.parent {q with cite := fun _ _ => q.cite x hx} v

def splitFit (l : Ledger V) (p : Proposal V) (q : FittedPattern V) (v : DarkTower.AIF.CascadeBuild.Verdict) :=
  q.square.howeverHolds.Nonempty ∧ (∀ x hx, citedAt l p q v x hx) ∧
    writtenBy q.patternHash q.judge l.saved.trail = false

/-- THEN gives the facts the parts together deliver, including every outstanding want.
A refused split can be restated with the same pattern, so openQuestion does not apply. -/
def Fitted (l : Ledger V) (p : Proposal V) :=
  ∃ q v, p.fit = some (q,v) ∧ q.fitter = p.proposer ∧ splitFit l p q v ∧
    (∀ x ∈ q.square.thenYields, ∃ a ∈ p.parts, x ∈ a.goal) ∧
    (∀ x ∈ l.saved.mission.wantOf p.parent.hole.id,
      x ∉ (LifecycleFirstFit.facts l.saved.mission).holds → x ∈ q.square.thenYields)

def namesPresent (s : SavedOn V) :=
  ∀ r ∈ s.mission.rows, ∀ i ∈ r.needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i

/-- The list itself stays in the original save. Its words in order give
the parent's statement for restoration. The proposed parent takes its
belief from the existing row's saved state. -/
def fromList (r : Row) (list : JudgedList V) : Row :=
  let quoted := if list.goals.card = 1 then list.conditions.filter (fun q => !q.ticked) else list.conditions
  let words := String.intercalate "\n" (quoted.map (·.words))
  {r with hole := {r.hole with typing := .typed words}, belief := some (r.belief.getD provisional.adequacy)}

/-- A waiting draft retains the place it cited. A move of the same
bytes changes only the reading of the untyped row. The draft must still
match its span, statement, shares, needs, resolver and scope. -/
def parentOn (s : SavedOn V) (r parent : Row) :=
  r = parent ∨
    (r.hole.typing = .untyped ∧ ∃ list, parentStatement s r = some list ∧
      list.issue r.hole.place.reading.contentHash = none ∧
      list.goals = s.mission.wantOf r.hole.id ∧
      ∃ old : MissionReading, old.contentHash = r.hole.place.reading.contentHash ∧
        parent = fromList {r with hole := {r.hole with place := {r.hole.place with reading := old}}} list)

def availableParent (s : SavedOn V) (parent : Row) :=
  (∃ r, Available s.mission.rows r ∧ parentOn s r parent) ∧ namesPresent s

/-- The sole open quotation supplies the parent statement, even when
the fit supplies none of its goal. The saved comparison or typing must
name this row, this text and the outstanding fact. -/
def singleMiss (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  (s.mission.wantOf r.hole.id).card = 1 ∧
  ∃ e ∈ s.trail, match e with
    | .fitted f .fits (some missed) =>
      f.positive ∧ f.cited.row = r.hole.id ∧ f.cited.textHash = c.textHash ∧
      missed = owed s r ∧ missed.Nonempty ∧ (owed s r \ f.thenFacts) = missed
    | .typing b _ _ found .. =>
      b.before.id = r.hole.id ∧ b.observation.evidence.artifactRevision = c.textHash ∧
      b.observation.verdict = .inadequate ∧ found = owed s r ∧ found.Nonempty
    | _ => False

/-- A failed comparison is a reason to ask. It cannot itself supply
a parent statement. Only a judged list can do that before typing. -/
def listedAsk (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  (r ∈ s.mission.rows ∧ r.hole.place.reading.contentHash = c.textHash ∧
    r.hole.typing = .untyped ∧ ¬ settled s r ∧
    (narrow c s r ≠ [] ∨ inHandParts c s r ≠ [] ∨ singleMiss c s r)) ∧
  LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") ∧
    ∃ list, parentStatement s r = some list ∧ list.issue c.textHash = none ∧
      list.goals = s.mission.wantOf r.hole.id

def canAsk (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  listedAsk c s r ∨ workerReady c s r

/-- At the click boundary the fit must name the actual mission text and
a pattern already in this view. This is the ordinary library lookup;
the split's own citation check still reads each named source separately. -/
def listedSplit (c : ViewOn V) (p : Proposal V) :=
  p.text = c.text ∧ ∃ q v, p.fit = some (q,v) ∧ listedPattern c p.parent.hole.id q ∧ listedWriter c q.patternHash q.judge = false

/-- Provisional spare fact names per mission. The caller supplies the
names in the fact type and the part states their meaning. A rejected
draft spends nothing. Installed names stay spent, even after restoration. -/
def spareNames : ℕ := 1

def partFactsOf (p : Proposal V) : Finset V :=
  p.parts.toFinset.biUnion Part.goal

def rowFacts (s : SavedOn V) : Finset V :=
  s.mission.stated.holds ∪ s.mission.rows.toFinset.biUnion (fun r => s.mission.wantOf r.hole.id)

def reservedNames (s : SavedOn V) : Finset V :=
  (s.splits.filter (·.accepted)).toFinset.biUnion fun e =>
    partFactsOf e.proposal \ rowFacts e.original

def newNames (s : SavedOn V) (p : Proposal V) : Finset V :=
  partFactsOf p \ (rowFacts s ∪ (s.splits.filter (·.accepted)).toFinset.biUnion
    (fun e => rowFacts e.original ∪ partFactsOf e.proposal))

/-- A reserved fact may pass to the parts only from the row that owes it.
Lean compares no meanings: the parent's statement remains authoritative
and the judge checks the assembly against that parent. -/
@[simp] def inheritedNames (s : SavedOn V) (p : Proposal V) :=
  Disjoint (partFactsOf p \ s.mission.wantOf p.parent.hole.id) (reservedNames s)

def namesOK (s : SavedOn V) (p : Proposal V) (n : ℕ := spareNames) :=
  (reservedNames s ∪ newNames s p).card ≤ n ∧
  inheritedNames s p ∧
  ∀ a ∈ p.parts, ∀ b ∈ p.parts, a.id ≠ b.id →
    Disjoint (a.goal ∩ newNames s p) b.goal

/-- A final inference can keep the goal of the row it replaces if it
needs an earlier part. The ancestor test still applies to every part:
the same goal cannot be passed down twice in succession. -/
structure Valid (l : Ledger V) (p : Proposal V) (rule : Prop := namesOK l.saved p) : Prop where
  available : availableParent l.saved p.parent
  typed : p.parent.hole.fillClaim.isSome
  prior : p.parent.belief = some (before p)
  assembly : p.assembly ≠ ""
  proposer : p.proposer ≠ ""
  unique : (l.saved.mission.rows.map (·.hole.id)).Nodup
  size : 2 ≤ p.parts.length
  ids : (p.parts.map Part.id).Nodup
  distinct : (p.parts.map Part.goal).Nodup
  parts : ∀ a ∈ p.parts, a.id ≠ "" ∧ a.id ∉ used l ∧ a.statement ≠ "" ∧
    0 ≤ a.share ∧ a.share ≤ 1 ∧ a.goal.Nonempty ∧
    (p.parent.hole.resolver = .operator → a.resolver = .operator) ∧
    (∀ r ∈ l.saved.mission.rows, a.goal ≠ l.saved.mission.wantOf r.hole.id ∨
      (r.hole.id = p.parent.hole.id ∧ p.parts.getLast? = some a ∧ a.needs ≠ [])) ∧
    ∀ e ∈ l.splits, ancestor l e.proposal.parent.hole.id p.parent.hole.id →
      a.goal ≠ e.original.mission.wantOf e.proposal.parent.hole.id
  covers : ∀ v ∈ l.saved.mission.wantOf p.parent.hole.id, ∃ a ∈ p.parts, v ∈ a.goal
  allocation : p.parts.map Part.share = shares (before p) p.parts.length
  fitted : Fitted l p
  built : ∀ a ∈ p.parts, BuiltOK a
  parentNotSelf : p.parent.hole.id ∉ p.parent.needs.getD []
  earlier : ∀ a ∈ p.parts, ∀ i ∈ a.needs,
    i ∈ p.parts.map Part.id ∧ (p.parts.map Part.id).idxOf i < (p.parts.map Part.id).idxOf a.id
  names : rule

def observedBy (p : Proposal V) (id : String) (o : HoleObservation) :=
  o.holeId = id ∧ o.author = p.proposer ∧ o.judge ≠ "" ∧
  JudgeIndependent o ∧ o.instrument = provisional.instrument

def patternName (p : Proposal V) :=
  p.fit.map fun x => (x.1.patternId,x.1.patternHash)

def voteOK (p : Proposal V) (id text : String) (v : TypingObservation)
    (name : Option (String × String) := none) :=
  v.proposal = text ∧ observedBy p id v.evidence ∧
  v.evidence.value = v.verdict.asObservationValue ∧ v.pattern = name

def approved (p : Proposal V) :=
  ∃ v, p.review = some v ∧ v.verdict = .adequate ∧ voteOK p p.parent.hole.id p.assembly v (patternName p) ∧
    ∀ a ∈ p.parts, ∃ t o, a.vote = some t ∧ t.verdict = .adequate ∧ voteOK p a.id a.statement t ∧
      a.feasibility = some o ∧ observedBy p a.id o ∧ o.judge = t.evidence.judge ∧
      o.artifactRevision = t.evidence.artifactRevision ∧ o.value = .passingWitness

def accepts (l : Ledger V) (p : Proposal V) (n : ℕ := spareNames) :=
  Valid l p (namesOK l.saved p n) ∧ approved p ∧ before p < after p

/-- The former test is used here only to compare the two rules. -/
def earlierNames (s : SavedOn V) (p : Proposal V) :=
  (reservedNames s ∪ newNames s p).card ≤ spareNames ∧
  Disjoint (partFactsOf p) (reservedNames s) ∧
  ∀ a ∈ p.parts, ∀ b ∈ p.parts, a.id ≠ b.id →
    Disjoint (a.goal ∩ newNames s p) b.goal

theorem noReservation (s : SavedOn V) (p : Proposal V) (h : reservedNames s = ∅) :
    namesOK s p ↔ earlierNames s p := by simp [namesOK,earlierNames,inheritedNames,h]

theorem keepsAcceptance (l : Ledger V) (p : Proposal V)
    (ok : Valid l p (earlierNames l.saved p) ∧ approved p ∧ before p < after p) :
    accepts l p := by
  obtain ⟨v,yes,rise⟩ := ok
  have h := v.names
  exact ⟨{v with names := ⟨h.1,h.2.1.mono_left Finset.sdiff_subset,h.2.2⟩},yes,rise⟩

def split (l : Ledger V) (p : Proposal V) (n : ℕ := spareNames) : Ledger V :=
  let entries := l.splits ++ [⟨{l.saved with current := none},p,decide (accepts l p n),
     if p.review.isSome then p.parts.map Part.posterior else p.parts.map Part.share,false⟩]
  if accepts l p n then ⟨restoreCompleted {install l.saved p with splits := entries}⟩
  else ⟨{l.saved with splits := entries}⟩

/-- The proposal was judged only once. A name belongs to one row; a
later answer about that row cannot reopen a reviewed proposal. -/
def reviewedName (s : SavedOn V) (id name : String) :=
  (∃ e ∈ s.splits, e.proposal.parent.hole.id = id ∧ e.proposal.name = name) ∨
    ∃ reason reply, EntryOn.rejected (.splitBy id name) reason (.review reply) ∈ s.trail

theorem parentFields (s : SavedOn V) (r parent : Row) (h : parentOn s r parent) :
    r.hole.id = parent.hole.id ∧ r.scope = parent.scope ∧ r.needs = parent.needs := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem Valid.startingStored {l : Ledger V} {p : Proposal V} (ok : Valid l p) :
    before p = LifecycleClick.storedPrior l.saved p.parent.hole.id := by
  obtain ⟨r,here,matchRow⟩ := ok.available.1
  have id := (parentFields _ _ _ matchRow).1
  have found : l.saved.mission.rows.find? (fun t => t.hole.id == p.parent.hole.id) = some r := by
    cases h : l.saved.mission.rows.find? (fun t => t.hole.id == p.parent.hole.id) with
    | none => exact (by simpa [id] using List.find?_eq_none.mp h r here.1)
    | some u =>
      have same := List.inj_on_of_nodup_map ok.unique (List.mem_of_find?_eq_some h) here.1
        ((beq_iff_eq.mp (List.find?_some (p := fun (t : Row) => t.hole.id == p.parent.hole.id) h)).trans id.symm)
      rw [same]
  rw [LifecycleClick.storedPrior,found]
  have b := ok.prior
  rcases matchRow with rfl|⟨_,_,_,_,_,_,_,same⟩
  · simp [b]
  · rw [same] at b
    simp [fromList] at b
    simpa using b.symm

theorem Valid.starting {l : Ledger V} {p : Proposal V} (ok : Valid l p)
    (plain : chanceReading l.saved = none) :
    before p = LifecycleClick.prior l.saved (.attemptFill p.parent.hole.id) := by
  rw [priorWithoutReading _ _ plain]
  exact ok.startingStored

/-- The trial and the list of pending drafts use the same starting shares.
A change to the recorded belief leaves the draft in the trail but opens the question again. -/
def sharesMatch (s : SavedOn V) (p : Proposal V) :=
  p.parts ≠ [] ∧ before p = storedPrior s p.parent.hole.id ∧
  ∀ a ∈ p.parts, 0 ≤ a.share ∧ a.share ≤ 1

theorem Valid.shares {l : Ledger V} {p : Proposal V} (ok : Valid l p) :
    sharesMatch l.saved p := by
  refine ⟨?_,ok.startingStored,fun a ha => ⟨(ok.parts a ha).2.2.2.1,(ok.parts a ha).2.2.2.2.1⟩⟩
  intro empty
  have := ok.size
  simp [empty] at this

/-- A saved draft reserves no part ids. Once another split uses one,
this draft stays in the trail but no longer blocks a new question. -/
def pending (c : ViewOn V) (s : SavedOn V) (id : String) : List (Proposal V) :=
  s.trail.flatMap fun
    | .proposals row pin drafts =>
      if row = id ∧ pin = c.textHash then
        drafts.filter fun p => decide (¬ reviewedName s id p.name ∧ sharesMatch s p ∧
          (∀ a ∈ p.parts, a.id ∉ used ⟨s⟩) ∧ availableParent s p.parent)
      else []
    | _ => []

def askNow (c : ViewOn V) (s : SavedOn V) (r : Row) :=
  canAsk c s r ∧ pending c s r.hole.id = [] ∧ needsWrite r.hole.id c.textHash s.trail.reverse = false ∧
    ¬ closed s r.hole.id c.textHash .split

def unreviewed (p : Proposal V) :=
  p.review = none ∧ p.failures = "" ∧ ∀ a ∈ p.parts, a.vote = none ∧ a.feasibility = none

def draftOK (c : ViewOn V) (s : SavedOn V) (r : Row) (p : Proposal V) :=
  p.name ≠ "" ∧ p.parent.hole.id = r.hole.id ∧ unreviewed p ∧
  ¬ reviewedName s r.hole.id p.name ∧ listedSplit c p ∧ Valid ⟨s⟩ p

def draftBatch (c : ViewOn V) (s : SavedOn V) (r : Row) (ds : List (Proposal V)) :=
  askNow c s r ∧ ds ≠ [] ∧ (ds.map Proposal.name).Nodup ∧
    (ds.flatMap fun p => p.parts.map Part.id).Nodup ∧ ∀ p ∈ ds, draftOK c s r p

/-- Only the review fields may change. In particular no part, fitted
pattern, citation or starting share comes from the judgment. -/
def Proposal.draft (p : Proposal V) :=
  {p with
    review := none, failures := "",
    parts := p.parts.map fun (a : Part V) => {a with vote := none, feasibility := none}}

/-- The same row's split question and its named reviews are plan moves.
After a negative search the ordinary pattern write comes first. -/
def splitOffers (c : ViewOn V) (s : SavedOn V) (r : Row) : List Action :=
  if askNow c s r then [.askSplit r.hole.id]
  else if canAsk c s r then (pending c s r.hole.id).map fun d => .splitBy r.hole.id d.name
  else []

def draftIds (ds : List (Proposal V)) := ds.flatMap fun p => p.parts.map Part.id

def namesReason (s : SavedOn V) (p : Proposal V) (otherwise : LifecycleClick.Rejection) :=
  if spareNames < (reservedNames s ∪ newNames s p).card then .tooManyNames
  else if ¬ inheritedNames s p then .usedName else otherwise

def batchReason (s : SavedOn V) (ds : List (Proposal V)) :=
  if ¬ (draftIds ds).Nodup then LifecycleClick.Rejection.sharedPartIds
  else if ∃ p ∈ ds, spareNames < (reservedNames s ∪ newNames s p).card then .tooManyNames
  else if ∃ p ∈ ds, ¬ inheritedNames s p then .usedName
  else .invalidDrafts

def askReply (c : ViewOn V) (s : SavedOn V) (id : String) (ds : List (Proposal V)) :=
  if ∃ r, r.hole.id = id ∧ draftBatch c s r ds then
    EntryOn.proposals id c.textHash ds
  else .rejected (.askSplit id) (batchReason s ds) (.proposals ds)

def reviewReply (c : ViewOn V) (s : SavedOn V) (id name : String) (p : Proposal V) : SavedOn V :=
  let refuse := fun (t : SavedOn V) why =>
    {t with trail := t.trail ++ [.rejected (.splitBy id name) why (.review p)]}
  if ¬ (∃ r, r.hole.id = id ∧ canAsk c s r) ∨ ¬ (∃ d ∈ pending c s id, d.name = name) then
    refuse s .noDraft
  else if ¬ (∃ d ∈ pending c s id, d.name = name ∧ p.draft = d) then refuse s .wrongDraft
  else if ¬ listedSplit c p then refuse s .outsideLibrary
  else
    let t := (split ⟨s⟩ p).saved
    if accepts ⟨s⟩ p then t
    else refuse t (if ¬ Valid ⟨s⟩ p then namesReason s p .invalidSplit else if ¬ approved p then .splitReview else .noRise)

theorem overBudget (c : ViewOn V) (s : SavedOn V) (id : String) (ds : List (Proposal V))
    (distinct : (draftIds ds).Nodup) (excess : ∃ p ∈ ds, spareNames < (reservedNames s ∪ newNames s p).card) :
    askReply c s id ds = .rejected (.askSplit id) .tooManyNames (.proposals ds) := by
  obtain ⟨p,hp,limit⟩ := excess
  have bad : ¬ ∃ r, r.hole.id = id ∧ draftBatch c s r ds := by
    rintro ⟨r,_,ok⟩
    exact limit.not_ge (ok.2.2.2.2 p hp).2.2.2.2.2.names.1
  simp [askReply,bad,batchReason,distinct,show ∃ p ∈ ds, spareNames < (reservedNames s ∪ newNames s p).card from
    ⟨p,hp,limit⟩]

theorem namesSpent (s : SavedOn V) (p : Proposal V) (x : V)
    (old : x ∈ reservedNames s) (part : x ∈ partFactsOf p)
    (other : x ∉ s.mission.wantOf p.parent.hole.id) : ¬ Valid ⟨s⟩ p :=
  fun ok => Finset.disjoint_left.mp ok.names.2.1 (Finset.mem_sdiff.mpr ⟨part,other⟩) old

theorem Valid.located {l : Ledger V} {p : Proposal V} (ok : Valid l p) :
    ∃ r ∈ l.saved.mission.rows, r.hole.id = p.parent.hole.id ∧ r.needs = p.parent.needs := by
  obtain ⟨r,here,matchRow⟩ := ok.available.1
  have h := parentFields _ _ _ matchRow
  exact ⟨r,here.1,h.1,h.2.2⟩

theorem Valid.scope {l : Ledger V} {p : Proposal V} (ok : Valid l p) :
    p.parent.scope = .inScope := by
  obtain ⟨r,here,matchRow⟩ := ok.available.1
  exact (parentFields _ _ _ matchRow).2.1.symm.trans here.2

theorem Valid.installed {l : Ledger V} {p : Proposal V} (ok : Valid l p)
    (a : Part V) (ha : a ∈ p.parts) : child p a ∈ (install l.saved p).mission.rows := by
  obtain ⟨r,hr,id,_⟩ := ok.located
  exact List.mem_flatMap.mpr ⟨r,hr,by simp only [replace,id,if_true]; exact List.mem_map_of_mem ha⟩

theorem restoredFields (s : SavedOn V) (p : Proposal V) :
    (restoreRows s p).mission.wantOf = s.mission.wantOf ∧ (restoreRows s p).trail = s.trail := by
  unfold restoreRows
  split <;> exact ⟨rfl,rfl⟩

theorem parentId (s : SavedOn V) (p : Proposal V) :
    (parentNow s p).hole.id = p.parent.hole.id := by
  unfold parentNow fill
  split
  · rw [returnHole]; split <;> rfl
  · rfl

theorem joinedFields (s : SavedOn V) (p : Proposal V) (r : Row) :
    (joined s p r).hole = r.hole ∧ (joined s p r).scope = r.scope ∧
    (joined s p r).belief = r.belief := by
  unfold joined
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem restoreGoals (s : SavedOn V) :
    (restoreCompleted s).mission.wantOf = s.mission.wantOf := by
  unfold restoreCompleted
  induction s.splits with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldr_cons]
    split
    · exact (restoredFields _ _).1.trans ih
    · exact ih

theorem restoreRow (s : SavedOn V) (r : Row) (hr : r ∈ s.mission.rows) :
    ∃ t ∈ (restoreCompleted s).mission.rows, t.hole = r.hole ∧ t.scope = r.scope ∧ t.belief = r.belief := by
  unfold restoreCompleted
  induction s.splits with
  | nil => exact ⟨r,hr,rfl,rfl,rfl⟩
  | cons e es ih =>
    rw [List.foldr_cons]
    split
    · obtain ⟨t,ht,eq,sc,b⟩ := ih
      unfold restoreRows
      split
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem ht),
          (joinedFields _ _ t).1.trans eq,(joinedFields _ _ t).2.1.trans sc,(joinedFields _ _ t).2.2.trans b⟩
      · exact ⟨t,ht,eq,sc,b⟩
    · exact ih

theorem restoreMember (s : SavedOn V) (p : Proposal V) (r : Row) (hr : r ∈ s.mission.rows)
    (h : complete s p ∧ absent s p) : joined s p r ∈ (restoreRows s p).mission.rows := by
  rw [restoreRows,if_pos h]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr)

open LifecyclePlanBoundary in
theorem restoredCredit (s : SavedOn V) (p : Proposal V) (h : complete s p ∧ absent s p)
    (r : Row) (cr : credited s.mission r) : credited (restoreRows s p).mission (joined s p r) := by
  let t := restoreRows s p
  let q := fun a => credited t.mission (joined s p a)
  apply cr q
  intro a filled supp
  apply creditRule
  have fields := joinedFields s p a
  · simpa only [Filled,fields.1,fields.2] using filled
  have source (i : String) (hi : i ∈ a.needs.getD []) :
      ∃ b ∈ t.mission.rows, b.hole.id = i ∧
        (credited t.mission b ∨ (t.mission.wantOf i).Nonempty ∧ ∀ v ∈ t.mission.wantOf i,
          v ∈ t.mission.stated.holds ∨ ∃ u ∈ t.mission.rows, credited t.mission u ∧ v ∈ t.mission.wantOf u.hole.id) := by
    obtain ⟨b,hb,id,ok⟩ := supp i hi
    refine ⟨joined s p b,restoreMember s p b hb h,(congrArg Hole.id (joinedFields s p b).1).trans id,?_⟩
    rcases ok with c|⟨ne,all⟩
    · exact .inl c
    · refine .inr ⟨(restoredFields s p).1.symm ▸ ne,fun v hv => ?_⟩
      rw [show t.mission.wantOf = _ from (restoredFields s p).1] at hv
      rcases all v hv with st|⟨u,hu,cu,vu⟩
      · exact .inl (by simpa [t,restoreRows,h] using st)
      · exact .inr ⟨joined s p u,restoreMember s p u hu h,cu,by simp [t,(restoredFields s p).1,(joinedFields s p u).1,vu]⟩
  intro i hi
  unfold joined at hi
  split at hi
  · rename_i link
    cases hn : a.needs with
    | none => simp [back,hn] at hi
    | some ns =>
      simp only [back,hn,Option.map_some,Option.getD_some,List.mem_eraseDups,List.mem_map] at hi
      obtain ⟨k,hk,rfl⟩ := hi
      split
      · refine ⟨parentNow s p,by simp [t,restoreRows,h],parentId s p,.inr ⟨?_,?_⟩⟩
        · simpa [t,(restoredFields s p).1] using link.2.2.1
        · intro v hv
          rw [show t.mission.wantOf = _ from (restoredFields s p).1] at hv
          obtain ⟨j,hj,hv⟩ := link.2.2.2 v hv
          obtain ⟨b,hb,id,cb⟩ := source j (link.2.1 hj)
          have val : v ∈ t.mission.wantOf j := by simpa [t,(restoredFields s p).1] using hv
          rcases cb with c|⟨_,all⟩
          · exact .inr ⟨b,hb,c,id.symm ▸ val⟩
          · exact all v val
      · exact source k (by simp [hn,hk])
  · exact source i hi

open LifecyclePlanBoundary in
theorem keptFacts (s : SavedOn V) (p : Proposal V) : finish s ⊆ finish (restoreRows s p) := by
  by_cases h : complete s p ∧ absent s p
  · intro v hv
    apply LifecycleFirstFit.factsHeld.mpr
    rcases LifecycleFirstFit.factsHeld.mp hv with st|⟨r,hr,cr,vr⟩
    · exact .inl (by simpa [restoreRows,h] using st)
    · exact .inr ⟨joined s p r,restoreMember s p r hr h,restoredCredit s p h r cr,
        by simpa [(restoredFields s p).1,(joinedFields s p r).1] using vr⟩
  · simp [restoreRows,h]

theorem keptSettled (s : SavedOn V) (p : Proposal V) (r : Row) (done : settled s r) :
    settled (restoreRows s p) (if complete s p ∧ absent s p then joined s p r else r) := by
  split
  · rename_i h
    rcases done with c|⟨ne,sub⟩
    · exact .inl (restoredCredit s p h r c)
    · right
      rw [(restoredFields s p).1,(joinedFields s p r).1]
      exact ⟨ne,sub.trans (keptFacts s p)⟩
  · simp [restoreRows, *]

variable {l : Ledger V} {p : Proposal V}

theorem listed {rule : Prop} (ok : Valid l p rule) (a : Part V) (ha : a ∈ p.parts) :
    goals p l.saved a.id = a.goal := by
  have f : p.parts.find? (fun b => b.id == a.id) = some a := by
    cases h : p.parts.find? (fun b => b.id == a.id) with
    | none => have bad := List.find?_eq_none.mp h a ha; simp at bad
    | some b =>
      have hb := List.mem_of_find?_eq_some h
      have same : b.id = a.id := by simpa using List.find?_some h
      rw [List.inj_on_of_nodup_map ok.ids hb ha same]
  simp [goals, f]

theorem unchanged (ok : Valid l p) (r : Row) (hr : r ∈ l.saved.mission.rows) :
    goals p l.saved r.hole.id = l.saved.mission.wantOf r.hole.id := by
  unfold goals
  rw [List.find?_eq_none.mpr]
  · rfl
  intro a ha
  have fresh := (ok.parts a ha).2.1
  simp only [used, List.mem_append, List.mem_map] at fresh
  simp [show a.id ≠ r.hole.id from fun e => fresh (.inl (.inl ⟨r, hr, e.symm⟩))]

namespace Refuted
open LifecycleClick.Refuted (Refusal)
open LifecycleHoleContext
def standing (s : SavedOn V) (e : Entry V) :=
  e ∈ s.splits ∧ e.active = true ∧ absent s e.proposal

def openPart (s : SavedOn V) (e : Entry V) (i : String) :=
  ∃ a ∈ e.proposal.parts, a.id = i ∧ ∃ r ∈ s.mission.rows,
    r.hole.id = i ∧ r.hole.typing = .typed a.statement ∧ ¬ settled s r

def usedReading (s : SavedOn V) (o : HoleObservation) :=
  (∃ n, EntryOn.partRefuted n ∈ s.trail ∧ n.reading.holeId = o.holeId ∧
    n.reading.artifactRevision = o.artifactRevision) ∨
  repeatedRevision s o.holeId o ∨
  (∃ e ∈ s.splits, ∃ a ∈ e.proposal.parts, a.id = o.holeId ∧
    ((∃ t, a.vote = some t ∧ t.evidence.artifactRevision = o.artifactRevision) ∨
     (∃ f, a.feasibility = some f ∧ f.artifactRevision = o.artifactRevision))) ∨
  ∃ q b n ids audit f, EntryOn.fill q f b n ids audit ∈ s.trail ∧ f.holeId = o.holeId ∧
    f.artifactRevision = o.artifactRevision

def refusal (s : SavedOn V) (e : Entry V) (o : HoleObservation) : Option Refusal :=
  if ¬ standing s e then some .noStandingSplit
  else if ¬ openPart s e o.holeId then some .notOpen
  else if ¬ JudgeIndependent o ∨ o.judge = "" ∨ o.instrument ≠ provisional.instrument then some .notIndependent
  else if o.value ≠ .recordedMismatch then some .notMismatch
  else if o.artifactRevision = "" ∨ usedReading s o then some .usedRevision
  else none

/-- Only the latest successful fill supplies assumptions and the old belief.
An already built part starts from its feasibility posterior. -/
def lastPass (s : SavedOn V) (r : Row) :=
  s.trail.reverse.findSome? fun
    | .fill q o b _ ids _ =>
      if o.holeId = r.hole.id ∧ r.hole.typing = .filled q ∧ o.value = .passingWitness
      then some (b,ids) else none
    | _ => none

def basis (s : SavedOn V) (r : Row) : Option ℚ × List String :=
  match lastPass s r with
  | some (b,ids) => (some b,ids)
  | none =>
    let built := s.splits.reverse.findSome? fun e =>
      if e.active then e.proposal.parts.findSome? fun a =>
        if a.id = r.hole.id ∧ a.built.isSome then some a.posterior else none
      else none
    (built.orElse fun _ => r.belief, r.needs.getD [])

/-- Standing splits below this division. Follow only accepted entries with an
absent parent. The old entries themselves are kept for the next unit. -/
def below (s : SavedOn V) (p : Proposal V) (i : String) :=
  ∀ f : String → Prop, (∀ j ∈ p.parts.map Part.id, f j) →
    (∀ e, standing s e → f e.proposal.parent.hole.id → ∀ j ∈ e.proposal.parts.map Part.id, f j) → f i

def lower (s : SavedOn V) (p : Proposal V) :=
  s.splits.filter fun e => decide (standing s e ∧ below s p e.proposal.parent.hole.id)

def division (s : SavedOn V) (p : Proposal V) :=
  p.parts.map Part.id ++ (lower s p).flatMap fun e => e.proposal.parts.map Part.id

theorem lowerClosed (s : SavedOn V) (p : Proposal V) (e : Entry V)
    (standingEntry : standing s e) (parent : e.proposal.parent.hole.id ∈ division s p) :
    e ∈ lower s p := by
  refine List.mem_filter.mpr ⟨standingEntry.1,decide_eq_true ⟨standingEntry,?_⟩⟩
  intro f direct next
  rcases List.mem_append.mp parent with a|a
  · exact direct _ a
  obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp a
  have info := of_decide_eq_true (List.mem_filter.mp ht).2
  exact next t info.1 (info.2 f direct next) _ child

theorem lowerLeast (s : SavedOn V) (p : Proposal V) (f : String → Prop)
    (direct : ∀ i ∈ p.parts.map Part.id, f i)
    (next : ∀ e, standing s e → f e.proposal.parent.hole.id →
      ∀ j ∈ e.proposal.parts.map Part.id, f j) (i : String) (h : i ∈ division s p) : f i := by
  rcases List.mem_append.mp h with a|a
  · exact direct _ a
  obtain ⟨e,he,child⟩ := List.mem_flatMap.mp a
  have info := of_decide_eq_true (List.mem_filter.mp he).2
  exact next e info.1 (info.2 f direct next) _ child

theorem flat (s : SavedOn V) (p : Proposal V)
    (h : ∀ e ∈ s.splits, e.proposal.parent.hole.id ∉ p.parts.map Part.id) :
    lower s p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨mem,ok⟩ := List.mem_filter.mp he
  exact h e mem ((of_decide_eq_true ok).2 (· ∈ p.parts.map Part.id) (fun _ x => x)
    (fun t ht x => (h t ht.1 x).elim))

/-- Recheck the discharges made since the claimant's last successful fill.
A new pass starts a new period of reliance. -/
def previousNeeds (s : SavedOn V) (r : Row) :=
  (s.trail.reverse.takeWhile fun
    | .fill _ o .. => !(o.holeId == r.hole.id && o.value == .passingWitness)
    | _ => true).flatMap fun
    | .partRefuted n => n.discharged.filterMap fun (t,i,_) =>
        if t.hole.id = r.hole.id then some i else none
    | _ => []

def lostNeed (s : SavedOn V) (i : String) :=
  ∃ r ∈ s.mission.rows, Filled r ∧ i ∈ previousNeeds s r


def leaves (s : SavedOn V) (p : Proposal V) (i : String) :=
  (i ∈ division s p ∨ lostNeed s i) ∧ ¬ ∃ r ∈ s.mission.rows, r.hole.id = i ∧ Filled r

/-- Only a pass that assumed this parent has its routed needs read back.
An earlier built part with no saved pass is read by its present needs. -/
def beforeSplit (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ∃ b ids, lastPass s r = some (b,ids) ∧ p.parent.hole.id ∈ ids

def redirect (s : SavedOn V) (p : Proposal V) (r : Row) : Row :=
  redirectNames p.parent.hole.id (division s p) r

def current (s : SavedOn V) (p : Proposal V) (r : Row) :=
  if beforeSplit s p r then (redirect s p r).needs.getD [] else r.needs.getD []

def relied (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ((basis s r).2 ++ current s p r ++ previousNeeds s r).eraseDups

/-- The same least credit rule as supports. A removed name can be met by
its whole goal even in the absence of its row. The parent is back, untyped.
Only the suppliers shrink as the excluded set grows. -/
def supplies (s : SavedOn V) (f : Row → Prop) (v : V) :=
  v ∈ s.mission.stated.holds ∨ ∃ u ∈ s.mission.rows, f u ∧ v ∈ s.mission.wantOf u.hole.id

def supports (s : SavedOn V) (p : Proposal V) (f : Row → Prop) (r : Row) :=
  ∀ i ∈ current s p r,
    (∃ t ∈ s.mission.rows, t.hole.id = i ∧ f t) ∨
    ((i ∈ division s p ∨ i = p.parent.hole.id ∨ ∃ t ∈ s.mission.rows, t.hole.id = i) ∧
      (s.mission.wantOf i).Nonempty ∧ ∀ v ∈ s.mission.wantOf i, supplies s f v)

def credit (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row) :=
  ∀ f : Row → Prop, (∀ t, Filled t → ¬g t.hole.id → supports s p f t → f t) → f r

theorem liftSupport (s : SavedOn V) (p : Proposal V) {f k : Row → Prop}
    (h : ∀ u, f u → k u) {r : Row} (a : supports s p f r) : supports s p k r := by
  intro i hi
  rcases a i hi with ⟨t,ht,id,c⟩|⟨present,ne,all⟩
  · exact .inl ⟨t,ht,id,h _ c⟩
  · refine .inr ⟨present,ne,fun v hv => ?_⟩
    rcases all v hv with st|⟨u,hu,c,w⟩
    · exact .inl st
    · exact .inr ⟨u,hu,h _ c,w⟩

theorem earns (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row)
    (f : Filled r) (alive : ¬g r.hole.id) (h : supports s p (credit s p g) r) :
    credit s p g r :=
  fun k step => step r f alive (liftSupport s p (fun _ c => c k step) h)

def missingFrom (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row) (i : String) :=
  (s.mission.wantOf i).filter fun v => ¬ supplies s (credit s p (fun j => g j ∨ j = r.hole.id)) v

def depends (s : SavedOn V) (p : Proposal V) (g : String → Prop) (i j : String) :=
  ∃ r ∈ s.mission.rows, r.hole.id = j ∧ Filled r ∧
    i ∈ relied s p r ∧ (missingFrom s p g r i).Nonempty

theorem monotone (s : SavedOn V) (p : Proposal V) {g k : String → Prop}
    (sub : ∀ i, g i → k i) {i j} (h : depends s p g i j) : depends s p k i j := by
  obtain ⟨r,hr,id,f,need,v,hv⟩ := h
  obtain ⟨want,no⟩ := Finset.mem_filter.mp hv
  refine ⟨r,hr,id,f,need,v,Finset.mem_filter.mpr ⟨want,fun a => no ?_⟩⟩
  rcases a with st|⟨t,ht,c,w⟩
  · exact .inl st
  · exact .inr ⟨t,ht,fun q step => c q (fun u b alive => step u b
      (fun h => alive (h.imp (sub _) (fun x => x)))),w⟩

def gone (s : SavedOn V) (p : Proposal V) (i : String) :=
  ∀ g : String → Prop, (∀ j, leaves s p j → g j) →
    (∀ a b, g a → depends s p g a b → g b) → g i

theorem least (s : SavedOn V) (p : Proposal V) (g : String → Prop)
    (start : ∀ i, leaves s p i → g i) (next : ∀ i j, g i → depends s p g i j → g j)
    (i : String) (h : gone s p i) : g i := h g start next

theorem seed (s : SavedOn V) (p : Proposal V) {i} (h : leaves s p i) : gone s p i :=
  fun _ start _ => start i h

theorem propagates (s : SavedOn V) (p : Proposal V) {i j}
    (lost : gone s p i) (edge : depends s p (gone s p) i j) : gone s p j :=
  fun g start next => next i j (lost g start next) (monotone s p
    (fun _ h => h g start next) edge)

theorem independent (s : SavedOn V) (p : Proposal V) (g : String → Prop)
    (start : ∀ i, leaves s p i → g i) (next : ∀ i j, g i → depends s p g i j → g j)
    (minimal : ∀ k : String → Prop, (∀ i, leaves s p i → k i) →
      (∀ i j, k i → depends s p k i j → k j) → ∀ i, g i → k i)
    (i : String) : g i ↔ gone s p i :=
  ⟨minimal _ (fun _ => seed s p) (fun _ _ => propagates s p) i, least s p g start next i⟩

theorem reason (s : SavedOn V) (p : Proposal V) {i} (h : gone s p i) :
    leaves s p i ∨ ∃ j, gone s p j ∧ depends s p (gone s p) j i := by
  let g := fun i => leaves s p i ∨ ∃ j, gone s p j ∧ depends s p (gone s p) j i
  have sub : ∀ i, g i → gone s p i := by
    rintro a (x|⟨_,x,y⟩)
    · exact seed s p x
    · exact propagates s p x y
  exact h g (fun _ x => .inl x) (fun j _ a b => .inr ⟨j,sub _ a,monotone s p sub b⟩)

def causes (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ((relied s p r).filter fun i => decide (gone s p i ∧
    (missingFrom s p (gone s p) r i).Nonempty)).map fun i => (i,missingFrom s p (gone s p) r i)

def parentBack (s : SavedOn V) (p : Proposal V) : Row :=
  returnNeeds s {p.parent with hole := {p.parent.hole with typing := .untyped}, belief := some (belief ((lower s p).foldr roll s) p)}

def retained (s : SavedOn V) (p : Proposal V) (r : Row) :=
  r.hole.id ∉ division s p ∨ ¬ gone s p r.hole.id

def removedName (s : SavedOn V) (p : Proposal V) (i : String) :=
  i ∈ division s p ∧ gone s p i

def claim (r : Row) : Option HoleStatement :=
  match r.hole.typing with
  | .untyped => none
  | .typed q | .filled q => some q

def revise (s : SavedOn V) (p : Proposal V) (r : Row) : Row :=
  if gone s p r.hole.id then
    {redirect s p r with hole := {r.hole with typing := .typed ((claim r).getD "")}, belief := (basis s r).1}
  else if ¬Filled r then redirect s p r
  else if beforeSplit s p r then redirect s p r
  else {r with needs := r.needs.map fun ids => ids.filter fun i => decide (¬removedName s p i)}

def returned (s : SavedOn V) (p : Proposal V) : SavedOn V :=
  {s with mission := {s.mission with rows := parentBack s p ::
    (s.mission.rows.filter fun r => decide (retained s p r)).map (revise s p)}}

structure Record (V : Type) [Fintype V] [DecidableEq V] where
  reading : HoleObservation
  reason : Option Refusal
  stayed : List String
  removed : List String
  withdrawn : List (Row × List (String × Finset V))
  ended : List (Entry V)
  discharged : List (Row × String × Finset V)

def write (s : SavedOn V) (e : Entry V) (o : HoleObservation) : SavedOn V × Record V :=
  let p := e.proposal
  match refusal s e o with
  | some why => (s,⟨o,some why,[],[],[],[],[]⟩)
  | none =>
    let ids := division s p
    (returned s p,⟨o,none,ids.filter fun i => decide (¬ gone s p i),
      ids.filter fun i => decide (gone s p i),
      (s.mission.rows.filter fun r => decide (Filled r ∧ gone s p r.hole.id)).map
        fun r => (r,causes s p r), e :: lower s p,
      s.mission.rows.flatMap fun r =>
        if Filled r ∧ ¬gone s p r.hole.id ∧ ¬beforeSplit s p r then
          (r.needs.getD []).filterMap fun i =>
            if removedName s p i then some (r,i,s.mission.wantOf i) else none
        else []⟩)

/-- Mark the entries recorded by the write, preserving their positions,
original saves, acceptance and evidence. A refused write has an empty list. -/
def mark (s : SavedOn V) (record : Record V) :=
  {s with splits := s.splits.map fun e => if e ∈ record.ended then {e with ended := true} else e}

def retire (s : SavedOn V) (e : Entry V) (o : HoleObservation) :=
  let w := write s e o
  (mark w.1 w.2,w.2)

theorem markHistory (s : SavedOn V) (r : Record V) :
    (mark s r).splits.map (fun e => {e with ended := false}) =
      s.splits.map (fun e => {e with ended := false}) := by
  simp only [mark,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split <;> rfl

theorem markEnded (s : SavedOn V) (r : Record V) (e : Entry V)
    (mem : e ∈ s.splits) (endHere : e ∈ r.ended) :
    {e with ended := true} ∈ (mark s r).splits ∧
    ¬standing (mark s r) {e with ended := true} := by
  refine ⟨List.mem_map.mpr ⟨e,mem,if_pos endHere⟩,?_⟩
  simp [standing,SplitEntry.active]

theorem markRefused (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (bad : refusal s e o ≠ none) : (retire s e o).1 = s := by
  cases h : refusal s e o <;> simp [h] at bad
  simp [retire,write,h,mark]
  cases s; rfl

theorem noSplit (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (empty : ∀ a ∈ s.splits, a.accepted ≠ true) :
    write s e o = (s,⟨o,some .noStandingSplit,[],[],[],[],[]⟩) := by
  have no : ¬ standing s e := fun h => empty e h.1 (Bool.and_eq_true _ _ |>.mp h.2.1).1
  simp [write,refusal,no]

theorem refused (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (h : refusal s e o ≠ none) : (write s e o).1 = s ∧ (write s e o).2.reason = refusal s e o := by
  cases a : refusal s e o <;> simp [write,a] at h ⊢

theorem independentReading (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) :
    standing s e ∧ openPart s e o.holeId ∧ JudgeIndependent o ∧ o.value = .recordedMismatch ∧
    ¬ usedReading s o := by
  unfold refusal at ok
  split_ifs at ok with h a b c d; try contradiction
  exact ⟨h,a,not_not.mp (not_or.mp b).1,not_not.mp c,(not_or.mp d).2⟩

theorem markApplied (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) (q : Entry V) (h : q ∈ (retire s e o).2.ended) :
    {q with ended := true} ∈ (retire s e o).1.splits ∧
      ¬standing (retire s e o).1 {q with ended := true} := by
  apply markEnded (write s e o).1 (write s e o).2 q _ h
  rw [retire,write,ok] at h
  change q ∈ e :: lower s e.proposal at h
  rcases List.mem_cons.mp h with rfl|b
  · rw [write,ok]
    exact (independentReading s q o ok).1.1
  · rw [write,ok]
    exact (List.mem_filter.mp b).1

theorem skipped (s : SavedOn V) (e : Entry V) (ended : e.ended = true) :
    roll e s = s ∧ (if e.active then restoreRows s e.proposal else s) = s := by
  simp [roll,SplitEntry.active,ended]

def refusedNote (s : SavedOn V) (index : ℕ) (o : HoleObservation) (why : Refusal) : SavedOn V :=
  {s with trail := s.trail ++ [.partRefuted ⟨index,o,some why,none,[],[],[],[],[],[],[],[]⟩]}

def recorded (s : SavedOn V) (row : String) (index : ℕ) (o : HoleObservation) : SavedOn V :=
  if o.holeId ≠ row then refusedNote s index o .notOpen else
  match s.splits[index]? with
  | none => refusedNote s index o .noStandingSplit
  | some e =>
    let w := retire s e o
    let report := w.2
    let positions := s.splits.zipIdx.filterMap fun (q,k) =>
      if q ∈ report.ended then some k else none
    let parent := if report.reason.isNone then some e.proposal.parent.hole.id else none
    let changes := s.mission.rows.filterMap fun r =>
      if report.reason.isNone ∧ retained s e.proposal r ∧ (revise s e.proposal r).needs ≠ r.needs
      then some (r.hole.id,r.needs,(revise s e.proposal r).needs) else none
    let reopened := report.withdrawn.filterMap fun (r,_) =>
      if retained s e.proposal r then some r.hole.id else none
    let credited := if report.reason.isNone then
      (LifecyclePlanBoundary.creditedRows w.1.mission).map (·.hole.id) else []
    {w.1 with trail := w.1.trail ++ [.partRefuted
      ⟨index,o,report.reason,parent,report.stayed,report.removed,report.withdrawn,
        positions,report.discharged,changes,reopened,credited⟩]}

theorem recordedPrefix (s : SavedOn V) (row : String) (i : ℕ) (o : HoleObservation) :
    s.trail <+: (recorded s row i o).trail := by
  unfold recorded
  split
  · exact List.prefix_append _ _
  split
  · exact List.prefix_append _ _
  · unfold retire write
    split <;> exact List.prefix_append _ _

theorem recordedGoal (s : SavedOn V) (row : String) (i : ℕ) (o : HoleObservation) :
    (recorded s row i o).mission.wantOf = s.mission.wantOf ∧
    (recorded s row i o).mission.entry = s.mission.entry := by
  unfold recorded
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  · unfold retire write
    split <;> exact ⟨rfl,rfl⟩

theorem recordedHistory (s : SavedOn V) (row : String) (i : ℕ) (o : HoleObservation) :
    (recorded s row i o).splits.map (fun e => {e with ended := false}) =
      s.splits.map (fun e => {e with ended := false}) := by
  unfold recorded
  split
  · rfl
  split
  · rfl
  · unfold retire write
    split <;> apply markHistory



theorem writtenNote (s : SavedOn V) (row : String) (i : ℕ) (o : HoleObservation) :
    ∃ n, (recorded s row i o).trail = s.trail ++ [.partRefuted n] ∧
        n.index = i ∧ n.reading = o := by
  unfold recorded
  split
  · exact ⟨_,rfl,rfl,rfl⟩
  split
  · exact ⟨_,rfl,rfl,rfl⟩
  · unfold retire write
    split <;> exact ⟨_,rfl,rfl,rfl⟩

theorem badReading (s : SavedOn V) (id : String) (i : ℕ) (o : HoleObservation)
    (e : Entry V) (atIndex : s.splits[i]? = some e) (same : o.holeId = id)
    (why : refusal s e o ≠ none) :
    (recorded s id i o).mission = s.mission ∧ (recorded s id i o).splits = s.splits := by
  unfold recorded
  rw [if_neg (not_not.mpr same),atIndex]
  dsimp only
  rw [markRefused s e o why]
  exact ⟨rfl,rfl⟩

end Refuted
end
end DarkTower.WarMachine.LifecycleSplit

namespace DarkTower.WarMachine.LifecycleClick
open DarkTower.AIF PolicyRollout PolicyHorizon
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (Defaults base obs typeG stopG)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (Catalogue Index EligibleIndex factsHeld)
open LifecyclePlanBoundary (credited creditFilled creditRule supports creditedRows freeCredit freeFacts)
open LifecyclePatternInput (FittedPattern)
open LifecycleSplit (repeatedRevision restoreCompleted)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V)

def writeFill (s : SavedOn V) (r : Row) (e : EntryOn V) : SavedOn V :=
  ⟨{ s.mission with rows := s.mission.rows.map fun t => if t.hole.id = r.hole.id then r else t },
    s.trail ++ [e],s.splits,s.current⟩

def Draft.listing (d : Draft V) : Listing := ⟨key d.pattern,d.parts,some d.writer⟩

@[simp] theorem draftKey (d : Draft V) : d.listing.key = key d.pattern := rfl

def copied (d : Draft V) := d.parts ∈ c.entries.map Listing.parts

def usable (s : SavedOn V) (id : String) (d : Draft V) :=
  let p := d.pattern
  p.reading.contentHash = c.textHash ∧ p.rowId = id ∧
    (∃ r ∈ s.mission.rows, r.hole.id = id ∧ r.hole.place.reading = p.reading) ∧
    p.patternHash ∉ answered id p.reading.contentHash s ∧ ¬ copied c d ∧ d.writer ≠ ""

def additions (s : SavedOn V) (id : String) (moves : List (MoveFor V)) : List (Draft V) :=
  moves.filterMap fun
    | .newPattern d => if usable c s id d then some d else none
    | _ => none

def copies (moves : List (MoveFor V)) : List Citation :=
  moves.filterMap fun
    | .newPattern d => if copied c d then some (citation d.pattern) else none
    | _ => none

def drafts (s : SavedOn V) (a : Action) (v : VerdictOn V) : List (Draft V) :=
  match a, v with
  | .writePattern id, .supply moves => additions c s id moves
  | _, _ => []

def proposed (s : SavedOn V) (a : Action) (v : VerdictOn V) : List (FittedPattern V) :=
  (drafts c s a v).map Draft.pattern

def publish (s : SavedOn V) (a : Action) (v : VerdictOn V) : ViewOn V :=
  {c with entries := (drafts c s a v).map Draft.listing ++ c.entries}

theorem noCopy (s : SavedOn V) (id : String) (moves : List (MoveFor V)) (d : Draft V)
    (old : copied c d) : d ∉ additions c s id moves := by
  intro h
  obtain ⟨m,_,e⟩ := List.mem_filterMap.mp h
  cases m <;> try contradiction
  dsimp only at e
  split at e
  · rename_i ok
    cases e
    exact ok.2.2.2.2.1 old
  · contradiction

theorem different (d : Draft V) (h : ∀ l ∈ c.entries, d.parts ≠ l.parts) : ¬ copied c d := by
  rintro old
  obtain ⟨l,hl,e⟩ := List.mem_map.mp old
  exact h l hl e.symm

def rendered (p : FittedPattern V) (q receipt : String) (d : TypingVerdict)
    (omitted : Finset V := ∅) (words : String := "") : Answer V :=
  .typing (citation p) q p.fitter p.judge receipt d omitted words

def supplied (moves : List (MoveFor V)) : Answer V :=
  .supply (moves.filterMap fun m => match m with | .newPattern d => some (citation d.pattern) | _ => none)

def describe : VerdictOn V → Answer V
  | .typing p q receipt d omitted words judge =>
    .typing (citation p) q p.fitter (judge.getD p.judge) receipt d omitted words
  | .fit xs => .batch (xs.map fun (p,q,v) => (note p q p.judge v,v.read.1))
  | .noAnswer who words => .noAnswer who words
  | .noneFits t f h => .noneFits t f h
  | .supply moves => supplied moves
  | .fill q o ids review => .fill q o ids review
  | .notDone id q worker reason receipt ids => .notDone id q worker reason receipt ids
  | .proposals drafts => .proposals drafts
  | .review p => .review p
  | .withReading reply i o => .withReading (describe reply) i o
  | .nothing => .nothing

def keys (ps : List (FittedPattern V)) := ps.map fun p => (p.patternId,p.patternHash)

/-- One rejection names all the copies in the answer. A mixed answer
still writes its usable entries, with the write last in the trail. -/
def authors (ds : List (Draft V)) := ds.map fun d => (key d.pattern,d.writer)

def supplyTrail (s : SavedOn V) (id : String) (moves : List (MoveFor V)) : List (EntryOn V) :=
  let denied := copies c moves
  let good := additions c s id moves
  let bad := if denied = [] then [] else [.rejected (.writePattern id) .copy (.supply denied)]
  if good = [] then
    if denied = [] then [.rejected (.writePattern id) .noUsablePattern (supplied moves)] else bad
  else bad ++ [.written id c.textHash (authors good)]

def recordFit (id : String) (s : SavedOn V) (answer : FittedPattern V × String × FitReply) :=
  let (p,q,d) := answer
  let f := note p q p.judge d
  let e : EntryOn V :=
    if p.patternHash ∈ answered id c.textHash s then
      .rejected (.fitRow id) .refusedBefore (.unjudged (citation p) p.fitter)
    else if ¬ listedPattern c id p then
      .rejected (.fitRow id) (if p.rowId ≠ id then .wrongRow else .outsideLibrary) (.fit f d.read.1)
    else if ¬ f.independent then .rejected (.fitRow id) .invalidFitJudge (.fit f d.read.1)
    else if mayJudge c s p.patternHash p.judge then .fitted f d.read.1 (some (missing s id p))
    else .rejected (.fitRow id) .writerJudged (.fit f d.read.1)
  {s with trail := s.trail ++ [e]}

def heldFit (s : SavedOn V) (id : String) (p : FittedPattern V) (q : String) :=
  listedPattern c id p ∧ (∃ j d comparison, EntryOn.fitted (note p q j d) .fits comparison ∈ s.trail ∧ (note p q j d).positive ∧ mayJudge c s (note p q j d).cited.hash (note p q j d).judge) ∧
    p.patternHash ∉ refused id c.textHash s

section PassiveReaders
variable (s : SavedOn V) (e : EntryOn V) (h : Passive e)
theorem namingPassive (a : NamingAnswer) : Passive (.naming a : EntryOn V) :=
  .inr (.inr (.inr (.inr ⟨_,rfl⟩)))

include h

theorem passiveJudgments :
    judgments (appendPassive s e).trail = judgments s.trail := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,judgments]

theorem passiveBelief (id : String) :
    typingBelief (appendPassive s e) id = typingBelief s id := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,typingBelief]

theorem passiveRefused (id hash : String) :
    refused id hash (appendPassive s e) = refused id hash s := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,refused]

theorem passiveNarrow (r : Row) :
    narrow c (appendPassive s e) r = narrow c s r := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,narrow,finish]

theorem passiveNeeds (id hash : String) :
    needsWrite id hash (appendPassive s e).trail.reverse = needsWrite id hash s.trail.reverse := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,needsWrite]

theorem passiveFits (r : Row) :
    fitsInHand c (appendPassive s e) r = fitsInHand c s r := by
  unfold fitsInHand
  rw [passiveRefused _ _ h,passiveJudgments _ _ h]
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive]

theorem passiveWorker (r : Row) :
    workerReady c (appendPassive s e) r ↔ workerReady c s r := by
  have history : reported c (appendPassive s e) r ↔ reported c s r := by
    rcases h with h | h | h | h | h
    · obtain ⟨_,_,rfl⟩ := h
      cases t : r.hole.typing <;> simp [reported,workerHistory,appendPassive,t,answerFor]
    · obtain ⟨_,_,_,_,_,rfl⟩ := h
      cases t : r.hole.typing <;> simp [reported,workerHistory,appendPassive,t,answerFor]
    · obtain ⟨_,_,_,_,_,rfl⟩ := h
      cases t : r.hole.typing <;> simp [reported,workerHistory,appendPassive,t,answerFor]
    · obtain ⟨_,rfl⟩ := h
      cases t : r.hole.typing <;> simp [reported,workerHistory,appendPassive,t,answerFor]
    · obtain ⟨_,rfl⟩ := h
      cases t : r.hole.typing <;> simp [reported,workerHistory,appendPassive,t,answerFor]
  simp only [workerReady,history]
  rfl

theorem passiveClosed (id hash : String) (request : Request) :
    closed (appendPassive s e) id hash request ↔ closed s id hash request := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,closed]

theorem passiveParts (r : Row) :
    inHandParts c (appendPassive s e) r = inHandParts c s r := by
  unfold inHandParts
  rw [passiveFits c s e h]
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,owed,finish]

theorem passiveOffers (r : Row) :
    offer c (appendPassive s e) r = offer c s r := by
  have full : fullInHand c (appendPassive s e) r ↔ fullInHand c s r := by
    unfold fullInHand
    rw [passiveFits c s e h]
    rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,owed,finish]
  have keys : typingKeys c (appendPassive s e) r = typingKeys c s r := by
    unfold typingKeys
    rw [passiveFits c s e h]
    apply List.filter_congr
    intro k _
    apply Bool.eq_iff_iff.mpr
    rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,coversKey,owed,finish]
  simp only [offer,keys,passiveNeeds s e h,passiveClosed s e h,full]

theorem passiveActions :
    actions c (appendPassive s e) = actions c s := by
  unfold actions
  rw [show offer c (appendPassive s e) = offer c s from funext (passiveOffers c s e h)]
  rfl

theorem passiveHeld (id : String) (p : FittedPattern V) (q : String) :
    heldFit c (appendPassive s e) id p q ↔ heldFit c s id p q := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [heldFit,appendPassive,refused]

end PassiveReaders

section ReturnReaders
variable (s : SavedOn V) (ds : ReturnReasons) (heldResult : Bool)

@[simp] theorem returnJudgments :
    judgments (appendReturn s ds heldResult).trail = judgments s.trail := by
  exact passiveJudgments s _ (.inl ⟨_,_,rfl⟩)

@[simp] theorem returnBelief (id : String) :
    typingBelief (appendReturn s ds heldResult) id = typingBelief s id := by
  exact passiveBelief s _ (.inl ⟨_,_,rfl⟩) id

@[simp] theorem returnRefused (id hash : String) :
    refused id hash (appendReturn s ds heldResult) = refused id hash s := by
  exact passiveRefused s _ (.inl ⟨_,_,rfl⟩) id hash

@[simp] theorem returnNarrow (r : Row) :
    narrow c (appendReturn s ds heldResult) r = narrow c s r := by
  exact passiveNarrow c s _ (.inl ⟨_,_,rfl⟩) r

@[simp] theorem returnNeeds (id hash : String) :
    needsWrite id hash (appendReturn s ds heldResult).trail.reverse = needsWrite id hash s.trail.reverse := by
  exact passiveNeeds s _ (.inl ⟨_,_,rfl⟩) id hash

@[simp] theorem returnFits (r : Row) :
    fitsInHand c (appendReturn s ds heldResult) r = fitsInHand c s r := by
  exact passiveFits c s _ (.inl ⟨_,_,rfl⟩) r

@[simp] theorem returnOffers (r : Row) :
    offer c (appendReturn s ds heldResult) r = offer c s r := by
  exact passiveOffers c s _ (.inl ⟨_,_,rfl⟩) r

@[simp] theorem returnActions :
    actions c (appendReturn s ds heldResult) = actions c s := by
  exact passiveActions c s _ (.inl ⟨_,_,rfl⟩)

@[simp] theorem returnHeld (id : String) (p : FittedPattern V) (q : String) :
    heldFit c (appendReturn s ds heldResult) id p q ↔ heldFit c s id p q := by
  exact passiveHeld c s _ (.inl ⟨_,_,rfl⟩) id p q

end ReturnReaders

/-- The worker brings the revision. A different judgment on the same
statement and revision is still the same work. Use the row's entire
history, including entries before a reset. -/
@[simp] def seenFill (s : SavedOn V) (id q revision : String) : Bool :=
  s.trail.any fun
    | .fill stmt o .. => o.holeId == id && stmt == q && o.artifactRevision == revision
    | _ => false

@[simp] def seenReport (s : SavedOn V) (id worker receipt : String) : Bool :=
  s.trail.any fun
    | .notDone row _ w _ pin .. => row == id && w == worker && pin == receipt
    | _ => false

/-- A rebuttal can change only the verdict on the same work. The same
judge must still pass the ordinary independent evidence test. -/
def finalVerdict (o : HoleObservation) (review : Option FillReview) :=
  ((review.bind (·.rebuttal)).bind Prod.snd).getD o

def validReview (o : HoleObservation) : Option FillReview → Prop
  | none => True
  | some review =>
    let final := finalVerdict o (some review)
    o.value = .recordedMismatch ∧
    final.holeId = o.holeId ∧ final.artifactRevision = o.artifactRevision ∧
    final.author = o.author ∧ final.judge = o.judge ∧
    JudgeIndependent final ∧ final.instrument = provisional.instrument ∧
    ∀ d, review.diagnosis = some d → final.value = .recordedMismatch

@[simp] theorem ordinaryVerdict (o : HoleObservation) :
    finalVerdict o none = o ∧ validReview o none := ⟨rfl,trivial⟩

/-- A note on a mismatch may be unusable even when the observation is
good. Only the note is left out. A note on a pass still fails validation. -/
def omittedFault (o : HoleObservation) (check : FillReview) : Option (Diagnosis × String) :=
  check.diagnosis.bind fun d =>
    if d.judge ≠ o.judge then some (d,"wrong judge")
    else if d.judge = o.author then some (d,"judge is the worker")
    else if d.receipt = "" then some (d,"missing receipt")
    else none

def effectiveReview (o : HoleObservation) (check : FillReview) :=
  if (omittedFault o check).isSome then {check with diagnosis := none} else check

def auditOf (s : SavedOn V) (r : Row) (o : HoleObservation) (review : Option FillReview) :=
  review.map fun check =>
    let used := effectiveReview o check
    let typing := used.diagnosis.bind fun d =>
      if d.fault = .statement then some (update (typingBelief s r.hole.id) .recordedMismatch) else none
    FillAudit.mk o used r.hole.place.reading.contentHash typing (omittedFault o check)

theorem suppliedReview (s : SavedOn V) (r : Row) (o : HoleObservation) (check : FillReview) :
    (auditOf s r o (some check)).map (fun a =>
      {a.review with diagnosis := (a.omitted.map Prod.fst).orElse (fun _ => a.review.diagnosis)}) = some check := by
  cases h : check.diagnosis with
  | none => simp [auditOf,effectiveReview,omittedFault,h]
            cases check; simp_all
  | some d =>
    simp only [auditOf,effectiveReview,omittedFault,h,Option.bind_some,Option.map_some]
    split_ifs <;> simp [h] <;> cases check <;> simp_all

theorem acceptedNote (s : SavedOn V) (r : Row) (o : HoleObservation) (check : FillReview)
    (well : ∀ d, check.diagnosis = some d → d.judge = o.judge ∧ d.judge ≠ o.author ∧ d.receipt ≠ "") :
    (auditOf s r o (some check)) = some ⟨o,check,r.hole.place.reading.contentHash,
      check.diagnosis.bind (fun d => if d.fault = .statement then
        some (update (typingBelief s r.hole.id) .recordedMismatch) else none),none⟩ := by
  have clear : omittedFault o check = none := by
    cases h : check.diagnosis with
    | none => simp [omittedFault,h]
    | some d =>
      obtain ⟨same,independent,receipt⟩ := well d h
      rw [same] at independent
      simp [omittedFault,h,same,independent,receipt]
  simp [auditOf,effectiveReview,clear]

@[simp] theorem ordinaryAudit (s : SavedOn V) (r : Row) (o : HoleObservation) :
    auditOf s r o none = none := rfl

/-- The second reading replaces the first. Without a second reading the
argument changes neither the verdict nor its use in the update. -/
theorem argumentOnly (o : HoleObservation) (words : String) :
    finalVerdict o (some {rebuttal := some (words,none)}) = o := rfl

theorem onRebuttal (o second : HoleObservation) (words : String) (d : Option Diagnosis) :
    finalVerdict o (some ⟨some (words,some second),d⟩) = second := rfl

theorem typingOnFault (s : SavedOn V) (r : Row) (o : HoleObservation) (check : FillReview)
    (d : Diagnosis) (fault : check.diagnosis = some d) (usable : omittedFault o check = none) :
    (auditOf s r o (some check)).bind FillAudit.typingAfter =
      if d.fault = .statement then some (update (typingBelief s r.hole.id) .recordedMismatch) else none := by
  simp [auditOf,effectiveReview,usable,fault]

def VerdictOn.plain : VerdictOn V → Prop
  | .withReading .. => False
  | _ => True

def failedAttempt (s : SavedOn V) (id : String) : Bool :=
  match s.trail.getLast? with
  | some (.notDone row ..) => row == id
  | some (.fill _ a ..) => a.holeId == id && a.value == .recordedMismatch
  | _ => false



/-- A supplied attempt reading is the same prior used in the comparison.
Only an accepted fill or worker report reads it. -/
def apply (s : SavedOn V) (a : Action) (v : VerdictOn V)
    (attempt : Option (String → ℚ) := none) : SavedOn V :=
  let reject := fun (reason : Rejection) (answer : Answer V) => { s with trail := s.trail ++ [.rejected a reason answer] }
  let find := fun i => s.mission.rows.find? (fun r => r.hole.id == i)
  match a, v with
  | .fitRow id, .fit xs =>
    if xs.isEmpty then reject .emptyFit (describe v) else xs.foldl (recordFit c id) s
  | .typeHole id k, .typing p q receipt d omitted words judge =>
    if h : ∃ r, EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r ∧
        r.hole.id = id ∧ heldFit c s id p q ∧ key p = k ∧
        judge.any (fun seat => !independentSeats p.fitter seat) = false then
      if omitted ⊆ s.mission.wantOf id then
        let result := LifecycleFirstFit.write h.choose_spec.1 (fun _ => q) receipt
          (typingRead d (omitted ∪ missing s id p)).1 judge
        ⟨result.1, s.trail ++ result.2.map (fun b =>
          .typing b omitted d (missing s id p) (partFacts s id p omitted) words),s.splits,s.current⟩
      else reject .invalidOmission (rendered p q receipt d omitted words)
    else if p.patternHash ∈ refused id c.textHash s then
      reject .refusedBefore (rendered p q receipt d omitted words)
    else reject .noFitInHand (rendered p q receipt d omitted words)
  | .fitRow id, .noneFits t f h =>
    if h = c.textHash ∧ t ≠ "" ∧ f ≠ "" then
      {s with trail := s.trail ++ [.noneFits id h f t]}
    else reject .invalidReading (describe v)
  | .writePattern id, .noAnswer who words =>
    {s with trail := s.trail ++ [.noAnswer .write id c.textHash who words]}
  | .askSplit id, .noAnswer who words =>
    {s with trail := s.trail ++ [.noAnswer .split id c.textHash who words]}
  | .writePattern id, .supply moves =>
    {s with trail := s.trail ++ supplyTrail c s id moves}
  | .attemptFill i, .fill q o ids review =>
    if o.holeId = i ∧ (repeatedRevision s i o ∨ seenFill s i q o.artifactRevision) then reject .reusedRevision (.fill q o ids review)
    else match find i with
    | none => reject .wrongRow (.fill q o ids review)
    | some r =>
      if canFill s r i ∧ r.hole.typing = .typed q ∧
          o.holeId = i ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument ∧ ids = assumed s r ∧ validReview o review then
        let final := finalVerdict o review
        let b := attempt.elim (prior s (.attemptFill i)) (fun read => read i)
        let next := update b final.value
        let hole := if final.value = .passingWitness then { r.hole with typing := .filled q } else r.hole
        let written := writeFill s { r with hole, belief := some next } (.fill q final b next ids (auditOf s r o review))
        if final.value = .passingWitness then restoreCompleted written else written
      else reject (if o.holeId = i then .invalidFill else .wrongRow) (.fill q o ids review)
  | .attemptFill i, .notDone id q worker reason receipt ids =>
    if id = i ∧ seenReport s i worker receipt then reject .reusedReceipt (describe v)
    else match find i with
    | none => reject .wrongRow (describe v)
    | some r =>
      if canFill s r i ∧ r.hole.typing = .typed q ∧ id = i ∧ ¬ settled s r ∧ ids = assumed s r then
        let b := attempt.elim (prior s (.attemptFill i)) (fun read => read i)
        let next := update b .recordedMismatch
        writeFill s { r with belief := some next } (.notDone id q worker reason receipt b next ids r.hole.place.reading.contentHash)
      else reject (if id = i then .invalidFill else .wrongRow) (describe v)
  | .askSplit id, .proposals ds => {s with trail := s.trail ++ [LifecycleSplit.askReply c s id ds]}
  | .askSplit id, .noneFits t f h =>
    if (∃ r, r.hole.id = id ∧ LifecycleSplit.askNow c s r) ∧ h = c.textHash ∧ t ≠ "" ∧ f ≠ "" then
      {s with trail := s.trail ++ [.noneFits id h f t]}
    else reject .invalidReading (describe v)
  | .splitBy id name, .review p => LifecycleSplit.reviewReply c s id name p
  | .attemptFill id, .withReading reply index o =>
    match reply with
    | .fill .. | .notDone .. =>
      let t := apply s a reply attempt
      if failedAttempt t id then LifecycleSplit.Refuted.recorded t id index o else t
    | _ => reject .wrongAction (describe v)
  | .done, _ | .stop, .nothing => s
  | _, _ => reject .wrongAction (describe v)
termination_by structural v

/-- Supplying the ordinary attempt prior preserves the whole save,
including a rejection, a report, or a separately checked part. -/
theorem applyAtToday (s : SavedOn V) (a : Action) (v : VerdictOn V) :
    apply c s a v (some (fun i => prior s (.attemptFill i))) = apply c s a v := by
  cases v with
  | fill q o ids review => cases a <;> rfl
  | notDone id q worker reason receipt ids => cases a <;> rfl
  | withReading reply index o =>
    cases a <;> try rfl
    cases reply <;> rfl
  | _ => cases a <;> rfl

/-- The selected rational prior is stored with an accepted fill, including
one followed by parent restoration. -/
theorem fillAtPrior (s : SavedOn V) (r : Row) (q : HoleStatement) (o : HoleObservation)
    (ids : List String) (review : Option FillReview) (read : String → ℚ)
    (found : (s.mission.rows.find? fun t => t.hole.id == r.hole.id) = some r)
    (good : canFill s r r.hole.id ∧ r.hole.typing = .typed q ∧
      o.holeId = r.hole.id ∧ JudgeIndependent o ∧ o.instrument = provisional.instrument ∧
      ids = assumed s r ∧ validReview o review)
    (fresh : ¬ repeatedRevision s r.hole.id o) (unused : seenFill s r.hole.id q o.artifactRevision = false) :
    let final := finalVerdict o review
    let b := read r.hole.id
    let next := update b final.value
    let hole := if final.value = .passingWitness then { r.hole with typing := .filled q } else r.hole
    let written := writeFill s {r with hole, belief := some next}
      (.fill q final b next ids (auditOf s r o review))
    apply c s (.attemptFill r.hole.id) (.fill q o ids review) (some read) =
      if final.value = .passingWitness then restoreCompleted written else written := by
  simp only [apply,found,unused,Bool.false_eq_true,or_false,fresh,and_false,if_false,good,
    if_true,Option.elim_some,and_self]

/-- The pre-existing test for a usable note is sufficient for the old
write. No extra entry is made and no omitted fault is recorded. -/
theorem validNoteWrite (s : SavedOn V) (r : Row) (q : String) (o : HoleObservation)
    (ids : List String) (check : FillReview)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (good : canFill s r r.hole.id ∧ r.hole.typing = .typed q ∧ o.holeId = r.hole.id ∧
      JudgeIndependent o ∧ o.instrument = provisional.instrument ∧ ids = assumed s r)
    (fresh : ¬ repeatedRevision s r.hole.id o) (unused : seenFill s r.hole.id q o.artifactRevision = false)
    (valid : validReview o (some check))
    (well : ∀ d, check.diagnosis = some d → d.judge = o.judge ∧ d.judge ≠ o.author ∧ d.receipt ≠ "") :
    let final := finalVerdict o (some check)
    let b := prior s (.attemptFill r.hole.id)
    let next := update b final.value
    let hole := if final.value = .passingWitness then {r.hole with typing := .filled q} else r.hole
    let a : FillAudit := ⟨o,check,r.hole.place.reading.contentHash,
      check.diagnosis.bind (fun d => if d.fault = .statement then
        some (update (typingBelief s r.hole.id) .recordedMismatch) else none),none⟩
    let saved := writeFill s {r with hole,belief := some next} (.fill q final b next ids (some a))
    apply c s (.attemptFill r.hole.id) (.fill q o ids (some check)) =
      if final.value = .passingWitness then restoreCompleted saved else saved := by
  dsimp only
  have yes : canFill s r r.hole.id ∧ r.hole.typing = .typed q ∧ o.holeId = r.hole.id ∧
      JudgeIndependent o ∧ o.instrument = provisional.instrument ∧ ids = assumed s r ∧
      validReview o (some check) := by
    exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2.1,good.2.2.2.2.2,valid⟩
  simp only [apply,found,unused,Bool.false_eq_true,or_false,fresh,and_false,if_false,yes,if_true,
    acceptedNote s r o check well]
  all_goals rfl

/-- The trial reads the holes and attempt beliefs from the written rows.
Read the new trail against the statement and text that were judged.
After a pass the live typing lookup can hide a previous diagnosis because
the row is now filled. Parent restoration is a subsequent operation.
Phase, publication, grounded commit, enactment and costs are outside
this projection. -/
def fillProjection (base : LifecycleState) (s t : SavedOn V) : LifecycleState :=
  {base with holes := t.mission.rows.map (·.hole)
             claimBelief := fun i => prior t (.attemptFill i)
             typingBelief := typingBelief {s with trail := t.trail}}

theorem fillPrior (s : SavedOn V) (r u : Row) (e : EntryOn V)
    (id : u.hole.id = r.hole.id)
    (found : s.mission.rows.find? (fun v => v.hole.id == r.hole.id) = some r)
    (i : String) (plain : chanceReading s = none) :
    prior (writeFill s u e) (.attemptFill i) =
      if i = r.hole.id then u.belief.getD provisional.adequacy else prior s (.attemptFill i) := by
  let f := fun t : Row => if t.hole.id = u.hole.id then u else t
  have same (t : Row) : (f t).hole.id = t.hole.id := by
    unfold f
    split
    · exact Eq.symm ‹t.hole.id = u.hole.id›
    · rfl
  have keeps : chanceReading (writeFill s u e) = none := plain
  rw [priorWithoutReading _ _ keeps,priorWithoutReading _ _ plain]
  unfold storedPrior
  change ((s.mission.rows.map f).find? (fun v => v.hole.id == i) |>.bind Row.belief).getD _ = _
  rw [List.find?_map,show (fun v : Row => v.hole.id == i) ∘ f = (fun v => v.hole.id == i)
    from funext fun v => by simp [same]]
  by_cases eq : i = r.hole.id
  · rw [eq,found]
    simp [f,id]
  · rw [if_neg eq]
    cases h : s.mission.rows.find? (fun t => t.hole.id == i) with
    | none => rfl
    | some t =>
      have key := List.find?_some h
      simp [f,id,show t.hole.id ≠ r.hole.id from fun e => eq ((beq_iff_eq.mp key).symm.trans e)]

theorem fillTypingRead (s : SavedOn V) (r : Row) (q : String) (o : HoleObservation)
    (review : Option FillReview) (ids : List String) (b next : ℚ)
    (listed : r ∈ s.mission.rows) (typed : r.hole.typing = .typed q)
    (id : (finalVerdict o review).holeId = r.hole.id) (valid : validReview o review) :
    let final := finalVerdict o review
    let e := EntryOn.fill (V := V) q final b next ids (auditOf s r o review)
    FillTyping (typingBelief s) (typingBelief {s with trail := s.trail ++ [e]})
      final (review.bind fun v => (effectiveReview o v).diagnosis) := by
  dsimp only
  cases review with
  | none => simp [FillTyping,typingBelief,ordinaryAudit]
  | some check =>
    have judge := valid.2.2.2.2.1
    refine ⟨?_,?_⟩
    · intro d hd
      change (effectiveReview o check).diagnosis = some d at hd
      unfold effectiveReview at hd
      split at hd
      · contradiction
      · rename_i clear
        have no : omittedFault o check = none := by simpa using clear
        simp only [omittedFault,hd,Option.bind_some] at no
        split_ifs at no with wrong author missing
        exact ⟨valid.2.2.2.2.2.2.2 d hd,(not_not.mp wrong).trans judge.symm,
          by rw [valid.2.2.2.1]; exact author,missing⟩
    · intro i
      have matchRow : ∃ t ∈ s.mission.rows,
          (t.hole.id = r.hole.id ∧ r.hole.place.reading.contentHash = t.hole.place.reading.contentHash) ∧
          t.hole.typing = .typed q := ⟨r,listed,⟨rfl,rfl⟩,typed⟩
      cases h : (effectiveReview o check).diagnosis with
      | none => simp [typingBelief,auditOf,h]
      | some d =>
        by_cases eq : i = r.hole.id
        · subst i
          have instrument := valid.2.2.2.2.2.2.1
          cases fault : d.fault
          · simp [typingBelief,auditOf,h,fault]
          · simp [typingBelief,auditOf,h,id,matchRow,instrument,marginal,fault]
        · simp [typingBelief,auditOf,h,id,eq,Ne.symm eq]

/-- The local write satisfies the outcome clauses for the final verdict.
The full action keeps that trail, and on a pass also restores completed
parents. The two projections coincide on the holes if none is restored. -/
theorem fillOutcome (base : LifecycleState) (s : SavedOn V) (r : Row) (q : String)
    (o : HoleObservation) (review : Option FillReview) (ids : List String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q)
    (id : o.holeId = r.hole.id) (independent : JudgeIndependent o)
    (instrument : o.instrument = provisional.instrument) (needs : ids = assumed s r)
    (fresh : ¬ repeatedRevision s r.hole.id o)
    (unused : seenFill s r.hole.id q o.artifactRevision = false)
    (valid : validReview o review) (plain : chanceReading s = none)
    (bounds : 0 ≤ r.belief.getD provisional.adequacy ∧ r.belief.getD provisional.adequacy ≤ 1) :
    let final := finalVerdict o review
    let b := r.belief.getD provisional.adequacy
    let next := update b final.value
    let hole := if final.value = .passingWitness then {r.hole with typing := .filled q} else r.hole
    let u := {r with hole, belief := some next}
    let written := writeFill s u (.fill q final b next ids (auditOf s r o review))
    let actual := apply c s (.attemptFill r.hole.id) (.fill q o ids review)
    let before := fillProjection base s s
    let after := fillProjection base s written
    actual = (if final.value = .passingWitness then restoreCompleted written else written) ∧
    actual.trail = written.trail ∧
    ClaimBeliefTransition before after final ∧
    FillTyping before.typingBelief after.typingBelief final (review.bind fun v => (effectiveReview o v).diagnosis) ∧
    (final.value = .passingWitness → FilledRows before.holes after.holes r.hole.id) ∧
    (final.value = .recordedMismatch → after.holes = before.holes ∧
      typingBelief actual = after.typingBelief) := by
  intro final b next hole u written actual before after
  have listed := List.mem_of_find?_eq_some found
  have key : final.holeId = r.hole.id := by
    cases review with
    | none => exact id
    | some check => exact valid.2.1.trans id
  have used : final.instrument = provisional.instrument := by
    cases review with
    | none => exact instrument
    | some check => exact valid.2.2.2.2.2.2.1
  have uid : u.hole.id = r.hole.id := by
    dsimp only [u,hole]
    split <;> rfl
  have acted : actual = (if final.value = .passingWitness then restoreCompleted written else written) := by
    simp only [actual,apply,found,id,unused,Bool.false_eq_true,or_false,fresh,
      true_and,and_true,if_false,openRow,typed,independent,instrument,needs,valid,if_true,Option.elim_none,prior,plain,storedPrior]
    rw [← needs]; rfl
  have post (i : String) : after.claimBelief i =
      if i = r.hole.id then next else before.claimBelief i :=
    fillPrior s r u _ uid found i plain
  have priorAt : before.claimBelief r.hole.id = b := by
    change prior s (.attemptFill r.hole.id) = b
    rw [priorWithoutReading _ _ plain]
    simp [found,b]
  refine ⟨acted,by rw [acted]; split <;> simp,?_,fillTypingRead s r q o review ids b next listed typed key valid,?_,?_⟩
  · rw [ClaimBeliefTransition,key,used,priorAt,post,if_pos rfl]
    refine ⟨?_,marginal _ _,fun i ne => by rw [post,if_neg ne]⟩
    have lo : 0 ≤ (b : ℝ) := by exact_mod_cast bounds.1
    have hi : (b : ℝ) ≤ 1 := by exact_mod_cast bounds.2
    cases final.value <;> norm_num [instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument] <;> linarith
  · intro pass
    refine ⟨r.hole,List.mem_map_of_mem listed,rfl,q,typed,?_⟩
    simp only [after,before,fillProjection,written,writeFill,List.map_map,Function.comp_def,uid]
    apply List.map_congr_left
    intro t ht
    by_cases same : t.hole.id = r.hole.id
    · have eq := List.inj_on_of_nodup_map unique ht listed same
      subst t
      simp [u,hole,pass]
    · simp [same]
  · intro fail
    have same : actual = written := by rw [acted,if_neg (by simp [fail])]
    have rows : written.mission.rows = s.mission.rows.map (fun t =>
        if t.hole.id = r.hole.id then {r with belief := some next} else t) := by
      simp [written,writeFill,u,hole,fail]
    have unchanged : written.mission.rows = s.mission.rows.map (fun t =>
        if t.hole.id = r.hole.id then {t with belief := some next} else t) := by
      rw [rows]
      apply List.map_congr_left
      intro t ht
      by_cases eq : t.hole.id = r.hole.id
      · rw [List.inj_on_of_nodup_map unique ht listed eq]
      · simp [eq]
    constructor
    · simp only [after,before,fillProjection,unchanged,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro t _
      split <;> rfl
    · rw [same]
      apply typingByHoles
      · simp only [unchanged,List.map_map,Function.comp_def]
        rw [show (fun t : Row => (if t.hole.id = r.hole.id then {t with belief := some next} else t).hole) =
          (fun t => t.hole) from funext fun _ => by split <;> rfl]
      · rfl

def reviewMove : Action → VerdictOn V → Prop
  | .splitBy .., .review _ => True
  | .attemptFill _, .withReading .. => True
  | _, _ => False

theorem noWriting (s : SavedOn V) (id who words : String) :
    let t := apply c s (.writePattern id) (.noAnswer who words)
    t.mission = s.mission ∧ t.trail = s.trail ++ [.noAnswer .write id c.textHash who words] ∧
    closed t id c.textHash .write ∧ needsWrite id c.textHash t.trail.reverse = false ∧
    ∀ r, r.hole.id = id → Action.writePattern id ∉ offer c t r := by
  dsimp only
  have stop : closed (apply c s (.writePattern id) (.noAnswer who words)) id c.textHash .write :=
    ⟨who,words,by simp [apply]⟩
  refine ⟨rfl,rfl,stop,by simp [apply,needsWrite],?_⟩
  intro r h
  exact fun mem => (offersWriting c _ _ _ |>.mp mem).2.2.2 (by rw [h]; exact stop)

theorem noDivision (s : SavedOn V) (id who words : String) :
    let t := apply c s (.askSplit id) (.noAnswer who words)
    t.mission = s.mission ∧ t.trail = s.trail ++ [.noAnswer .split id c.textHash who words] ∧
    closed t id c.textHash .split ∧ needsWrite id c.textHash t.trail.reverse = needsWrite id c.textHash s.trail.reverse ∧
    ∀ r, r.hole.id = id → ¬ LifecycleSplit.askNow c t r := by
  dsimp only
  have stop : closed (apply c s (.askSplit id) (.noAnswer who words)) id c.textHash .split :=
    ⟨who,words,by simp [apply]⟩
  refine ⟨rfl,rfl,stop,by simp [apply,needsWrite],?_⟩
  intro r h a
  exact a.2.2.2 (by rw [h]; exact stop)

theorem applySplits (s : SavedOn V) (a : Action) (v : VerdictOn V) (ordinary : ¬ reviewMove a v := by simp [reviewMove]) :
    (apply c s a v).splits = s.splits := by
  have batch (id : String) (xs : List (FittedPattern V × String × FitReply)) (t : SavedOn V) :
      (xs.foldl (recordFit c id) t).splits = t.splits := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; rfl
  cases a <;> cases v <;> dsimp only [apply] <;> try rfl
  all_goals try exact (ordinary trivial).elim
  · split
    · rfl
    · exact batch _ _ _
  · split <;> rfl
  · split
    · split <;> rfl
    · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · rw [LifecycleSplit.restoreSplits]; rfl
          · rfl
        · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

  · split <;> rfl

def ledgerHistory (s : SavedOn V) := s.splits.map fun e => {e with ended := false}

theorem applyHistory (s : SavedOn V) (a : Action) (v : VerdictOn V) :
    ledgerHistory s <+: ledgerHistory (apply c s a v) := by
  by_cases h : reviewMove a v
  · cases a <;> cases v <;> try contradiction
    · rename_i id reply i o
      have step (x : VerdictOn V) (raw : ¬ reviewMove (.attemptFill id) x) :
          ledgerHistory s <+: ledgerHistory (if failedAttempt (apply c s (.attemptFill id) x) id
            then LifecycleSplit.Refuted.recorded (apply c s (.attemptFill id) x) id i o
            else apply c s (.attemptFill id) x) := by
        split
        · unfold ledgerHistory
          rw [LifecycleSplit.Refuted.recordedHistory,applySplits _ _ _ _ raw]
        · unfold ledgerHistory
          rw [applySplits _ _ _ _ raw]
      cases reply <;> first | exact List.prefix_rfl | exact step _ (by simp [reviewMove])
    · simp only [apply,LifecycleSplit.reviewReply]
      split
      · exact List.prefix_rfl
      split
      · exact List.prefix_rfl
      split
      · exact List.prefix_rfl
      split <;> simp only [LifecycleSplit.split,ledgerHistory] <;> split <;>
        simp only [LifecycleSplit.restoreSplits,List.map_append] <;> exact List.prefix_append _ _
  · unfold ledgerHistory
    rw [applySplits _ _ _ _ h]


/-- All recorded answers are appended. A citation can keep its original
index even when the same receipt is used more than once. -/
theorem applyPrefix (s : SavedOn V) (a : Action) (v : VerdictOn V) :
    s.trail <+: (apply c s a v).trail := by
  have batch (id : String) (xs : List (FittedPattern V × String × FitReply)) (t : SavedOn V) :
      t.trail <+: (xs.foldl (recordFit c id) t).trail := by
    induction xs generalizing t with
    | nil => exact List.prefix_rfl
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply List.IsPrefix.trans _ (ih (recordFit c id t x))
      exact List.prefix_append _ _
  cases a <;> induction v <;> dsimp only [apply] <;> first | exact List.prefix_append _ _ | exact List.prefix_rfl | skip
  case attemptFill.withReading reply i o ih =>
    cases reply <;> dsimp only <;> try exact List.prefix_append _ _
    all_goals split
    all_goals first | exact ih.trans (LifecycleSplit.Refuted.recordedPrefix _ _ _ _) | exact ih
  · split
    · exact List.prefix_append _ _
    · exact batch _ _ _
  · split <;> exact List.prefix_append _ _
  · split <;> split <;> exact List.prefix_append _ _
  · split
    · exact List.prefix_append _ _
    split
    · exact List.prefix_append _ _
    split
    · split
      · rw [LifecycleSplit.restoreTrail]; exact List.prefix_append _ _
      · exact List.prefix_append _ _
    · exact List.prefix_append _ _
  · split
    · exact List.prefix_append _ _
    · split
      · exact List.prefix_append _ _
      · split <;> exact List.prefix_append _ _

  · split <;> exact List.prefix_append _ _
  · unfold LifecycleSplit.reviewReply
    split
    · exact List.prefix_append _ _
    split
    · exact List.prefix_append _ _
    split
    · exact List.prefix_append _ _
    split <;> simp only [LifecycleSplit.split] <;> split <;>
      simp only [LifecycleSplit.restoreTrail] <;> first | exact List.prefix_rfl | exact List.prefix_append _ _

theorem indexKept (s t : SavedOn V) (h : s.trail <+: t.trail)
    (i : Nat) (e : EntryOn V) (old : s.trail[i]? = some e) : t.trail[i]? = some e := by
  obtain ⟨suffix,eq⟩ := h
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  exact old

theorem returnPrefix (s : SavedOn V) (ds : ReturnReasons) (heldResult : Bool) :
    s.trail <+: (appendReturn s ds heldResult).trail := List.prefix_append _ _

theorem stillClosed (s : SavedOn V) (id hash : String) (k : Request) (a : Action) (v : VerdictOn V)
    (h : closed s id hash k) : closed (apply c s a v) id hash k := by
  obtain ⟨who,words,mem⟩ := h
  exact ⟨who,words,(applyPrefix c s a v).subset mem⟩

theorem resumeTrail (x : StartInput) (v : V) (s : SavedOn V) (l : Option (JudgedList V)) :
    s.trail <+: (resumeOn x v (some s) l).trail := by
  cases l with
  | none => exact List.prefix_rfl
  | some l =>
    simp only [resumeOn]
    split
    · exact List.prefix_append _ _
    · exact List.prefix_rfl

theorem refuseRevision (s : SavedOn V) (i q : String) (o : HoleObservation) (ids : List String)
    (id : o.holeId = i) (same : repeatedRevision s i o) :
    apply c s (.attemptFill i) (.fill q o ids) =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedRevision (.fill q o ids)]} := by
  simp [apply,id,same]

theorem repeatFill (s : SavedOn V) (i q : String) (o : HoleObservation) (ids : List String)
    (id : o.holeId = i) (old : seenFill s i q o.artifactRevision = true) :
    apply c s (.attemptFill i) (.fill q o ids) =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedRevision (.fill q o ids)]} := by
  simp only [apply,id,old,or_true,and_self,if_true]

/-- A new verdict, even with an argument attached, cannot evade the
trail check. The entire submission is retained in the rejection. -/
theorem repeatWithReview (s : SavedOn V) (i q : String) (o : HoleObservation) (ids : List String)
    (review : Option FillReview) (id : o.holeId = i) (old : seenFill s i q o.artifactRevision = true) :
    apply c s (.attemptFill i) (.fill q o ids review) =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedRevision (.fill q o ids review)]} := by
  simp only [apply,id,old,or_true,and_self,if_true]

theorem repeatReport (s : SavedOn V) (i q worker reason receipt : String) (ids : List String)
    (old : seenReport s i worker receipt = true) :
    apply c s (.attemptFill i) (.notDone i q worker reason receipt ids) =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedReceipt (.notDone i q worker reason receipt ids)]} := by
  simp only [apply,old,and_self,if_true,describe]

theorem seenOnResume (x : StartInput) (v : V) (s : SavedOn V) (l : Option (JudgedList V))
    (i q revision worker receipt : String) :
    seenFill (resumeOn x v (some s) l) i q revision = seenFill s i q revision ∧
    seenReport (resumeOn x v (some s) l) i worker receipt = seenReport s i worker receipt := by
  cases l with
  | none => exact ⟨rfl,rfl⟩
  | some l => simp only [resumeOn]; split <;> simp [seenReport,seenFill,refresh]

theorem unanswered (s : SavedOn V) (i : String) :
    apply c s (.attemptFill i) .nothing =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) .wrongAction .nothing]} := rfl

theorem historyWithoutReports (s : SavedOn V) (r : Row)
    (plain : ∀ q o p b ids audit, EntryOn.fill q o p b ids (some audit) ∉ s.trail)
    (none : ∀ id q w reason receipt b next ids pin, EntryOn.notDone id q w reason receipt b next ids pin ∉ s.trail) :
    workerHistory s r = match r.hole.typing with
    | .typed q =>
      let recent := s.trail.reverse.takeWhile fun
        | .typing b .. => !(b.before.id == r.hole.id && b.observation.verdict == .adequate)
        | _ => true
      recent.reverse.filter fun
        | .fill statement o .. => o.holeId == r.hole.id && statement == q && o.value == .recordedMismatch
        | e => answerFor s r.hole.id e
    | _ => s.trail.filter (answerFor s r.hole.id) := by
  unfold workerHistory
  split <;> try rfl
  dsimp only
  apply List.filter_congr
  intro e mem
  have old := List.mem_reverse.mp ((List.takeWhile_prefix _).subset (List.mem_reverse.mp mem))
  cases e <;> try rfl
  · rename_i q o b d ids audit
    cases audit with
    | none => simp
    | some a => exact (plain _ _ _ _ _ _ old).elim
  · exact (none _ _ _ _ _ _ _ _ _ old).elim

theorem wroteNotDone (s : SavedOn V) (r : Row) (q : HoleStatement) (worker reason receipt : String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬ settled s r)
    (freshReport : seenReport s r.hole.id worker receipt = false) :
    let b := prior s (.attemptFill r.hole.id)
    let next := update b .recordedMismatch
    apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r)) =
      writeFill s {r with belief := some next} (.notDone r.hole.id q worker reason receipt b next (assumed s r) r.hole.place.reading.contentHash) := by
  simp only [apply,found,openRow,typed,outstanding,freshReport, Bool.false_eq_true, and_false, if_false, true_and, not_false_eq_true, if_true, Option.elim_none]

/-- A worker report uses the same prior as the accepted fill on this row. -/
theorem reportAtPrior (s : SavedOn V) (r : Row) (q : HoleStatement) (worker reason receipt : String)
    (read : String → ℚ)
    (found : (s.mission.rows.find? fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬ settled s r)
    (freshReport : seenReport s r.hole.id worker receipt = false) :
    let b := read r.hole.id
    let next := update b .recordedMismatch
    apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))
      (some read) = writeFill s {r with belief := some next}
      (.notDone r.hole.id q worker reason receipt b next (assumed s r) r.hole.place.reading.contentHash) := by
  simp only [apply,found,openRow,typed,outstanding,freshReport,Bool.false_eq_true,and_false,
    if_false,true_and,not_false_eq_true,if_true,Option.elim_some]

theorem rejectedNotDone (s : SavedOn V) (i id : String) (q : HoleStatement) (worker reason receipt : String)
    (ids : List String) (fresh : seenReport s i worker receipt = false)
    (bad : ¬ ∃ r, s.mission.rows.find? (fun t => t.hole.id == i) = some r ∧
      canFill s r i ∧ r.hole.typing = .typed q ∧ id = i ∧ ¬ settled s r ∧ ids = assumed s r) :
    let why := if (s.mission.rows.find? (fun t => t.hole.id == i)).isSome ∧ id = i then
      Rejection.invalidFill else .wrongRow
    apply c s (.attemptFill i) (.notDone id q worker reason receipt ids) =
      {s with trail := s.trail ++ [.rejected (.attemptFill i) why (.notDone id q worker reason receipt ids)]} := by
  simp only [apply,fresh,Bool.false_eq_true,and_false,if_false]
  cases h : s.mission.rows.find? (fun t => t.hole.id == i) with
  | none => simp [describe]
  | some r =>
    have no : ¬ (canFill s r i ∧ r.hole.typing = .typed q ∧ id = i ∧ ¬ settled s r ∧ ids = assumed s r) :=
      fun good => bad ⟨r,h,good⟩
    simp [describe,no]

theorem sameFailure (s : SavedOn V) (r : Row) (q : HoleStatement) (worker reason receipt : String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬ settled s r)
    (freshReport : seenReport s r.hole.id worker receipt = false)
    (o : HoleObservation) (id : o.holeId = r.hole.id) (judge : JudgeIndependent o)
    (freshFill : seenFill s r.hole.id q o.artifactRevision = false)
    (freshRevision : ¬ repeatedRevision s r.hole.id o) (instrument : o.instrument = provisional.instrument) (failed : o.value = .recordedMismatch) :
    (apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))).mission =
    (apply c s (.attemptFill r.hole.id) (.fill q o (assumed s r))).mission := by
  rw [wroteNotDone c _ _ _ _ _ _ found openRow typed outstanding freshReport]
  simp only [apply,freshFill,Bool.false_eq_true,or_false,ordinaryVerdict,ordinaryAudit,and_true]
  simp [found,openRow,typed,id,judge,instrument,failed,freshRevision]
  rfl

/-- Replacing a belief leaves the least closure alone. In particular a
claim that depends on a filled row still has exactly the same witnesses. -/
theorem creditMap (s t : SavedOn V) (f : Row → Row)
    (rows : t.mission.rows = s.mission.rows.map f)
    (want : t.mission.wantOf = s.mission.wantOf) (stated : t.mission.stated = s.mission.stated)
    (same : ∀ r, (f r).hole.id = r.hole.id ∧ (f r).hole.typing = r.hole.typing ∧ (f r).scope = r.scope ∧ (f r).needs = r.needs)
    (r : Row) : credited t.mission (f r) ↔ credited s.mission r := by
  have filled (u : Row) : LifecycleHoleContext.Filled (f u) ↔ LifecycleHoleContext.Filled u := by
    simp only [LifecycleHoleContext.Filled,(same u).2.1,(same u).2.2.1]
  constructor
  · intro h p step
    apply h (fun u => ∀ v, f v = u → p v) _ r rfl
    intro u done ready v eq
    subst u
    apply step v ((filled v).mp done)
    intro i hi
    obtain ⟨a,ha,id,why⟩ := ready i (by rw [(same v).2.2.2]; exact hi)
    rw [rows] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [(same b).1] at id
    refine ⟨b,hb,id,?_⟩
    rw [want,stated] at why
    rcases why with yes|⟨ne,all⟩
    · exact .inl (yes _ rfl)
    · refine .inr ⟨ne,fun x hx => ?_⟩
      rcases all x hx with old|⟨w,hw,cc,held⟩
      · exact .inl old
      · rw [rows] at hw
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
        exact .inr ⟨z,hz,cc _ rfl,by rw [← (same z).1]; exact held⟩
  · intro h p step
    apply h (fun u => p (f u))
    intro u done ready
    apply step _ ((filled u).mpr done)
    intro i hi
    rw [(same u).2.2.2] at hi
    obtain ⟨a,ha,id,why⟩ := ready i hi
    rw [rows,want,stated]
    refine ⟨f a,List.mem_map_of_mem ha,by rw [(same a).1]; exact id,?_⟩
    rcases why with yes|⟨ne,all⟩
    · exact .inl yes
    · refine .inr ⟨ne,fun x hx => ?_⟩
      rcases all x hx with old|⟨w,hw,cc,held⟩
      · exact .inl old
      · exact .inr ⟨f w,List.mem_map_of_mem hw,cc,by rw [(same w).1]; exact held⟩

theorem beliefCredit (s t : SavedOn V) (f : Row → Row)
    (rows : t.mission.rows = s.mission.rows.map f)
    (want : t.mission.wantOf = s.mission.wantOf) (stated : t.mission.stated = s.mission.stated)
    (same : ∀ r, (f r).hole = r.hole ∧ (f r).scope = r.scope ∧ (f r).needs = r.needs)
    (r : Row) : credited t.mission (f r) ↔ credited s.mission r :=
  creditMap s t f rows want stated (fun r => ⟨congrArg (·.id) (same r).1,
    congrArg (·.typing) (same r).1,(same r).2⟩) r

section Answer
def putsBack (ds : ReturnReasons) (id : String) : Bool :=
  !(ds.any fun e => e.1 == id && e.2.contains .operator) &&
    ds.any fun e => e.1 == id && e.2.contains .notBetter

/-- Provisional reset until the reliability of an operator's answer is learned.
Only answers that restored this row's belief end its spell of failures.
The cited position is in the whole trail. Keep the old entries and positions. -/
def closesFailures (id : String) : EntryOn V → Bool
  | .operatorAnswer _ _ _ true restored => restored.contains id
  | .partRefuted n => n.parent == some id || n.reopened.contains id
  | .fill _ o .. => o.holeId == id && o.value == .passingWitness
  | _ => false

def failurePrior (id : String) : EntryOn V → Option ℚ
  | .fill _ o b .. => if o.holeId == id && o.value == .recordedMismatch then some b else none
  | .notDone row _ _ _ _ b .. => if row == id then some b else none
  | _ => none

/-- Read the oldest failure since the last pass or restoration of this row. -/
def beforeFailures (id : String) (trail : List (EntryOn V)) : Option ℚ :=
  (trail.reverse.takeWhile fun e => !(closesFailures id e)).reverse.findSome? (failurePrior id)

def resetRow (s : SavedOn V) (ds : ReturnReasons) (r : Row) : Row :=
  if LifecycleHoleContext.Filled r then r
  else if ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) then
    {r with hole := {r.hole with resolver := .agent "agent"}}
  else if putsBack ds r.hole.id = true ∧ r.hole.resolver ≠ .operator ∧ ¬ beats s r.hole.id then
    {r with belief := (beforeFailures r.hole.id s.trail).orElse fun _ => r.belief}
  else r

def restore (s : SavedOn V) (ds : ReturnReasons) : SavedOn V :=
  {s with mission := {s.mission with rows := s.mission.rows.map (resetRow s ds)}}

/-- Use the same open-row and notBetter tests as the return. A length
or a last entry has no operator handoff. Only a return can name one. -/
def retryReasons (s : SavedOn V) : ReturnReasons :=
  (s.mission.rows.filter fun r => decide (r.scope = .inScope ∧ ¬ settled s r ∧
    canFill s r r.hole.id ∧ ¬ beats s r.hole.id ∧
    (beforeFailures r.hole.id s.trail).isSome)).map fun r => (r.hole.id,[.notBetter])

/-- An older ending is stale. A negative answer may be followed by a
different answer on the same ending. A positive answer closes it. -/
def mayAnswer (words receipt : String) (canNow : Bool) : EntryOn V → Bool
  | .operatorAnswer _ w r false _ => canNow || !(w == words && r == receipt)
  | .skim _ => true
  | .naming _ => false
  | _ => false

/-- A bare entry remains the last answerable entry through a suffix
of negative answers and skims. A skim is never an answer target.
A positive answer or new work ends that suffix. -/
def answerTarget (s : SavedOn V) (i : ℕ) : Option ReturnReasons :=
  match s.trail[i]? with
  | some (.returned ds _) => some ds
  | some (.lengthReached ..) => some (retryReasons s)
  | some (.operatorAnswer ..) | some (.skim _) | some (.naming _) | none => none
  | some _ => if (s.trail.drop (i+1)).all (mayAnswer "" "" true) then some (retryReasons s) else none

/-- Only rows that actually received a failed prior close their spell.
The operator never supplies these ids. -/
def restoredIds (s : SavedOn V) (ds : ReturnReasons) : List String :=
  (s.mission.rows.filter fun r => decide (¬ LifecycleHoleContext.Filled r ∧
    putsBack ds r.hole.id = true ∧ r.hole.resolver ≠ .operator ∧ ¬ beats s r.hole.id ∧
    (beforeFailures r.hole.id s.trail).isSome)).map (·.hole.id)

def answer (s : SavedOn V) (i : ℕ) (words receipt : String) (canNow : Bool) : SavedOn V :=
  if (s.trail.drop (i+1)).all (mayAnswer words receipt canNow) then
    match answerTarget s i with
    | none => s
    | some ds => appendPassive (if canNow then restore s ds else s)
        (.operatorAnswer i words receipt canNow (if canNow then restoredIds s ds else []))
  else s

theorem seenAfterAnswer (s : SavedOn V) (j : ℕ) (words ticket : String) (yes : Bool)
    (i q revision worker receipt : String) :
    seenFill (answer s j words ticket yes) i q revision = seenFill s i q revision ∧
    seenReport (answer s j words ticket yes) i worker receipt = seenReport s i worker receipt := by
  unfold answer
  split
  · split <;> cases yes <;> simp [appendPassive,restore]
  · exact ⟨rfl,rfl⟩

theorem answerTwice (s : SavedOn V) (i : ℕ) (words receipt : String) (canNow : Bool) :
    answer (answer s i words receipt canNow) i words receipt canNow = answer s i words receipt canNow := by
  conv => lhs; arg 1; unfold answer
  split
  · rename_i ok
    cases t : answerTarget s i with
    | none => rw [answer,if_pos ok,t]
    | some ds =>
      have lt : i < s.trail.length := by
        by_contra h
        simp [answerTarget,List.getElem?_eq_none (Nat.le_of_not_gt h)] at t
      have le : i+1 ≤ s.trail.length := lt
      cases canNow <;> simp [answer,appendPassive,restore,List.drop_append_of_le_length le,mayAnswer,ok,t]
  · rename_i bad
    rw [answer,if_neg bad]

theorem afterNo (s : SavedOn V) (i : ℕ) (words receipt w r : String)
    (target : answerTarget s i = some (retryReasons s)) (endAt : i+1 = s.trail.length) :
    let t := answer s i words receipt false
    answerTarget t i = some (retryReasons t) ∧
    answer t i w r true = appendPassive (restore t (retryReasons t))
      (.operatorAnswer i w r true (restoredIds t (retryReasons t))) := by
  have no : answer s i words receipt false =
      appendPassive s (.operatorAnswer i words receipt false []) := by
    simp [answer,target,endAt]
  dsimp only
  rw [no]
  have lt : i < s.trail.length := by omega
  have tail : (appendPassive s (.operatorAnswer i words receipt false [])).trail.drop (i+1) =
      [.operatorAnswer i words receipt false []] := by
    simp [appendPassive,endAt]
  have eq : retryReasons (appendPassive s (.operatorAnswer i words receipt false [])) = retryReasons s := by
    have old (id : String) : beforeFailures id (s.trail ++ [.operatorAnswer i words receipt false []]) =
        beforeFailures id s.trail := by
      simp [beforeFailures,closesFailures,failurePrior]
    simp only [retryReasons,appendPassive,old]
    rfl
  have yes : answerTarget (appendPassive s (.operatorAnswer i words receipt false [])) i =
      some (retryReasons (appendPassive s (.operatorAnswer i words receipt false []))) := by
    unfold answerTarget
    rw [show (appendPassive s (.operatorAnswer i words receipt false [])).trail[i]? = s.trail[i]? from
      by simp [appendPassive,List.getElem?_append_left lt],tail,eq]
    cases e : s.trail[i]? <;> simp [answerTarget,e,endAt,mayAnswer] at target ⊢
    all_goals split <;> simp_all
  exact ⟨yes,by simp [answer,tail,mayAnswer,yes]⟩

theorem lastAnswer (s : SavedOn V) (i : ℕ) (words receipt : String) (canNow : Bool)
    (j : ℕ) (w r : String) (b : Bool) (ids : List String)
    (last : s.trail[i]? = some (.operatorAnswer j w r b ids)) :
    answer s i words receipt canNow = s := by
  simp [answer,answerTarget,last]

theorem lastFailure (s : SavedOn V) (i : ℕ) (q : HoleStatement) (o : HoleObservation)
    (p b : ℚ) (a : List String) (last : s.trail[i]? = some (.fill q o p b a))
    (endAt : i+1 = s.trail.length) :
    answerTarget s i = some (retryReasons s) := by simp [answerTarget,last,endAt]

theorem namingTarget (s : SavedOn V) (i : ℕ) (a : NamingAnswer)
    (h : s.trail[i]? = some (.naming a)) : answerTarget s i = none := by
  rw [answerTarget,h]

theorem skimTarget (s : SavedOn V) (i : ℕ) (n : SkimNote) (h : s.trail[i]? = some (.skim n)) :
    answerTarget s i = none ∧ ∀ words receipt canNow, answer s i words receipt canNow = s := by
  simp [answerTarget,h,answer]

theorem lengthTarget (s : SavedOn V) (i n : ℕ) (typed held : Bool)
    (left : List LengthWork) (previous : Bool)
    (h : s.trail[i]? = some (.lengthReached n typed held left previous)) :
    answerTarget s i = some (retryReasons s) := by simp [answerTarget,h]

theorem returnedTarget (s : SavedOn V) (i : ℕ) (ds : ReturnReasons) (held : Bool)
    (h : s.trail[i]? = some (.returned ds held)) :
    answerTarget s i = some ds := by simp [answerTarget,h]

theorem returnBeforeSkim (s : SavedOn V) (i : ℕ) (ds : ReturnReasons) (held : Bool)
    (h : s.trail[i]? = some (.returned ds held)) (n : SkimNote) :
    answerTarget (appendPassive s (.skim n)) i = some ds := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  apply returnedTarget _ _ _ held
  simpa [appendPassive,List.getElem?_append_left lt] using h

theorem resetFields (s : SavedOn V) (ds : ReturnReasons) (r : Row) :
    (resetRow s ds r).hole.id = r.hole.id ∧ (resetRow s ds r).hole.typing = r.hole.typing ∧
    (resetRow s ds r).scope = r.scope ∧ (resetRow s ds r).needs = r.needs ∧
    (resetRow s ds r).hole.place = r.hole.place ∧ (LifecycleHoleContext.Filled r → resetRow s ds r = r) := by
  unfold resetRow
  split
  · simp
  · rename_i h
    split
    · exact ⟨rfl,rfl,rfl,rfl,rfl,fun x => (h x).elim⟩
    · split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,fun x => (h x).elim⟩

theorem resetBelief (s : SavedOn V) (ds : ReturnReasons) (r : Row)
    (openRow : ¬ LifecycleHoleContext.Filled r)
    (noOp : ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) = false)
    (named : ds.any (fun e => e.1 == r.hole.id && e.2.contains .notBetter) = true)
    (machine : r.hole.resolver ≠ .operator) (low : ¬ beats s r.hole.id)
    (b : ℚ) (old : beforeFailures r.hole.id s.trail = some b) :
    (resetRow s ds r).belief = some b := by
  have put : putsBack ds r.hole.id = true := by simp only [putsBack,noOp,named]; rfl
  rw [resetRow,if_neg openRow,if_neg (Bool.eq_false_iff.mp noOp),if_pos ⟨put,machine,low⟩,old]
  rfl

/-- The prior after an answer to a return, length ending or last entry.
The oldest failed prior after the last pass or restoration wins. -/
theorem answerReset (s : SavedOn V) (i : ℕ) (words receipt : String) (ds : ReturnReasons)
    (atEnd : answerTarget s i = some ds) (ok : answer s i words receipt true ≠ s)
    (j : ℕ) (r : Row) (atRow : s.mission.rows[j]? = some r)
    (openRow : ¬ LifecycleHoleContext.Filled r) (named : putsBack ds r.hole.id = true)
    (machine : r.hole.resolver ≠ .operator) (low : ¬ beats s r.hole.id) :
    let recent := (s.trail.reverse.takeWhile fun e => !(closesFailures r.hole.id e)).reverse
    let old := recent.findSome? (failurePrior r.hole.id)
    (answer s i words receipt true).mission.rows[j]?.map Row.belief =
      some (old.orElse fun _ => r.belief) := by
  have allowed : (s.trail.drop (i+1)).all (mayAnswer words receipt true) = true := by
    by_contra h
    exact ok (by rw [answer,if_neg h])
  have noOp := (Bool.and_eq_true_iff.mp named).1
  have notOp : ¬ ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) = true := by
    exact fun h => by rw [h] at noOp; contradiction
  dsimp only
  rw [answer,if_pos allowed,atEnd]
  change ((s.mission.rows.map (resetRow s ds))[j]?).map Row.belief = _
  rw [List.getElem?_map,atRow]
  simp only [Option.map_some,resetRow,if_neg openRow,if_neg notOp,if_pos (And.intro named (And.intro machine low))]
  rfl

theorem keptRow (s : SavedOn V) (ds : ReturnReasons) (r : Row)
    (noOp : ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) = false)
    (keep : beats s r.hole.id ∨ putsBack ds r.hole.id = false) :
    resetRow s ds r = r := by
  simp only [resetRow,noOp,Bool.false_eq_true,if_false]
  rcases keep with win|no <;> simp [*]

theorem retryNoOperator (s : SavedOn V) (id : String) :
    (retryReasons s).any (fun e => e.1 == id && e.2.contains .operator) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  simp at yes

theorem retryTarget (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (inside : r.scope = .inScope) (outstanding : ¬ settled s r)
    (work : canFill s r r.hole.id) (low : ¬ beats s r.hole.id)
    (failed : (beforeFailures r.hole.id s.trail).isSome) :
    putsBack (retryReasons s) r.hole.id = true := by
  rw [putsBack,retryNoOperator]
  simp only [Bool.not_false,Bool.true_and,List.any_eq_true]
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,decide_eq_true
    ⟨inside,outstanding,work,low,failed⟩⟩),by simp⟩

theorem retryKeeps (s : SavedOn V) (r : Row)
    (h : beats s r.hole.id ∨ r.hole.resolver = .operator ∨
      (beforeFailures r.hole.id s.trail).isNone) :
    resetRow s (retryReasons s) r = r := by
  simp only [resetRow,retryNoOperator,Bool.false_eq_true,if_false]
  rcases h with win|op|none
  · simp [win]
  · simp [op]
  · simp [Option.isNone_iff_eq_none.mp none]

theorem retryIds (s : SavedOn V) (r : Row) (listed : r ∈ s.mission.rows)
    (openRow : ¬ LifecycleHoleContext.Filled r) (inside : r.scope = .inScope)
    (outstanding : ¬ settled s r) (work : canFill s r r.hole.id)
    (low : ¬ beats s r.hole.id) (failed : (beforeFailures r.hole.id s.trail).isSome) :
    r.hole.id ∈ restoredIds s (retryReasons s) := by
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,decide_eq_true
    ⟨openRow,retryTarget s r listed inside outstanding work low failed,work.2.1,low,failed⟩⟩)

theorem answerWords (s : SavedOn V) (i : ℕ) (words receipt : String) (ds : ReturnReasons)
    (atEnd : answerTarget s i = some ds) (ok : answer s i words receipt true ≠ s)
    (id : String) (reset : id ∈ restoredIds s ds) :
    let t := answer s i words receipt true
    let msg := EntryOn.operatorAnswer (V := V) i words receipt true (restoredIds s ds)
    t.trail = s.trail ++ [msg] ∧ answerFor t id msg = true ∧ closesFailures id msg = true := by
  have allowed : (s.trail.drop (i+1)).all (mayAnswer words receipt true) = true := by
    by_contra h
    exact ok (by rw [answer,if_neg h])
  simp [answer,allowed,atEnd,answerFor,closesFailures,reset,appendPassive,restore]

theorem answerKeeps (s : SavedOn V) (i : ℕ) (words receipt : String)
    (j : ℕ) (r : Row) (atRow : s.mission.rows[j]? = some r)
    (keep : LifecycleHoleContext.Filled r ∨
      (beats s r.hole.id ∨ r.hole.resolver = .operator) ∧
        ∀ ds, answerTarget s i = some ds →
          ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) = false) :
    (answer s i words receipt true).mission.rows[j]? = some r := by
  unfold answer
  split
  · cases t : answerTarget s i with
    | none => exact atRow
    | some ds =>
      change (s.mission.rows.map (resetRow s ds))[j]? = _
      rw [List.getElem?_map,atRow]
      rcases keep with filled|⟨win|op,no⟩
      · simp [resetRow,filled]
      · exact congrArg some (keptRow s ds r (no ds t) (.inl win))
      · apply congrArg some
        unfold resetRow
        split
        · rfl
        rw [if_neg (Bool.eq_false_iff.mp (no ds t))]
        simp [op]
  · exact atRow

theorem resetAgent (s : SavedOn V) (ds : ReturnReasons) (r : Row)
    (openRow : ¬ LifecycleHoleContext.Filled r)
    (named : ds.any (fun e => e.1 == r.hole.id && e.2.contains .operator) = true) :
    (resetRow s ds r).hole.resolver = .agent "agent" ∧ (resetRow s ds r).belief = r.belief := by
  rw [resetRow,if_neg openRow,if_pos named]
  exact ⟨rfl,rfl⟩

theorem restoreFacts (s : SavedOn V) (ds : ReturnReasons) :
    finish (restore s ds) = finish s ∧ delivered (restore s ds) = delivered s := by
  let t := restore s ds
  let f := resetRow s ds
  have rows : t.mission.rows = s.mission.rows.map f := rfl
  have fields (r : Row) := resetFields s ds r
  have credit := creditMap s t f rows rfl rfl (fun r => ⟨(fields r).1,(fields r).2.1,
      (fields r).2.2.1,(fields r).2.2.2.1⟩)
  have facts : finish t = finish s := by
    ext x
    rw [finish,finish,factsHeld,factsHeld,rows]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨a,ha,cc,w⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      rw [(fields u).1] at w
      exact ⟨u,hu,(credit u).mp cc,w⟩
    · rintro ⟨u,hu,cc,w⟩
      exact ⟨f u,List.mem_map_of_mem hu,(credit u).mpr cc,by rw [(fields u).1]; exact w⟩
  refine ⟨facts,?_⟩
  change delivered t = delivered s
  apply Bool.eq_iff_iff.mpr
  rw [delivered,delivered,List.all_eq_true,List.all_eq_true,rows]
  have eq (u : Row) : (u.scope = .inScope → settled s u) ↔ ((f u).scope = .inScope → settled t (f u)) := by
    simp only [settled,show (f u).hole.id = u.hole.id from (fields u).1,
      show (f u).scope = u.scope from (fields u).2.2.1,credit u,show
      (LifecycleFirstFit.facts t.mission).holds = (LifecycleFirstFit.facts s.mission).holds from facts]
    rfl
  constructor
  · intro h u hu
    exact decide_eq_true ((eq u).mpr (of_decide_eq_true (h _ (List.mem_map_of_mem hu))))
  · intro h v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact decide_eq_true ((eq u).mp (of_decide_eq_true (h u hu)))

theorem staleAnswer (s : SavedOn V) (i : ℕ) (words receipt : String) (canNow : Bool)
    (later : ∃ e ∈ s.trail.drop (i+1), mayAnswer words receipt canNow e = false) :
    answer s i words receipt canNow = s := by
  obtain ⟨e,he,bad⟩ := later
  have stop : ¬ (s.trail.drop (i+1)).all (mayAnswer words receipt canNow) = true := by
    intro ok
    exact Bool.false_ne_true (bad.symm.trans (List.all_eq_true.mp ok e he))
  simp [answer,stop]

theorem answerNo (s : SavedOn V) (i : ℕ) (words receipt : String) :
    answer s i words receipt false = s ∨
    answer s i words receipt false = appendPassive s (.operatorAnswer i words receipt false []) := by
  unfold answer
  split
  · split <;> first | exact .inl rfl | exact .inr rfl
  · exact .inl rfl

theorem answerFields (s : SavedOn V) (i : ℕ) (words receipt : String) (canNow : Bool) :
    let t := answer s i words receipt canNow
    t.splits = s.splits ∧ t.mission.wantOf = s.mission.wantOf ∧ t.mission.stated = s.mission.stated ∧
    s.trail <+: t.trail ∧ finish t = finish s ∧ delivered t = delivered s ∧
    (t.mission.rows = s.mission.rows ∨ ∃ ds, t.mission.rows = s.mission.rows.map (resetRow s ds)) := by
  have same : s.splits = s.splits ∧ s.mission.wantOf = s.mission.wantOf ∧
      s.mission.stated = s.mission.stated ∧ s.trail <+: s.trail ∧ finish s = finish s ∧
      delivered s = delivered s ∧ (s.mission.rows = s.mission.rows ∨
        ∃ ds, s.mission.rows = s.mission.rows.map (resetRow s ds)) :=
    ⟨rfl,rfl,rfl,List.prefix_rfl,rfl,rfl,.inl rfl⟩
  dsimp only [answer]
  split
  · split
    · exact same
    · rename_i ds _
      cases canNow
      · exact ⟨rfl,rfl,rfl,List.prefix_append _ _,rfl,rfl,.inl rfl⟩
      · exact ⟨rfl,rfl,rfl,List.prefix_append _ _,(restoreFacts s ds).1,(restoreFacts s ds).2,
          .inr ⟨ds,rfl⟩⟩
  · exact same

end Answer

theorem beliefFacts (s : SavedOn V) (r : Row) (b : ℚ) (e : EntryOn V)
    (unique : ∀ u ∈ s.mission.rows, u.hole.id = r.hole.id → u = r) :
    let t := writeFill s {r with belief := some b} e
    t.mission.wantOf = s.mission.wantOf ∧ finish t = finish s ∧ delivered t = delivered s ∧
    ∀ u ∈ s.mission.rows, u.hole.id ≠ r.hole.id →
      prior t (.attemptFill u.hole.id) = prior s (.attemptFill u.hole.id) ∧ u ∈ t.mission.rows := by
  let t := writeFill s {r with belief := some b} e
  let f := fun u : Row => if u.hole.id = r.hole.id then {r with belief := some b} else u
  have rows : t.mission.rows = s.mission.rows.map f := rfl
  have same (u : Row) (hu : u ∈ s.mission.rows) :
      (f u).hole = u.hole ∧ (f u).scope = u.scope ∧ (f u).needs = u.needs := by
    by_cases h : u.hole.id = r.hole.id
    · rw [unique u hu h]
      simp [f]
    · simp [f,h]
  have credit (u : Row) (hu : u ∈ s.mission.rows) :
      credited t.mission (f u) ↔ credited s.mission u := by
    let g := fun a : Row => if a ∈ s.mission.rows then f a else a
    have eq : t.mission.rows = s.mission.rows.map g := by
      rw [rows]
      exact List.map_congr_left fun a ha => (if_pos ha).symm
    have h := beliefCredit s t g eq rfl rfl (fun a => by
      by_cases ha : a ∈ s.mission.rows
      · rw [show g a = f a from if_pos ha]
        exact same a ha
      · simp [g,ha]) u
    rw [show g u = f u from if_pos hu] at h
    exact h
  have facts : finish t = finish s := by
    ext x
    rw [finish,finish,factsHeld,factsHeld,rows]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨a,ha,cc,w⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      rw [(same u hu).1] at w
      exact ⟨u,hu,(credit u hu).mp cc,w⟩
    · rintro ⟨u,hu,cc,w⟩
      exact ⟨f u,List.mem_map_of_mem hu,(credit u hu).mpr cc,by rw [(same u hu).1]; exact w⟩
  refine ⟨rfl,facts,?_,?_⟩
  · change delivered t = delivered s
    apply Bool.eq_iff_iff.mpr
    rw [delivered,delivered,List.all_eq_true,List.all_eq_true,rows]
    have eq (u : Row) (hu : u ∈ s.mission.rows) :
        (u.scope = .inScope → settled s u) ↔ ((f u).scope = .inScope → settled t (f u)) := by
      simp only [settled,(same u hu).1,(same u hu).2.1,credit u hu,show
        (LifecycleFirstFit.facts t.mission).holds = (LifecycleFirstFit.facts s.mission).holds from facts]
      rfl
    constructor
    · intro h u hu
      exact decide_eq_true ((eq u hu).mpr (of_decide_eq_true (h _ (List.mem_map_of_mem hu))))
    · intro h v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact decide_eq_true ((eq u hu).mp (of_decide_eq_true (h u hu)))
  · intro u hu ne
    refine ⟨?_,List.mem_map.mpr ⟨u,hu,by simp [ne]⟩⟩
    change prior t (.attemptFill u.hole.id) = _
    have kept : chanceReading t = chanceReading s := rfl
    simp only [prior,kept]
    cases active : chanceReading s <;> try rfl
    simp only [Option.elim_none,storedPrior,rows]
    clear credit facts same rows hu unique
    generalize s.mission.rows = rs
    induction rs with
    | nil => rfl
    | cons a xs ih =>
      by_cases h : a.hole.id = r.hole.id
      · simp only [List.map_cons,List.find?_cons,show f a = {r with belief := some b} from if_pos h,
          h,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
        exact ih
      · simp only [List.map_cons,List.find?_cons,show f a = a from if_neg h]
        split <;> first | rfl | exact ih

theorem notDoneFacts (s : SavedOn V) (r : Row) (q : HoleStatement) (worker reason receipt : String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬ settled s r)
    (freshReport : seenReport s r.hole.id worker receipt = false)
    (unique : ∀ u ∈ s.mission.rows, u.hole.id = r.hole.id → u = r) :
    let t := apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))
    t.mission.wantOf = s.mission.wantOf ∧ finish t = finish s ∧ delivered t = delivered s ∧
    ∀ u ∈ s.mission.rows, u.hole.id ≠ r.hole.id →
      prior t (.attemptFill u.hole.id) = prior s (.attemptFill u.hole.id) ∧ u ∈ t.mission.rows := by
  rw [wroteNotDone c _ _ _ _ _ _ found openRow typed outstanding freshReport]
  exact beliefFacts s r _ _ unique


theorem notDoneOffers (s : SavedOn V) (r : Row) (q : HoleStatement) (worker reason receipt : String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬ settled s r)
    (freshReport : seenReport s r.hole.id worker receipt = false)
    (unique : ∀ u ∈ s.mission.rows, u.hole.id = r.hole.id → u = r)
    (u : Row) (different : u.hole.id ≠ r.hole.id) :
    let t := apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))
    offer c t u = offer c s u := by
  let t := apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))
  have facts := notDoneFacts c s r q worker reason receipt found openRow typed outstanding freshReport unique
  have trail : t.trail = s.trail ++ [.notDone r.hole.id q worker reason receipt
      (prior s (.attemptFill r.hole.id)) (update (prior s (.attemptFill r.hole.id)) .recordedMismatch) (assumed s r) r.hole.place.reading.contentHash] := by
    unfold t
    rw [wroteNotDone c _ _ _ _ _ _ found openRow typed outstanding freshReport]
    rfl
  have rows : t.mission.rows = s.mission.rows.map (fun v =>
      if v.hole.id = r.hole.id then {r with belief := some (update (prior s (.attemptFill r.hole.id)) .recordedMismatch)} else v) := by
    unfold t
    rw [wroteNotDone c _ _ _ _ _ _ found openRow typed outstanding freshReport]
    rfl
  have row : ∀ v ∈ s.mission.rows, ∃ w ∈ t.mission.rows, w.hole.id = v.hole.id ∧ w.scope = v.scope ∧
      (v.hole.id ≠ r.hole.id → w = v) := by
    intro v hv
    rw [rows]
    refine ⟨_,List.mem_map_of_mem hv,?_⟩
    by_cases h : v.hole.id = r.hole.id
    · rw [unique v hv h]
      simp
    · simp [h]
  have back : ∀ w ∈ t.mission.rows, ∃ v ∈ s.mission.rows, v.hole.id = w.hole.id ∧ v.scope = w.scope ∧
      (w.hole.id ≠ r.hole.id → v = w) := by
    intro w hw
    rw [rows] at hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    refine ⟨v,hv,?_⟩
    by_cases h : v.hole.id = r.hole.id
    · rw [unique v hv h]
      simp
    · simp [h]
  have transfer (a b : SavedOn V)
      (forward : ∀ v ∈ a.mission.rows, ∃ w ∈ b.mission.rows, w.hole.id = v.hole.id ∧ w.scope = v.scope ∧
        (v.hole.id ≠ r.hole.id → w = v))
      (fromB : ∀ w ∈ b.mission.rows, ∃ v ∈ a.mission.rows, v.hole.id = w.hole.id ∧ v.scope = w.scope ∧
        (w.hole.id ≠ r.hole.id → v = w))
      (goal : b.mission.wantOf = a.mission.wantOf) (held : finish b = finish a)
      (history : judgments b.trail = judgments a.trail) (p : FittedPattern V)
      (ok : EligibleIndex c.text a.mission (judgments a.trail) (single p) (only p) u) :
      EligibleIndex c.text b.mission (judgments b.trail) (single p) (only p) u := by
    obtain ⟨w,hw,_,_,same⟩ := forward u ok.listed
    have mem : u ∈ b.mission.rows := same different ▸ hw
    refine ⟨mem,?_,ok.untyped,?_,fun key => ⟨⟨mem,ok.fit.1⟩,(ok.work key).2⟩,?_,history.symm ▸ ok.fresh,?_⟩
    · intro v hv id
      obtain ⟨z,hz,eq,_,same⟩ := fromB v hv
      exact (same (id.symm ▸ different)).symm.trans (ok.unique z hz (eq.trans id))
    · refine ⟨ok.fit.1,ok.fit.2.1,ok.fit.2.2.1,ok.fit.2.2.2.1,?_,ok.fit.2.2.2.2.2⟩
      rw [goal,show (LifecycleFirstFit.facts b.mission).holds = (LifecycleFirstFit.facts a.mission).holds from held]
      exact ok.fit.2.2.2.2.1
    · rw [show (LifecycleFirstFit.facts b.mission).holds = (LifecycleFirstFit.facts a.mission).holds from held]
      exact ok.outstanding
    · intro v hv sc ne
      obtain ⟨z,hz,eq,scope,_⟩ := fromB v hv
      rw [goal,← eq]
      exact ok.distinct z hz (scope.trans sc) (eq ▸ ne)
  have history : judgments t.trail = judgments s.trail := by simp [trail,judgments]
  have eligible (p : FittedPattern V) :
      EligibleIndex c.text t.mission (judgments t.trail) (single p) (only p) u ↔
      EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) u :=
    ⟨transfer t s back row facts.1.symm facts.2.1.symm history.symm p,
      transfer s t row back facts.1 facts.2.1 history p⟩
  have refusedEq : refused u.hole.id c.textHash t = refused u.hole.id c.textHash s := by
    simp [refused,trail]
  change offer c t u = _
  unfold offer typingKeys coversKey fullInHand owed fitsInHand
  rw [facts.1,facts.2.1]
  rw [refusedEq]
  have noWrite : needsWrite u.hole.id c.textHash t.trail.reverse = needsWrite u.hole.id c.textHash s.trail.reverse := by
    rw [trail,List.reverse_append]
    rfl
  rw [noWrite]
  have same : closed t u.hole.id c.textHash .write ↔ closed s u.hole.id c.textHash .write := by simp [closed,trail]
  rw [same]
  have judgeEq : judgments (s.trail ++ [.notDone r.hole.id q worker reason receipt
      (prior s (.attemptFill r.hole.id)) (update (prior s (.attemptFill r.hole.id)) .recordedMismatch) (assumed s r) r.hole.place.reading.contentHash]) =
      judgments s.trail := by simp [judgments]
  rw [trail,judgeEq] at eligible
  simp only [trail,judgeEq,eligible,mayJudge,writtenBy,List.any_append,List.any_cons,List.any_nil,Bool.or_false,List.filterMap_append,List.filterMap_cons,List.filterMap_nil,List.append_nil,List.mem_append,List.mem_singleton,reduceCtorEq,or_false]
  rfl

theorem wrongAssumptions (s : SavedOn V) (r : Row) (q : HoleStatement) (o : HoleObservation)
    (ids : List String) (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (row : o.holeId = r.hole.id) (freshFill : seenFill s r.hole.id q o.artifactRevision = false)
    (fresh : ¬ repeatedRevision s r.hole.id o) (bad : ids ≠ assumed s r) :
    apply c s (.attemptFill r.hole.id) (.fill q o ids) =
      {s with trail := s.trail ++ [.rejected (.attemptFill r.hole.id) .invalidFill (.fill q o ids)]} := by
  simp only [apply,freshFill,Bool.false_eq_true,or_false,ordinaryVerdict,ordinaryAudit,and_true]
  simp [found,row,bad,fresh]

theorem applyTypingWith {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (omitted : Finset V)
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (words : String := "") (judge : Option String := none)
    (independent : judge.any (fun seat => !independentSeats p.fitter seat) = false := by rfl) :
    let a := Action.typeHole r.hole.id (key p)
    let v := VerdictOn.typing p q receipt d omitted words judge
    apply c s a v =
      if omitted ⊆ s.mission.wantOf r.hole.id then
        let result := LifecycleFirstFit.write ok (fun _ => q) receipt (typingRead d (omitted ∪ missing s r.hole.id p)).1 judge
        ⟨result.1, s.trail ++ result.2.map fun b => .typing b omitted d (missing s r.hole.id p) (partFacts s r.hole.id p omitted) words,s.splits,s.current⟩
      else {s with trail := s.trail ++ [.rejected a .invalidOmission (rendered p q receipt d omitted words)]} := by
  let h : ∃ t, EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) t ∧
      t.hole.id = r.hole.id ∧ heldFit c s r.hole.id p q ∧ True ∧
        judge.any (fun seat => !independentSeats p.fitter seat) = false :=
    ⟨r,ok,rfl,named,trivial,independent⟩
  simp only [apply,dif_pos h]
  have same (t : Row) (e : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) t)
      (id : t.hole.id = r.hole.id) :
      LifecycleFirstFit.write e (fun _ => q) receipt (typingRead d (omitted ∪ missing s r.hole.id p)).1 judge =
      LifecycleFirstFit.write ok (fun _ => q) receipt (typingRead d (omitted ∪ missing s r.hole.id p)).1 judge := by
    have eq := ok.unique t e.listed id
    subst t
    rfl
  rw [same _ h.choose_spec.1 h.choose_spec.2.1]

theorem acceptedCovers (s : SavedOn V) (id : String) (p : FittedPattern V) (d : TypingVerdict)
    (omitted : Finset V) (yes : (typingRead d (omitted ∪ missing s id p)).1 = .adequate) :
    s.mission.wantOf id \ finish s ⊆ p.square.thenYields := by
  unfold typingRead at yes
  split at yes
  · rename_i h
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.union_eq_empty.mp h).2
  · contradiction

theorem typingFacts {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (omitted : Finset V)
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (valid : omitted ⊆ s.mission.wantOf r.hole.id) :
    let t := apply c s (.typeHole r.hole.id (key p)) (.typing p q receipt d omitted)
    let id := r.hole.id
    let read := (typingRead d (omitted ∪ missing s id p)).1
    t.trail = s.trail ++ [.typing (LifecycleFirstFit.breadcrumb r p (fun _ => q) receipt read)
      omitted d (missing s id p) (partFacts s id p omitted)] ∧
    (read = .adequate → s.mission.wantOf id \ finish s ⊆ p.square.thenYields ∧
      t.mission.wantOf id = p.square.thenYields) ∧
    (read = .inadequate → t.mission = s.mission ∧ p.patternHash ∈ refused id c.textHash t) := by
  dsimp only
  rw [applyTypingWith c _ _ _ _ named ok,if_pos valid]
  refine ⟨rfl,fun yes => ⟨acceptedCovers s _ _ _ _ yes,?_⟩,fun no => ?_⟩
  · rw [yes]
    simp [LifecycleFirstFit.write,single,only]
  · rw [no]
    simp [refused,LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,only,single,named.1.2.1]

theorem invalidOmission {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (omitted : Finset V)
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (bad : ¬ omitted ⊆ s.mission.wantOf r.hole.id) :
    let a := Action.typeHole r.hole.id (key p)
    apply c s a (.typing p q receipt d omitted) =
      {s with trail := s.trail ++ [.rejected a .invalidOmission (rendered p q receipt d omitted)]} := by
  dsimp only
  rw [applyTypingWith c _ _ _ _ named ok,if_neg bad]

theorem applyTyping {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict)
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (full : missing s r.hole.id p = ∅ := by exact oneComparison ok) :
    let result := LifecycleFirstFit.write ok (fun _ => q) receipt d
    apply c s (.typeHole r.hole.id (key p)) (.typing p q receipt d) =
      ⟨result.1, s.trail ++ result.2.map (fun b => .typing b),s.splits,s.current⟩ := by
  rw [applyTypingWith c q receipt d ∅ named ok,if_pos (Finset.empty_subset _)]
  simp [partFacts,full,typingRead,LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

theorem sameWrite {s : SavedOn V} {cat : Catalogue V} {i : Index cat} {r : Row}
    (ok : EligibleIndex c.text s.mission (judgments s.trail) cat i r)
    (reader : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)
    (allowed : heldFit c s r.hole.id (cat.get i).1 (reader (cat.get i).1.square.thenYields))
    (full : missing s r.hole.id (cat.get i).1 = ∅) :
    let p := (cat.get i).1
    let old := LifecycleFirstFit.write ok reader receipt d
    apply c s (.typeHole r.hole.id (key p)) (.typing p (reader p.square.thenYields) receipt d) =
      ⟨old.1, s.trail ++ old.2.map (fun b => .typing b),s.splits,s.current⟩ := by
  dsimp only
  have same : (single (cat.get i).1).get (only (cat.get i).1) = cat.get i :=
    Prod.ext rfl ok.fit.2.2.2.1.symm
  rw [applyTyping c _ _ _ allowed (LifecycleFirstFit.transfer ok same) full]
  rfl

theorem refusedTyping (s : SavedOn V) (id : String) (p : FittedPattern V)
    (old : p.patternHash ∈ refused id c.textHash s) (q receipt : String) (d : TypingVerdict) :
    apply c s (.typeHole id (key p)) (.typing p q receipt d) =
      {s with trail := s.trail ++ [.rejected (.typeHole id (key p)) .refusedBefore
        (rendered p q receipt d ∅)]} := by
  have bad : ¬ ∃ t, EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) t ∧
      t.hole.id = id ∧ heldFit c s id p q ∧ True ∧
        Option.any (fun seat => !independentSeats p.fitter seat) (none : Option String) = false :=
    fun ⟨_,_,_,ok,_⟩ => ok.2.2 old
  simp only [apply,dif_neg bad,if_pos old]

theorem refusedFitAgain (s : SavedOn V) (id : String) (p : FittedPattern V)
    (old : p.patternHash ∈ answered id c.textHash s) (q : String) (d : FitReply) :
    recordFit c id s (p,q,d) =
      {s with trail := s.trail ++ [.rejected (.fitRow id) .refusedBefore
        (.unjudged (citation p) p.fitter)]} := by
  simp only [recordFit,if_pos old]

theorem refusedName (s : SavedOn V) (id : String) (p other : FittedPattern V)
    (same : p.patternHash = other.patternHash) (old : p.patternHash ∈ answered id c.textHash s) :
    ¬ askable c s id other := fun ok => ok.2 (same ▸ old)

theorem answeredPersists (s : SavedOn V) (id hash : String) (e : EntryOn V)
    (old : hash ∈ answered id c.textHash s) :
    hash ∈ answered id c.textHash {s with trail := s.trail ++ [e]} := by
  simp only [answered,refused,List.filterMap_append,List.mem_append] at old ⊢
  tauto

theorem afterFit (s : SavedOn V) (id : String) (p : FittedPattern V)
    (named : askable c s id p) (q : String) (d : FitReply) (good : (note p q p.judge d).independent ∧ mayJudge c s p.patternHash p.judge) :
    p.patternHash ∈ answered id c.textHash (recordFit c id s (p,q,d)) := by
  simp only [recordFit,if_neg named.2,if_neg (not_not.mpr named.1),if_neg (not_not.mpr good.1),if_pos good.2]
  have good := good.1
  by_cases eq : d.read.1 = .fits <;> simp [answered,refused,FitNote.positive,note,citation,named.1.1,named.1.2.1,eq] at good ⊢ <;> tauto

theorem acceptedFit (s : SavedOn V) (id : String) (p : FittedPattern V)
    (q : String) (named : askable c s id p) (good : (note p q).independent ∧ mayJudge c s p.patternHash p.judge) :
    recordFit c id s (p,q,.fits) = {s with trail := s.trail ++ [.fitted (note p q) .fits (some (missing s id p))]} := by
  simp only [recordFit,if_neg named.2,if_neg (not_not.mpr named.1),if_neg (not_not.mpr good.1),if_pos good.2]
  rfl

/-- A saved comparison does not enter the fresh test for a part. -/
theorem comparisonIndependent (s : SavedOn V) (r : Row) (f : FitNote V)
    (v : CascadeBuild.Verdict) (x y : Option (Finset V)) :
    inHandParts c {s with trail := s.trail ++ [.fitted f v x]} r =
    inHandParts c {s with trail := s.trail ++ [.fitted f v y]} r := by
  have same : fitsInHand c {s with trail := s.trail ++ [.fitted f v x]} r =
      fitsInHand c {s with trail := s.trail ++ [.fitted f v y]} r := by
    have ban : refused r.hole.id c.textHash {s with trail := s.trail ++ [.fitted f v x]} =
        refused r.hole.id c.textHash {s with trail := s.trail ++ [.fitted f v y]} := by
      simp only [refused,List.filterMap_append,List.filterMap_cons,List.filterMap_nil]
    have used : judgments (s.trail ++ [.fitted f v x]) = judgments (s.trail ++ [.fitted f v y]) := by
      simp [judgments]
    have judge : ∀ a b, mayJudge c {s with trail := s.trail ++ [.fitted f v x]} a b =
        mayJudge c {s with trail := s.trail ++ [.fitted f v y]} a b := by
      intros
      simp [mayJudge,writtenBy]
    unfold fitsInHand
    simp only [ban,used,judge,List.filterMap_append,List.filterMap_cons,List.filterMap_nil]
    cases v <;> rfl
  unfold inHandParts
  rw [same]
  cases v <;> simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,owed,finish]

theorem invalidJudge (s : SavedOn V) (id : String) (p : FittedPattern V)
    (q : String) (d : FitReply) (named : askable c s id p)
    (bad : ¬ (note p q p.judge d).independent) :
    let a := recordFit c id s (p,q,d)
    a.trail = s.trail ++ [.rejected (.fitRow id) .invalidFitJudge (.fit (note p q p.judge d) d.read.1)] ∧
    answered id c.textHash a = answered id c.textHash s ∧
    refused id c.textHash a = refused id c.textHash s ∧ askable c a id p := by
  simp only [recordFit,if_neg named.2,if_neg (not_not.mpr named.1),if_pos bad]
  refine ⟨trivial,by simp [answered,refused],by simp [refused],named.1,?_⟩
  simpa [answered,refused] using named.2

theorem authorExcluded (s : SavedOn V) (id : String) (p : FittedPattern V) (q : String)
    (h : heldFit c s id p q) :
    ∃ j, j ≠ p.fitter ∧ listedWriter c p.patternHash j = false ∧ writtenBy p.patternHash j s.trail = false := by
  obtain ⟨j,d,_,_,good,ok⟩ := h.2.1
  have ne : j ≠ p.fitter := by
    simp [FitNote.positive,note] at good
    tauto
  exact ⟨j,ne,by simpa [note,citation] using ok⟩

theorem refusedWriter (s : SavedOn V) (id : String) (p : FittedPattern V) (q : String) (d : FitReply)
    (named : askable c s id p) (independent : (note p q p.judge d).independent)
    (author : ¬ mayJudge c s p.patternHash p.judge) :
    let a := recordFit c id s (p,q,d)
    a.trail = s.trail ++ [.rejected (.fitRow id) .writerJudged (.fit (note p q p.judge d) d.read.1)] ∧
    askable c a id p := by
  simp only [recordFit,if_neg named.2,if_neg (not_not.mpr named.1),if_neg (not_not.mpr independent),if_neg author]
  exact ⟨trivial,named.1,by simpa [answered,refused] using named.2⟩

theorem listedAgain (s : SavedOn V) (id : String) (p : FittedPattern V) (q : String)
    (d : FitReply) (later : ViewOn V) (named : askable later s id p) :
    askable later {s with trail := s.trail ++ [.rejected (.fitRow id) .outsideLibrary (.fit (note p q p.judge d) d.read.1)]} id p := by
  exact ⟨named.1,by simpa [answered,refused] using named.2⟩

theorem invalidSaved (s : SavedOn V) (r : Row)
    (bad : ∀ f comparison, EntryOn.fitted f .fits comparison ∈ s.trail → ¬ f.positive) :
    fitsInHand c s r = [] ∧ ∀ p q, ¬ heldFit c s r.hole.id p q := by
  constructor
  · apply List.filterMap_eq_nil_iff.mpr
    intro e he
    cases e <;> try rfl
    rename_i f d comparison
    cases d <;> try rfl
    dsimp only
    rw [if_neg (show ¬ (f.positive ∧ mayJudge c s f.cited.hash f.judge) from fun h => bad f _ he h.1)]
    simp
  · rintro p q ⟨_,⟨j,d,comparison,mem,good⟩,_⟩
    exact bad _ _ mem good.1

theorem inHand {s : SavedOn V} {p : FittedPattern V} {r : Row} {q : String}
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r) :
    key p ∈ fitsInHand c s r := by
  apply List.mem_filterMap.mpr
  obtain ⟨j,d,comparison,mem,good⟩ := named.2.1
  refine ⟨_,mem,?_⟩
  dsimp only
  rw [if_pos,if_pos good]
  · rfl
  · exact ⟨_,rfl,named.1,named.2.2,ok⟩

theorem fullFit {s : SavedOn V} {p : FittedPattern V} {r : Row} {q : String}
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (full : missing s r.hole.id p = ∅) : fullInHand c s r := by
  obtain ⟨j,d,comparison,mem,good⟩ := named.2.1
  exact ⟨_,_,mem,inHand c named ok,named.1.1,named.1.2.1,good.1,Finset.sdiff_eq_empty_iff_subset.mp full⟩

/-- Recheck coverage on every offer. If the goal or held facts have
changed, the same eligible note can now authorize typing. -/
theorem restoredTyping {s : SavedOn V} {p : FittedPattern V} {r : Row} {q : String}
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (full : missing s r.hole.id p = ∅) :
    Action.typeHole r.hole.id (key p) ∈ offer c s r := by
  obtain ⟨j,d,comparison,mem,good⟩ := named.2.1
  apply (offersTyping c s r _ _).mpr
  exact ⟨rfl,List.mem_filter.mpr ⟨inHand c named ok,decide_eq_true
    ⟨_,_,mem,rfl,named.1.1,named.1.2.1,good.1,Finset.sdiff_eq_empty_iff_subset.mp full⟩⟩⟩

theorem lastFit {s : SavedOn V} {p : FittedPattern V} {r : Row} {q : String}
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (l : List (EntryOn V)) {comparison : Option (Finset V)} (shape : s.trail = l ++ [.fitted (note p q) .fits comparison])
    (none : ∀ f comparison, EntryOn.fitted f .fits comparison ∉ l) :
    fitsInHand c s r = [key p] := by
  unfold fitsInHand
  rw [shape,List.filterMap_append,List.filterMap_eq_nil_iff.mpr, List.nil_append]
  · simp only [List.filterMap_cons,List.filterMap_nil]
    have yes : ∃ u : FittedPattern V, note u (note p q).statement (note p q).judge (note p q).judgment = note p q ∧
        listedPattern c r.hole.id u ∧ u.patternHash ∉ refused r.hole.id c.textHash s ∧
        EligibleIndex c.text s.mission (judgments s.trail) (single u) (only u) r :=
      ⟨_,rfl,named.1,named.2.2,ok⟩
    rw [shape] at yes
    obtain ⟨j,d,_,mem,good⟩ := named.2.1
    rw [shape] at mem
    have same := (EntryOn.fitted.inj (List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left (none _ _)))).1
    have valid : (note p q).positive ∧ mayJudge c s (note p q).cited.hash (note p q).judge := by
      rw [← same]
      exact good
    rw [if_pos yes,if_pos valid]
    rfl
  · intro e he
    cases e <;> try rfl
    rename_i f d comparison
    cases d <;> try rfl
    exact (none f _ he).elim

theorem noRetyping (s : SavedOn V) (r : Row) (name hash : String)
    (old : hash ∈ refused r.hole.id c.textHash s) :
    (name,hash) ∉ fitsInHand c s r := by
  intro mem
  obtain ⟨e,he,h⟩ := List.mem_filterMap.mp mem
  cases e <;> try contradiction
  rename_i f v comparison
  cases v <;> try contradiction
  dsimp only at h
  split at h
  · rename_i yes
    obtain ⟨p,eq,_,allowed,_⟩ := yes
    split at h <;> try contradiction
    have same := (Prod.mk.inj (Option.some.inj h)).2
    have e : p.patternHash = f.cited.hash := congrArg (fun z => z.cited.hash) eq
    exact allowed ((e.trans same).symm ▸ old)
  · contradiction

theorem denied (s : SavedOn V) (id : String) (p : FittedPattern V)
    (q : String) (d : FitReply) (named : askable c s id p) (good : (note p q p.judge d).independent ∧ mayJudge c s p.patternHash p.judge)
    (no : d.tension = false ∨ d.ground = false ∨ d.result = false) :
    let a := recordFit c id s (p,q,d)
    p.patternHash ∈ refused id c.textHash a ∧ ¬ askable c a id p ∧
    (∀ r, key p ∉ fitsInHand c a r ∨ r.hole.id ≠ id) ∧ ¬ heldFit c a id p q ∧
    ∀ receipt v, apply c a (.typeHole id (key p)) (.typing p q receipt v) =
      {a with trail := a.trail ++ [.rejected (.typeHole id (key p)) .refusedBefore
        (rendered p q receipt v ∅)]} := by
  have neg : d.read.1 ≠ .fits := by
    intro yes
    have := d.yes yes
    grind
  have old : p.patternHash ∈ refused id c.textHash (recordFit c id s (p,q,d)) := by
    simp only [recordFit,if_neg named.2,if_neg (not_not.mpr named.1),if_neg (not_not.mpr good.1),if_pos good.2]
    have good := good.1
    simp [refused,note,citation,named.1.1,named.1.2.1,neg] at good ⊢
    tauto
  refine ⟨old,fun h => h.2 (List.mem_append_left _ old),fun r => ?_,fun h => h.2.2 old,
    refusedTyping c _ _ _ old q⟩
  by_cases eq : r.hole.id = id
  · exact .inl (noRetyping c _ r _ _ (eq.symm ▸ old))
  · exact .inr eq

theorem inHand_iff (s : SavedOn V) (r : Row) (k : String × String) :
    k ∈ fitsInHand c s r ↔ ∃ p : FittedPattern V, ∃ q, key p = k ∧ heldFit c s r.hole.id p q ∧
      EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r := by
  constructor
  · intro mem
    obtain ⟨e,he,h⟩ := List.mem_filterMap.mp mem
    cases e <;> try contradiction
    rename_i f v comparison
    cases v <;> try contradiction
    dsimp only at h
    split at h
    · rename_i yes
      obtain ⟨p,eq,named,allowed,ok⟩ := yes
      split at h <;> try contradiction
      rename_i good
      refine ⟨p,f.statement,?_,⟨named,⟨f.judge,f.judgment,comparison,eq.symm ▸ he,eq.symm ▸ good⟩,allowed⟩,ok⟩
      rw [← eq] at h
      exact Option.some.inj h
    · contradiction
  · rintro ⟨p,q,rfl,named,ok⟩
    exact inHand c named ok

/-- Filling the other row can add held facts, but cannot supply a missing
premise of EligibleIndex. CitedFit uses JointFit, which has no held-input
test. A fill leaves goals and typing judgments alone. -/
theorem beforeOtherFill (s : SavedOn V) (t u r : Row) (e : EntryOn V)
    (rows : s.mission.rows = [t,r]) (different : r.hole.id ≠ t.hole.id)
    (id : u.hole.id = t.hole.id) (filled : LifecycleHoleContext.Filled u)
    (free : u.needs.getD [] = [])
    (p : FittedPattern V) (ok : EligibleIndex c.text (writeFill s u e).mission
      (judgments s.trail) (single p) (only p) r) :
    EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r := by
  have new : (writeFill s u e).mission.rows = [u,r] := by simp [writeFill,rows,id,different]
  have more : finish s ⊆ finish (writeFill s u e) := by
    intro v hv
    simp only [finish,factsHeld,rows,new,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    rcases hv with a|⟨w,hw,done,want⟩
    · exact .inl a
    · rcases hw with rfl|rfl
      · exact .inr ⟨u,.inl rfl,(freeCredit _ _ free).mpr filled,by rw [id]; exact want⟩
      · exact (ok.fit.2.1 (creditFilled _ _ done)).elim
  refine ⟨by simp [rows],?_,ok.untyped,⟨ok.fit.1,ok.fit.2.1,ok.fit.2.2.1,rfl,
    fun a => ok.fit.2.2.2.2.1 (a.trans more),ok.fit.2.2.2.2.2⟩,?_,
    fun a => ok.outstanding (a.trans more),ok.fresh,?_⟩
  · intro w hw eq
    simp [rows] at hw
    rcases hw with rfl|rfl
    · exact (different eq.symm).elim
    · rfl
  · intro z
    exact ⟨⟨by simp [rows],ok.fit.1⟩,(ok.work z).2⟩
  · intro w hw sc diff
    simp [rows] at hw
    rcases hw with rfl|rfl
    · have h' := ok.distinct u (by rw [new]; simp) filled.1 (fun eq => different (eq.symm.trans id))
      rw [id] at h'
      exact h'
    · exact (diff rfl).elim


theorem collision (s : SavedOn V) (p : FittedPattern V) (q : String) (r : Row) (rowId : r.hole.id = p.rowId)
    (named : askable c s p.rowId p) (good : (note p q).independent ∧ mayJudge c s p.patternHash p.judge)
    (t : Row) (listed : t ∈ s.mission.rows) (scope : t.scope = .inScope)
    (different : t.hole.id ≠ p.rowId) (same : p.square.thenYields = s.mission.wantOf t.hole.id) :
    let a := recordFit c p.rowId s (p,q,.fits)
    a.trail = s.trail ++ [.fitted (note p q) .fits (some (missing s p.rowId p))] ∧
    key p ∉ fitsInHand c a r ∧
    ¬ askable c a p.rowId p := by
  refine ⟨congrArg SavedOn.trail (acceptedFit c _ _ _ _ named good),?_,fun h => h.2 (afterFit c _ _ _ named q .fits good)⟩
  intro mem
  obtain ⟨u,z,eq,held,ok⟩ := (inHand_iff _ _ _ _).mp mem
  have hash := (Prod.mk.inj eq).2
  obtain ⟨j,d,comparison,mem,valid⟩ := held.2.1
  have noteEq : note u z j d = note p q := by
    rw [acceptedFit c _ _ _ _ named good] at mem
    rcases List.mem_append.mp mem with old|new
    · exact (named.2 (List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨_,old,by simp [note,citation,held.1.1,rowId,held.1.2.1,hash] at valid ⊢; tauto⟩))).elim
    · exact (EntryOn.fitted.inj (List.mem_singleton.mp new)).1
  exact ok.distinct t listed scope (rowId.symm ▸ different)
    ((congrArg FitNote.thenFacts noteEq).trans same)

theorem answeredAfter (s : SavedOn V) (id hash : String) (a : Action) (v : VerdictOn V)
    (old : hash ∈ answered id c.textHash s) :
    hash ∈ answered id c.textHash (apply c s a v) := by
  have more (t : SavedOn V) (l : List (EntryOn V)) (eq : t.trail = s.trail ++ l) :
      hash ∈ answered id c.textHash t := by
    simp only [answered,refused,eq,List.filterMap_append,List.mem_append] at old ⊢
    tauto
  have batch (t : SavedOn V) (i : String) (xs : List (FittedPattern V × String × FitReply))
      (h : hash ∈ answered id c.textHash t) :
      hash ∈ answered id c.textHash (xs.foldl (recordFit c i) t) := by
    induction xs generalizing t with
    | nil => exact h
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih
      exact answeredPersists c t id hash _ h
  obtain ⟨suffix,eq⟩ := applyPrefix c s a v
  exact more _ suffix eq.symm
theorem batchAnswered (s : SavedOn V) (id : String) (p : FittedPattern V)
    (q : String) (d : FitReply) (named : askable c s id p) (good : (note p q p.judge d).independent ∧ mayJudge c s p.patternHash p.judge)
    (xs : List (FittedPattern V × String × FitReply)) :
    p.patternHash ∈ answered id c.textHash
      (apply c s (.fitRow id) (.fit ((p,q,d) :: xs))) := by
  simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons]
  have keep (t : SavedOn V) (old : p.patternHash ∈ answered id c.textHash t) :
      p.patternHash ∈ answered id c.textHash (xs.foldl (recordFit c id) t) := by
    induction xs generalizing t with
    | nil => exact old
    | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih _ (answeredPersists c t id _ _ old)
  exact keep _ (afterFit c s id p named q d good)


theorem fitKeeps (s : SavedOn V) (id : String) (xs : List (FittedPattern V × String × FitReply)) :
    (xs.foldl (recordFit c id) s).mission = s.mission := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,ih]; rfl

theorem goalStable (s : SavedOn V) (a : Action) (v : VerdictOn V) (i : String)
    (ordinary : ¬ reviewMove a v)
    (no : ¬ ∃ b omitted said found covered words, (apply c s a v).trail = s.trail ++ [.typing b omitted said found covered words] ∧
      b.before.id = i ∧ b.observation.verdict = .adequate) :
    (apply c s a v).mission.wantOf i = s.mission.wantOf i := by
  cases a <;> cases v <;> dsimp only [apply] at no ⊢ <;> try rfl
  all_goals try exact (ordinary trivial).elim
  · split
    · rfl
    · rw [fitKeeps]
  · split <;> rfl
  · split
    · rename_i id k p q receipt d omitted words typingJudge h
      split
      · rename_i valid
        by_cases yes : (typingRead d (omitted ∪ missing s id p)).1 = .adequate
        · rw [dif_pos h,if_pos valid,yes] at no
          rw [yes]
          have diff : h.choose.hole.id ≠ i := by
            intro eq
            exact no ⟨LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate typingJudge,
              omitted,d,_,_,words,rfl,eq,rfl⟩
          change Function.update s.mission.wantOf h.choose.hole.id p.square.thenYields i = s.mission.wantOf i
          exact Function.update_of_ne (Ne.symm diff) _ _
        · simp [LifecycleFirstFit.write,yes]
      · rfl
    · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · split
          · unfold restoreCompleted
            have goals (es : List (SplitEntry V)) (t : SavedOn V) :
                (es.foldr (fun e z => if e.active then LifecycleSplit.restoreRows z e.proposal else z) t).mission.wantOf =
                t.mission.wantOf := by
              induction es with
              | nil => rfl
              | cons e es ih =>
                rw [List.foldr_cons]
                split
                · unfold LifecycleSplit.restoreRows
                  split <;> exact ih
                · exact ih
            rw [goals]; rfl
          · rfl
        · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

  · split <;> rfl

def click (s : SavedOn V) (v : VerdictOn V) : SavedOn V := apply c s (choose c s) v

def next (s : SavedOn V) (v : VerdictOn V) : ViewOn V :=
  publish c s (choose c s) v

theorem writes (s : SavedOn V) (id : String) (moves : List (MoveFor V))
    (chosen : choose c s = .writePattern id) :
    (next c s (.supply moves)).library = keys ((additions c s id moves).map Draft.pattern) ++ c.library ∧
    click c s (.supply moves) = {s with trail := s.trail ++ supplyTrail c s id moves} := by
  simp [click,next,chosen,apply,publish,drafts,keys,Draft.listing,Function.comp_def,key]

theorem writerRecorded (s : SavedOn V) (id : String) (moves : List (MoveFor V)) (d : Draft V)
    (h : d ∈ additions c s id moves) :
    writtenBy d.pattern.patternHash d.writer (apply c s (.writePattern id) (.supply moves)).trail = true := by
  have ok : additions c s id moves ≠ [] := by intro e; rw [e] at h; contradiction
  have named : (key d.pattern,d.writer) ∈ authors (additions c s id moves) := List.mem_map.mpr ⟨_,h,rfl⟩
  unfold writtenBy
  apply List.any_eq_true.mpr
  refine ⟨.written id c.textHash (authors (additions c s id moves)),by simp [apply,supplyTrail,ok],?_⟩
  exact List.any_eq_true.mpr ⟨_,named,by simp [key]⟩

theorem copyRefused (s : SavedOn V) (id : String) (moves : List (MoveFor V)) (d : Draft V)
    (h : .newPattern d ∈ moves) (old : copied c d) :
    d.listing ∉ (drafts c s (.writePattern id) (.supply moves)).map Draft.listing ∧
    .rejected (.writePattern id) .copy (.supply (copies c moves)) ∈
      (apply c s (.writePattern id) (.supply moves)).trail ∧
    citation d.pattern ∈ copies c moves := by
  have found : citation d.pattern ∈ copies c moves :=
    List.mem_filterMap.mpr ⟨_,h,by simp [old]⟩
  have nonempty : copies c moves ≠ [] := by intro e; rw [e] at found; contradiction
  refine ⟨?_,?_,found⟩
  · intro inList
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp inList
    obtain ⟨m,_,e⟩ := List.mem_filterMap.mp hu
    cases m <;> try contradiction
    dsimp only at e
    split at e
    · rename_i ok
      cases e
      have same := congrArg Listing.parts eq
      change u.parts = d.parts at same
      exact ok.2.2.2.2.1 (by rw [copied,same]; exact old)
    · contradiction
  · by_cases ready : additions c s id moves = [] <;> simp [apply,supplyTrail,nonempty,ready]

theorem noRestoredFit (s : SavedOn V) (id : String) (moves : List (MoveFor V))
    (chosen : choose c s = .writePattern id) (r : Row)
    (rowId : r.hole.id = id) (empty : fitsInHand c s r = []) :
    fitsInHand (next c s (.supply moves)) s r = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  have none := List.filterMap_eq_nil_iff.mp empty e he
  cases e <;> try rfl
  rename_i f d comparison
  cases d <;> try rfl
  dsimp only at none ⊢
  by_cases good : f.positive ∧ mayJudge (next c s (.supply moves)) s f.cited.hash f.judge
  case neg => simp only [if_neg good,ite_self]
  rw [if_neg]
  rintro ⟨p,eq,listed,valid,ok⟩
  have held : EntryOn.fitted (note p f.statement f.judge f.judgment) .fits comparison ∈ s.trail := eq.symm ▸ he
  have name := listed.2.2
  rw [(writes c s id moves chosen).1] at name
  rcases List.mem_append.mp name with newly|old
  · obtain ⟨u,hu,same⟩ := List.mem_map.mp newly
    obtain ⟨d,hd,eqp⟩ := List.mem_map.mp hu
    obtain ⟨m,_,h⟩ := List.mem_filterMap.mp hd
    cases m <;> try contradiction
    dsimp only at h
    split at h
    · rename_i useful
      have ez := Option.some.inj h
      subst d
      subst u
      have used : p.patternHash ∈ answered id c.textHash s := by
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨_,held,by rw [← eq] at good; simp [next,note,citation,listed.1,rowId,listed.2.1] at good ⊢; tauto⟩
      exact useful.2.2.2.1 ((Prod.mk.inj same).2.symm ▸ (useful.1.symm ▸ used))
    · contradiction
  · have prior : listedPattern c r.hole.id p := ⟨listed.1,listed.2.1,old⟩
    have yes : ∃ t : FittedPattern V, note t f.statement f.judge f.judgment = f ∧ listedPattern c r.hole.id t ∧
        t.patternHash ∉ refused r.hole.id c.textHash s ∧
        EligibleIndex c.text s.mission (judgments s.trail) (single t) (only t) r := ⟨p,eq,prior,valid,ok⟩
    have permitted : mayJudge c s f.cited.hash f.judge := by
      have h := good.2
      simp [mayJudge,listedWriter,next,publish] at h ⊢
      exact ⟨h.1.2,h.2⟩
    rw [if_pos yes,if_pos ⟨good.1,permitted⟩] at none
    contradiction


theorem nextFit (s : SavedOn V) (id : String) (moves : List (MoveFor V))
    (chosen : choose c s = .writePattern id) (made : additions c s id moves ≠ []) (r : Row)
    (rowId : r.hole.id = id) (empty : fitsInHand c s r = [])
    (openWrite : ¬ closed s id c.textHash .write) :
    offer (next c s (.supply moves)) (click c s (.supply moves)) r = [.fitRow id] := by
  let d := next c s (.supply moves)
  let t := click c s (.supply moves)
  have none : fitsInHand d s r = [] := noRestoredFit c s id moves chosen r rowId empty
  have hist : t.trail = s.trail ++ supplyTrail c s id moves :=
    congrArg SavedOn.trail (writes c s id moves chosen).2
  have permit (hash j : String) : mayJudge d t hash j = mayJudge d s hash j := by
    apply Bool.eq_iff_iff.mpr
    by_cases old : copies c moves = []
    all_goals
      simp [mayJudge,listedWriter,writtenBy,hist,supplyTrail,made,old,authors,d,next,publish,chosen,drafts,Draft.listing]
      tauto
  have eq : fitsInHand d t r = fitsInHand d s r := by
    have denied : refused r.hole.id d.textHash t = refused r.hole.id d.textHash s := by
      by_cases old : copies c moves = [] <;> simp [refused,hist,supplyTrail,made,old]
    have paper : judgments t.trail = judgments s.trail := by
      by_cases old : copies c moves = [] <;> simp [judgments,hist,supplyTrail,made,old]
    have rows : t.mission = s.mission := by rw [show t = _ from (writes c s id moves chosen).2]
    unfold fitsInHand
    rw [denied,paper,rows]
    simp only [permit,hist,List.filterMap_append]
    by_cases old : copies c moves = [] <;> simp [supplyTrail,made,old]
  change offer d t r = _
  rw [offer,show typingKeys d t r = [] by simp [typingKeys,eq,none],if_neg (noFull d t r (eq.trans none))]
  by_cases old : copies c moves = []
  all_goals
    simp [closed] at openWrite
    simp [needsWrite,hist,supplyTrail,made,old,rowId,d,next,publish,openWrite]

theorem clickTyping {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (chosen : choose c s = .typeHole r.hole.id (key p))
    (full : missing s r.hole.id p = ∅ := by exact oneComparison ok) :
    let result := LifecycleFirstFit.write ok (fun _ => q) receipt d
    click c s (.typing p q receipt d) =
      ⟨result.1, s.trail ++ result.2.map (fun b => .typing b),s.splits,s.current⟩ := by
  rw [click, chosen]
  exact applyTyping c q receipt d named ok full

theorem afterInadequate {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r) :
    p.patternHash ∈ refused r.hole.id c.textHash
      (apply c s (.typeHole r.hole.id (key p)) (.typing p q receipt .inadequate)) := by
  rw [applyTypingWith c q receipt .inadequate ∅ named ok,if_pos (Finset.empty_subset _)]
  simp [typingRead,refused,LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,only,single,named.1.2.1]

theorem clickPattern {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (chosen : choose c s = .typeHole r.hole.id (key p))
    (full : missing s r.hole.id p = ∅ := by exact oneComparison ok) :
    let b := LifecycleFirstFit.breadcrumb r p (fun _ => q) receipt d
    b.Valid ∧ b.observation.pattern = some (p.patternId,p.patternHash) ∧
      (click c s (.typing p q receipt d)).trail = s.trail ++ [.typing b] := by
  rw [clickTyping c q receipt d named ok chosen full]
  exact ⟨LifecycleFirstFit.validWrite ok _ _ _,rfl,rfl⟩

theorem fillKeeps (s : SavedOn V) (wf : LifecycleFirstFit.DistinctGoals s.mission)
    (r : Row) (e : EntryOn V) (source : Row) (listed : source ∈ s.mission.rows)
    (scope : source.scope = .inScope) (key : r.hole.id = source.hole.id) :
    LifecycleFirstFit.DistinctGoals (writeFill s r e).mission := by
  let f (t : Row) := if t.hole.id = r.hole.id then r else t
  intro t ht st u hu su ne
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  change s.mission.wantOf (f x).hole.id ≠ s.mission.wantOf (f y).hole.id
  change f x ≠ f y at ne
  by_cases ex : x.hole.id = r.hole.id <;> by_cases ey : y.hole.id = r.hole.id
  · exact (ne (by simp [f,ex,ey])).elim
  · simp [f,ex,ey] at ne ⊢
    rw [key] at ey ⊢
    exact wf source listed scope y hy (by simpa [f,ey,key] using su) (fun h => ey (congrArg (·.hole.id) h.symm))
  · simp [f,ex,ey] at ne ⊢
    rw [key] at ex ⊢
    exact wf x hx (by simpa [f,ex,key] using st) source listed scope (fun h => ex (congrArg (·.hole.id) h))
  · simp [f,ex,ey] at ne ⊢
    exact wf x hx (by simpa [f,ex] using st) y hy (by simpa [f,ey] using su) ne

theorem choiceDoesNotReview (s : SavedOn V) (v : VerdictOn V)
    (plain : v.plain := by simp [VerdictOn.plain]) :
    ¬ reviewMove (choose c s) v := by
  rw [choose_eq]
  split
  · cases v <;> simp [reviewMove]
  · have mem := (best c s).property
    generalize (best c s).val = a at mem ⊢
    cases a <;> cases v <;> try simp [reviewMove,VerdictOn.plain] at plain ⊢
    simp only [actions,menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap,reduceCtorEq,false_or] at mem
    obtain ⟨r,_,mem⟩ := mem
    unfold offer at mem
    split_ifs at mem <;> simp at mem

theorem clickKeeps (s : SavedOn V) (wf : LifecycleFirstFit.DistinctGoals s.mission) (empty : s.splits = [])
    (v : VerdictOn V) (plain : v.plain := by simp [VerdictOn.plain]) : LifecycleFirstFit.DistinctGoals (click c s v).mission := by
  unfold click
  have allowed := choiceDoesNotReview c s v plain
  generalize choose c s = act at allowed ⊢
  cases act <;> cases v <;> simp only [apply, LifecycleSplit.noRepeated _ _ _ empty, false_or] <;> try exact wf
  all_goals try exact (plain : False).elim
  all_goals try exact (allowed trivial).elim
  · split
    · exact wf
    · rename_i h
      rw [fitKeeps]; exact wf
  · split <;> exact wf
  · split
    · rename_i h
      split
      · exact LifecycleFirstFit.keepsGoals h.choose_spec.1 _ _ wf _
      · exact wf
    · split <;> exact wf
  · split
    · exact wf
    split
    · exact wf
    · split
      · rename_i r hr ok
        split
        · rw [LifecycleSplit.restoreEmpty _ (by exact empty)]
          apply fillKeeps _ wf _ _ r ok.1.1.1 ok.1.1.2
          rfl
        · apply fillKeeps _ wf _ _ r ok.1.1.1 ok.1.1.2
          rfl
      · exact wf
  · split
    · exact wf
    split
    · exact wf
    · split
      · rename_i r hr ok
        exact fillKeeps _ wf _ _ r ok.1.1.1 ok.1.1.2 rfl
      · exact wf

  · split <;> exact wf

/-- A typing can drop a wanted fact only if it was held. An outstanding
untyped row could not have been the settled witness for an earlier credit. -/
theorem holdsAfterTyping {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (q receipt : String) :
    finish s ⊆ (LifecycleFirstFit.facts (LifecycleFirstFit.write ok (fun _ => q) receipt .adequate).1).holds := by
  let m := (LifecycleFirstFit.write ok (fun _ => q) receipt .adequate).1
  let f := LifecycleFirstFit.replaceRow r (LifecycleFirstFit.breadcrumb r p (fun _ => q) receipt .adequate)
  have rowId (u : Row) : (f u).hole.id = u.hole.id := by
    by_cases id : u.hole.id = r.hole.id <;> simp [f,LifecycleFirstFit.replaceRow,id,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have keep (u : Row) (hu : u ∈ s.mission.rows) (id : u.hole.id ≠ r.hole.id) : u ∈ m.rows :=
    List.mem_map.mpr ⟨u,hu,by simp [LifecycleFirstFit.replaceRow,id]⟩
  have other (u : Row) (hu : u ∈ s.mission.rows) (h : credited s.mission u) : u.hole.id ≠ r.hole.id :=
    fun eq => ok.fit.2.1 (ok.unique u hu eq ▸ creditFilled _ _ h)
  have goal (i : String) (ne : i ≠ r.hole.id) : m.wantOf i = s.mission.wantOf i :=
    Function.update_of_ne ne _ _
  let both := fun u => credited s.mission u ∧ credited m u
  have step (t : Row) (filled : LifecycleHoleContext.Filled t) (h : supports s.mission both t) : both t := by
    have old : supports s.mission (credited s.mission) t := by
      intro i hi
      obtain ⟨u,hu,id,why⟩ := h i hi
      refine ⟨u,hu,id,why.imp And.left fun z => ⟨z.1,fun v hv => ?_⟩⟩
      rcases z.2 v hv with a|⟨w,hw,c,want⟩
      · exact .inl a
      · exact .inr ⟨w,hw,c.1,want⟩
    refine ⟨creditRule _ _ filled old,creditRule _ _ filled ?_⟩
    intro i hi
    obtain ⟨u,hu,id,why⟩ := h i hi
    rcases why with done|⟨ne,held⟩
    · exact ⟨u,keep u hu (other u hu done.1),id,.inl done.2⟩
    have diff : i ≠ r.hole.id := by
      intro eq
      apply ok.fit.2.2.2.2.1
      rw [← eq]
      intro v hv
      apply factsHeld.mpr
      rcases held v hv with a|⟨w,hw,c,want⟩
      · exact .inl a
      · exact .inr ⟨w,hw,c.1,want⟩
    refine ⟨f u,List.mem_map_of_mem hu,(rowId u).trans id,.inr ?_⟩
    rw [goal i diff]
    refine ⟨ne,fun v hv => ?_⟩
    rcases held v hv with a|⟨w,hw,c,want⟩
    · exact .inl a
    · exact .inr ⟨w,keep w hw (other w hw c.1),c.2,by rw [goal _ (other w hw c.1)]; exact want⟩
  intro v hv
  apply factsHeld.mpr
  rcases factsHeld.mp hv with h|⟨t,ht,cr,w⟩
  · exact .inl h
  · exact .inr ⟨t,keep t ht (other t ht cr),(cr both step).2,by rw [goal _ (other t ht cr)]; exact w⟩

def due (s : SavedOn V) (v : V) :=
  v ∈ finish s ∨ ∃ r ∈ s.mission.rows, r.scope = .inScope ∧ v ∈ s.mission.wantOf r.hole.id

theorem dueIff (s : SavedOn V) (v : V) :
    due s v ↔ v ∈ s.mission.stated.holds ∨ ∃ r ∈ s.mission.rows, r.scope = .inScope ∧ v ∈ s.mission.wantOf r.hole.id := by
  constructor
  · rintro (h|h)
    · rcases factsHeld.mp h with a|⟨r,hr,cr,w⟩
      · exact .inl a
      · exact .inr ⟨r,hr,(creditFilled _ _ cr).1,w⟩
    · exact .inr h
  · exact Or.imp (fun h => factsHeld.mpr (.inl h)) id

theorem _root_.DarkTower.WarMachine.LifecycleSplit.restoredDue (s : SavedOn V) (p : LifecycleSplit.Proposal V) (x : V)
    (old : due s x) : due (LifecycleSplit.restoreRows s p) x := by
  rcases old with h|⟨r,hr,sc,w⟩
  · exact .inl (LifecycleSplit.keptFacts s p h)
  · unfold LifecycleSplit.restoreRows
    split
    · refine .inr ⟨LifecycleSplit.joined s p r,List.mem_cons_of_mem _ (List.mem_map_of_mem hr),?_,?_⟩
      · unfold LifecycleSplit.joined; split <;> exact sc
      · unfold LifecycleSplit.joined; split <;> exact w
    · exact .inr ⟨r,hr,sc,w⟩

open LifecycleSplit (Ledger Proposal split restoreCompleted restoredDue install goals child replace route listed unchanged) in
theorem _root_.DarkTower.WarMachine.LifecycleSplit.restoreDue (s : SavedOn V) (x : V) (old : due s x) :
    due (restoreCompleted s) x := by
  unfold restoreCompleted
  induction s.splits with
  | nil => exact old
  | cons e es ih =>
    rw [List.foldr_cons]
    split
    · exact restoredDue _ _ _ ih
    · exact ih

open LifecycleSplit (Ledger Proposal split restoreCompleted restoreDue install goals child replace route listed unchanged) in
theorem _root_.DarkTower.WarMachine.LifecycleSplit.splitDue (l : Ledger V) (p : Proposal V) (x : V)
    (old : LifecycleClick.due l.saved x) : LifecycleClick.due (split l p).saved x := by
  rw [split]
  split
  · rename_i ok
    apply restoreDue
    rw [LifecycleClick.dueIff] at old ⊢
    rcases old with h|⟨r,hr,sc,w⟩
    · exact .inl h
    · by_cases eq : r.hole.id = p.parent.hole.id
      · obtain ⟨a,ha,goal⟩ := ok.1.covers x (eq ▸ w)
        refine .inr ⟨child p a,List.mem_flatMap.mpr ⟨r,hr,by
          simp only [replace,if_pos eq]; exact List.mem_map_of_mem ha⟩,rfl,?_⟩
        change x ∈ goals p l.saved a.id
        rw [listed ok.1 a ha]
        exact goal
      · refine .inr ⟨route p r,List.mem_flatMap.mpr ⟨r,hr,by simp [replace,eq]⟩,sc,?_⟩
        change x ∈ goals p l.saved r.hole.id
        rw [LifecycleSplit.unchanged ok.1 r hr]
        exact w
  · exact old

theorem preservesDue (s : SavedOn V) (a : Action) (v : VerdictOn V) (x : V)
    (before : due s x) (plain : v.plain := by simp [VerdictOn.plain]) : due (apply c s a v) x := by
  rw [dueIff] at before ⊢
  cases a <;> cases v <;> dsimp only [apply] <;> try exact before
  all_goals try exact (plain : False).elim
  · split
    · exact before
    · rw [fitKeeps]; exact before
  · split <;> exact before
  · split
    · rename_i id k p q receipt d omitted words typingJudge h
      split
      · by_cases yes : (typingRead d (omitted ∪ missing s id p)).1 = .adequate
        · rw [yes]
          have ok := h.choose_spec.1
          have key := h.choose_spec.2.1
          rcases before with old|⟨u,hu,sc,w⟩
          · exact .inl old
          · by_cases same : u.hole.id = h.choose.hole.id
            · by_cases held : x ∈ finish s
              · exact (dueIff _ _).mp (.inl (holdsAfterTyping c ok q receipt held))
              · have need := acceptedCovers s id p d omitted yes
                have give := need (Finset.mem_sdiff.mpr ⟨by rw [← key,← same]; exact w,held⟩)
                refine .inr ⟨_,List.mem_map_of_mem (f := LifecycleFirstFit.replaceRow h.choose
                  (LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate)) hu,?_,?_⟩
                · change (LifecycleFirstFit.replaceRow h.choose
                    (LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate) u).scope = .inScope
                  simpa only [LifecycleFirstFit.replaceRow,if_pos same] using ok.fit.1
                · simpa [single,only,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,same,
                    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] using give
            · have sameRow : LifecycleFirstFit.replaceRow h.choose
                  (LifecycleFirstFit.breadcrumb h.choose p (fun _ => q) receipt .adequate) u = u := by
                simp only [LifecycleFirstFit.replaceRow,if_neg same]
              refine .inr ⟨u,List.mem_map.mpr ⟨u,hu,sameRow⟩,sc,?_⟩
              change x ∈ Function.update s.mission.wantOf h.choose.hole.id p.square.thenYields u.hole.id
              rw [Function.update_of_ne same]
              exact w
        · simp only [LifecycleFirstFit.write,if_neg yes]; exact before
      · exact before
    · split <;> exact before
  · split
    · exact before
    split
    · exact before
    · rename_i o ids review _ _ t find
      split
      · rename_i good
        have keep (es : List (SplitEntry V)) (b : SavedOn V) (old : due b x) :
            due (es.foldr (fun e z => if e.active then LifecycleSplit.restoreRows z e.proposal else z) b) x := by
          rw [dueIff] at old ⊢
          induction es with
          | nil => exact old
          | cons e es ih =>
            rw [List.foldr_cons]
            split
            · unfold LifecycleSplit.restoreRows
              split
              · rcases ih with h|⟨r,hr,sc,want⟩
                · exact .inl h
                · refine .inr ⟨LifecycleSplit.joined _ _ r,List.mem_cons_of_mem _ (List.mem_map_of_mem hr),?_,?_⟩
                  · unfold LifecycleSplit.joined; split <;> exact sc
                  · unfold LifecycleSplit.joined; split <;> exact want
              · exact ih
            · exact ih
        split
        · rw [← dueIff]
          apply keep
          rw [dueIff]
          rcases before with old|⟨u,hu,sc,w⟩
          · exact .inl old
          · refine .inr ⟨_,List.mem_map_of_mem hu,?_,?_⟩
            · cases (finalVerdict o review).value <;> simp [good.1.1.2] <;> split <;> simp [sc]
            · cases (finalVerdict o review).value <;> simp [writeFill] <;> split <;> simp_all
        · rcases before with old|⟨u,hu,sc,w⟩
          · exact .inl old
          · refine .inr ⟨_,List.mem_map_of_mem hu,?_,?_⟩
            · cases (finalVerdict o review).value <;> simp [good.1.1.2] <;> split <;> simp [sc]
            · cases (finalVerdict o review).value <;> simp [writeFill] <;> split <;> simp_all
      · exact before
  · split
    · exact before
    split
    · exact before
    · split
      · rename_i good
        rcases before with old|⟨u,hu,sc,w⟩
        · exact .inl old
        · refine .inr ⟨_,List.mem_map_of_mem hu,?_,?_⟩
          · split
            · exact good.1.1.2
            · exact sc
          · simp [writeFill]; split <;> simp_all
      · exact before

  · split <;> exact before
  · rename_i id name p
    unfold LifecycleSplit.reviewReply
    split
    · exact before
    split
    · exact before
    split
    · exact before
    have h := (dueIff _ _).mp (LifecycleSplit.splitDue ⟨s⟩ p x ((dueIff _ _).mpr before))
    split <;> exact h

theorem deliveredDue (s : SavedOn V) (h : delivered s = true) (x : V) (d : due s x) :
    x ∈ finish s := by
  rcases d with a|⟨r,hr,sc,w⟩
  · exact a
  exact factsHeld.mpr (sources s r hr (of_decide_eq_true (List.all_eq_true.mp h r hr) sc) w)


theorem click_total (s : SavedOn V) (v : VerdictOn V) : ∃ t, click c s v = t := ⟨_, rfl⟩

theorem done_stays (s : SavedOn V) (h : delivered s = true) (v : VerdictOn V) :
    choose c s = .done ∧ click c s v = s := by simp [click, choose_eq, h, apply]

def retryG : ℝ := 9/50 * Real.log (297/400) + 41/50 * Real.log (1353/50) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem retryScore : (direct (1/10)).expectedFreeEnergy obs attemptPolicy 0 = ↑retryG := by
  unfold direct LifecycleCostLearning.fixedDirect base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
  simp (disch := decide) [retryG, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
    LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  norm_cast
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
  ring

theorem retryOrder : stopG < retryG := by
  unfold retryG stopG
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25/41)
  have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
  rw [show (25:ℝ)/41 = (41/25)⁻¹ by norm_num, Real.log_inv] at b
  rw [show (5:ℝ)/4 = 10 / 2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow] at d
  rw [show (297:ℝ)/400 = (33/2)*(9/10)*(1/10)/2 by norm_num,
    show (1353:ℝ)/50 = (33/2)*(41/25) by norm_num,
    Real.log_div (by norm_num : (33:ℝ)/2*(9/10)*(1/10) ≠ 0) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_div one_ne_zero (by norm_num), Real.log_one]
  norm_num at d
  linarith [Real.log_two_lt_d9]

theorem zeroScore : (direct 0).expectedFreeEnergy obs attemptPolicy 0 = ↑(stopG + 7/10 * Real.log 2) := by
  unfold direct LifecycleCostLearning.fixedDirect base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
  simp (disch := decide) [stopG, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
    LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  norm_cast
  rw [show (33:ℝ)/80 = (33/2)*(1/10) / 4 by norm_num,
    show (297:ℝ)/10 = (33/2)*(9/10)*2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  ring

theorem zeroOrder : (↑stopG : EReal) < (direct 0).expectedFreeEnergy obs attemptPolicy 0 := by
  rw [zeroScore, EReal.coe_lt_coe_iff]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

open SituatedTypingChoice.Forecast (pass passing)

def clampBelief (b : ℚ) := max 0 (min 1 b)
def attemptChance (b : ℚ) := pass (clampBelief b)

theorem attemptScore (b : ℚ) :
    (direct b).expectedFreeEnergy obs attemptPolicy 0 =
      ↑(let q := attemptChance b
        q * Real.log (q * (33/8)) + (1-q) * Real.log ((1-q) * 33) -
          (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10)) : ℝ) := by
  unfold direct LifecycleCostLearning.fixedDirect LifecycleFirstStep.base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
  simp (disch := decide) [attemptChance, passing, clampBelief, attemptPrediction, M, forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
    LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  have lo : (0:ℝ) ≤ ((max 0 (min 1 b) : ℚ) : ℝ) := by exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have hi : ((max 0 (min 1 b) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  norm_cast
  push_cast at lo hi ⊢
  rw [if_pos (by linarith), if_pos (by linarith),Real.log_div one_ne_zero (by norm_num),Real.log_one]
  ring

theorem liveMonotone (current : Option LifecyclePreferenceTable.Readout) {x y : ℚ}
    (base : (current.getD LifecyclePreferenceTable.startReadout).learned = none)
    (le : x ≤ y) (ok : liveWins current x) : liveWins current y := by
  let a := attemptChance x
  let b := attemptChance y
  have limits (z : ℚ) : 1/10 ≤ attemptChance z ∧ attemptChance z ≤ 9/10 := by
    have lo : (0:ℝ) ≤ clampBelief z := by exact_mod_cast le_max_left (0:ℚ) (min 1 z)
    have hi : (clampBelief z : ℝ) ≤ 1 := by exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 z)
    rw [attemptChance, passing]
    constructor <;> linarith
  obtain ⟨al,ah⟩ : 1/10 ≤ a ∧ a ≤ 9/10 := limits _
  obtain ⟨bl,bh⟩ : 1/10 ≤ b ∧ b ≤ 9/10 := limits _
  have ab : a ≤ b := by
    have ordered : (clampBelief x : ℝ) ≤ clampBelief y := by exact_mod_cast max_le_max le_rfl (min_le_min le_rfl le)
    dsimp [a,b,attemptChance]
    rw [passing,passing]
    linarith
  have tangent (u v k : ℝ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
      u * (Real.log (v*k) - Real.log (u*k)) ≤ v - u := by
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [Real.log_mul hv.ne' hk.ne', Real.log_mul hu.ne' hk.ne',
      add_sub_add_right_eq_sub]
    simpa [mul_sub, mul_div_cancel₀ _ hu.ne'] using mul_le_mul_of_nonneg_left h hu.le
  have m := tangent a b (33/8) (by linarith) (by linarith) (by norm_num)
  have n := tangent (1-a) (1-b) 33 (by linarith) (by linarith) (by norm_num)
  let c := (current.getD LifecyclePreferenceTable.startReadout).costs
  have test (u : ℚ) : liveWins current u ↔ LifecycleCostLearning.wins c u := by
    cases current with
    | none => exact (LifecycleCostLearning.startWins _).symm
    | some t =>
      change t.learned = none at base
      rw [liveWins,LifecyclePreferenceTable.Readout.preference,base]
      exact Iff.rfl
  rw [test] at ok ⊢
  rw [LifecycleCostLearning.wins,LifecycleCostLearning.attemptCost,LifecycleCostLearning.stopCost] at ok ⊢
  change (direct _).expectedFreeEnergy _ _ _ + _ < (direct _).expectedFreeEnergy _ _ _ + _ at ok ⊢
  by_cases low : b ≤ 1/2
  · have r := Real.log_le_log (show 0 < b*(33/8) by linarith) (show b*(33/8) ≤ (1-b)*33 by linarith)
    apply lt_of_le_of_lt _ ok
    apply add_le_add_left
    rw [attemptScore,attemptScore,EReal.coe_le_coe_iff]
    dsimp only
    change b * _ + (1-b) * _ - _ ≤ a * _ + (1-a) * _ - _
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ab) (sub_nonpos.mpr r)]
  have fit : (direct y).expectedFreeEnergy obs attemptPolicy 0 ≤
        (direct (1/2)).expectedFreeEnergy obs attemptPolicy 0 := by
    rw [attemptScore,attemptScore,EReal.coe_le_coe_iff]
    dsimp only
    change b * _ + (1-b) * _ - _ ≤ attemptChance (1/2) * _ + (1-attemptChance (1/2)) * _ - _
    rw [show attemptChance (1/2) = 1/2 by norm_num [attemptChance,passing,clampBelief]]
    rw [show b*(33/8) = (1/2*(33/8))*(2*b) by ring, show (1-b)*33 = (1/2*33)*(2*(1-b)) by ring,
      Real.log_mul (x := 1/2*(33/8)) (by norm_num) (by linarith),
      Real.log_mul (x := 1/2*33) (by norm_num) (by linarith),show (1:ℝ)-1/2 = 1/2 by ring]
    have lowLog : Real.log (1/2*33) = Real.log (1/2*(33/8)) + 3 * Real.log 2 := by
      rw [show (1:ℝ)/2*33 = (1/2*(33/8))*2^3 by ring, Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
      norm_num
    rw [lowLog]
    have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 2*b by linarith)) (show 0 ≤ b by linarith)
    have v := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 2*(1-b) by linarith)) (show 0 ≤ 1-b by linarith)
    nlinarith [Real.log_two_gt_d9, mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr (le_of_not_ge low)),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge low)) (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  apply lt_of_le_of_lt (add_le_add_left fit _)
  have h := LifecycleCostLearning.halfWins c
  rw [LifecycleCostLearning.wins,LifecycleCostLearning.attemptCost,LifecycleCostLearning.stopCost] at h
  exact h

theorem monotoneWin {x y : ℚ} (le : x ≤ y) (ok : wins x) : wins y :=
  liveMonotone none rfl le ok

@[simp] theorem losesRetry : ¬ wins (1/10) := by
  have h := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at h
  change (base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at h
  rw [wins,retryScore,show direct provisional.adequacy = base provisional from half,h,EReal.coe_lt_coe_iff]
  exact not_lt_of_ge retryOrder.le

@[simp] theorem losesRetryInv : ¬ wins 10⁻¹ := by simpa [one_div] using losesRetry

def Wins (s : SavedOn V) (a : Action) (g : ℝ) : Prop :=
  choose c s = a ∧ G c s (idle c s) = ↑stopG ∧ g < stopG ∧
  ∀ w : Work c s, w.val = a → G c s w = ↑g

theorem two (s : SavedOn V) (a : Action) (h : delivered s = false)
    (ha : actions c s = {a, .stop}) (hc : channel a = .attempt)
    (hp : prior s a = 1/2) :
    Wins c s a typeG := by
  let w : Work c s := ⟨a, by simp [ha]⟩
  have stop : G c s (idle c s) = ↑stopG := by
    rw [directG, show prior s (idle c s).val = 1/2 from rfl, half]
    rw [← (LifecycleFirstStep.scores Example.single).2, LifecycleFirstStep.projection]
    rfl
  have work (u : Work c s) (hu : u.val = a) : G c s u = ↑typeG := by
    rw [directG, hu, hc]
    rw [hp, half, ← (LifecycleFirstStep.scores Example.single).1, LifecycleFirstStep.projection]
    rfl
  have lt := LifecycleFirstStep.order
  refine ⟨chooses c s h w ?_, stop, lt, work⟩
  intro u ne
  have eq : u = idle c s := by
    apply Subtype.ext
    have mem := Eq.mp (congrArg (fun t : Finset Action => u.val ∈ t) ha) u.property
    exact (Finset.mem_insert.mp mem).resolve_left (fun e => ne (Subtype.ext e)) |> Finset.mem_singleton.mp
  rw [eq, stop, work w rfl, EReal.coe_lt_coe_iff]
  exact lt

theorem freshWins (s : SavedOn V) (a b : Action) (h : delivered s = false)
    (ha : actions c s = {a,b,.stop}) (ca : channel a = .attempt) (cb : channel b = .attempt)
    (pa : prior s a = 1/2) (pb : prior s b = 1/10) : choose c s = a := by
  let w : Work c s := ⟨a, by simp [ha]⟩
  apply chooses c s h w
  intro u ne
  have mem : u.val = b ∨ u.val = .stop := by simpa [ha,show u.val ≠ a from fun e => ne (Subtype.ext e)] using u.property
  rw [directG, directG, show w.val = a from rfl, ca, pa, half,
    show (fun _ => SliceAction.attempt) = attemptPolicy from rfl]
  have t : (base provisional).expectedFreeEnergy obs attemptPolicy 0 = ↑typeG := by
    rw [← (LifecycleFirstStep.scores Example.single).1, LifecycleFirstStep.projection]; rfl
  rw [t]
  rcases mem with e|e
  · rw [e,cb,pb,show (fun _ => SliceAction.attempt) = attemptPolicy from rfl, retryScore]
    exact EReal.coe_lt_coe_iff.mpr (LifecycleFirstStep.order.trans retryOrder)
  · rw [e, show prior s .stop = 1/2 from rfl, half]
    have tStop : (base provisional).expectedFreeEnergy obs returnPolicy 0 = ↑stopG := by
      rw [← (LifecycleFirstStep.scores Example.single).2, LifecycleFirstStep.projection]; rfl
    rw [show (fun _ => channel .stop) = returnPolicy from rfl, tStop]
    exact EReal.coe_lt_coe_iff.mpr LifecycleFirstStep.order

def state (x : StartInput) (k : HoleTyping) (b : ℚ) (l : List Entry) : Saved :=
  ⟨{ start x with
      rows := [{ row x with hole := { (row x).hole with typing := k }, belief := some b }]
      wantOf := if k = .untyped then (start x).wantOf else Function.update (start x).wantOf "initial" {()} }, l,[],none⟩

theorem fillChoice (c : View) (x : StartInput) (q : String) (b : ℚ) (l : List Entry) (h : b = 1/2) :
    Wins c (state x (.typed q) b l) (.attemptFill "initial") typeG := by
  refine two c _ _ ?_ ?_ rfl ?_
  · simp [delivered, settled, LifecycleFirstFit.facts, creditedRows, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]
  · simp [actions, menu, settled, LifecycleFirstFit.facts, creditedRows, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start, CanWork, canFill, Available]
    exact Finset.pair_comm _ _
  · simp [prior, state, row, h]

def evidence (v : ObservationValue) : HoleObservation :=
  { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with holeId := "initial", value := v }

/-- The synthetic mission says "Name required." The only fact is cited
as the obstacle, and the reader supplies the statement for its THEN. -/
def passage := "Name required."

def patternOn (x : StartInput) (v : V) : FittedPattern V where
  patternId := "name"
  patternHash := "name-v1"
  reading := x.text
  rowId := "initial"
  square := ⟨∅,{v},∅,{v},∅,1,zero_le_one,le_rfl⟩
  cite _ _ := ⟨0,14⟩
  fitter := "author"
  judge := "judge"
  tension _ _ _ := True
  ground _ _ _ _ := True
  result _ _ _ _ _ := True

def pattern (x : StartInput) := patternOn x ()

def catalogue (x : StartInput) : Catalogue Unit := single (pattern x)
/-- The synthetic listings used by the examples. -/
def sampleParts : PatternParts := ⟨"work is open","the name is missing","a name is needed","name it"⟩
def samples (ks : List (String × String)) := ks.map fun k => Listing.mk k sampleParts none
@[simp] theorem sampleKeys (ks : List (String × String)) : (samples ks).map Listing.key = ks := by
  simp [samples,Function.comp_def]
def seen (x : StartInput) : View := ⟨passage,x.text.contentHash,samples (keys [pattern x])⟩
def proposal (x : StartInput) (q : String) (v : TypingVerdict) : Verdict :=
  VerdictOn.typing (pattern x) q "adequacy-review" v

def judge (x : StartInput) (q : String) (v : TypingVerdict) :=
  LifecycleFirstFit.breadcrumb (row x) (pattern x) (fun _ => q) "adequacy-review" v

theorem eligible (x : StartInput) (l : List Entry)
    (fresh : LifecycleFirstFit.openQuestion (pattern x) (judgments l)) :
    EligibleIndex passage (start x) (judgments l) (catalogue x) ⟨0,by simp [catalogue,single]⟩ (row x) := by
  have cited : LifecycleFirstFit.Cited passage (row x) (pattern x) := by
    refine ⟨rfl,rfl,?_,by simp [pattern, patternOn],by simp [pattern, patternOn],by simp [pattern, patternOn]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ passage.utf8ByteSize
    decide +kernel
  have fit := (LifecycleFirstFit.start_has_fit x (pattern x) cited
    ⟨⟨(),by simp [pattern, patternOn]⟩,trivial,trivial,trivial⟩).1
  have out : ¬ (start x).wantOf (row x).hole.id ⊆ (LifecycleFirstFit.facts (start x)).holds := by
    rw [LifecycleFirstFit.facts,freeFacts _ (by simp [start,row])]
    exact fit.2.2.2.2.1
  have fit' := LifecycleFirstFit.openRow x cited out fit.2.2.2.2.2
  exact ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,fit',
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,out,fresh,fun t ht _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim⟩

theorem newText (c : ViewOn V) (s : SavedOn V) (r : Row)
    (different : ∀ i f t stamp, EntryOn.noneFits i c.textHash f t stamp ∉ s.trail)
    (fresh : ∀ (f : FitNote V) comparison, EntryOn.fitted f .fits comparison ∈ s.trail → f.cited.textHash ≠ c.textHash)
    (openWrite : ¬ closed s r.hole.id c.textHash .write) :
    offer c s r = [.fitRow r.hole.id] := by
  have clear (l : List (EntryOn V)) (h : ∀ i f t stamp, EntryOn.noneFits i c.textHash f t stamp ∉ l) :
      needsWrite r.hole.id c.textHash l = false := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have tail := ih fun i f t stamp he => h i f t stamp (List.mem_cons_of_mem _ he)
      cases e <;> simp [needsWrite,tail]
      rename_i i hash f t stamp
      intro _ eq
      subst hash
      exact h i f t stamp (List.mem_cons_self)
  have noFits : fitsInHand c s r = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    cases e <;> try rfl
    rename_i f d comparison
    cases d <;> try rfl
    dsimp only
    rw [if_neg]
    rintro ⟨p,h,listed,_⟩
    exact fresh f _ he ((congrArg (fun z => z.cited.textHash) h).symm.trans listed.2.1)
  rw [offer,show typingKeys c s r = [] by simp [typingKeys,noFits],if_neg (noFull c s r noFits),clear s.trail.reverse (by simpa using different)]
  simp [-closed,openWrite]

theorem priorRefusal (x y : StartInput) (q : String) :
    let t := state x .untyped (1/2) [.typing (judge x q .inadequate)]
    typingBelief (resume y (some t)) "initial" =
      (if x.text.contentHash = y.text.contentHash then 1/10 else provisional.adequacy) := by
  by_cases same : x.text.contentHash = y.text.contentHash <;>
    by_cases path : x.text.source.path = y.text.source.path <;>
    norm_num [path,typingBelief,resume,resumeOn,refresh,reanchor,state,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,patternOn,row,provisional,same,
      LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide]

theorem refusedOnNewText (x y : StartInput) (q : String) :
    let t := state x .untyped (1/2) [.typing (judge x q .inadequate)]
    let u := resume y (some t)
    typingBelief {u with trail := u.trail ++ [.typing (judge y q .inadequate)]} "initial" = 1/10 := by
  by_cases same : x.text.contentHash = y.text.contentHash <;>
    by_cases path : x.text.source.path = y.text.source.path <;>
    norm_num [path,typingBelief,resume,resumeOn,refresh,reanchor,state,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,patternOn,row,provisional,same,
      LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide]

theorem returnsToText (x y : StartInput) (q : String) :
    let t := state x .untyped (1/2) [.typing (judge x q .inadequate),.typing (judge y q .adequate)]
    x.text.contentHash ≠ y.text.contentHash →
    typingBelief (resume x (some (resume y (some t)))) "initial" = 1/10 := by
  dsimp only
  intro different
  norm_num [typingBelief,resume,resumeOn,refresh,reanchor,state,judge,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,patternOn,row,provisional,different,
    Ne.symm different,LifecycleTurn.Examples.instrument, show TypingVerdict.inadequate ≠ .adequate by decide]

theorem resetQuestion (p : FittedPattern V) (s : SavedOn V)
    (new : ∀ b ∈ judgments s.trail, b.observation.evidence.artifactRevision ≠ p.reading.contentHash) :
    LifecycleFirstFit.openQuestion p (judgments s.trail) := by
  unfold LifecycleFirstFit.openQuestion
  rw [List.find?_eq_none.mpr]
  · simp
  intro b hb
  simp only [decide_eq_true_eq]
  exact fun eq => new b (List.mem_reverse.mp hb) (congrArg Prod.snd (congrArg Prod.snd eq))

theorem resetRefusal (s : SavedOn V) (id hash : String)
    (old : ∀ b ∈ judgments s.trail, b.observation.evidence.artifactRevision ≠ hash)
    (fits : ∀ f d comparison, EntryOn.fitted f d comparison ∈ s.trail → f.cited.textHash ≠ hash) :
    answered id hash s = [] := by
  unfold answered refused
  rw [List.filterMap_eq_nil_iff.mpr, List.filterMap_eq_nil_iff.mpr]
  · rfl
  · intro e he
    cases e <;> try rfl
    rename_i f d comparison
    cases d <;> try rfl
    simp [fits f _ _ he]
  · intro e he
    cases e <;> try rfl
    · rename_i b omitted said found covered words reviewer
      have h := old b (List.mem_filterMap.mpr ⟨_,he,rfl⟩)
      simp [h]
    · rename_i f d comparison
      simp [fits f d _ he]

theorem oldFitExcluded (c : ViewOn V) (s : SavedOn V) (r : Row) (p : FittedPattern V)
    (changed : r.hole.place.reading.contentHash ≠ p.reading.contentHash) :
    ¬ EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r :=
  fun ok => changed ok.fit.2.2.1.1

theorem askChoice (c : View) (x : StartInput) (l : List Entry) (a : Action)
    (one : offer c (state x .untyped (1/2) l) (row x) = [a])
    (channelA : channel a = .attempt) (priorA : prior (state x .untyped (1/2) l) a = 1/2) :
    Wins c (state x .untyped (1/2) l) a typeG := by
  have h := two c (state x .untyped (1/2) l) a (by simp [delivered, settled, LifecycleFirstFit.facts, creditedRows, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start])
    (by simp [actions, menu, settled, LifecycleFirstFit.facts, creditedRows, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start, CanWork, canFill, Available] at *
        exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)) channelA priorA
  exact h

theorem freshFitting (c : View) (x : StartInput) :
    choose c (resume x none) = .fitRow "initial" ∧
    (∀ k, Action.typeHole "initial" k ∉ actions c (resume x none)) ∧
    Action.writePattern "initial" ∉ actions c (resume x none) := by
  have h := askChoice c x [] (.fitRow "initial") (by simp [offer,typingKeys,fullInHand,state,needsWrite,fitsInHand,row]) rfl rfl
  exact ⟨by simpa [state,row,resume,resumeOn,fresh,freshFor,start] using h.1,by
    simp [actions,menu,offer,needsWrite,typingKeys,fitsInHand,resume,resumeOn,fresh,start,row,CanWork,canFill,Available]⟩

theorem fillClick (c : View) (x : StartInput) (q : String) (l : List Entry) (v : ObservationValue)
    (fresh : seenFill (state x (.typed q) (1/2) l) "initial" q (evidence v).artifactRevision = false) :
    click c (state x (.typed q) (1/2) l) (.fill q (evidence v)) =
      state x (if v = .passingWitness then .filled q else .typed q) (update (1/2) v)
        (l ++ [.fill q (evidence v) (1/2) (update (1/2) v)]) := by
  rw [click, (fillChoice c _ _ _ _ rfl).1]
  simp only [apply,fresh,Bool.false_eq_true,or_false,ordinaryVerdict,ordinaryAudit,and_true]
  cases v <;> simp [state, row, canFill, Available, writeFill, evidence, JudgeIndependent, prior,
    provisional, LifecycleTurn.Examples.obs, show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

/-- A low prior can remain below the resolution threshold even on a
pass. This is the write on a supplied attempt, not a claim that the
current policy offers that attempt. -/
theorem lowPass (x : StartInput) (q : String) :
    let s := state x (.typed q) (1/10) []
    let t := apply (seen x) s (.attemptFill "initial") (.fill q (evidence .passingWitness))
    prior t (.attemptFill "initial") = 1/2 ∧
    t.mission.rows.map (·.hole.typing) = [.filled q] := by
  simp [apply,state,row,canFill,Available,writeFill,evidence,JudgeIndependent,
    provisional,LifecycleTurn.Examples.obs,prior,update,LifecycleTurn.Examples.instrument,
    LifecycleSplit.repeatedRevision,restoreCompleted]
  norm_num

def fitReply (x : StartInput) (q : String) : Verdict := .fit [(pattern x,q,.fits)]
def fitted (x : StartInput) (q : String) := click (seen x) (resume x none) (fitReply x q)
def first (x : StartInput) (q : String) := click (seen x) (fitted x q) (proposal x q .adequate)
def second (x : StartInput) (q : String) := click (seen x) (first x q) (.fill q (evidence .passingWitness))

theorem freshMissing (x : StartInput) (v : V) :
    missing (fresh x v) "initial" (patternOn x v) = ∅ := by
  exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.sdiff_subset)

theorem fittedOne (x : StartInput) (q : String) :
    fitted x q = state x .untyped (1/2) [.fitted (note (pattern x) q) .fits (some ∅)] := by
  have named : listedPattern (seen x) "initial" (pattern x) := ⟨rfl,rfl,by simp [seen,keys]⟩
  rw [fitted,click,(freshFitting _ _).1]
  simp only [fitReply,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,recordFit]
  simp only [if_neg (show (pattern x).patternHash ∉ answered "initial" (seen x).textHash (resume x none) from
    by simp [answered,refused,resume,resumeOn,fresh]),if_neg (not_not.mpr named)]
  rw [show missing (resume x none) "initial" (pattern x) = ∅ from freshMissing x ()]
  rfl

theorem badFitJudges (x : StartInput) (q : String) (j : String)
    (bad : j = "" ∨ j = (pattern x).fitter) :
    let f := note (pattern x) q j
    let s := state x .untyped (1/2) [.fitted f .fits]
    fitsInHand (seen x) s (row x) = [] ∧ ¬ heldFit (seen x) s "initial" (pattern x) q := by
  have h := invalidSaved (seen x) (state x .untyped (1/2) [.fitted (note (pattern x) q j) .fits])
    (row x) (by
      intro f comparison mem
      have eq := (EntryOn.fitted.inj (List.mem_singleton.mp mem)).1
      rw [eq]
      rcases bad with rfl|rfl <;> simp [FitNote.positive,note])
  exact ⟨h.1,h.2 _ _⟩

theorem deniedThen (x : StartInput) (q words : String) :
    let d : FitReply := ⟨true,true,false,words,.fits⟩
    let s := click (seen x) (resume x none) (.fit [(pattern x,q,d)])
    s.trail = [.fitted (note (pattern x) q "judge" d) .doesNot (some ∅)] ∧ d.read.2 = true ∧
    ¬ askable (seen x) s "initial" (pattern x) ∧
    choose (seen x) s = .fitRow "initial" := by
  let d : FitReply := ⟨true,true,false,words,.fits⟩
  let l : List Entry := [.fitted (note (pattern x) q "judge" d) .doesNot (some ∅)]
  have named : askable (seen x) (resume x none) "initial" (pattern x) := by
    simp [askable,listedPattern,seen,keys,answered,refused,resume,resumeOn,fresh,pattern,patternOn]
  have h := denied (seen x) _ _ _ q d named ⟨rfl,rfl⟩ (.inr (.inr rfl))
  have eq : click (seen x) (resume x none) (.fit [(pattern x,q,d)]) = state x .untyped (1/2) l := by
    rw [click,(freshFitting _ _).1]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,
      recordFit,if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show missing (resume x none) "initial" (pattern x) = ∅ from freshMissing x ()]
    rfl
  dsimp only
  change (click (seen x) (resume x none) (.fit [(pattern x,q,d)])).trail = _ ∧ _
  rw [eq]
  refine ⟨rfl,rfl,?_,(askChoice _ _ _ _ ?_ rfl rfl).1⟩
  · rw [← eq,click,(freshFitting _ _).1]
    exact h.2.1
  · simp [offer,typingKeys,fullInHand,fitsInHand,state,l,needsWrite,row]

theorem typedChoice (x : StartInput) (q : String) :
    Wins (seen x) (fitted x q) (.typeHole "initial" (key (pattern x))) typeG := by
  rw [fittedOne]
  let l : List Entry := [.fitted (note (pattern x) q) .fits (some ∅)]
  have ok := eligible x l (by simp [LifecycleFirstFit.openQuestion,judgments,l])
  have named : heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [refused,state,l]⟩
  have win : Wins (seen x) (state x .untyped (1/2) l) (.typeHole "initial" (key (pattern x))) typeG := by
    apply askChoice _ _ _ _ _ rfl rfl
    rw [offer,oneKey _ _ _ _ (lastFit (seen x) (s := state x .untyped (1/2) l) (r := row x) named ok [] rfl (by simp)) (fullFit _ (s := state x .untyped (1/2) l) (r := row x) named ok (oneComparison (s := state x .untyped (1/2) l) ok)),if_pos (fullFit _ (s := state x .untyped (1/2) l) (r := row x) named ok (oneComparison (s := state x .untyped (1/2) l) ok))]; rfl
  exact win

/-- Moving the sole fact from HOWEVER to IF changes the saved note. -/
theorem noteAlias (x : StartInput) (q : String) :
    let p := pattern x
    let u : FittedPattern Unit := {p with
      square := {p.square with ifHolds := {()}, howeverHolds := ∅}
      cite := fun _ _ => ⟨0,14⟩}
    note p q ≠ note u q ∧
    ¬ EligibleIndex passage (start x) [] (single u) (only u) (row x) := by
  constructor
  · intro eq
    have h := (sameFacts eq).2.1
    change ({()} : Finset Unit) = ∅ at h
    simp at h
  · intro ok
    exact Finset.not_nonempty_empty ok.fit.2.2.2.2.2.1

/-- A caller can still change a predicate without changing the saved facts. -/
theorem predicateMatters (x : StartInput) (q : String) :
    let p := pattern x
    let u := {p with tension := fun _ _ _ => False}
    note p q = note u q ∧ EligibleIndex passage (start x) [] (single p) (only p) (row x) ∧
    ¬ EligibleIndex passage (start x) [] (single u) (only u) (row x) :=
  ⟨rfl,eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments]),
    fun ok => ok.fit.2.2.2.2.2.2.1⟩

theorem separateJudges (x : StartInput) (q : String) :
    let s := resume x (some (fitted x q))
    let u := {pattern x with judge := "reviewer"}
    let d := click (seen x) s (.typing u q "receipt" .adequate)
    d.trail = [.fitted (note (pattern x) q) .fits (some ∅),
      .typing (LifecycleFirstFit.breadcrumb (row x) u (fun _ => q) "receipt" .adequate)] ∧
    (note (pattern x) q).judge = "judge" ∧
    (LifecycleFirstFit.breadcrumb (row x) u (fun _ => q) "receipt" .adequate).observation.evidence.judge =
      "reviewer" := by
  let u := {pattern x with judge := "reviewer"}
  have named : heldFit (seen x) (fitted x q) "initial" u q := by
    rw [fittedOne]
    exact ⟨⟨rfl,rfl,by simp [seen,keys,u]⟩,⟨"judge",_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [refused,state]⟩
  have ok : EligibleIndex (seen x).text (fitted x q).mission (judgments (fitted x q).trail)
      (single u) (only u) (row x) := by
    rw [fittedOne]
    have h := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
    exact ⟨h.listed,h.unique,h.untyped,⟨h.fit.1,h.fit.2.1,⟨rfl,rfl,h.fit.2.2.1.2.2.1,
      by change "author" ≠ ""; decide,by change "reviewer" ≠ ""; decide,by change "reviewer" ≠ "author"; decide⟩,rfl,h.fit.2.2.2.2.1,h.fit.2.2.2.2.2⟩,h.work,h.outstanding,
      by simp [judgments,state,LifecycleFirstFit.openQuestion],h.distinct⟩
  have chosen : choose (seen x) (fitted x q) = .typeHole "initial" (key u) := (typedChoice x q).1
  have h := clickTyping (seen x) (s := fitted x q) (p := u) (r := row x) q "receipt" .adequate named ok chosen
  refine ⟨?_,rfl,rfl⟩
  rw [resume,resumeOn,refreshSame x (fitted x q) (by rw [fittedOne]; simp [state,row])]
  rw [h]
  simp only [LifecycleFirstFit.write,fittedOne]
  rfl

theorem selfJudged (x : StartInput) (q : String) :
    let s := resume x (some (fitted x q))
    let u := {pattern x with judge := (pattern x).fitter}
    click (seen x) s (.typing u q "receipt" .adequate) =
      {s with trail := s.trail ++ [.rejected (.typeHole "initial" (key u)) .noFitInHand
        (rendered u q "receipt" .adequate)]} := by
  let u := {pattern x with judge := (pattern x).fitter}
  have bad : ¬ ∃ r, EligibleIndex (seen x).text (fitted x q).mission (judgments (fitted x q).trail)
      (single u) (only u) r ∧ r.hole.id = "initial" ∧ heldFit (seen x) (fitted x q) "initial" u q ∧ key u = key (pattern x) ∧
      Option.any (fun seat => !independentSeats u.fitter seat) (none : Option String) = false :=
    fun ⟨_,ok,_⟩ => ok.fit.2.2.1.2.2.2.2.2 rfl
  have clear : u.patternHash ∉ refused "initial" (seen x).textHash (fitted x q) := by
    rw [fittedOne]
    simp [refused,state]
  rw [resume,resumeOn,refreshSame x (fitted x q) (by rw [fittedOne]; simp [state,row])]
  change click (seen x) (fitted x q) (.typing u q "receipt" .adequate) = _
  rw [click,(typedChoice x q).1]
  simp only [apply,dif_neg bad,if_neg clear]
  rfl


theorem run_two (x : StartInput) (q : String) :
    Wins (seen x) (resume x none) (.fitRow "initial") typeG ∧
    first x q = state x (.typed q) (1/2) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate)] ∧
    typingBelief (first x q) "initial" = 9/10 ∧ delivered (first x q) = false ∧
    Wins (seen x) (first x q) (.attemptFill "initial") typeG ∧
    second x q = state x (.filled q) (9/10) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] ∧ delivered (second x q) = true := by
  let l : List Entry := [.fitted (note (pattern x) q) .fits (some ∅)]
  have ok := eligible x l (by simp [LifecycleFirstFit.openQuestion,judgments,l])
  have named : heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [refused,state,l]⟩
  have win := typedChoice x q
  rw [fittedOne] at win
  have one : first x q = state x (.typed q) (1/2) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate)] := by
    rw [first,fittedOne,proposal,clickTyping (seen x) (s := state x .untyped (1/2) l) (p := pattern x) (r := row x) q "adequacy-review" .adequate named ok win.1]
    rfl
  have two : second x q = state x (.filled q) (9/10) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate),
      .fill q (evidence .passingWitness) (1/2) (9/10)] := by
    rw [second,one,fillClick _ _ _ _ _ rfl]
    norm_num [update,provisional,LifecycleTurn.Examples.instrument]
  rw [one,two]
  refine ⟨?_,rfl,?_,?_,?_,rfl,?_⟩
  · simpa [state,row,resume,resumeOn,fresh,freshFor,start] using
      askChoice (seen x) x [] (.fitRow "initial") (by simp [offer,typingKeys,fullInHand,state,needsWrite,fitsInHand,row]) rfl rfl
  · norm_num [typingBelief,state,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,pattern,patternOn,row,provisional,LifecycleTurn.Examples.instrument]
  · simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start]
  · simpa using fillChoice (seen x) x q (1/2) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate)] rfl
  · simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start]

def alternative (x : StartInput) := { pattern x with patternId := "name-alt", patternHash := "name-v2" }
def draft (x : StartInput) : Draft Unit :=
  ⟨alternative x,{sampleParts with thenText := "give the name in the record"},"writer"⟩
@[simp] theorem draftPattern (x : StartInput) : (draft x).pattern = alternative x := rfl
def enlarged (x : StartInput) : View :=
  {seen x with entries := (draft x).listing :: (seen x).entries}
def retry (x : StartInput) (q : String) : Verdict :=
  .typing (alternative x) q "adequacy-review" .adequate
def noneAnswer (x : StartInput) : Verdict := .noneFits "no matching tension" "author" x.text.contentHash
def supply (x : StartInput) : Verdict := .supply [.newPattern (draft x)]

theorem copyAndNew (x : StartInput) (s : Saved) (h : usable (seen x) s "initial" (draft x)) :
    let copy : Draft Unit := ⟨{pattern x with patternId := "renamed", patternHash := "other"},sampleParts,"writer"⟩
    let answer : Verdict := .supply [.newPattern copy,.newPattern (draft x)]
    publish (seen x) s (.writePattern "initial") answer = enlarged x ∧
    (apply (seen x) s (.writePattern "initial") answer).trail = s.trail ++
      [.rejected (.writePattern "initial") .copy (.supply [citation copy.pattern]),
       .written "initial" x.text.contentHash [(key (alternative x),"writer")]] := by
  dsimp only
  have diff : ¬ copied (seen x) (draft x) := h.2.2.2.2.1
  have old : copied (seen x) (⟨{pattern x with patternId := "renamed", patternHash := "other"},sampleParts,"writer"⟩ : Draft Unit) := by
    simp [copied,seen,samples,keys]
  have no : ¬ usable (seen x) s "initial" (⟨{pattern x with patternId := "renamed", patternHash := "other"},sampleParts,"writer"⟩ : Draft Unit) :=
    fun ok => ok.2.2.2.2.1 old
  simp [publish,drafts,additions,apply,supplyTrail,copies,no,old,h,diff,enlarged,authors,key]
  exact ⟨rfl,rfl⟩

theorem copyOnly (x : StartInput) (s : Saved) :
    let copy : Draft Unit := ⟨{pattern x with patternId := "renamed", patternHash := "other"},sampleParts,"writer"⟩
    let answer : Verdict := .supply [.newPattern copy]
    publish (seen x) s (.writePattern "initial") answer = seen x ∧
    (apply (seen x) s (.writePattern "initial") answer).trail = s.trail ++
      [.rejected (.writePattern "initial") .copy (.supply [citation copy.pattern])] := by
  dsimp only
  simp [publish,drafts,additions,apply,supplyTrail,copies,usable,copied,seen,samples,keys]

def altReply (x : StartInput) (q : String) : Verdict := .fit [(alternative x,q,.fits)]
def altNote (x : StartInput) (q : String) : Entry := .fitted (note (alternative x) q) .fits (some ∅)
def both (x : StartInput) (q : String) : Verdict :=
  .fit [(pattern x,q,.fits),(alternative x,q,.fits)]

theorem alternate (x : StartInput) (l : List Entry)
    (fresh : LifecycleFirstFit.openQuestion (alternative x) (judgments l)) :
    EligibleIndex passage (start x) (judgments l) (single (alternative x)) (only (alternative x)) (row x) := by
  have ok := eligible x [] (by simp [LifecycleFirstFit.openQuestion,judgments])
  exact ⟨ok.listed,ok.unique,ok.untyped,ok.fit,ok.work,ok.outstanding,fresh,ok.distinct⟩

theorem altTyping (x : StartInput) (q : String) (l : List Entry)
    (ok : LifecycleFirstFit.openQuestion (alternative x) (judgments l))
    (named : heldFit (enlarged x) (state x .untyped (1/2) l) "initial" (alternative x) q)
    (one : fitsInHand (enlarged x) (state x .untyped (1/2) l) (row x) = [key (alternative x)]) :
    let s := state x .untyped (1/2) l
    choose (enlarged x) s = .typeHole "initial" (key (alternative x)) ∧
    click (enlarged x) s (retry x q) = state x (.typed q) (1/2)
      (l ++ [.typing (LifecycleFirstFit.breadcrumb (row x) (alternative x) (fun _ => q)
        "adequacy-review" .adequate)]) := by
  have win := (askChoice (enlarged x) x l (.typeHole "initial" (key (alternative x))) (by
    have full := fullFit _ (s := state x .untyped (1/2) l) (r := row x) named (alternate x l ok) (oneComparison (s := state x .untyped (1/2) l) (alternate x l ok))
    rw [offer,oneKey _ _ _ _ one full,if_pos full]; rfl) rfl rfl).1
  refine ⟨win,?_⟩
  rw [retry,clickTyping (enlarged x) (s := state x .untyped (1/2) l)
    (r := row x) (p := alternative x) q "adequacy-review" .adequate named (alternate x l ok) win (oneComparison (alternate x l ok))]
  rfl

/-- The later click still knows the author even if this view has lost
the attribution. The author cannot judge the fit; the next seat can. -/
theorem writerLater (x : StartInput) (q : String) :
    let a := apply (seen x) (resume x none) (.fitRow "initial") (noneAnswer x)
    let w := apply (seen x) a (.writePattern "initial") (supply x)
    let t := resume x (some w)
    let u := {alternative x with judge := "writer"}
    let b := apply (enlarged x) t (.fitRow "initial") (.fit [(u,q,.fits)])
    b.trail = t.trail ++ [.rejected (.fitRow "initial") .writerJudged (.fit (note u q) .fits)] ∧
    ¬ mayJudge (seen x) t u.patternHash u.judge ∧
    (apply (enlarged x) b (.fitRow "initial") (altReply x q)).trail =
      b.trail ++ [altNote x q] := by
  dsimp only
  have wrote : additions (seen x) (apply (seen x) (resume x none) (.fitRow "initial") (noneAnswer x))
      "initial" [.newPattern (draft x)] = [draft x] := by
    simp [additions,usable,copied,draft,samples,sampleParts,answered,refused,alternative,pattern,patternOn,
      row,start,seen,apply,noneAnswer,resume,resumeOn,fresh,freshFor]
  have no : ¬ copied (seen x) (draft x) := by simp [copied,seen,samples,sampleParts,draft,keys]
  let a := apply (seen x) (resume x none) (.fitRow "initial") (noneAnswer x)
  let w := apply (seen x) a (.writePattern "initial") (supply x)
  let t := resume x (some w)
  let u := {alternative x with judge := "writer"}
  have prev : t.trail = [.noneFits "initial" x.text.contentHash "author" "no matching tension",
      .written "initial" x.text.contentHash [(key (alternative x),"writer")]] := by
    change (apply (seen x) a (.writePattern "initial") (supply x)).trail = _
    have receipt : a.trail = [.noneFits "initial" x.text.contentHash "author" "no matching tension"] := by
      simp [a,apply,noneAnswer,seen,resume,resumeOn,fresh,freshFor]
    have added : additions (seen x) a "initial" [.newPattern (draft x)] = [draft x] := wrote
    simp [supply,apply,supplyTrail,added,copies,no,receipt,authors]
    exact ⟨rfl,rfl⟩
  have named : askable (enlarged x) t "initial" u := by
    simp [askable,listedPattern,enlarged,seen,u,alternative,pattern,patternOn,answered,refused,prev,key,draft,Draft.listing]
  have h := refusedWriter (enlarged x) t "initial" u q .fits named rfl (by simp [u,enlarged,draft,Draft.listing,alternative,pattern,patternOn,prev,key])
  have noJudge : ¬ mayJudge (seen x) t u.patternHash u.judge := by simp [prev,u,alternative,pattern,patternOn,key]
  let b := recordFit (enlarged x) "initial" t (u,q,.fits)
  have again : askable (enlarged x) b "initial" (alternative x) := h.2
  have valid : mayJudge (enlarged x) b (alternative x).patternHash (alternative x).judge := by
    unfold mayJudge
    rw [show b.trail = _ from h.1,prev]
    rfl
  have fit := acceptedFit (enlarged x) b "initial" (alternative x) q again ⟨rfl,valid⟩
  change b.trail = _ ∧ ¬ mayJudge (seen x) t u.patternHash u.judge ∧
    (recordFit (enlarged x) "initial" b (alternative x,q,.fits)).trail = _
  have no : missing b "initial" (alternative x) = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    exact Finset.Subset.trans Finset.sdiff_subset (Finset.subset_univ _)
  rw [no] at fit
  exact ⟨h.1,noJudge,congrArg SavedOn.trail fit⟩

theorem writtenFit (x : StartInput) (q : String) :
    let s := resume x none
    let a := click (seen x) s (noneAnswer x)
    let b := click (seen x) a (supply x)
    let c' := next (seen x) a (supply x)
    let d := click c' b (altReply x q)
    let e := click c' d (retry x q)
    choose (seen x) s = .fitRow "initial" ∧ choose (seen x) a = .writePattern "initial" ∧
    c' = enlarged x ∧ choose c' b = .fitRow "initial" ∧
    choose c' d = .typeHole "initial" (key (alternative x)) ∧
    choose c' e = .attemptFill "initial" ∧ delivered e = false ∧
    delivered (click c' e (.fill q (evidence .passingWitness))) = true := by
  let l : List Entry := [.noneFits "initial" x.text.contentHash "author" "no matching tension"]
  let a := state x .untyped (1/2) l
  have first : click (seen x) (resume x none) (noneAnswer x) = a := by
    rw [click,(freshFitting _ _).1]
    simp [apply,noneAnswer,seen,a,l,state,resume,resumeOn,fresh,start,row]
  have choice : choose (seen x) a = .writePattern "initial" :=
    (askChoice (seen x) x l _ (by simp [offer,typingKeys,fullInHand,state,row,l,needsWrite,seen,fitsInHand]) rfl rfl).1
  have added : additions (seen x) a "initial" [.newPattern (draft x)] = [draft x] := by
    simp [additions,usable,copied,draft,samples,sampleParts,answered,refused,a,l,state,alternative,pattern,patternOn,row,start,seen]
  have step := writes (seen x) a "initial" [.newPattern (draft x)] choice
  have freshDraft : ¬ copied (seen x) (draft x) := by
    simp [copied,seen,samples,sampleParts,draft,keys]
  simp [supplyTrail,added,copies,freshDraft] at step
  let m := l ++ [.written "initial" x.text.contentHash (authors [draft x])]
  have b : click (seen x) a (supply x) = state x .untyped (1/2) m := step.2
  have cv : next (seen x) a (supply x) = enlarged x := by
    simp [next,publish,drafts,supply,choice,added,enlarged]
  have win : choose (enlarged x) (state x .untyped (1/2) m) = .fitRow "initial" :=
    (askChoice (enlarged x) x m _ (by simp [offer,typingKeys,fullInHand,state,row,m,l,needsWrite,enlarged,seen,fitsInHand]) rfl rfl).1
  let n := m ++ [altNote x q]
  have fit : click (enlarged x) (state x .untyped (1/2) m) (altReply x q) = state x .untyped (1/2) n := by
    rw [click,win]
    simp only [altReply,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit _ _ _ _ _ (by simp [askable,listedPattern,enlarged,seen,keys,state,answered,refused,m,l,alternative,pattern,patternOn]; rfl) ⟨rfl,rfl⟩]
    rw [show missing (state x .untyped (1/2) m) "initial" (alternative x) = ∅ from freshMissing x ()]
    rfl
  have named : heldFit (enlarged x) (state x .untyped (1/2) n) "initial" (alternative x) q := by
    simp [heldFit,listedPattern,enlarged,seen,keys,state,refused,n,m,l,altNote,alternative,pattern,patternOn,key,note,citation,draft,Draft.listing,samples,authors]
  have ok : LifecycleFirstFit.openQuestion (alternative x) (judgments n) := by
    simp [judgments,n,m,l,altNote,LifecycleFirstFit.openQuestion]
  have one : fitsInHand (enlarged x) (state x .untyped (1/2) n) (row x) = [key (alternative x)] := by
    exact lastFit _ named (alternate x n ok) m rfl (by simp [m,l])
  have t := altTyping x q n ok named one
  dsimp only
  rw [first,b,cv,fit,t.2,fillClick _ _ _ _ _ rfl]
  exact ⟨(freshFitting _ _).1,choice,rfl,win,t.1,(fillChoice _ _ _ _ _ rfl).1,
    by simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start],
    by simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start]⟩


theorem twoFits (x : StartInput) (q : String) :
    let a := click (enlarged x) (resume x none) (both x q)
    let b := click (enlarged x) a (proposal x q .inadequate)
    let d := click (enlarged x) b (retry x q)
    Action.typeHole "initial" (key (pattern x)) ∈ actions (enlarged x) a ∧
    Action.typeHole "initial" (key (alternative x)) ∈ actions (enlarged x) a ∧
    (choose (enlarged x) a = .typeHole "initial" (key (pattern x)) →
      Action.typeHole "initial" (key (pattern x)) ∉ actions (enlarged x) b ∧
      choose (enlarged x) b = .typeHole "initial" (key (alternative x)) ∧
      d.mission.rows = [{row x with hole := {(row x).hole with typing := .typed q}}]) := by
  let c := enlarged x
  let l : List Entry := [.fitted (note (pattern x) q) .fits (some ∅),altNote x q]
  let a := state x .untyped (1/2) l
  have fit : click c (resume x none) (both x q) = a := by
    rw [click,(freshFitting _ _).1]
    simp only [both,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c (resume x none) "initial" (pattern x) q (by simp [askable,listedPattern,c,enlarged,seen,keys,answered,refused,resume,resumeOn,fresh,pattern,patternOn]) ⟨rfl,rfl⟩]
    rw [show missing (resume x none) "initial" (pattern x) = ∅ from freshMissing x ()]
    rw [acceptedFit c ({resume x none with trail := (resume x none).trail ++ [.fitted (note (pattern x) q) .fits (some ∅)]}) "initial" (alternative x) q (by
      simp [askable,listedPattern,c,enlarged,seen,keys,answered,refused,resume,resumeOn,fresh,
        alternative,pattern,patternOn,note,citation]
      rfl) ⟨rfl,rfl⟩]
    rw [show missing ({resume x none with trail := (resume x none).trail ++ [.fitted (note (pattern x) q) .fits (some ∅)]}) "initial" (alternative x) = ∅ from freshMissing x ()]
    rfl
  have ok := eligible x l (by simp [judgments,l,altNote,LifecycleFirstFit.openQuestion])
  have other := alternate x l (by simp [judgments,l,altNote,LifecycleFirstFit.openQuestion])
  have named : heldFit c a "initial" (pattern x) q := by
    simp [heldFit,listedPattern,c,enlarged,seen,keys,a,state,refused,l,altNote,alternative,pattern,patternOn,key,note,citation,draft,Draft.listing,samples]
  have second : heldFit c a "initial" (alternative x) q := by
    simp [heldFit,listedPattern,c,enlarged,seen,keys,a,state,refused,l,altNote,alternative,pattern,patternOn,key,note,citation,draft,Draft.listing,samples]
  have showMenu (s : Saved) (h : s.mission = a.mission) :
      ∀ k, Action.typeHole "initial" k ∈ actions c s ↔ k ∈ typingKeys c s (row x) := by
    refine (offers c s (row x) ?_ ?_ ?_).1
    · rw [h]; exact ok.work ""
    · rw [show settled s (row x) = settled a (row x) by unfold settled; rw [h]]
      simp [settled,a,state,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,start]
    · rw [h]; simp [a,state]
  dsimp only
  rw [fit]
  refine ⟨(showMenu a rfl _).mpr ((offersTyping c a _ _ _).mp
    (restoredTyping c named ok (oneComparison ok))).2,(showMenu a rfl _).mpr
    ((offersTyping c a _ _ _).mp (restoredTyping c second other (oneComparison other))).2,?_⟩
  intro chosen
  let m := l ++ [.typing (judge x q .inadequate)]
  let b := state x .untyped (1/2) m
  have reject : click c a (proposal x q .inadequate) = b := by
    rw [proposal,clickTyping c (s := a) (p := pattern x) (r := row x) q "adequacy-review" .inadequate named ok chosen]
    rfl
  have old : (pattern x).patternHash ∈ refused "initial" c.textHash b := by
    rw [← reject,proposal,click,chosen]
    exact afterInadequate c (s := a) (p := pattern x) (r := row x) q "adequacy-review" named ok
  have remaining : heldFit c b "initial" (alternative x) q := by
    simp [heldFit,listedPattern,c,enlarged,seen,keys,b,state,refused,m,l,altNote,alternative,pattern,patternOn,key,
      judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row,note,citation,draft,Draft.listing,samples]
  have fresh : LifecycleFirstFit.openQuestion (alternative x) (judgments m) := by
    simp [judgments,m,l,altNote,LifecycleFirstFit.openQuestion,LifecycleFirstFit.asked,LifecycleFirstFit.question,
      judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row,alternative,pattern,patternOn]
  have one : fitsInHand c b (row x) = [key (alternative x)] := by
    have mem := inHand c (s := b) (r := row x) remaining (alternate x m fresh)
    have no := noRetyping c b (row x) (pattern x).patternId (pattern x).patternHash old
    simp only [fitsInHand,show b.trail = [.fitted (note (pattern x) q) .fits (some ∅),
      .fitted (note (alternative x) q) .fits (some ∅),.typing (judge x q .inadequate)] from rfl,
      List.filterMap_cons,List.filterMap_nil] at mem no ⊢
    split_ifs at mem no ⊢ <;> simp [key,note,citation] at mem no ⊢
  have win := altTyping x q m fresh remaining one
  rw [reject,win.2]
  exact ⟨fun h => noRetyping c b (row x) _ _ old (List.mem_filter.mp ((showMenu b rfl _).mp h)).1,win.1,rfl⟩


theorem anotherGoal (x : StartInput) (q : String) :
    let t := {row x with hole := {(row x).hole with id := "other"}}
    let s : Saved := ⟨{start x with rows := [row x,t], wantOf := fun i =>
      if i = "other" then {()} else ∅},[],[],none⟩
    let a := apply (seen x) s (.fitRow "initial") (fitReply x q)
    a.trail = [.fitted (note (pattern x) q) .fits (some ∅)] ∧
    key (pattern x) ∉ fitsInHand (seen x) a (row x) ∧
    ¬ askable (seen x) a "initial" (pattern x) := by
  let t := {row x with hole := {(row x).hole with id := "other"}}
  let s : Saved := ⟨{start x with rows := [row x,t], wantOf := fun i =>
      if i = "other" then {()} else ∅},[],[],none⟩
  have named : askable (seen x) s "initial" (pattern x) := by
    simp [askable,listedPattern,seen,keys,s,answered,refused,pattern,patternOn]
  have result := collision (seen x) s (pattern x) q (row x) rfl named ⟨rfl,rfl⟩ t (by simp [s]) rfl (by change "other" ≠ "initial"; decide) rfl
  rw [show missing s (pattern x).rowId (pattern x) = ∅ from
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (Finset.subset_univ _))] at result
  exact result


theorem run_failed_fill (x : StartInput) (q : String) :
    let f := click (seen x) (first x q) (.fill q (evidence .recordedMismatch))
    f = state x (.typed q) (1/10) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate),
      .fill q (evidence .recordedMismatch) (1/2) (1/10)] ∧
    choose (seen x) f = .stop ∧ G (seen x) f (idle (seen x) f) = ↑stopG ∧
    ∀ w : Work (seen x) f, w.val = .attemptFill "initial" → G (seen x) f w = ↑retryG := by
  dsimp only
  rw [(run_two x q).2.1, fillClick _ _ _ _ _ rfl]
  rw [show update (1/2) .recordedMismatch = 1/10 by
    norm_num [update,provisional,LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]]
  refine ⟨rfl,?_⟩
  let c := seen x
  let s := state x (.typed q) (1/10) [.fitted (note (pattern x) q) .fits (some ∅),.typing (judge x q .adequate),
    .fill q (evidence .recordedMismatch) (1/2) (1/10)]
  have idleG : G c s (idle c s) = ↑stopG := by
    rw [directG, show prior s (idle c s).val = 1/2 from rfl, half,
      ← (LifecycleFirstStep.scores Example.single).2, LifecycleFirstStep.projection]
    rfl
  have attempt (w : Work c s) (hw : w.val = .attemptFill "initial") : G c s w = ↑retryG := by
    rw [directG, hw, show prior s (.attemptFill "initial") = 1/10 from rfl]
    exact retryScore
  refine ⟨chooses c s ?_ (idle c s) ?_, idleG, attempt⟩
  · simp [s,delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start]
  · intro w ne
    have mem := w.property
    simp [s,actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,start,CanWork,canFill,Available] at mem
    rw [idleG, attempt w (mem.resolve_left (fun e => ne (Subtype.ext e))), EReal.coe_lt_coe_iff]
    exact retryOrder

theorem unnamed_run (q : String) :
    (startingHole Example.unnamed).2 = .nameBenefit ∧
    (second Example.unnamed q).mission.rows =
      [{ row Example.unnamed with hole := { (row Example.unnamed).hole with typing := .filled q }, belief := some (9/10) }] ∧ delivered (second Example.unnamed q) = true := by
  rw [(run_two Example.unnamed q).2.2.2.2.2.1]
  exact ⟨rfl, rfl, by simp [delivered, settled, LifecycleFirstFit.facts, creditedRows, LifecycleHoleContext.held, LifecycleHoleContext.Filled, Finset.subset_iff, state, row, start]⟩

theorem wrong_hole (x : StartInput) (q : String) (o : HoleObservation) (h : o.holeId ≠ "initial") :
    let v := VerdictOn.fill q o
    click (seen x) (first x q) v = { first x q with trail := (first x q).trail ++ [.rejected (.attemptFill "initial") .wrongRow (.fill q o)] } := by
  dsimp only
  rw [click, (run_two x q).2.2.2.2.1.1, (run_two x q).2.1]
  simp [apply, state, row, h]

/-- A filled row owing the sole fact blocks every index, even on a different row. -/
theorem sharedGoal (s : Saved) (t : Row) (listed : t ∈ s.mission.rows)
    (filled : LifecycleHoleContext.Filled t) (free : t.needs.getD [] = []) (goal : () ∈ s.mission.wantOf t.hole.id)
    (text : String) (cat : Catalogue Unit) (i : Index cat) (r : Row) :
    ((s.mission.wantOf r.hole.id).Nonempty → settled s r) ∧ ¬ EligibleIndex text s.mission (judgments s.trail) cat i r := by
  have held : ∀ v, v ∈ (LifecycleFirstFit.facts s.mission).holds := by
    intro v
    cases v
    exact factsHeld.mpr (.inr ⟨t,listed,(freeCredit _ _ free).mpr filled,goal⟩)
  exact ⟨fun ne => .inr ⟨ne,fun v _ => held v⟩,fun ok => ok.outstanding (fun v _ => held v)⟩

def twoRows : Saved :=
  let x := Example.single
  let a := row x
  let done := { a with hole := { a.hole with typing := .filled "checked" } }
  let pending := { a with hole := { a.hole with id := "other" } }
  ⟨{ start x with rows := [done,pending], wantOf := fun _ => {()} },[],[],none⟩

theorem blockedSecond (text : String) (cat : Catalogue Unit) (i : Index cat)
    (reader : Finset Unit → HoleStatement) (receipt : String) (d : TypingVerdict) :
    let v := VerdictOn.typing (cat.get i).1 (reader (cat.get i).1.square.thenYields) receipt d
    actions ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows = {.stop} ∧ choose ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows = .done ∧
    (∀ r, ¬ EligibleIndex text twoRows.mission (judgments twoRows.trail) cat i r) ∧
    click ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows v = twoRows ∧ delivered (click ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows v) = true := by
  have done : delivered twoRows = true := by
    simp [delivered,settled,twoRows,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  have blocked (r : Row) := sharedGoal twoRows _ (List.mem_cons_self (l := _))
    ⟨rfl,"checked",rfl⟩ rfl (by simp [twoRows]) text cat i r
  dsimp only
  rw [(done_stays ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows done (VerdictOn.typing (cat.get i).1 (reader (cat.get i).1.square.thenYields) receipt d)).2]
  refine ⟨?_,(done_stays ⟨text,(cat.get i).1.reading.contentHash,samples (keys (cat.map Prod.fst))⟩ twoRows done (VerdictOn.typing (cat.get i).1 (reader (cat.get i).1.square.thenYields) receipt d)).1,fun r => (blocked r).2,rfl,done⟩
  simp [actions,menu,twoRows,row,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff]

namespace Covered
open LifecycleFirstFit.Example (input text other)
open SituatedTypingChoice.Forecast (cat a)

def startRows : SavedOn (Fin 3) := ⟨LifecycleFirstFit.Example.two,[],[],none⟩
def read (_ : Finset (Fin 3)) := "Check both facts"
def library : ViewOn (Fin 3) := ⟨text,input.text.contentHash,samples (keys (cat.map Prod.fst))⟩
def fit := VerdictOn.fit [((cat.get a).1,read ∅,.fits)]
def initial := click library startRows fit
def offer := VerdictOn.typing (cat.get a).1 (read ∅) "review" .adequate
theorem available : EligibleIndex library.text startRows.mission (judgments startRows.trail)
    (single (cat.get a).1) (only (cat.get a).1) (row input) :=
  LifecycleFirstFit.transfer SituatedTypingChoice.Forecast.eligible.1 rfl

theorem named : askable library startRows (row input).hole.id (cat.get a).1 := by
  refine ⟨⟨available.fit.2.2.1.2.1.symm,available.fit.2.2.1.1.symm,?_⟩,?_⟩
  · simp only [library,ViewOn.library,sampleKeys,keys]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,List.get_mem cat a,rfl⟩,rfl⟩
  · simp [answered,refused,startRows]

theorem firstFit (h : choose library startRows = .fitRow "initial") :
    initial = {startRows with trail := [.fitted (note (cat.get a).1 (read ∅)) .fits (some ∅)]} := by
  rw [initial,click,h]
  simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit library _ "initial" _ _ (show askable library startRows "initial" (cat.get a).1 from named) ⟨rfl,rfl⟩]
  rw [show missing startRows "initial" (cat.get a).1 = ∅ from
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
      change ({0} : Finset (Fin 3)) ⊆ {0,1}; decide))]
  rfl

def typed := click library initial offer

theorem typedAfter (h : choose library startRows = .fitRow "initial")
    (first : choose library initial = .typeHole "initial" (key (cat.get a).1)) :
    typed = ⟨(LifecycleFirstFit.write SituatedTypingChoice.Forecast.eligible.1 read "review" .adequate).1,
      [.fitted (note (cat.get a).1 (read ∅)) .fits (some ∅),
        .typing (LifecycleFirstFit.breadcrumb (row input) SituatedTypingChoice.Forecast.whole read "review" .adequate)],[],none⟩ := by
  have e := firstFit h
  have held : heldFit library initial "initial" (cat.get a).1 (read ∅) :=
    ⟨named.1,by rw [e]; exact ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by rw [e]; simp [refused]⟩
  have ok : EligibleIndex library.text initial.mission (judgments initial.trail)
      (single (cat.get a).1) (only (cat.get a).1) (row input) := by rw [e]; exact available
  have full : missing initial (row input).hole.id (cat.get a).1 = ∅ := by
    rw [e]
    simp [missing,startRows,LifecycleFirstFit.Example.two,row,cat,a,SituatedTypingChoice.Forecast.whole,
      SituatedTypingChoice.wanted,Finset.sdiff_eq_empty_iff_subset,Finset.subset_iff]
  rw [typed,offer,clickTyping library (s := initial) (p := (cat.get a).1) (r := row input)
    (read ∅) "review" .adequate held ok first full]
  simp only [LifecycleFirstFit.write,e]
  rfl

def filled := click library typed (.fill (read ∅) (evidence .passingWitness))

theorem ties (fitFirst : choose library startRows = .fitRow "initial")
    (first : choose library initial = .typeHole "initial" (key (cat.get a).1)) :
    let tied (s : SavedOn (Fin 3)) (x y : Action) :=
      actions library s = {x,y,.stop} ∧ ∀ w : Work library s, ∀ u : Work library s, w.val = x → u.val = y →
        G library s w = G library s u ∧ G library s w < G library s (idle library s)
    tied initial (.typeHole "initial" (key (cat.get a).1)) (.fitRow "other") ∧
    tied typed (.attemptFill "initial") (.fitRow "other") := by
  have eq := typedAfter fitFirst first
  have score (s : SavedOn (Fin 3)) (w : Work library s) (h : prior s w.val = 1/2)
      (c : channel w.val = .attempt) : G library s w = ↑typeG ∧ G library s w < G library s (idle library s) := by
    have g : G library s w = ↑typeG := by
      rw [directG,h,c,half,← (LifecycleFirstStep.scores input).1,LifecycleFirstStep.projection]
      rfl
    refine ⟨g,?_⟩
    have stop : G library s (idle library s) = ↑stopG := by
      rw [directG,show prior s (idle library s).val = 1/2 from rfl,half,
        ← (LifecycleFirstStep.scores input).2,LifecycleFirstStep.projection]
      rfl
    rw [g,stop,EReal.coe_lt_coe_iff]
    exact LifecycleFirstStep.order
  have pair (s : SavedOn (Fin 3)) (w u : Work library s) (h : prior s w.val = 1/2)
      (c : channel w.val = .attempt) (h' : prior s u.val = 1/2) (c' : channel u.val = .attempt) :=
    And.intro ((score s w h c).1.trans (score s u h' c').1.symm) (score s w h c).2
  have held : heldFit library initial "initial" (cat.get a).1 (read ∅) :=
    ⟨named.1,by rw [firstFit fitFirst]; exact ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by rw [firstFit fitFirst]; simp [refused]⟩
  have ok : EligibleIndex library.text initial.mission (judgments initial.trail)
      (single (cat.get a).1) (only (cat.get a).1) (row input) := by rw [firstFit fitFirst]; exact available
  have yes : LifecycleClick.offer library initial (row input) = [.typeHole "initial" (key (cat.get a).1)] := by
    have one := lastFit _ held ok [] (by rw [firstFit fitFirst];rfl) (by simp)
    have all : missing initial (row input).hole.id (cat.get a).1 = ∅ := by
      rw [firstFit fitFirst]
      simp [missing,startRows,LifecycleFirstFit.Example.two,row,cat,a,SituatedTypingChoice.Forecast.whole,
        SituatedTypingChoice.wanted,Finset.sdiff_eq_empty_iff_subset,Finset.subset_iff]
    have full := fullFit _ held ok all
    rw [LifecycleClick.offer,oneKey _ _ _ _ one full,if_pos full]; rfl
  have no : LifecycleClick.offer library initial other = [.fitRow "other"] := by
    rw [firstFit fitFirst]
    simp [LifecycleClick.offer,typingKeys,needsWrite,fullInHand,fitsInHand,listedPattern,other,note,citation,cat,a,
      SituatedTypingChoice.Forecast.whole,LifecycleFirstFit.Example.pattern]
    intro p h₁ _ _ _ _ _ _ _ _ _ h₂ _ _ _ _ _
    grind
  dsimp only
  rw [eq]
  constructor <;> constructor
  · simp [actions,menu,settled,firstFit fitFirst,startRows,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff,CanWork,canFill,Available,-one_div]
    rw [firstFit fitFirst] at yes no
    simp [startRows,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,other,row,-one_div] at yes no
    rw [yes,no]
    ext x; simp; tauto
  · intro w u hw hu
    exact pair _ w u (by rw [hw]; rfl) (by rw [hw]; rfl) (by rw [hu]; rfl) (by rw [hu]; rfl)
  · have clear : fitsInHand library typed other = [] := by
      unfold fitsInHand
      rw [eq]
      simp only [List.filterMap_cons,List.filterMap_nil]
      rw [if_neg]
      rintro ⟨p,h,listed,_⟩
      have id : p.rowId = "initial" := congrArg (fun f => f.cited.row) h
      exact (by decide : "other" ≠ "initial") (listed.1.symm.trans id)
    have ask : LifecycleClick.offer library typed other = [.fitRow "other"] := by
      rw [LifecycleClick.offer,show typingKeys library typed other = [] by simp [typingKeys,clear],if_neg (noFull _ _ _ clear),eq]
      simp [needsWrite,other]
    rw [eq] at ask
    simp [actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      cat,a,SituatedTypingChoice.Forecast.whole,SituatedTypingChoice.wanted,read,
      other,row,Finset.subset_iff,CanWork,canFill,Available,-one_div] at ask ⊢
    rw [ask]
    ext x; simp; tauto
  · intro w u hw hu
    exact pair _ w u (by rw [hw]; rfl) (by rw [hw]; rfl) (by rw [hu]; rfl) (by rw [hu]; rfl)

/-- The order from V-LEAN-58. Both work actions tie on the original priors.
The hypotheses name the two minimisers used, without resolving the ties. -/
theorem stuck (fitFirst : choose library startRows = .fitRow "initial")
    (first : choose library initial = .typeHole "initial" (key (cat.get a).1))
    (next : choose library typed = .attemptFill "initial") :
    delivered initial = false ∧ delivered typed = false ∧
    delivered filled = true ∧ choose library filled = .done ∧ actions library filled = {.stop} ∧
    other ∈ filled.mission.rows ∧ other.hole.typing = .untyped ∧
    settled filled other ∧ finish filled = {0,1} := by
  let s : SavedOn (Fin 3) := ⟨(LifecycleFirstFit.write SituatedTypingChoice.Forecast.eligible.1 read "review" .adequate).1,
    [.fitted (note (cat.get a).1 (read ∅)) .fits (some ∅),.typing (LifecycleFirstFit.breadcrumb (row input) SituatedTypingChoice.Forecast.whole read "review" .adequate)],[],none⟩
  have eq : typed = s := typedAfter fitFirst first
  rw [filled,click,next,eq]
  rw [firstFit fitFirst]
  simp [s,startRows,delivered,choose_eq,actions,menu,settled,finish,apply,writeFill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,LifecycleFirstFit.write,
    LifecycleFirstFit.replaceRow,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,
    LifecycleFirstFit.Example.ctx0,cat,a,SituatedTypingChoice.Forecast.whole,
    LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    other,row,read,Finset.subset_iff,update,LifecycleTurn.Examples.instrument,SituatedTypingChoice.wanted]
  norm_num
  ext v
  simp [LifecycleHoleContext.held,LifecycleHoleContext.Filled]

end Covered

namespace TwoRows
open LifecycleFirstFit.Example (input other text i2 readingThen judgmentReceipt)

def done := { row input with hole := { (row input).hole with typing := .filled "checked" } }
def before : SavedOn (Fin 3) := ⟨{LifecycleFirstFit.Example.two with rows := [done,other], wantOf := fun i => if i = "initial" then {0} else {2}},[],[],none⟩
def library : ViewOn (Fin 3) := ⟨text,input.text.contentHash,samples (keys (LifecycleFirstFit.Example.catalogue.map Prod.fst))⟩
def typing := VerdictOn.typing LifecycleFirstFit.Example.second (readingThen LifecycleFirstFit.Example.second.square.thenYields) judgmentReceipt .adequate
def givenFit := VerdictOn.fit [(LifecycleFirstFit.Example.second,
  readingThen LifecycleFirstFit.Example.second.square.thenYields,.fits)]
def fitted := click library before givenFit
def typed := click library fitted typing

theorem wrongRow :
    apply library before (.fitRow "initial") givenFit =
      {before with trail := [.rejected (.fitRow "initial") .wrongRow
        (.fit (note LifecycleFirstFit.Example.second
          (readingThen LifecycleFirstFit.Example.second.square.thenYields)) .fits)]} := by
  simp [givenFit,apply,recordFit,answered,refused,listedPattern,before,LifecycleFirstFit.Example.second]

def statement := readingThen LifecycleFirstFit.Example.second.square.thenYields
def witness := { evidence .passingWitness with holeId := "other" }
def filled := click library typed (.fill statement witness)

def withBelief (b : ℚ) : SavedOn (Fin 3) :=
  {before with mission := {before.mission with rows := [{done with belief := some b},other]}}

theorem availableAt (b : ℚ) : EligibleIndex text (withBelief b).mission [] LifecycleFirstFit.Example.catalogue i2 other := by
  have e := LifecycleFirstFit.Example.eligible2
  refine ⟨by simp [withBelief,before],?_,rfl,⟨rfl,by simp [LifecycleHoleContext.Filled,other,row],
    e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,?_,?_,e.fresh,?_⟩
  · intro t h eq
    simp [withBelief,before] at h
    rcases h with rfl|rfl
    · exact (by decide : "initial" ≠ "other") eq |>.elim
    · rfl
  · intro h
    have d := factsHeld.mp (h (show (2 : Fin 3) ∈ (withBelief b).mission.wantOf other.hole.id by change (2 : Fin 3) ∈ ({2} : Finset (Fin 3)); decide))
    simp [withBelief,before,LifecycleFirstFit.Example.two,done,other,row,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      LifecycleHoleContext.Filled] at d
  · intro q
    exact ⟨⟨by simp [withBelief,before],rfl⟩,by simp [other,row],rfl,rfl⟩
  · intro h
    have d := factsHeld.mp (h (show (2 : Fin 3) ∈ (LifecycleFirstFit.Example.catalogue.get i2).1.square.thenYields by decide +revert))
    simp [withBelief,before,LifecycleFirstFit.Example.two,done,other,row,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      LifecycleHoleContext.Filled] at d
  · intro t ht _ ne
    simp [withBelief,before] at ht
    rcases ht with rfl|rfl
    · change ({2} : Finset (Fin 3)) ≠ {0}; decide
    · exact (ne rfl).elim

theorem available : EligibleIndex text before.mission [] LifecycleFirstFit.Example.catalogue i2 other :=
  availableAt (1/2)

theorem deliveredSecond :
    Wins library before (.fitRow "other") typeG ∧ Wins library typed (.attemptFill "other") typeG ∧
    typed.mission.rows = [done,{other with hole := {other.hole with typing := .typed statement}}] ∧
    filled.mission.rows = [done,{other with hole := {other.hole with typing := .filled statement}, belief := some (9/10)}] ∧ delivered filled = true := by
  have ask : offer library before other = [.fitRow "other"] := by simp [offer,typingKeys,fullInHand,before,fitsInHand,needsWrite,other]
  have a : Wins library before (.fitRow "other") typeG := by
    have h := two library before (.fitRow "other") (by simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row])
      (by simp [actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row,CanWork,canFill,Available,-one_div]; exact (congrArg (fun z => insert Action.stop z.toFinset) ask).trans (Finset.pair_comm _ _))
      rfl rfl
    simpa [prior,provisional] using h
  let s : SavedOn (Fin 3) := ⟨{before.mission with
      rows := [done,{other with hole := {other.hole with typing := .typed statement}}]
      wantOf := Function.update before.mission.wantOf "other" {2}},
      [.fitted (note LifecycleFirstFit.Example.second statement) .fits (some ∅),.typing (LifecycleFirstFit.breadcrumb other LifecycleFirstFit.Example.second readingThen judgmentReceipt .adequate)],[],none⟩
  let p := LifecycleFirstFit.Example.second
  have named : askable library before "other" p := by
    simp [askable,listedPattern,library,keys,answered,refused,before,p,LifecycleFirstFit.Example.catalogue,
      LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]
  have ok := LifecycleFirstFit.transfer (other := single p) (j := only p) available rfl
  have eqFit : fitted = {before with trail := [.fitted (note p statement) .fits (some ∅)]} := by
    rw [fitted,click,a.1]
    simp only [givenFit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit library _ _ _ _ named ⟨rfl,rfl⟩]
    rw [show missing before "other" p = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
        change ({2} : Finset (Fin 3)) ⊆ {2}; exact Finset.Subset.rfl))]
    rfl
  have held : heldFit library fitted "other" p statement :=
    ⟨named.1,by rw [eqFit]; exact ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by rw [eqFit]; simp [refused]⟩
  have ready : EligibleIndex library.text fitted.mission (judgments fitted.trail) (single p) (only p) other := by
    rw [eqFit]; exact ok
  have winner : choose library fitted = .typeHole "other" (key p) := by
    apply (two library _ _ _ _ rfl rfl).1
    · rw [eqFit]; simp [delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row]
    · have h := lastFit library (r := other) held ready [] (by rw [eqFit];rfl) (by simp)
      rw [eqFit] at h ⊢
      simp [actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,before,done,other,row,CanWork,canFill,Available]
      simp [before,done,other,row,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0] at h
      have full := fullFit library (r := other) held ready (by simp [missing,eqFit,before,other,row,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern])
      rw [eqFit] at full
      simp [before,done,other,row,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0] at full
      rw [offer,oneKey _ _ _ _ h full,if_pos full]
      exact Finset.pair_comm _ _
  have eq : typed = s := by
    rw [typed,show typing = .typing p statement judgmentReceipt .adequate from rfl,clickTyping library statement judgmentReceipt .adequate held ready winner (by simp [missing,eqFit,before,other,row,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern])]
    simp only [LifecycleFirstFit.write,eqFit]
    rfl
  have b : Wins library typed (.attemptFill "other") typeG := by
    rw [eq]
    have h := two library s (.attemptFill "other") (by simp [s,delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,before,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,done,other,row])
      (by simp [s,actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,before,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,done,other,row,CanWork,canFill,Available]; exact Finset.pair_comm _ _) rfl
      (by simp [s,prior,done,other,row])
    simpa [s,prior,done,other,row] using h
  refine ⟨a,b,by rw [eq],?_⟩
  rw [filled,click,b.1,eq]
  simp [s,apply,writeFill,canFill,Available,JudgeIndependent,witness,evidence,LifecycleTurn.Examples.obs,provisional,prior,
    done,other,row,delivered,settled,LifecycleHoleContext.Filled,update,LifecycleTurn.Examples.instrument]
  norm_num
/-- Fit the second row, fill the first, then type the second. Its IF
becomes held at the fill, but typing was already offered before it. -/
theorem firstSuppliesIf :
    let t := {row input with hole := {(row input).hole with typing := .typed "checked"}}
    let s : SavedOn (Fin 3) := {before with mission := {before.mission with rows := [t,other]}}
    let a := apply library s (.fitRow "other") givenFit
    let b := apply library a (.attemptFill "initial") (.fill "checked" (evidence .passingWitness))
    let p := LifecycleFirstFit.Example.second
    let act := Action.typeHole "other" (key p)
    0 ∈ p.square.ifHolds ∧ 0 ∉ finish a ∧ 0 ∈ finish b ∧
    act ∈ actions library a ∧ act ∈ actions library b ∧
    ¬ askable library b "other" p ∧
    (apply library b act typing).mission.rows =
      [{done with belief := some (9/10)},{other with hole := {other.hole with typing := .typed statement}}] := by
  let t := {row input with hole := {(row input).hole with typing := .typed "checked"}}
  let s : SavedOn (Fin 3) := {before with mission := {before.mission with rows := [t,other]}}
  let p := LifecycleFirstFit.Example.second
  let l : List (EntryOn (Fin 3)) := [.fitted (note p statement) .fits (some ∅)]
  let a := {s with trail := l}
  let e : EntryOn (Fin 3) := .fill "checked" (evidence .passingWitness) (1/2) (9/10)
  let b := writeFill a {done with belief := some (9/10)} e
  have named : askable library s "other" p := by
    simp [askable,listedPattern,library,keys,answered,refused,s,before,p,LifecycleFirstFit.Example.catalogue,
      LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]
  have fit : apply library s (.fitRow "other") givenFit = a := by
    simp only [givenFit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit library _ _ _ _ named ⟨rfl,rfl⟩]
    rw [show missing s "other" p = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
        change ({2} : Finset (Fin 3)) ⊆ {2}; exact Finset.Subset.rfl))]
    rfl
  have fill : apply library a (.attemptFill "initial") (.fill "checked" (evidence .passingWitness)) = b := by
    simp [apply,a,s,t,b,e,l,done,before,row,canFill,Available,writeFill,evidence,JudgeIndependent,provisional,prior,
      LifecycleTurn.Examples.obs,update,LifecycleTurn.Examples.instrument]
    norm_num
  have heldA : heldFit library a "other" p statement := ⟨named.1,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [a,l,refused]⟩
  have heldB : heldFit library b "other" p statement :=
    ⟨named.1,⟨_,_,_,List.mem_append_left _ (List.mem_singleton_self _),⟨rfl,rfl⟩,rfl⟩,by simp [b,writeFill,a,l,e,refused]⟩
  have ok : EligibleIndex library.text b.mission (judgments a.trail) (single p) (only p) other :=
    LifecycleFirstFit.transfer (availableAt (9/10)) rfl
  have early := beforeOtherFill library a t {done with belief := some (9/10)} other e rfl
    (by change "other" ≠ "initial"; decide) rfl ⟨rfl,"checked",rfl⟩ rfl p ok
  have offered (z : SavedOn (Fin 3)) (h : heldFit library z "other" p statement)
      (ready : EligibleIndex library.text z.mission (judgments z.trail) (single p) (only p) other)
      (unique : (z.mission.rows.map (·.hole.id)).Nodup) (complete : missing z other.hole.id p = ∅) :
      Action.typeHole "other" (key p) ∈ actions library z := by
    have openRow : ¬settled z other := fun d => d.elim (fun h => ready.fit.2.1 (creditFilled _ _ h)) (fun h => ready.fit.2.2.2.2.1 h.2)
    have full := complete
    exact ((offers library z other (ready.work "") openRow unique).1 _).mpr
      ((offersTyping library z _ _ _).mp (restoredTyping library h ready full)).2
  dsimp only
  have wrote := applyTyping library statement judgmentReceipt .adequate heldB
    (show EligibleIndex library.text b.mission (judgments b.trail) (single p) (only p) other from ok)
    (by simp [missing,b,writeFill,a,s,before,other,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern])
  rw [fit,fill,show typing = .typing p statement judgmentReceipt .adequate from rfl]
  refine ⟨by decide,?_,?_,offered _ heldA early (by simp [a,s,t,other,row]) (by simp [missing,a,s,before,other,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]),
    offered _ heldB ok (by simp [b,writeFill,a,s,t,done,other,row]) (by simp [missing,b,writeFill,a,s,before,other,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]),?_,congrArg (fun z => z.mission.rows) wrote⟩
  · simp [finish,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      a,s,t,before,other,row,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0]
  · exact factsHeld.mpr (.inr ⟨{done with belief := some (9/10)},List.mem_cons_self,(freeCredit _ _ rfl).mpr ⟨rfl,"checked",rfl⟩,by change (0 : Fin 3) ∈ ({0} : Finset (Fin 3)); decide⟩)
  · intro h
    apply h.2
    rw [← fill]
    exact answeredAfter library a _ _ _ _ (by rw [← fit]; exact afterFit library s _ p named statement .fits ⟨rfl,rfl⟩)


/-- A change that does reopen the saved fit. The first row initially
owns the same goal. A THEN that also supplies 0 frees the second. -/
theorem goalChanged :
    let p := LifecycleFirstFit.Example.second
    let x := row input
    let s : SavedOn (Fin 3) := {before with mission := {before.mission with
      rows := [x,other], wantOf := fun i => if i = "initial" then {2} else {1}}}
    let u := {patternOn input (0 : Fin 3) with
      square := {(patternOn input (0 : Fin 3)).square with thenYields := {0,2}}}
    let c : ViewOn (Fin 3) := {library with entries := ⟨key u,sampleParts,none⟩ :: library.entries}
    let a := apply c s (.fitRow "other") givenFit
    let b := apply c a (.fitRow "initial") (.fit [(u,"new goal",.fits)])
    let d := apply c b (.typeHole "initial" (key u)) (.typing u "new goal" "review" .adequate)
    key p ∉ fitsInHand c a other ∧ key p ∈ fitsInHand c d other ∧
    ¬ askable c d "other" p := by
  let p := LifecycleFirstFit.Example.second
  let x := row input
  let s : SavedOn (Fin 3) := {before with mission := {before.mission with
    rows := [x,other], wantOf := fun i => if i = "initial" then {2} else {1}}}
  let u := {patternOn input (0 : Fin 3) with
      square := {(patternOn input (0 : Fin 3)).square with thenYields := {0,2}}}
  let c : ViewOn (Fin 3) := {library with entries := ⟨key u,sampleParts,none⟩ :: library.entries}
  let a := apply c s (.fitRow "other") givenFit
  let b := apply c a (.fitRow "initial") (.fit [(u,"new goal",.fits)])
  let d := apply c b (.typeHole "initial" (key u)) (.typing u "new goal" "review" .adequate)
  have old : askable c s "other" p := by
    simp [askable,listedPattern,c,library,keys,answered,refused,s,before,p,LifecycleFirstFit.Example.catalogue,
      LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]
  have first : a = {s with trail := [.fitted (note p statement) .fits (some {1})]} := by
    simp only [a,givenFit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c _ _ _ _ old ⟨rfl,rfl⟩]
    rw [show missing s "other" p = {1} by
      have empty : finish s = ∅ := by
        ext z
        simp [finish,factsHeld,s,before,x,other,row,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0]
      rw [missing,empty]
      exact (show (SDiff.sdiff (SDiff.sdiff ({1} : Finset (Fin 3)) ∅) {2}) = {1} from by decide)]
    rfl
  have named : askable c a "initial" u := by
    rw [first]
    simp [askable,listedPattern,c,library,key,answered,refused,p,u,patternOn,note,citation,
      LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]
  have second : b = {a with trail := a.trail ++ [.fitted (note u "new goal") .fits (some ∅)]} := by
    simp only [b,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c _ _ _ _ named ⟨rfl,by rw [first]; rfl⟩]
    rw [show missing a "initial" u = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
        rw [first]
        change ({2} : Finset (Fin 3)) ⊆ {0,2}; decide))]
  have held : heldFit c b "initial" u "new goal" :=
    ⟨named.1,by rw [second];exact ⟨_,_,_,List.mem_append_right _ (List.mem_singleton_self _),⟨rfl,rfl⟩,by simp [first,c,library,samples]⟩,by rw [second,first];simp [refused]⟩
  have ok : EligibleIndex c.text b.mission (judgments b.trail) (single u) (only u) x := by
    rw [second,first]
    have e := LifecycleFirstFit.Example.eligible0
    refine ⟨e.listed,e.unique,rfl,⟨rfl,by simp [LifecycleHoleContext.Filled,x,row],
      ⟨rfl,rfl,?_,by decide,by decide,by decide⟩,rfl,?_,⟨⟨0,by simp [single,u,patternOn]⟩,trivial,trivial,trivial⟩⟩,
      e.work,?_,by simp [LifecycleFirstFit.openQuestion,judgments],?_⟩
    · intro _ _; change 0 < 14 ∧ 14 ≤ text.utf8ByteSize; decide +kernel
    · simp [LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,s,before,x,row,other,
        LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,Finset.subset_iff]
    · simp [LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,s,before,x,row,other,
        LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,Finset.subset_iff,u,patternOn,single]
      exact ⟨2,by decide⟩
    · intro r hr _ diff
      simp [s] at hr
      rcases hr with rfl|rfl
      · contradiction
      · decide +kernel
  have typed : d = ⟨(LifecycleFirstFit.write ok (fun _ => "new goal") "review" .adequate).1,
      b.trail ++ [.typing (LifecycleFirstFit.breadcrumb x u (fun _ => "new goal") "review" .adequate)],[],none⟩ :=
    applyTyping c (s := b) (p := u) (r := x) "new goal" "review" .adequate held ok (by
      rw [second,first]
      simp [missing,s,u,x,row,Finset.sdiff_eq_empty_iff_subset,Finset.subset_iff])
  have ready : EligibleIndex c.text d.mission (judgments d.trail) (single p) (only p) other := by
    rw [typed]
    simp only [LifecycleFirstFit.write,second,first]
    have e := LifecycleFirstFit.Example.eligible2
    refine ⟨by simp [s,x,row,other,LifecycleFirstFit.replaceRow],?_,rfl,⟨rfl,by simp [LifecycleHoleContext.Filled,other,row],
      e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,?_,?_,?_,?_⟩
    all_goals simp [s,before,single,x,row,other,LifecycleFirstFit.replaceRow,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      LifecycleFirstFit.openQuestion,LifecycleFirstFit.asked,LifecycleFirstFit.question,judgments,CanWork,Available,
      Finset.subset_iff,u,patternOn,p,LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern]
    decide
  have heldP : heldFit c d "other" p statement := by
    rw [typed]
    simp only [LifecycleFirstFit.write,second,first]
    simp [heldFit,listedPattern,c,library,key,keys,p,refused,LifecycleFirstFit.Example.catalogue,
      LifecycleFirstFit.Example.second,LifecycleFirstFit.Example.pattern,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,x,row]
    exact ⟨"reader",.fits,⟨some {1},.inl ⟨rfl,rfl⟩⟩,by simp [note,citation],by simp [samples]⟩
  have prior := (collision c s p statement other rfl old ⟨rfl,rfl⟩ x (by simp [s]) rfl (by change "initial" ≠ "other"; decide) rfl).2.1
  have answeredNow : p.patternHash ∈ answered "other" c.textHash d :=
    answeredAfter c b _ _ _ _ (answeredAfter c a _ _ _ _ (afterFit c _ _ _ old statement .fits ⟨rfl,rfl⟩))
  exact ⟨prior,inHand c heldP ready,fun h => h.2 answeredNow⟩


end TwoRows

/-- On a needs-free mission the old held set and skip test induce the same
menu, scores and decision. The fit/typing list is already the same offer:
its only input from held facts is the set in EligibleIndex. -/
theorem withoutNeeds (s : SavedOn V) (free : ∀ r ∈ s.mission.rows, r.needs.getD [] = []) :
    let old := (LifecycleHoleContext.contextOf s.mission.stated s.mission.wantOf s.mission.rows).holds
    let done := fun r : Row => LifecycleHoleContext.Filled r ∨
      (s.mission.wantOf r.hole.id).Nonempty ∧ s.mission.wantOf r.hole.id ⊆ old
    let m := menu s done (offer c s)
    let d := s.mission.rows.all fun r => decide (r.scope = .inScope → done r)
    finish s = old ∧ delivered s = d ∧ actions c s = m ∧
    (∀ a : Work c s, ∀ b : ↥m, a.val = b.val → G c s a = scoreOn s m b) ∧
    ∀ e, choose c s = decision d m (scoreOn s m) e := by
  intro old done m d
  have facts : finish s = old := freeFacts _ free
  have same (r : Row) (hr : r ∈ s.mission.rows) : settled s r ↔ done r := by
    unfold settled done
    rw [freeCredit _ _ (free r hr),show (LifecycleFirstFit.facts s.mission).holds = old from facts]
  have del : delivered s = d := by
    simp only [delivered,d,List.all_eq,decide_eq_decide,decide_eq_true_eq]
    exact forall_congr' fun r => imp_congr_ctx Iff.rfl fun hr => by simp [same r hr]
  have act : actions c s = m := by
    unfold actions m menu
    congr 2
    exact List.flatMap_congr fun r hr => by simp [same r hr]
  refine ⟨facts,del,act,?_,?_⟩
  · generalize m = a at act ⊢
    subst a
    exact fun _ _ e => congrArg _ (Subtype.ext e)
  · generalize m = a at act ⊢
    subst a
    rw [choose,del]
    exact fun _ => rfl

set_option maxHeartbeats 600000 in
/-- The trial reads the rows and their attempt projection, settled and
waiting flags, and offers independently of fact type. -/
theorem sameTrial {U : Type} [Fintype U] [DecidableEq U] (d : ViewOn U) (s : SavedOn V) (t : SavedOn U) (h : s.mission.rows = t.mission.rows)
    (reading : chanceReading s = chanceReading t)
    (flags : ∀ r ∈ s.mission.rows, settled s r ↔ settled t r)
    (offersAgree : ∀ r ∈ s.mission.rows, offer c s r = offer d t r)
    (waiting : ∀ r ∈ s.mission.rows, waits s r ↔ waits t r) :
    choose c s = choose d t ∧ delivered s = delivered t ∧
    ∀ a : Work c s, ∀ b : Work d t, a.val = b.val → G c s a = G d t b := by
  have act : actions c s = actions d t := by
    unfold actions menu
    rw [← h]
    congr 2
    apply List.flatMap_congr
    intro r hr
    by_cases done : settled s r
    · simp [done,(flags r hr).mp done]
    have w : waitingNeed s r ↔ waitingNeed t r := by
      simpa [waits,done,← flags r hr] using waiting r hr
    simp [flags r hr,offersAgree r hr,canFill,Available,h,w]
  have del : delivered s = delivered t := by
    unfold delivered
    rw [← h]
    simp only [List.all_eq, decide_eq_decide, decide_eq_true_eq]
    exact forall_congr' fun r => imp_congr_ctx Iff.rfl fun hr => by simp [flags r hr]
  have priors : prior s = prior t := by
    funext a
    cases a <;> try rfl
    simp only [prior,reading,storedPrior,h]
  have scores : scoreOn s = scoreOn t := by
    funext m a
    simp only [scoreOn,trialOn,forecast,priors]
  have equal (m n : Finset Action) (eq : m = n)
      (hs : ∃ a, ∀ b, scoreOn s m a ≤ scoreOn s m b)
      (ht : ∃ a, ∀ b, scoreOn t n a ≤ scoreOn t n b) :
      decision (delivered s) m (scoreOn s m) hs = decision (delivered t) n (scoreOn t n) ht ∧
      ∀ a : ↥m, ∀ b : ↥n, a.val = b.val → scoreOn s m a = scoreOn t n b := by
    subst n
    revert hs ht
    rw [del, scores]
    exact fun _ _ => ⟨rfl,fun _ _ e => congrArg _ (Subtype.ext e)⟩
  have eq := equal _ _ act (minimum c s) (minimum d t)
  exact ⟨eq.1,del,eq.2⟩

namespace NeedsExample
open LifecycleHoleRows.Apparatus LifecycleHoleContext.Example

def overlap (k : String) : SavedOn (Fin 3) :=
  {startState k with mission := {(startState k).mission with
    wantOf := fun i => if i = "A9" then {0,1} else wants i}}
def reply (r : Row) (v : ObservationValue) (ids : List String := []) : VerdictOn (Fin 3) :=
  .fill (match r.hole.typing with | .typed q => q | _ => "") {evidence v with holeId := r.hole.id} ids
def failedA1 (v : ViewOn (Fin 3)) (k : String) :=
  apply v (overlap k) (.attemptFill "A1") (reply (a1 k) .recordedMismatch)
private theorem failedCurrent (v : ViewOn (Fin 3)) (k : String) : (failedA1 v k).current = none := by
  simp [failedA1,overlap,apply,writeFill,reply,startState,rows,a1,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

def pendingA9 (v : ViewOn (Fin 3)) (k : String) :=
  apply v (overlap k) (.attemptFill "A9") (reply (a9 k) .passingWitness ["A1"])
def fixedA1 (v : ViewOn (Fin 3)) (k : String) :=
  apply v (pendingA9 v k) (.attemptFill "A1") (reply (a1 k) .passingWitness)

def low (k : String) := {a1 k with belief := some (1/10)}
def passed (k : String) := {LifecycleHoleContext.fill (a9 k) with belief := some (9/10)}
def repaired (k : String) := {LifecycleHoleContext.fill (a1 k) with belief := some (9/10)}

theorem sameGoals (v : ViewOn (Fin 3)) (k : String) :
    (failedA1 v k).mission.wantOf = (overlap k).mission.wantOf ∧
    (pendingA9 v k).mission.wantOf = (overlap k).mission.wantOf ∧
    (fixedA1 v k).mission.wantOf = (overlap k).mission.wantOf ∧
    (pendingA9 v k).mission.stated = statedFacts ∧ (fixedA1 v k).mission.stated = statedFacts := by
  simp [beats,liveWins,prior,fixedA1,pendingA9,failedA1,overlap,apply,writeFill,reply,startState,rows,a1,a5,a9,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,canFill,Available,waitingNeed,
    assumed,met,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,statedFacts,wants,List.idxOf_cons,Finset.subset_iff]

theorem rowsAfter (v : ViewOn (Fin 3)) (k : String) :
    (failedA1 v k).mission.rows = [low k,a5 k,a9 k] ∧
    (pendingA9 v k).mission.rows = [a1 k,a5 k,passed k] ∧
    (fixedA1 v k).mission.rows = [repaired k,a5 k,passed k] := by
  simp [beats,liveWins,prior,fixedA1,pendingA9,failedA1,overlap,apply,writeFill,reply,startState,rows,a1,a5,a9,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,canFill,Available,waitingNeed,
    assumed,met,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,statedFacts,wants,List.idxOf_cons,Finset.subset_iff,low,passed,
    repaired,LifecycleHoleContext.fill,update,LifecycleTurn.Examples.instrument]
  norm_num

theorem savedReading (v : ViewOn (Fin 3)) (k : String) :
    (pendingA9 v k).trail = (overlap k).trail ++
      [.fill (match (a9 k).hole.typing with | .typed q => q | _ => "")
        {evidence .passingWitness with holeId := "A9"} (1/2) (9/10) ["A1"]] := by
  simp [beats,liveWins,prior,pendingA9,overlap,apply,writeFill,reply,startState,rows,a1,a5,a9,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,canFill,Available,waitingNeed,
    assumed,met,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,statedFacts,wants,List.idxOf_cons,Finset.subset_iff,update,
    LifecycleTurn.Examples.instrument]
  norm_num

theorem overlapOpen (v : ViewOn (Fin 3)) (k : String) :
    prior (failedA1 v k) (.attemptFill "A1") = 1/10 ∧
    assumed (failedA1 v k) (a9 k) = [] ∧
    delivered (pendingA9 v k) = false ∧ finish (pendingA9 v k) = ∅ ∧
    actions v (pendingA9 v k) = {.attemptFill "A1",.stop} ∧
    LifecycleHoleContext.Filled (passed k) := by
  let s := pendingA9 v k
  have rs : s.mission.rows = [a1 k,a5 k,passed k] := (rowsAfter v k).2.1
  have goals : s.mission.wantOf = (overlap k).mission.wantOf := (sameGoals v k).2.1
  have stated : s.mission.stated = statedFacts := (sameGoals v k).2.2.2.1
  have none : ¬ credited s.mission (passed k) := by
    intro h
    apply h (fun t => t ∉ s.mission.rows) _ (by simp [rs])
    intro t f need mem
    simp [rs] at mem
    rcases mem with rfl|rfl|rfl
    · simp [LifecycleHoleContext.Filled,a1] at f
    · simp [LifecycleHoleContext.Filled,a5] at f
    · simp [supports,rs,passed,LifecycleHoleContext.fill,a9,a1,a5,
        goals,overlap,wants,stated,
        statedFacts] at need
  have empty : finish s = ∅ := by
    ext x
    simp [finish,factsHeld,rs,none,stated,statedFacts,
      a1,a5,LifecycleHoleContext.Filled]
  refine ⟨?_,?_,?_,empty,?_,by simp [LifecycleHoleContext.Filled,passed,LifecycleHoleContext.fill,a9]⟩
  · simp [prior,(rowsAfter v k).1,failedCurrent,low,a1]
  · have r := (rowsAfter v k).1
    simp [beats,liveWins,show (failedA1 v k).current = Option.none by simp [failedA1,overlap,apply,writeFill,reply,startState,rows,a1,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional],prior,assumed,met,settled,r,low,a1,a5,a9,LifecycleFirstFit.facts,creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,List.idxOf_cons,
      (sameGoals v k).1,overlap,wants]
  · change delivered s = false
    simp [delivered,settled,rs,none,show (LifecycleFirstFit.facts s.mission).holds = ∅ from empty,
      a1,a5,LifecycleHoleContext.Filled,goals,overlap,wants]
  · change actions v s = _
    simp [actions,menu,settled,rs,show (LifecycleFirstFit.facts s.mission).holds = ∅ from empty,
      a1,a5,LifecycleHoleContext.Filled,goals,overlap,wants,
      CanWork,canFill,Available,passed,a9,LifecycleHoleContext.fill,Finset.pair_comm]

theorem overlapDone (v : ViewOn (Fin 3)) (k : String) :
    delivered (fixedA1 v k) = true ∧ finish (fixedA1 v k) = {0,1} := by
  let s := fixedA1 v k
  have rs : s.mission.rows = [repaired k,a5 k,passed k] := (rowsAfter v k).2.2
  have goals : s.mission.wantOf = (overlap k).mission.wantOf := (sameGoals v k).2.2.1
  have stated : s.mission.stated = statedFacts := (sameGoals v k).2.2.2.2
  have first : credited s.mission (repaired k) := by
    simp [repaired,LifecycleHoleContext.fill,a1,LifecycleHoleContext.Filled]
  have claim : credited s.mission (passed k) := by
    apply creditRule
    · simp [LifecycleHoleContext.Filled,passed,LifecycleHoleContext.fill,a9]
    · intro i hi
      have eq : i = "A1" := by simpa [passed,LifecycleHoleContext.fill,a9] using hi
      exact ⟨repaired k,by simp [rs],eq.symm,.inl first⟩
  change delivered s = true ∧ finish s = _
  constructor
  · simp [delivered,settled,rs,first,claim,a5,LifecycleHoleContext.Filled,
      show (repaired k).scope = .inScope from rfl, show (passed k).scope = .inScope from rfl]
  · ext x
    simp [finish,factsHeld,rs,stated,statedFacts,
      goals,overlap,wants,repaired,passed,LifecycleHoleContext.fill,a1,a9,a5,LifecycleHoleContext.Filled]
    tauto
/-- A low belief leaves the first attempt on the menu but bars its use
as an assumption. In the same state the click prefers stop. -/
theorem failedMenu (v : ViewOn (Fin 3)) (k : String) :
    let s := failedA1 v k
    waits s (a9 k) ∧ actions v s = {.attemptFill "A1",.stop} ∧ choose v s = .stop := by
  intro s
  have rs : s.mission.rows = [low k,a5 k,a9 k] := (rowsAfter v k).1
  have goals : s.mission.wantOf = (overlap k).mission.wantOf := (sameGoals v k).1
  have closed := noCredit s.mission k
  simp [a9] at closed
  have idleRows : (LifecycleFirstFit.facts s.mission).holds = ∅ := by
    ext x
    simp [factsHeld,rs,low,a1,a5,a9,closed,LifecycleHoleContext.Filled,
      show s.mission.stated = statedFacts from by simp [s,failedA1,overlap,apply,writeFill,startState,reply,rows,a1,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional],
      statedFacts]
  have wait : waits s (a9 k) := by
    simp [waits,waitingNeed,met,assumed,beats,show s.current = Option.none by simp [s,failedA1,overlap,apply,writeFill,reply,startState,rows,a1,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional],prior,settled,rs,idleRows,closed,
      low,a1,a5,a9,LifecycleHoleContext.Filled,goals,overlap,wants,List.idxOf_cons]
  have menuEq : actions v s = {.attemptFill "A1",.stop} := by
    simp [actions,menu,settled,rs,idleRows,closed,low,a1,a5,a9,LifecycleHoleContext.Filled,goals,overlap,wants,
      CanWork,canFill,Available,waitingNeed,met,assumed,beats,show s.current = Option.none by simp [s,failedA1,overlap,apply,writeFill,reply,startState,rows,a1,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional],prior,List.idxOf_cons,Finset.pair_comm]
  refine ⟨wait,menuEq,?_⟩
  have openRow : delivered s = false := by
    simp [delivered,settled,rs,idleRows,closed,low,a1,a5,a9,LifecycleHoleContext.Filled,goals,overlap,wants]
  apply chooses v s openRow (idle v s)
  intro w ne
  have h : w.val = .attemptFill "A1" := by
    have mem := Eq.mp (congrArg (fun t : Finset Action => w.val ∈ t) menuEq) w.property
    exact (Finset.mem_insert.mp mem).resolve_right (fun e => ne (Subtype.ext (Finset.mem_singleton.mp e)))
  rw [directG,directG,h,show prior s (.attemptFill "A1") = 1/10 from (overlapOpen v k).1]
  have st := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at st
  change (base provisional).expectedFreeEnergy obs returnPolicy 0 = _ at st
  change (direct provisional.adequacy).expectedFreeEnergy obs returnPolicy 0 <
    (direct (1/10)).expectedFreeEnergy obs attemptPolicy 0
  rw [show direct provisional.adequacy = base provisional from half,st,retryScore,EReal.coe_lt_coe_iff]
  exact retryOrder

/-- A repair needs new work. The old revision could not be accepted by
changing the verdict alone. -/
def repairReply (k : String) : VerdictOn (Fin 3) :=
  .fill (match (a1 k).hole.typing with | .typed q => q | _ => "")
    {evidence .passingWitness with holeId := "A1", artifactRevision := "repaired"}

theorem offeredAgain (v : ViewOn (Fin 3)) (k : String) :
    let s := apply v (failedA1 v k) (.attemptFill "A1") (repairReply k)
    actions v s = {.attemptFill "A9",.stop} ∧ choose v s = .attemptFill "A9" := by
  intro s
  have old : (failedA1 v k).trail = [.fill (match (a1 k).hole.typing with | .typed q => q | _ => "")
      {evidence .recordedMismatch with holeId := "A1"} (1/2) (1/10)] := by
    simp [failedA1,overlap,apply,writeFill,reply,startState,rows,a1,a5,a9,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,canFill,Available,waitingNeed,
      assumed,met,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,prior,
      LifecycleHoleContext.Filled,statedFacts,wants,List.idxOf_cons,Finset.subset_iff,update,
      LifecycleTurn.Examples.instrument]
    norm_num
  have rs : s.mission.rows = [{repaired k with belief := some (1/2)},a5 k,a9 k] := by
    simp [s,apply,writeFill,repairReply,old,show (failedA1 v k).splits = [] from applySplits _ _ _ _ (by simp [reply,reviewMove]),(rowsAfter v k).1,low,a1,a5,a9,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,repaired,LifecycleHoleContext.fill,
      update,LifecycleTurn.Examples.instrument,prior,failedCurrent]
    norm_num
  have g : s.mission.wantOf = (overlap k).mission.wantOf := by
    simp [s,apply,writeFill,repairReply,old,show (failedA1 v k).splits = [] from applySplits _ _ _ _ (by simp [reply,reviewMove]),(rowsAfter v k).1,low,a1,a5,a9,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,(sameGoals v k).1]
  have st : s.mission.stated = statedFacts := by
    simp [s,apply,writeFill,repairReply,reply,a1,a5,a9,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,failedA1,overlap,startState,rows]
  have ordinary : s.current = none := by
    simp [s,apply,writeFill,repairReply,old,
      show (failedA1 v k).splits = [] from applySplits _ _ _ _ (by simp [reply,reviewMove]),
      (rowsAfter v k).1,low,a1,a5,a9,canFill,Available,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional,failedCurrent]
  have no : ¬ credited s.mission (a9 k) := noCredit _ _
  simp [a9] at no
  have menuEq : actions v s = {.attemptFill "A9",.stop} := by
    simp [actions,menu,settled,rs,g,st,no,repaired,LifecycleHoleContext.fill,a1,a5,a9,CanWork,canFill,
      Available,waitingNeed,met,assumed,beats,prior,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,statedFacts,overlap,wants,List.idxOf_cons,Finset.subset_iff,Finset.pair_comm]
  refine ⟨menuEq,(two v s (.attemptFill "A9") ?_ menuEq rfl ?_).1⟩
  · simp [delivered,settled,rs,g,st,no,repaired,LifecycleHoleContext.fill,a1,a5,a9,
      LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      statedFacts,overlap,wants,Finset.subset_iff]
  · simp [prior,rs,ordinary,repaired,LifecycleHoleContext.fill,a1,a5,a9]

end NeedsExample

/-- The gate depends on the earlier statement's own score, regardless of
whether that statement is itself waiting. A filled statement passes directly. -/
theorem assumeWhen (s : SavedOn V) (r t : Row) (listed : t ∈ s.mission.rows)
    (need : t.hole.id ∈ r.needs.getD []) (earlier :
      (s.mission.rows.map (·.hole.id)).idxOf t.hole.id < (s.mission.rows.map (·.hole.id)).idxOf r.hole.id)
    (openNeed : ¬ met s t.hole.id) (scope : t.scope = .inScope)
    (statement : t.hole.typing ≠ .untyped) (win : LifecycleHoleContext.Filled t ∨ beats s t.hole.id) :
    t.hole.id ∈ assumed s r := by
  simp only [assumed,List.mem_filter,decide_eq_true_eq]
  exact ⟨need,openNeed,earlier,t,listed,rfl,scope,statement,win⟩

theorem onlyStop (s : SavedOn V) (h : delivered s = false) (only : actions c s = {.stop}) :
    choose c s = .stop := by
  rw [choose_eq,if_neg (by simp [h])]
  exact Finset.mem_singleton.mp
    (Eq.mp (congrArg (fun t : Finset Action => (best c s).val ∈ t) only) (best c s).property)

/-- An answer naming exactly the offered assumptions survives the check
on the same save, subject to the ordinary identity and instrument checks. -/
theorem matchingAnswer (s : SavedOn V) (r : Row) (q : HoleStatement) (o : HoleObservation)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q)
    (id : o.holeId = r.hole.id) (judge : JudgeIndependent o) (instrument : o.instrument = provisional.instrument)
    (fresh : ¬ repeatedRevision s r.hole.id o) (freshFill : seenFill s r.hole.id q o.artifactRevision = false) :
    let b := prior s (.attemptFill r.hole.id)
    (apply c s (.attemptFill r.hole.id) (.fill q o (assumed s r))).trail =
      s.trail ++ [.fill q o b (update b o.value) (assumed s r)] := by
  simp only [apply,freshFill,Bool.false_eq_true,or_false,ordinaryVerdict,ordinaryAudit,and_true]
  simp [found,openRow,typed,id,judge,instrument,writeFill,fresh]
  split <;> simp

theorem sameRefusal (s : SavedOn V) (b : TypingBreadcrumb) (omitted : Finset V) (d : TypingVerdict)
    (found covered : Finset V) :
    let a : SavedOn V := {s with trail := s.trail ++ [.typing b omitted d found covered]}
    let t : SavedOn V := {s with trail := s.trail ++ [.typing b]}
    a.mission = t.mission ∧ typingBelief a = typingBelief t ∧
    (∀ r, offer c a r = offer c t r) ∧ actions c a = actions c t ∧ choose c a = choose c t := by
  let a : SavedOn V := {s with trail := s.trail ++ [.typing b omitted d found covered]}
  let t : SavedOn V := {s with trail := s.trail ++ [.typing b]}
  have offersEq (r : Row) : offer c a r = offer c t r := by
    simp only [offer,typingKeys,coversKey,fullInHand,owed,finish,List.mem_append,List.mem_singleton,reduceCtorEq,or_false,fitsInHand,refused,judgments,a,t,List.filterMap_append,List.filterMap_cons,
      List.filterMap_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append]
    simp only [mayJudge,writtenBy,a,t,List.any_append,List.any_cons,List.any_nil,Bool.or_false,closed,List.mem_append,List.mem_singleton,reduceCtorEq,or_false]
    congr 1
  dsimp only
  refine ⟨rfl,?_,offersEq,?_,(sameTrial c c a t rfl rfl (fun _ _ => Iff.rfl)
    (fun r _ => offersEq r) (fun _ _ => Iff.rfl)).1⟩
  · funext i
    simp only [typingBelief,List.reverse_append,List.reverse_cons,List.reverse_nil]
    rfl
  · change actions c a = actions c t
    simp only [actions,menu,offersEq]
    rfl

theorem omittedAgrees {s : SavedOn V} {p : FittedPattern V} {r : Row}
    (q receipt : String) (d : TypingVerdict) (omitted : Finset V)
    (named : heldFit c s r.hole.id p q)
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) r)
    (nonempty : omitted.Nonempty) (wanted : omitted ⊆ s.mission.wantOf r.hole.id) :
    let a := apply c s (.typeHole r.hole.id (key p)) (.typing p q receipt d omitted)
    let t := apply c s (.typeHole r.hole.id (key p)) (.typing p q receipt .inadequate)
    a.mission = t.mission ∧ typingBelief a = typingBelief t ∧
    (∀ u, offer c a u = offer c t u) ∧ actions c a = actions c t ∧ choose c a = choose c t ∧
    key p ∉ fitsInHand c a r := by
  let b := LifecycleFirstFit.breadcrumb r p (fun _ => q) receipt .inadequate
  have h := sameRefusal c s b omitted d (missing s r.hole.id p) (partFacts s r.hole.id p omitted)
  have k := sameRefusal c s b ∅ .inadequate (missing s r.hole.id p) (partFacts s r.hole.id p ∅)
  dsimp only
  rw [applyTypingWith c _ _ _ _ named ok,if_pos wanted,applyTypingWith c _ _ _ _ named ok,
    if_pos (Finset.empty_subset _)]
  rw [show (typingRead d (omitted ∪ missing s r.hole.id p)).1 = .inadequate from by simp [typingRead,nonempty.ne_empty]]
  rw [show (typingRead .inadequate (∅ ∪ missing s r.hole.id p)).1 = .inadequate from by
    simp [typingRead]]
  refine ⟨h.1.trans k.1.symm,h.2.1.trans k.2.1.symm,fun u => (h.2.2.1 u).trans (k.2.2.1 u).symm,
    h.2.2.2.1.trans k.2.2.2.1.symm,h.2.2.2.2.trans k.2.2.2.2.symm,?_⟩
  apply noRetyping
  simp [refused,LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,only,single,named.1.2.1]

def oneView (x : StartInput) (v : V) : ViewOn V := ⟨passage,x.text.contentHash,samples (keys [patternOn x v])⟩
def oneProposal (x : StartInput) (v : V) (q : String) : VerdictOn V :=
  .typing (patternOn x v) q "adequacy-review" .adequate

theorem oneEligible (x : StartInput) (v : V) :
    EligibleIndex passage (fresh x v).mission [] [(patternOn x v,.fits)] ⟨0,by simp⟩ (row x) := by
  have outstanding : ¬ ({v} : Finset V) ⊆ (LifecycleFirstFit.facts (fresh x v).mission).holds := by
    intro h
    have d := factsHeld.mp (h (Finset.mem_singleton_self v))
    simp [fresh,start,row,LifecycleHoleContext.Filled] at d
  have cited : LifecycleFirstFit.Cited passage (row x) (patternOn x v) := by
    refine ⟨rfl,rfl,?_,by simp [patternOn],by simp [patternOn],by simp [patternOn]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ passage.utf8ByteSize
    decide +kernel
  refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,
    LifecycleFirstFit.openRow x cited ?_ ⟨⟨v,by simp [patternOn]⟩,trivial,trivial,trivial⟩,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,outstanding,
    by simp [LifecycleFirstFit.openQuestion],fun t ht _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim⟩
  rw [(freshGoal x v).1]
  exact outstanding

namespace OmissionExample

def startTwo (x : StartInput) : SavedOn Bool :=
  ⟨{(fresh x true).mission with wantOf := fun _ => {true,false}},[],[],none⟩

theorem narrowTyping (x : StartInput) (q receipt : String) (words : String := "") :
    let c := oneView x true
    let p := patternOn x true
    let s := click c (startTwo x) (.fit [(p,q,.fits)])
    let a := apply c s (.typeHole "initial" (key p)) (.typing p q receipt .inadequate {false} words)
    let t := apply c s (.typeHole "initial" (key p)) (.typing p q receipt .adequate)
    a.trail = [.fitted (note p q) .fits (some {false}),
      .typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => q) receipt .inadequate) {false} .inadequate {false} {true} words] ∧
    narrow c a (row x) = [(q,citation p,p.judge,{true})] ∧ maySplit c a (row x) ∧
    maySplit c t (row x) ∧ narrow c t (row x) = [(q,citation p,p.judge,{true})] ∧
    t.mission = (startTwo x).mission ∧ typingBelief t "initial" = 1/10 ∧ delivered t = false ∧
    t.trail = [.fitted (note p q) .fits (some {false}),
      .typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => q) receipt .inadequate) ∅ .adequate {false} {true}] ∧ a.mission = (startTwo x).mission := by
  let c := oneView x true
  let p := patternOn x true
  let s : SavedOn Bool := {startTwo x with trail := [.fitted (note p q) .fits (some {false})]}
  have first : choose c (startTwo x) = .fitRow "initial" := by
    apply (two c _ _ ?_ ?_ rfl rfl).1
    · simp [delivered,settled,startTwo,fresh,start,row,LifecycleFirstFit.facts,creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [actions,menu,settled,startTwo,fresh,start,row,LifecycleFirstFit.facts,creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,CanWork,canFill,Available,
        offer,typingKeys,fullInHand,fitsInHand,needsWrite]
      exact Finset.pair_comm _ _
  have named : askable c (startTwo x) "initial" p := by
    simp [askable,listedPattern,c,p,oneView,keys,startTwo,answered,refused,patternOn]
  have fit : click c (startTwo x) (.fit [(p,q,.fits)]) = s := by
    rw [click,first]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c _ _ _ _ named ⟨rfl,rfl⟩]
    rw [show missing (startTwo x) "initial" p = {false} by
      have empty : finish (startTwo x) = ∅ := by
        ext z
        simp [finish,factsHeld,startTwo,fresh,start,row,LifecycleHoleContext.Filled]
      rw [missing,empty]
      exact (show (SDiff.sdiff (SDiff.sdiff ({true,false} : Finset Bool) ∅) {true}) = {false} from by decide)]
    rfl
  have held : heldFit c s "initial" p q :=
    ⟨named.1,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [s,refused]⟩
  have ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) (row x) := by
    have e := oneEligible x true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [s,startTwo,fresh,start,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [s,startTwo,fresh,start,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,single,only,p,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  dsimp only
  rw [fit,show "initial" = (row x).hole.id from rfl]
  rw [applyTypingWith c q receipt .inadequate {false} held ok words,
    applyTypingWith c q receipt .adequate ∅ held ok,if_pos (Finset.empty_subset _)]
  rw [if_pos (show ({false} : Finset Bool) ⊆ s.mission.wantOf (row x).hole.id by simp [s,startTwo])]
  have noFacts : finish s = ∅ := by
    ext z
    simp [finish,factsHeld,s,startTwo,fresh,start,row,LifecycleHoleContext.Filled]
  have omitted : missing s (row x).hole.id p = {false} := by
    rw [missing,noFacts]
    exact (by decide : ({true,false} \ ∅) \ ({true} : Finset Bool) = {false})
  have cover (m : Finset Bool) (e : m = ∅ ∨ m = {false}) : partFacts s (row x).hole.id p m = {true} := by
    rw [partFacts,omitted]
    rcases e with rfl|rfl
    · exact (by decide : (if (∅ : Finset Bool) ∪ {false} = ∅ then ∅ else ({true,false} ∩ ({true} : Finset Bool)) \ ∅) = {true})
    · exact (by decide : (if ({false} : Finset Bool) ∪ {false} = ∅ then ∅ else ({true,false} ∩ ({true} : Finset Bool)) \ {false}) = {true})
  simp only [cover _ (.inl rfl),cover _ (.inr rfl),omitted]
  simp [narrow,finish,LifecycleHoleContext.contextOf,maySplit,leavesOut,typingRead,typingBelief,delivered,s,startTwo,settled,fresh,start,row,LifecycleFirstFit.write,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,single,only,
    LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,
    p,oneView,patternOn,citation,provisional,LifecycleTurn.Examples.instrument]
  norm_num

/-- A second typing enlarges the goal. The old refusal would now cover
{0,2} if it were read against that new goal. Reopening the row does not
bring that refusal back into the list of parts. -/
theorem changedGoal (x : StartInput) :
    let p := patternOn x (0 : Fin 3)
    let u := {p with
      patternId := "larger", patternHash := "larger-v1"
      square := {p.square with thenYields := {0,1,2}}}
    let c : ViewOn (Fin 3) := ⟨passage,x.text.contentHash,samples (keys [p,u])⟩
    let s : SavedOn (Fin 3) := ⟨{(fresh x 0).mission with wantOf := fun _ => {0,1}},[],[],none⟩
    let a := apply c s (.fitRow "initial") (.fit [(p,"short",.fits)])
    let b := apply c a (.typeHole "initial" (key p)) (.typing p "short" "first" .inadequate {1})
    let t := apply c b (.fitRow "initial") (.fit [(u,"long",.fits)])
    let d := apply c t (.typeHole "initial" (key u)) (.typing u "long" "second" .adequate)
    let reopened := {d with mission := {d.mission with rows := [row x]}}
    b.mission.wantOf "initial" = {0,1} ∧
    narrow c b (row x) = [("short",citation p,p.judge,{0})] ∧
    d.mission.wantOf "initial" = {0,1,2} ∧
    d.mission.rows = [{row x with hole := {(row x).hole with typing := .typed "long"}}] ∧
    narrow c d (row x) = [] ∧ narrow c reopened (row x) = [] ∧
    ¬ maySplit c reopened (row x) := by
  intro p u c s a b t d reopened
  have fit (z : SavedOn (Fin 3)) (w : FittedPattern (Fin 3)) (q : String)
      (named : askable c z "initial" w) (good : (note w q).independent ∧ mayJudge c z w.patternHash w.judge) :
      apply c z (.fitRow "initial") (.fit [(w,q,.fits)]) =
        {z with trail := z.trail ++ [.fitted (note w q) .fits (some (missing z "initial" w))]} := by
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    exact acceptedFit c _ _ _ _ named good
  have eligible (z : SavedOn (Fin 3)) (w : FittedPattern (Fin 3))
      (mission : z.mission = s.mission) (cited : LifecycleFirstFit.Cited c.text (row x) w)
      (joint : JointFit w.tension w.ground w.result (row x).hole w.square)
      (out : ¬ w.square.thenYields ⊆ (LifecycleFirstFit.facts z.mission).holds)
      (new : LifecycleFirstFit.openQuestion w (judgments z.trail)) :
      EligibleIndex c.text z.mission (judgments z.trail) (single w) (only w) (row x) := by
    have e := oneEligible x (0 : Fin 3)
    rw [mission] at out ⊢
    refine ⟨e.listed,e.unique,e.untyped,LifecycleFirstFit.openRow x cited ?_ joint,
      e.work,out,new,?_⟩
    · simp [s,fresh,start,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
      exact ⟨0,by simp⟩
    · intro r hr _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hr))).elim
  have first : a = {s with trail := [.fitted (note p "short") .fits (some {1})]} := by
    unfold a
    rw [fit s p "short" (by
      simp [askable,listedPattern,c,keys,s,answered,refused,p,patternOn]) (by exact ⟨rfl,rfl⟩)]
    rw [show missing s "initial" p = {1} by
      have empty : finish s = ∅ := by
        ext z
        simp [finish,factsHeld,s,fresh,start,row,LifecycleHoleContext.Filled]
      rw [missing,empty]
      exact (show (SDiff.sdiff (SDiff.sdiff ({0,1} : Finset (Fin 3)) ∅) {0}) = {1} from by decide)]
    rfl
  have hp : heldFit c a "initial" p "short" := by
    rw [first]
    refine ⟨by simp [listedPattern,c,keys,p,patternOn],⟨p.judge,.fits,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ep : EligibleIndex c.text a.mission (judgments a.trail) (single p) (only p) (row x) := by
    apply eligible a p (by rw [first]) (oneEligible x (0 : Fin 3)).fit.2.2.1
      (oneEligible x (0 : Fin 3)).fit.2.2.2.2.2
    · rw [first]
      simp [s,fresh,start,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,p,patternOn]
    · rw [first]
      exact (oneEligible x (0 : Fin 3)).fresh
  have refusedStep : b = {s with trail := [.fitted (note p "short") .fits (some {1}),
      .typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "short") "first" .inadequate)
        {1} .inadequate {1} {0}]} := by
    unfold b
    rw [show "initial" = (row x).hole.id from rfl,applyTypingWith c _ _ _ _ hp ep,
      if_pos (show ({1} : Finset (Fin 3)) ⊆ a.mission.wantOf (row x).hole.id by rw [first]; simp [s])]
    have noFacts : finish a = ∅ := by
      rw [first]
      ext z
      simp [finish,factsHeld,s,fresh,start,row,LifecycleHoleContext.Filled]
    have goal : a.mission.wantOf (row x).hole.id = {0,1} := by rw [first]
    simp [missing,partFacts,typingRead,p,patternOn,noFacts,goal,congrArg SavedOn.trail first,congrArg SavedOn.splits first,congrArg SavedOn.current first,
      LifecycleFirstFit.write,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,single,only]
    exact ⟨by rw [first],by decide,by decide⟩
  have second : t = {b with trail := b.trail ++ [.fitted (note u "long") .fits (some ∅)]} := by
    unfold t
    rw [fit b u "long" (by
      rw [refusedStep]
      simp [askable,listedPattern,c,keys,answered,refused,u,p,patternOn,note,citation,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]) (by exact ⟨rfl,by rw [refusedStep]; rfl⟩)]
    rw [show missing b "initial" u = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
        rw [refusedStep]
        change ({0,1} : Finset (Fin 3)) ⊆ {0,1,2}; decide))]
  have hu : heldFit c t "initial" u "long" := by
    rw [second,refusedStep]
    refine ⟨by simp [listedPattern,c,keys,u,p,patternOn],⟨u.judge,.fits,_,List.mem_append_right _ (List.mem_singleton_self _),⟨rfl,rfl⟩,rfl⟩,?_⟩
    simp [refused,u,p,patternOn,note,citation,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have eu : EligibleIndex c.text t.mission (judgments t.trail) (single u) (only u) (row x) := by
    apply eligible t u (by rw [second,refusedStep]) (oneEligible x (0 : Fin 3)).fit.2.2.1
      ⟨⟨0,Finset.mem_singleton_self _⟩,trivial,trivial,trivial⟩
    · rw [second,refusedStep]
      simp [s,fresh,start,row,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,u]
      exact ⟨0,by simp⟩
    · rw [second,refusedStep]
      simp [LifecycleFirstFit.openQuestion,judgments,LifecycleFirstFit.asked,LifecycleFirstFit.question,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,u,p,patternOn]
  have typedStep : d = ⟨(LifecycleFirstFit.write eu (fun _ => "long") "second" .adequate).1,
      t.trail ++ [.typing (LifecycleFirstFit.breadcrumb (row x) u (fun _ => "long") "second" .adequate)],t.splits,t.current⟩ :=
    applyTyping c _ _ _ hu eu (by
      rw [second,refusedStep]
      simp [missing,s,u,row,Finset.sdiff_eq_empty_iff_subset,Finset.subset_iff])
  have empty : narrow c d (row x) = [] := by
    rw [typedStep]
    exact narrowAfterAdequate c ⟨_,t.trail,t.splits,t.current⟩ _ _ _ _ rfl rfl
  have noPart : inHandParts c reopened (row x) = [] := by
    have trail : reopened.trail = [.fitted (note p "short") .fits (some {1}),
        .typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "short") "first" .inadequate) {1} .inadequate {1} {0},
        .fitted (note u "long") .fits (some ∅),.typing (LifecycleFirstFit.breadcrumb (row x) u (fun _ => "long") "second" .adequate)] := by
      change d.trail = _
      rw [typedStep]
      have tt := congrArg SavedOn.trail second
      rw [refusedStep] at tt
      change t.trail ++ _ = _
      rw [tt]; rfl
    have goals : reopened.mission.wantOf "initial" = {0,1,2} := by
      change d.mission.wantOf "initial" = _
      rw [typedStep]
      simp [LifecycleFirstFit.write,single,only,u,row]
    have absent : key p ∉ fitsInHand c reopened (row x) := by
      have denied : p.patternHash ∈ refused (row x).hole.id c.textHash reopened := by
        simp [refused,trail,p,patternOn,c,row,LifecycleStart.row,LifecycleFirstFit.breadcrumb,
          LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
      intro mem
      obtain ⟨entry,here,eq⟩ := List.mem_filterMap.mp mem
      rw [trail] at here
      simp only [List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl|rfl|rfl|rfl
      · dsimp only at eq
        split at eq
        · rename_i h
          obtain ⟨z,same,_,valid,_⟩ := h
          have hash : z.patternHash = p.patternHash := congrArg (fun f => f.cited.hash) same
          exact valid (hash.symm ▸ denied)
        · contradiction
      · contradiction
      · dsimp only at eq
        split_ifs at eq; simp [key,p,u,patternOn,note,citation] at eq
      · contradiction
    unfold inHandParts
    rw [trail]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_neg (fun h => absent h.1)]
    have sub : owed reopened (row x) ⊆ (note u "long").thenFacts := by
      apply Finset.sdiff_subset.trans
      change reopened.mission.wantOf "initial" ⊆ {0,1,2}
      exact goals.le
    rw [if_neg (fun h => (h.2.2.2.2.1.ne_empty (Finset.sdiff_eq_empty_iff_subset.mpr sub)))]
  have erased : narrow c reopened (row x) = [] := by
    unfold reopened narrow
    rw [show d.trail = _ from congrArg SavedOn.trail typedStep]
    simp [row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  refine ⟨by rw [refusedStep],?_,?_,?_,empty,erased,fun h => h.2.2.2.2.elim (· erased) (· noPart)⟩
  · rw [refusedStep]
    simp [narrow,finish,s,fresh,start,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,leavesOut,c,p,citation,patternOn,row,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  · rw [typedStep]
    simp [LifecycleFirstFit.write,single,only,u,row]
  · rw [typedStep]
    simp [LifecycleFirstFit.write,second,refusedStep,s,fresh,start,LifecycleFirstFit.replaceRow,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

theorem extraCases (x : StartInput) (q receipt : String) :
    let p := patternOn x (0 : Fin 3)
    let c := oneView x (0 : Fin 3)
    let a : SavedOn (Fin 3) := ⟨{(fresh x 0).mission with wantOf := fun _ => {0,1,2}},[],[],none⟩
    let s := apply c a (.fitRow "initial") (.fit [(p,q,.fits)])
    let t := apply c s (.typeHole "initial" (key p)) (.typing p q receipt .adequate {1})
    let b : SavedOn (Fin 3) := ⟨{a.mission with wantOf := fun _ => {0,1}, stated := ⟨{1},fun _ _ => "given"⟩},[],[],none⟩
    let h := apply c b (.fitRow "initial") (.fit [(p,q,.fits)])
    let u := apply c h (.typeHole "initial" (key p)) (.typing p q receipt .adequate)
    t.mission = a.mission ∧
    t.trail = s.trail ++ [.typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => q) receipt .inadequate)
      {1} .adequate {1,2} {0}] ∧ narrow c t (row x) = [(q,citation p,p.judge,{0})] ∧
    finish h = {1} ∧ u.mission.wantOf "initial" = {0} ∧
    u.mission.rows = [{row x with hole := {(row x).hole with typing := .typed q}}] := by
  intro p c a s t b h u
  have fit (z : SavedOn (Fin 3)) (e : z.trail = []) :
      apply c z (.fitRow "initial") (.fit [(p,q,.fits)]) =
        {z with trail := [.fitted (note p q) .fits (some (missing z "initial" p))]} := by
    have named : askable c z "initial" p := by
      simp [askable,listedPattern,c,p,oneView,keys,answered,refused,patternOn,e]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c _ _ _ _ named ⟨rfl,by simp [e,c,oneView,samples]⟩,e]
    rfl
  have ready (z : SavedOn (Fin 3)) (rows : z.mission.rows = [row x])
      (fact : (0 : Fin 3) ∈ z.mission.wantOf "initial") (absent : (0 : Fin 3) ∉ finish z) (e : z.trail = []) :
      let y := apply c z (.fitRow "initial") (.fit [(p,q,.fits)])
      heldFit c y "initial" p q ∧
        EligibleIndex c.text y.mission (judgments y.trail) (single p) (only p) (row x) := by
    dsimp only
    rw [fit z e]
    have old := oneEligible x (0 : Fin 3)
    refine ⟨⟨by simp [listedPattern,c,p,oneView,keys,patternOn],⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [refused]⟩,⟨by simp [rows],by simp [rows],rfl,⟨old.fit.1,old.fit.2.1,old.fit.2.2.1,
      rfl,fun sub => absent (sub fact),old.fit.2.2.2.2.2⟩,?_,fun sub => absent (sub (by simp [single,only,p,patternOn])),
      old.fresh,?_⟩⟩
    · intro w
      exact ⟨⟨by simp [rows],rfl⟩,by simp [row],rfl,rfl⟩
    · intro r hr _ diff
      rw [rows] at hr
      exact (diff (congrArg (·.hole.id) (List.mem_singleton.mp hr))).elim
  have sa : s = {a with trail := [.fitted (note p q) .fits (some (missing a "initial" p))]} := fit a rfl
  have hb : h = {b with trail := [.fitted (note p q) .fits (some (missing b "initial" p))]} := fit b rfl
  have empty : finish s = ∅ := by
    rw [sa]
    ext v
    simp [finish,factsHeld,a,fresh,start,row,LifecycleHoleContext.Filled]
  have present : finish h = {1} := by
    rw [hb]
    ext v
    simp [finish,factsHeld,b,a,fresh,start,row,LifecycleHoleContext.Filled]
  have left : heldFit c s "initial" p q ∧ EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) (row x) := ready a rfl (by simp [a]) (by rw [show finish a = finish s from by rw [sa];rfl,empty];simp) rfl
  have right : heldFit c h "initial" p q ∧ EligibleIndex c.text h.mission (judgments h.trail) (single p) (only p) (row x) := ready b rfl (by simp [b]) (by rw [show finish b = finish h from by rw [hb];rfl,present];decide) rfl
  have old : s.mission.wantOf (row x).hole.id = {0,1,2} := by rw [sa]
  have new : h.mission.wantOf (row x).hole.id = {0,1} := by rw [hb]
  have eq : t = {s with trail := s.trail ++ [.typing
      (LifecycleFirstFit.breadcrumb (row x) p (fun _ => q) receipt .inadequate) {1} .adequate {1,2} {0}]} := by
    unfold t
    rw [show "initial" = (row x).hole.id from rfl,applyTypingWith c _ _ _ _ left.1 left.2,
      if_pos (show ({1} : Finset (Fin 3)) ⊆ s.mission.wantOf (row x).hole.id by rw [old]; simp)]
    have compared : missing s (row x).hole.id p = {1,2} := by
      rw [missing,old,empty]
      exact (by decide : ({0,1,2} \ ∅) \ ({0} : Finset (Fin 3)) = {1,2})
    have covered : partFacts s (row x).hole.id p {1} = {0} := by
      rw [partFacts,compared,old]
      exact (by decide : (if ({1} : Finset (Fin 3)) ∪ {1,2} = ∅ then ∅ else ({0,1,2} ∩ ({0} : Finset (Fin 3))) \ {1}) = {0})
    simp only [compared,covered]
    simp [typingRead,LifecycleFirstFit.write,single,only]
  rw [eq]
  refine ⟨by rw [sa],rfl,?_,present,?_⟩
  · rw [sa]
    simp [narrow,finish,a,fresh,start,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,leavesOut,c,p,oneView,patternOn,citation,row,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  · unfold u
    rw [show "initial" = (row x).hole.id from rfl,applyTyping c _ _ _ right.1 right.2
      (by rw [missing,new,present]; exact (by decide : ({0,1} \ {1}) \ ({0} : Finset (Fin 3)) = ∅))]
    have hmission : h.mission = b.mission := by rw [hb]
    simp only [LifecycleFirstFit.write,if_true,hmission]
    simp [single,only,p,patternOn,row,LifecycleFirstFit.replaceRow,b,a,fresh,start,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]


end OmissionExample

/-- The embedding sends the sole fact to v. Successful entries carry only
the cited facts and the original judgment or fill evidence. -/
theorem agreement (x : StartInput) (v : V) (q : String) :
    let a := click (oneView x v) (fresh x v) (.fit [(patternOn x v,q,.fits)])
    let b := click (oneView x v) a (oneProposal x v q)
    let c := click (oneView x v) b (.fill q (evidence .passingWitness))
    Wins (oneView x v) a (.typeHole "initial" (key (patternOn x v))) typeG ∧ Wins (oneView x v) b (.attemptFill "initial") typeG ∧
    b.mission.rows = (first x q).mission.rows ∧ c.mission.rows = (second x q).mission.rows ∧
    typingBelief b "initial" = typingBelief (first x q) "initial" ∧
    b.trail = [.fitted (note (patternOn x v) q) .fits (some ∅),.typing (judge x q .adequate)] ∧
    c.trail = [.fitted (note (patternOn x v) q) .fits (some ∅),.typing (judge x q .adequate),.fill q (evidence .passingWitness) (1/2) (9/10)] ∧
    delivered b = delivered (first x q) ∧ delivered c = delivered (second x q) := by
  let c := oneView x v
  let p := patternOn x v
  let a : SavedOn V := {fresh x v with trail := [.fitted (note p q) .fits (some ∅)]}
  have named : askable c (fresh x v) "initial" p := by
    simp [c,p,askable,listedPattern,oneView,keys,fresh,answered,refused,patternOn]
  have first : choose c (fresh x v) = .fitRow "initial" := by
    apply (two c _ _ (freshOpen x v) _ rfl rfl).1
    simp [fresh,start,actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,row,CanWork,canFill,Available,offer,typingKeys,fullInHand,fitsInHand,needsWrite]
    exact Finset.pair_comm _ _
  have fit : click c (fresh x v) (.fit [(p,q,.fits)]) = a := by
    rw [click,first]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit c _ _ _ _ named ⟨rfl,rfl⟩,show missing (fresh x v) "initial" p = ∅ from freshMissing x v]
    rfl
  have held : heldFit c a "initial" p q :=
    ⟨named.1,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [a,refused]⟩
  have ok : EligibleIndex c.text a.mission (judgments a.trail) (single p) (only p) (row x) := oneEligible x v
  let b : SavedOn V := ⟨{a.mission with
    rows := [{row x with hole := {(row x).hole with typing := .typed q}}]
    wantOf := Function.update a.mission.wantOf "initial" {v}},[.fitted (note (patternOn x v) q) .fits (some ∅),.typing (judge x q .adequate)],[],none⟩
  have ask : offer c a (row x) = [.typeHole "initial" (key p)] := by
    have full := fullFit c held ok (by simp [missing,a,fresh,row,p,patternOn])
    rw [offer,oneKey _ _ _ _ (lastFit c held ok [] rfl (by simp)) full,if_pos full]; rfl
  have w : Wins c a (.typeHole "initial" (key (patternOn x v))) typeG := by
    have h := two c a (.typeHole "initial" (key p)) (by simp [a,fresh,start,delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row])
      (by simp [a,fresh,start,actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row,CanWork,canFill,Available,-one_div]; exact (congrArg (fun z => insert Action.stop z.toFinset) ask).trans (Finset.pair_comm _ _)) rfl rfl
    exact h
  have full : missing a (row x).hole.id p = ∅ := by
    simp [missing,a,fresh,row,p,patternOn]
  have one : click c a (oneProposal x v q) = b :=
    (clickTyping c q "adequacy-review" .adequate held ok w.1 full).trans rfl
  have f : Wins (oneView x v) b (.attemptFill "initial") typeG := by
    have h := two (oneView x v) b (.attemptFill "initial") (by simp [b,a,fresh,delivered,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row])
      (by simp [b,a,fresh,actions,menu,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row,CanWork,canFill,Available]; exact Finset.pair_comm _ _) rfl (by simp [b,prior,row])
    simpa [b,prior,row] using h
  have old := run_two x q
  dsimp only
  rw [show click (oneView x v) (fresh x v) (.fit [(patternOn x v,q,.fits)]) = a from fit,show click (oneView x v) a (oneProposal x v q) = b from one,old.2.1,old.2.2.2.2.2.1,click,f.1]
  refine ⟨w,f,rfl,?_,rfl,rfl,?_,?_,?_⟩ <;>
    simp [b,apply,writeFill,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,prior,
      row,state,a,fresh,start,settled,LifecycleFirstFit.facts,creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,delivered,update,LifecycleTurn.Examples.instrument] <;> norm_num

theorem resume_run (x : StartInput) (q : String) :
    click (seen x) (resume x (some (first x q))) (.fill q (evidence .passingWitness)) = second x q := by
  rw [resume,resumeOn,refreshTyped x (first x q) (by rw [(run_two x q).2.1]; simp [state])]
  rfl

end

@[simp] theorem noteJudge {V : Type} [Fintype V] [DecidableEq V] (p : FittedPattern V) (q j : String) :
    note p q j = note p q ↔ j = p.judge :=
  ⟨congrArg FitNote.judge,fun h => by rw [h]⟩
@[simp] theorem noteJudgment {V : Type} [Fintype V] [DecidableEq V] (p : FittedPattern V)
    (q j : String) (d : FitReply) : note p q j d = note p q ↔ j = p.judge ∧ d = .fits :=
  ⟨fun h => ⟨congrArg FitNote.judge h,congrArg FitNote.judgment h⟩,fun h => by rw [h.1,h.2]⟩
@[simp] theorem patternJudge (x : StartInput) (q : String) :
    (note (pattern x) q).fitter = "author" ∧ (note (pattern x) q).judge = "judge" := ⟨rfl,rfl⟩
end DarkTower.WarMachine.LifecycleClick
