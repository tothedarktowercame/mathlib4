import DarkTower.WarMachine.WholeClick
import DarkTower.WarMachine.SituatedSplitOrder
import DarkTower.WarMachine.WholeClickQuotedLemma
import DarkTower.WarMachine.WholeClickSplitMoves

/-! A choice made with fuel, the exit with less, and the change to the
work key. Both the worker and the second judge use the original work
revision. The old statement was found at fault. Starting with two fits
in hand lets the click finish within four moves. -/
namespace DarkTower.WarMachine.WholeClick.Retype
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleClick (Action EntryOn SavedOn VerdictOn key delivered)
open LifecycleRetype.Example (claim fail pass new)
open LifecyclePatternInput (FittedPattern)
open SituatedNextMove (ordered first holeTies extra)
open SituatedPlanFuel (Decision)
open SelectionFeasibility (readings belief chance)
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => Decidable.decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

abbrev X := WholeClick.Example.x
abbrev Q := WholeClick.Example.q
def next := Q ++ "!"
def p := LifecycleClick.pattern X
def other := LifecycleClick.alternative X
def supply := [p,other]
def view := LifecycleClick.enlarged X
def start := LifecycleClick.resume X none
def two : VerdictOn Unit := .fit [(p,Q,.fits),(other,next,.fits)]
def ready := LifecycleClick.apply view start (.fitRow "initial") two
def old := Action.typeHole "initial" (key p)
def fresh := Action.typeHole "initial" (key other)
def attempt := Action.attemptFill "initial"
def question := Action.askSplit "initial"
def firstAnswer := LifecycleClick.proposal X Q .adequate
def finding : VerdictOn Unit := .fill Q fail [] (some (claim .statement))
def answer : VerdictOn Unit := .typing other next "adequacy-review" .adequate
def passAnswer : VerdictOn Unit := .fill next pass
def typed := LifecycleClick.apply view ready old firstAnswer
def failed := LifecycleClick.apply view typed attempt finding
def w : LifecycleRetype.Withdrawal := ⟨"initial",Q,3,key other,next⟩
def rewritten := LifecycleRetype.retype view failed w answer
def endState := LifecycleClick.apply view rewritten attempt passAnswer

def reply : ReplyOn Unit := fun s _ a => match a with
  | .typeHole _ k => if k = key p then firstAnswer else answer
  | .attemptFill _ => if s.trail.length = 3 then finding else passAnswer
  | .fitRow _ => two
  | _ => .nothing

/-- A saved positive note does not change the first layer's feasibility
reading. Its full pattern must be supplied again. -/
def input (fuel : ℕ) : ClickInputOn Unit :=
  {WholeClick.Example.i₁ with
    saved := fun id => if id = "a" then some ready else none
    view := fun _ => view
    patterns := fun _ => supply
    fuel := some fuel}

def trace (n : ℕ) := drive reply plannedLength ready view supply none LifecycleCostLearning.initial LifecyclePreferenceTable.initial (some n)
def chose (s : SavedOn Unit) (n : ℕ) := plan s view supply (some n)

open LifecycleClick (state pattern alternative note altNote judge)
open LifecycleStart (row)
open LifecycleRetype (candidate openFor current clear withdraw)
open LifecycleRetype.Example (faultEntry)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstFit (EligibleIndex)
open LifecycleClick (heldFit single only judgments settled missing)

def target := {row X with hole := {(row X).hole with typing := .typed Q}, belief := some (1/10)}
def notes : List (EntryOn Unit) := [.fitted (note p Q) .fits (some ∅),altNote X next]
def trail := notes ++ [.typing (judge X Q .adequate)]
def diagnoses := trail ++ [faultEntry .statement]

theorem fits : ready = state X .untyped (1/2) notes := by
  simp [ready,start,two,view,p,other,notes,LifecycleClick.apply,LifecycleClick.recordFit,
    LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
    LifecycleClick.answered,LifecycleClick.refused,LifecycleClick.listedPattern,note,
    LifecycleClick.citation,LifecycleClick.FitNote.independent,LifecycleClick.FitNote.positive,
    LifecycleClick.keys,key,missing,LifecycleClick.finish,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,LifecycleStart.start,row,
    pattern,alternative,LifecycleClick.patternOn,altNote,LifecycleClick.enlarged,
    LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.seen,LifecycleClick.samples,state]

theorem started (n : ℕ) :
    click (input n) reply = .work (SelectionRunRecord.run WholeClick.Example.raw) "a"
      (chose ready n) {trace n with listIssue := some .noList} := by
  have fed : (input n).fed = WholeClick.Example.raw := by
    change WholeClickDelivered.feedOn (input n).saved WholeClick.Example.raw = _
    have yes : SelectionFeasibility.fromSave (some ready) =
        SelectionFeasibility.fromSave (V := Unit) none := by
      rw [fits]
      rfl
    unfold WholeClickDelivered.feedOn
    congr 1
    · have stay : delivered ready = false := by
        rw [fits]
        simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,state,row,LifecycleStart.start]
      simp [input,WholeClick.Example.raw,SelectionMissionField.Example.a,SelectionMissionField.Example.b,
        SelectionMissionField.Example.e,SelectionMissionField.Example.row,WholeClickDelivered.markOn,
        SelectionMissionField.Row.id,stay]
    · funext id
      dsimp only [input]
      split
      · change (_ || WholeClickDelivered.pending ready) = _
        rw [show WholeClickDelivered.pending ready = false by rw [fits]; rfl]
        exact Bool.or_false _
      · exact Bool.or_false _
    · funext id
      dsimp only [input]
      split
      · exact yes
      · rfl
  have found : lookup (input n) 1 = some SelectionMissionField.Example.a := by
    simp [lookup,fed,WholeClick.Example.disposed3]
    rfl
  unfold click decide
  dsimp only
  simp only [fed,WholeClick.Example.result3.1.1,found]
  simp only [input,WholeClick.Example.i₁,WholeClick.Example.input3,
    show SelectionMissionField.Example.a.kind ≠ .set [] by decide,
    show SelectionMissionField.Example.a.pin = some SelectionMissionField.Example.pin from rfl,
    show SelectionMissionField.Example.a.id = "a" from rfl,
    ne_eq, not_true_eq_false,or_self,if_false]
  rfl

theorem acceptedFits :
    let r := row X
    let valid := fun f q => heldFit view ready r.hole.id f q ∧
        EligibleIndex view.text ready.mission (judgments ready.trail) (single f) (only f) r
    valid p Q ∧ valid other next := by
  dsimp only
  rw [fits]
  have same : (state X .untyped (1/2) notes).mission = LifecycleStart.start X := by
    simp [state,LifecycleStart.start,row]
  constructor
  · constructor
    · refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,List.mem_cons_self,⟨rfl,rfl⟩,rfl⟩,?_⟩
      · simp [view,p,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.keys]
      · simp [state,notes,altNote,LifecycleClick.refused]
    · rw [same]
      exact LifecycleClick.eligible X notes (by simp [LifecycleFirstFit.openQuestion,judgments,notes,altNote])
  · constructor
    · refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,rfl⟩,?_⟩
      · simp [view,other,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.keys,
          LifecycleClick.draft,key]
      · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      · simp [state,notes,altNote,LifecycleClick.refused]
    · rw [same]
      exact LifecycleClick.alternate X notes (by simp [LifecycleFirstFit.openQuestion,judgments,notes,altNote])

theorem readyKeys : LifecycleClick.typingKeys view ready (row X) = [key p,key other] := by
  have a := acceptedFits.1
  have b := acceptedFits.2
  have cover (f : FittedPattern Unit) (q : String) (m : EntryOn.fitted (note f q) .fits (some ∅) ∈ ready.trail)
      (named : heldFit view ready (row X).hole.id f q) (e : f.square.thenYields = Finset.univ) (good : (note f q).positive) :
      LifecycleClick.coversKey view ready (row X) (key f) :=
    ⟨_,_,m,rfl,named.1.1,named.1.2.1,good,by
      change _ ⊆ f.square.thenYields
      rw [e]
      exact Finset.subset_univ _⟩
  have first := cover p Q (by rw [fits]; exact List.mem_cons_self) a.1 rfl ⟨rfl,rfl⟩
  have second := cover other next (by rw [fits]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) b.1 rfl ⟨rfl,rfl⟩
  have enter : LifecycleClick.fitsInHand view ready (row X) = [key p,key other] := by
    have trailEq : ready.trail = notes := congrArg (·.trail) fits
    have readOne (f : FittedPattern Unit) (q : String)
        (eq : EligibleIndex view.text ready.mission (judgments ready.trail) (single f) (only f) (row X))
        (named : heldFit view ready (row X).hole.id f q)
        (good : (note f q).positive ∧ LifecycleClick.mayJudge view ready (note f q).cited.hash (note f q).judge) :
        (if ∃ u : FittedPattern Unit, note u (note f q).statement (note f q).judge (note f q).judgment = note f q ∧
          LifecycleClick.listedPattern view (row X).hole.id u ∧
          u.patternHash ∉ LifecycleClick.refused (row X).hole.id view.textHash ready ∧
          EligibleIndex view.text ready.mission (judgments notes) (single u) (only u) (row X) then
          (if (note f q).positive ∧ LifecycleClick.mayJudge view ready (note f q).cited.hash (note f q).judge then
            some ((note f q).cited.name,(note f q).cited.hash) else none) else none) = some (key f) := by
      rw [← trailEq,if_pos ⟨f,rfl,named.1,named.2.2,eq⟩,if_pos good]
      rfl
    have ok₁ : (note p Q).positive ∧ LifecycleClick.mayJudge view ready (note p Q).cited.hash (note p Q).judge := by
      rw [fits]; exact ⟨⟨rfl,rfl⟩,rfl⟩
    have ok₂ : (note other next).positive ∧ LifecycleClick.mayJudge view ready (note other next).cited.hash (note other next).judge := by
      rw [fits]; exact ⟨⟨rfl,rfl⟩,rfl⟩
    have firstNote := readOne p Q a.2 a.1 ok₁
    have nextNote := readOne other next b.2 b.1 ok₂
    simp only [LifecycleClick.fitsInHand,trailEq,notes,altNote,List.filterMap_cons,List.filterMap_nil]
    rw [notes,altNote] at firstNote nextNote
    rw [other] at nextNote
    rw [firstNote,nextNote]
    rfl
  rw [LifecycleClick.typingKeys,enter]
  simp [first,second]

theorem initialTyping : typed = state X (.typed Q) (1/2) trail := by
  have e := LifecycleClick.eligible X notes (by simp [LifecycleFirstFit.openQuestion,judgments,notes,altNote])
  have ok : EligibleIndex view.text (state X .untyped (1/2) notes).mission
      (judgments notes) (single p) (only p) (row X) := by
    have same : (state X .untyped (1/2) notes).mission = LifecycleStart.start X := by
      simp [state,LifecycleStart.start,row]
    rw [same]
    exact e
  have named : heldFit view (state X .untyped (1/2) notes) (row X).hole.id p Q := by
    refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,List.mem_cons_self,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · simp [view,p,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.keys]
    · simp [state,notes,altNote,LifecycleClick.refused]
  rw [typed,fits,firstAnswer,LifecycleClick.proposal]
  exact (LifecycleClick.applyTyping view Q "adequacy-review" .adequate named ok
    (LifecycleClick.oneComparison ok)).trans rfl

theorem bad : failed = state X (.typed Q) (1/10) diagnoses := by
  rw [failed,initialTyping]
  simp [finding,view,attempt,LifecycleClick.apply,LifecycleClick.prior,claim,fail,LifecycleClick.validReview,
    LifecycleClick.finalVerdict,LifecycleClick.writeFill,state,LifecycleClick.canFill,
    LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
    LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
    LifecycleClick.auditOf,LifecycleClick.effectiveReview,LifecycleClick.omittedFault,LifecycleClick.update,LifecycleTurn.Examples.instrument,
    LifecycleClick.typingBelief,diagnoses,trail,notes,altNote,judge,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,LifecycleClick.patternOn,
    faultEntry,LifecycleRetype.Example.x,LifecycleRetype.Example.q,Q,p,next,X,
    WholeClick.Example.x,WholeClick.Example.q,WholeClick.Example.input3,
    SelectionMissionField.Example.pin,LifecycleStart.fromRow,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleStart.Example.single,LifecycleStart.Example.text]
  norm_num

theorem waiting : openFor view failed target Q 3 := by
  rw [bad]
  refine ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [target,row],?_,rfl,rfl,?_,?_⟩
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,target]
  · simp [LifecycleRetype.finding,LifecycleRetype.latest,LifecycleRetype.concerns,state,diagnoses,
      trail,notes,faultEntry,claim,fail,LifecycleClick.evidence,target,row,view,LifecycleClick.enlarged,
      LifecycleClick.seen,X,WholeClick.Example.x,WholeClick.Example.input3,SelectionMissionField.Example.pin]
    exact ⟨rfl,rfl⟩
  · intro t h _
    exact List.mem_singleton.mp h

theorem withdrawn : withdraw failed "initial" = state X .untyped (1/10) diagnoses := by
  rw [bad]
  simp [withdraw,clear,state,row,LifecycleStart.start]

theorem approved : candidate view failed target other next := by
  refine ⟨⟨⟨Q,3,waiting,by simp [next]⟩,?_,?_⟩,?_⟩
  · rw [bad]
    refine ⟨⟨rfl,rfl,?_⟩,⟨"judge",.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [view,other,LifecycleClick.enlarged,LifecycleClick.draft,key]
    · simp [state,diagnoses,trail,notes,altNote,faultEntry,other,p,alternative,pattern,note,
        LifecycleClick.citation,LifecycleClick.patternOn]
    · simp [view,LifecycleClick.enlarged,LifecycleClick.Draft.listing,LifecycleClick.draft,
        LifecycleClick.seen,LifecycleClick.samples,state,diagnoses,trail,notes,altNote,faultEntry,
        key,note,LifecycleClick.citation,other,p,alternative,pattern,LifecycleClick.patternOn]
    · simp [LifecycleClick.refused,state,diagnoses,trail,notes,altNote,judge,faultEntry,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        p,other,pattern,alternative,LifecycleClick.patternOn]
  · unfold LifecycleRetype.eligible
    rw [show target.hole.id = "initial" from rfl,withdrawn,bad]
    have ok := LifecycleClick.alternate X diagnoses (by
      simp [LifecycleFirstFit.openQuestion,diagnoses,trail,notes,altNote,judgments,judge,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        LifecycleFirstFit.asked,LifecycleFirstFit.question,p,pattern,alternative,LifecycleClick.patternOn,faultEntry])
    refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,?_,?_,?_,ok.fresh,?_⟩
    · exact ⟨ok.fit.1,ok.fit.2.1,ok.fit.2.2.1,ok.fit.2.2.2.1,by
        simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,clear,target],ok.fit.2.2.2.2.2⟩
    · exact fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [clear,target,row],rfl,rfl⟩
    · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,
        single,other,alternative,pattern,LifecycleClick.patternOn]
    · intro u hu _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hu))).elim
  · rw [bad]
    refine ⟨note other next,some ∅,?_,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · simp [LifecycleClick.owed,withdraw,state,target,row,clear,LifecycleStart.start,
        note,other,alternative,pattern,LifecycleClick.patternOn,LifecycleClick.finish,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled]

theorem faulted : SituatedRetyping.barred view failed "initial" Q := by
  rw [bad]
  exact ⟨faultEntry .statement,List.mem_append_right _ (List.mem_singleton_self _),
    rfl,rfl,rfl,rfl,_,rfl,rfl⟩

theorem useSecond : SituatedRetyping.usable view failed target other next := by
  refine ⟨approved,?_⟩
  rw [bad]
  simp [SituatedRetyping.barred,SituatedRetyping.fault,state,diagnoses,trail,notes,
    faultEntry,claim,LifecycleRetype.Example.q,Q,next,WholeClick.Example.q,altNote]

theorem directWrite :
    rewritten = state X (.typed next) (1/2) (diagnoses ++
      [.typing (LifecycleFirstFit.breadcrumb (row X) other (fun _ => next) "adequacy-review" .adequate)]) := by
  have full : missing failed "initial" other = ∅ := by
    rw [bad]
    simp [missing,LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,state,row,other,alternative,pattern,LifecycleClick.patternOn,LifecycleStart.start]
  have h := LifecycleRetype.write view failed target other next Q 3 approved.1
    "adequacy-review" .adequate ∅ "" (Finset.empty_subset _)
  rw [rewritten,answer,show w = LifecycleRetype.record target Q 3 other next from rfl,h]
  rw [show missing failed target.hole.id other = ∅ from full]
  have empty : LifecycleClick.partFacts (withdraw failed target.hole.id) target.hole.id other ∅ = ∅ := by
    rw [show target.hole.id = "initial" from rfl]
    rw [withdrawn]
    simp [LifecycleClick.partFacts,missing,LifecycleClick.finish,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,state,row,other,alternative,
      pattern,LifecycleClick.patternOn,LifecycleStart.start]
  rw [empty]
  simp [LifecycleRetype.replace,LifecycleRetype.reset,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,single,only,
    clear,withdraw,bad,state,target,row,LifecycleStart.start,other,alternative,pattern,LifecycleClick.patternOn,provisional, LifecycleClick.typingRead]

theorem lastFill :
    endState = {rewritten with
      mission := (state X (.filled next) (9/10) []).mission
      trail := rewritten.trail ++ [.fill next pass (1/2) (9/10)]} := by
  rw [endState,directWrite]
  simp [LifecycleClick.apply,LifecycleClick.prior,passAnswer,LifecycleRetype.Example.pass,fail,LifecycleClick.writeFill,state,LifecycleClick.canFill,
      LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,provisional,LifecycleSplit.repeatedRevision,
      LifecycleSplit.restoreCompleted,LifecycleClick.auditOf,LifecycleClick.effectiveReview,LifecycleClick.omittedFault,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      diagnoses,trail,notes,altNote,judge,faultEntry,other,p,alternative,pattern,LifecycleClick.patternOn,
      LifecycleRetype.Example.q,Q,next,WholeClick.Example.q,attempt]
  norm_num

theorem facts :
    LifecycleClick.prior typed attempt = 1/2 ∧ LifecycleClick.prior failed attempt = 1/10 ∧
    LifecycleClick.typingBelief failed "initial" = 1/2 ∧
    LifecycleClick.prior rewritten attempt = 1/2 ∧
    LifecycleClick.typingBelief rewritten "initial" = 9/10 ∧
    LifecycleClick.prior endState attempt = 9/10 ∧ delivered endState = true ∧
    readings failed = [.recordedMismatch] ∧ readings endState = [.recordedMismatch,.passingWitness] := by
  rw [lastFill,directWrite,bad,initialTyping]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩
  simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]

theorem reading : chance (belief (readings failed)) = 2/11 ∧
    chance (belief (readings endState)) = 2/3 := by
  rw [facts.2.2.2.2.2.2.2.1,facts.2.2.2.2.2.2.2.2]
  refine ⟨?_,?_⟩
  · simp (disch := decide) [chance,belief,DarkTower.AIF.SlowUpdate.update,DarkTower.AIF.SlowUpdate.post,
      DarkTower.AIF.SlowUpdate.evid,SelectionFeasibility.prior,SelectionFeasibility.states,Finset.sum_insert,
      DarkTower.AIF.SlowUpdate.lik,SelectionFeasibility.channel,CascadeEFE.finiteKernel,
      SelectionFeasibility.likelihood,LifecycleTurn.instrumentLikelihood,provisional,LifecycleTurn.Examples.instrument]
    norm_num
  · rw [← LifecycleRetype.Example.delivery.2.2.1]
    exact LifecycleRetype.Example.delivery.2.2.2

theorem freshQuestion :
    "initial" ∈ SituatedRetyping.requests LifecycleRetype.Example.c LifecycleRetype.Example.alone := by
  let t := LifecycleRetype.Example.target
  have openR : openFor LifecycleRetype.Example.c LifecycleRetype.Example.alone t Q 2 := by
    refine ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [t,LifecycleRetype.Example.target,row],?_,
      rfl,rfl,rfl,fun _ h _ => List.mem_singleton.mp h⟩
    simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,
      LifecycleRetype.Example.alone,state,t,LifecycleRetype.Example.target,row,LifecycleStart.start]
  have present : t ∈ LifecycleRetype.Example.alone.mission.rows := List.mem_singleton_self _
  apply SituatedRetyping.freshRequest _ _ t present
  · refine ⟨⟨Q,2,openR⟩,?_⟩
    rintro ⟨k,_,f,comp,mem,_,_,_,_,notOld⟩
    simp [LifecycleRetype.Example.alone,state] at mem
    rcases mem with ⟨rfl,_⟩|bad
    · exact notOld ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        rfl,rfl,rfl,rfl,_,rfl,rfl⟩
    · cases bad
  · have active : SituatedRetyping.currentFault LifecycleRetype.Example.c LifecycleRetype.Example.alone t.hole.id = true :=
      List.any_eq_true.mpr ⟨t,present,decide_eq_true ⟨rfl,Q,2,openR⟩⟩
    refine fun h => ?_
    rcases h with h|⟨e,he,eq⟩
    · exact Bool.false_ne_true (h.2.2.symm.trans active)
    · simp [LifecycleRetype.Example.alone,state] at he
      rcases he with rfl|rfl|rfl <;> contradiction

theorem withdrawalsKnown :
    w ∈ SituatedRetyping.withdrawals view failed supply ∧
      ∀ a ∈ SituatedRetyping.withdrawals view failed supply, a = w := by
    constructor
    · have pos := waiting.2.2.2.2.2.1
      exact List.mem_flatMap.mpr ⟨target,waiting.1.1,List.mem_filterMap.mpr
        ⟨(other,next),(LifecycleRetype.listed _ _ _ _ _ _).mpr ⟨by simp [supply],approved⟩,by
          dsimp only
          rw [SituatedRetyping.replacement,dif_pos useSecond]
          have found := useSecond.1.1.1.choose_spec.choose_spec.1
          have at3 := Option.some.inj (found.2.2.2.2.2.1.symm.trans pos)
          have original := LifecycleHole.HoleTyping.typed.inj (found.2.2.2.2.1.symm.trans waiting.2.2.2.2.1)
          dsimp only
          rw [at3,original];rfl⟩⟩
    · intro a ha
      obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ha
      obtain ⟨⟨p',q'⟩,m,yes⟩ := List.mem_filterMap.mp h
      rw [bad] at hr
      have same : r = target := List.mem_singleton.mp hr
      subst r
      obtain ⟨inSupply,ok⟩ := (LifecycleRetype.listed _ _ _ _ _ _).mp m
      simp only [supply,List.mem_cons,List.not_mem_nil,or_false] at inSupply
      have word : p' = other ∧ q' = next := by
        obtain ⟨j,d,a,entered,_⟩ := ok.1.2.1.2.1
        rw [bad] at entered
        rcases inSupply with rfl|rfl
        · simp [state,diagnoses,trail,notes,altNote,faultEntry,p,pattern,alternative,
            LifecycleClick.patternOn,note,LifecycleClick.citation] at entered
          exact (LifecycleRetype.different _ _ _ _ waiting ((show q' = Q by tauto) ▸ ok)).elim
        · simp [state,diagnoses,trail,notes,altNote,faultEntry,other,pattern,alternative,
            LifecycleClick.patternOn,note,LifecycleClick.citation] at entered
          exact ⟨rfl,by tauto⟩
      obtain ⟨rfl,rfl⟩ := word
      dsimp only at yes
      rw [SituatedRetyping.replacement,dif_pos useSecond] at yes
      have found := useSecond.1.1.1.choose_spec.choose_spec.1
      have at3 := Option.some.inj (found.2.2.2.2.2.1.symm.trans waiting.2.2.2.2.2.1)
      have original := LifecycleHole.HoleTyping.typed.inj (found.2.2.2.2.1.symm.trans waiting.2.2.2.2.1)
      dsimp only at yes
      rw [at3,original] at yes
      exact (Option.some.inj yes).symm
theorem replaced :
    SituatedRetyping.special view failed ∧
    SituatedRetyping.withdrawal view failed supply fresh = some w ∧
    SituatedRetyping.byConvention (some w) [some fresh,some question] = some "by convention" := by
  refine ⟨.inl ⟨target,waiting.1.1,Q,3,waiting⟩,?_,by simp [SituatedRetyping.byConvention,w,question]⟩
  have eq := withdrawalsKnown
  unfold SituatedRetyping.withdrawal
  cases h : (SituatedRetyping.withdrawals view failed supply).find? (fun a => fresh == .typeHole a.row a.fit) with
  | none => have no := List.find?_eq_none.mp h w eq.1; simp [w,fresh] at no
  | some a => exact congrArg some (eq.2 a (List.mem_of_find?_eq_some h))

/-- The fault keeps the option to try a different fit. A second fault
on that fit cannot reopen the first statement on these bytes. -/
theorem cannotAlternate :
    let t := LifecycleClick.apply view rewritten attempt
      (.fill next {fail with artifactRevision := "other work"} [] (some (claim .statement)))
    SituatedRetyping.barred view t "initial" Q ∧
    ∀ r, ¬ SituatedRetyping.usable view t r p Q := by
  intro t
  have membership : faultEntry .statement ∈ t.trail := by
    have old : faultEntry .statement ∈ failed.trail := by
      rw [bad]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have h := (LifecycleRetype.trailKept view failed w answer).1
    exact (LifecycleClick.applyPrefix view rewritten attempt
      (.fill next {fail with artifactRevision := "other work"} [] (some (claim .statement)))).subset (h.subset old)
  have no : SituatedRetyping.barred view t "initial" Q :=
    ⟨_,membership,rfl,rfl,rfl,rfl,_,rfl,rfl⟩
  refine ⟨no,fun r h => ?_⟩
  have id := h.1.1.2.1.1.1
  exact h.2 (by rw [← id]; exact no)

/-- The probability of a gain on a row with one outstanding fact is the
same for both alternatives. Use the actual score comparison. -/
theorem equalChoices {A : Type} [Fintype A] [DecidableEq A] (s : SavedOn Unit)
    (q : EndPrediction Unit A Empty) (g : Finset A → Finset Empty → Prop)
    (hs : LifecycleClick.finish s = ∅)
    (empty : g ∅ ∅) (one : ∀ i, g {i} ∅)
    (onlyOne : ∀ sq, g sq ∅ → ∀ i ∈ sq, ∀ j ∈ sq, i = j)
    (idle : ∀ p y z, p.phase ≠ .justHanded ∨ p.squares = ∅ →
        q.mass p y z = if z = y then 1 else 0)
    (pos : ∀ p y z, 0 < q.mass p y z → y ⊆ z)
    (same : ∀ i j, SplitExample.predictionAfter q i = SplitExample.predictionAfter q j)
    (k : A) (f : A → Action) :
    (SituatedNextMove.tied s (by decide : 2 ≤ 4) (SituatedFitRow.buildTrial s q g (by decide))).image
      (SituatedNextMove.translate f) = Finset.univ.image (fun i => some (f i)) := by
  let ht : 2 ≤ plannedLength := by decide
  have work (i : A) := (SplitExample.tiedAt q idle s g empty one onlyOne pos hs i).mpr
    (fun j => by rw [same i j])
  have no := SituatedNoReturn.comparison ht s g q k empty (one k)
    (SituatedNoReturn.ScoreOrder ht s g q idle pos k)
  ext a
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    cases i with
    | addSquare i => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | addJoining j => exact j.elim
    | handOver => exact (no hi).elim
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,work i,rfl⟩

theorem twoPlans {A : Type} [Fintype A] [DecidableEq A] (g : Finset A → Finset Empty → Prop)
    (u v : A) (different : u ≠ v) (all : ∀ i, i = u ∨ i = v)
    (empty : g ∅ ∅) (one : ∀ i, g {i} ∅)
    (onlyOne : ∀ sq, g sq ∅ → ∀ i ∈ sq, ∀ j ∈ sq, i = j) :
    (SituatedAllowedPlans.orders g 4).card = 3 := by
  have eq : SituatedAllowedPlans.orders g 4 = {[],[u],[v]} := by
    ext xs
    rw [SituatedAllowedPlans.listed]
    constructor
    · rintro ⟨nd,_,good⟩
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => rcases all a with rfl|rfl <;> simp
        | cons b tail =>
          have same := onlyOne _ good a (by simp) b (by simp)
          subst b
          simp at nd
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl) <;> simp [empty,one]
  rw [eq]
  simp [different]

theorem initialChoice (l : LifecycleFirstFit.Catalogue Unit)
    (cat : SituatedMove.catalogue view ready supply = .inr l)
    (available : ¬SituatedRetyping.special view ready)
    (openRow : delivered ready = false) (plain : extra view ready = [])
    (noAsk : SituatedFitRow.requests view ready = ∅)
    (idle : SituatedHandOver.attempts view ready = ∅)
    (free : SituatedHandOver.free ready)
    (order : ordered view ready = [old,fresh])
    (size : l.length = 2)
    (rowId : ∀ i : SituatedMissionTrial.I l, (l.get i).1.rowId = "initial")
    (full : ∀ i : SituatedMissionTrial.I l, SituatedHandOver.yields l ready i = {()})
    (actions : Finset.univ.image (fun i => some (SituatedNextMove.typing l i)) = {some old,some fresh}) :
    chose ready 3 = .act old [some old,some fresh] [] := by
  let ht : 2 ≤ plannedLength := by decide
  let h := SituatedMove.inHand view ready supply l cat
  let law := SituatedHandOver.forecast view l ready
  let good := SituatedMissionTrial.allowed view l ready
  have one (i) : good {i} ∅ := by
    refine ⟨?_,?_⟩
    · intro j _
      exact (h.1 j).imp fun _ h => h.1
    · simp
  have onlyOne (sq) (ok : good sq ∅) (i) (hi : i ∈ sq) (j) (hj : j ∈ sq) :
      i = j := ok.2 _ hi _ hj (.inl ((rowId _).trans (rowId _).symm))
  have same (i j : SituatedMissionTrial.I l) :
      SplitExample.predictionAfter law i = SplitExample.predictionAfter law j := by
    funext z
    unfold SplitExample.predictionAfter
    rw [SituatedHandOver.single _ _ _ _ _ _ rfl idle i rfl free,
      SituatedHandOver.single _ _ _ _ _ _ rfl idle j rfl free,
      rowId,rowId,full,full]
  have won := equalChoices ready law good (by
      rw [fits]
      simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,state,row,LifecycleStart.start,LifecycleHoleContext.contextOf])
    (by simp [good,SituatedMissionTrial.allowed]) one onlyOne
    (fun p y z m => SituatedHandOver.unchanged _ _ _ _ _ _ (m.imp id fun a => ⟨idle,a⟩))
    (fun _ _ _ m => SituatedNoReturn.preserves _ _ _ _ _ _ _ _ _ _ m)
    same ⟨0,by omega⟩ (SituatedNextMove.typing l)
  have enough : SituatedPlanFuel.count (T := 4) view l ready ≤ 3 := by
    rw [SituatedPlanFuel.count,if_pos plain,if_pos noAsk]
    rw [SituatedPlanFuel.lengthEq _ (SituatedPlanFuel.catalogueOrder l) (List.nodup_finRange _) (fun i => List.mem_finRange i)]
    have every (i : SituatedMissionTrial.I l) :
        i = ⟨0,by omega⟩ ∨ i = ⟨1,by omega⟩ := by
      have bound := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with z|z
      · exact .inl (Fin.ext z)
      · exact .inr (Fin.ext z)
    exact (twoPlans good _ _ (by simp) every (by simp [good,SituatedMissionTrial.allowed]) one onlyOne).le
  have exactChoice := (SituatedReplan.sufficient ht view ready supply 3 ⟨available,by
    intro m eq; rw [cat] at eq; cases eq; exact enough⟩)
  unfold chose plan
  change (SituatedReplan.compare ht view ready supply (some 3)).1 = _
  rw [exactChoice,show (SituatedReplan.compare ht view ready supply none).1 =
      SituatedMove.decideMove view ready supply ht from rfl,SituatedMove.resolved _ _ _ _ openRow cat]
  have best : SituatedNextMove.winners view l ready ht h = {some old,some fresh} := by
    rw [SituatedNextMove.winners,if_pos plain,SituatedNextMove.ordinaryWinners,
      SituatedFitRow.trial,SituatedFitRow.trialFor,if_pos noAsk]
    exact won.trans actions
  simp [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,SituatedNextMove.additions,
    best,order,first,SituatedMove.ties,old,fresh,p,other,key,LifecycleClick.alternative,
    LifecycleClick.pattern,LifecycleClick.patternOn]

/-- Unfinished scans never play any first move from their partial
leaders. A terminal return keeps that comparison, including the zero
fuel case where the operator gets the whole list left over. -/
theorem shortStart (l : LifecycleFirstFit.Catalogue Unit)
    (cat : SituatedMove.catalogue view ready supply = .inr l)
    (ordinary : ¬SituatedRetyping.special view ready)
    (openRow : delivered ready = false) (idle : SituatedHandOver.attempts view ready = ∅)
    (less : 0 < SituatedPlanFuel.count (T := 4) view l ready) :
    (trace 0).moves = [] ∧ (trace 0).ending = .returned (SituatedMove.reasons ready) ∧
    ((trace 0).terminal.bind Decision.record).isSome = true ∧
    (store' (input 0) reply "a").map (fun s => s.trail.getLast?) =
      some (some (.returned (SituatedMove.reasons ready) false)) := by
  let ht : 2 ≤ plannedLength := by decide
  have r := SituatedReplan.returnedAtBound ht view ready supply ordinary 0 l openRow cat less idle
  have before : plan ready view supply (some 0) = .returned (SituatedMove.reasons ready) := r.1
  have record := (SituatedReplan.atBound ht view ready supply ordinary 0 l openRow cat less).2
  have kept : (SituatedReplan.decideMove (by decide : 2 ≤ plannedLength) view ready supply 0).record.isSome = true := by
    rw [record];rfl
  rw [store',started,storeAt]
  simp only [trace,show plannedLength = 4 from rfl,driveStepDefault,before,compared,SituatedReplan.compare,
    Option.bind_some,kept,closeStore,saveMoves,List.take_nil,List.foldl_nil,
    List.length_nil,zero_le,if_true,Function.update_self,TraceOn.saved,persisted,LifecycleClick.appendReturn,
    List.any_nil,Option.map_some,List.getLast?_append,List.getLast?_singleton]
  exact ⟨trivial,trivial,trivial,rfl⟩

def both : LifecycleFirstFit.Catalogue Unit := [(p,.fits),(other,.fits)]

theorem inOrder : ordered view ready = [old,fresh] := by
  have work : LifecycleHoleWork.CanWork ready.mission.rows (row X) (.typeHole "initial" "") := by
    rw [fits]
    simp [LifecycleHoleWork.CanWork,state,LifecycleHoleRows.Available,row,LifecycleStart.start]
  have no : ¬LifecycleClick.canFill ready (row X) (row X).hole.id := by
    intro h
    obtain ⟨_,eq⟩ := h.2.2.2.1
    cases eq
  have more : extra view ready = [] := by
    apply SituatedNextMove.noTextList
    rw [fits]
    intro r hr
    rw [show r = row X from List.mem_singleton.mp hr]
    exact ⟨rfl,fun h => no (by rw [fits]; exact h.1)⟩
  have openRow : ¬settled ready (row X) := by
    rw [fits]
    simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  have yes := LifecycleClick.fullFit view acceptedFits.1.1 acceptedFits.1.2
    (LifecycleClick.oneComparison acceptedFits.1.2)
  rw [ordered,more,List.map_nil,SituatedNextMove.beforeFit_nil,
    show ready.mission.rows = [row X] from by rw [fits]; rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg openRow,if_pos (show LifecycleHoleWork.CanWork [row X] (row X) (.typeHole (row X).hole.id "") from by rw [← show ready.mission.rows = [row X] from by rw [fits]; rfl]; exact work),if_neg no,
    LifecycleClick.offer,readyKeys,if_pos yes]
  rfl

theorem onHand : SituatedMove.catalogue view ready supply = .inr both := by
  have a : SituatedMove.test view ready ("initial",key p) p = true :=
    decide_eq_true ⟨rfl,⟨Q,acceptedFits.1.1,LifecycleClick.oneComparison acceptedFits.1.2⟩,
      row X,acceptedFits.1.2⟩
  have b : SituatedMove.test view ready ("initial",key other) other = true :=
    decide_eq_true ⟨rfl,⟨next,acceptedFits.2.1,LifecycleClick.oneComparison acceptedFits.2.2⟩,
      row X,acceptedFits.2.2⟩
  have diff : SituatedMove.test view ready ("initial",key other) p = false :=
    decide_eq_false (fun h => (by decide : key p ≠ key other) (congrArg Prod.snd h.1))
  have keys : SituatedMove.names view ready = [("initial",key p),("initial",key other)] := by
    rw [SituatedMove.names,inOrder]
    simp [old,fresh,SituatedMove.naming,key,p,other,pattern,alternative,LifecycleClick.patternOn]
  simp only [SituatedMove.catalogue,keys,SituatedMove.scan,supply,List.find?_cons,a,b,diff]
  rfl

theorem firstPlan : chose ready 3 = .act old [some old,some fresh] [] ∧
    (trace 0).ending = .returned (SituatedMove.reasons ready) ∧ (trace 0).moves = [] ∧
    ((trace 0).terminal.bind Decision.record).isSome = true := by
  have plain : extra view ready = [] := by
    apply SituatedNextMove.noTextList
    rw [fits]
    intro r hr
    rw [show r = row X from List.mem_singleton.mp hr]
    exact ⟨rfl,fun h => by obtain ⟨_,eq⟩ := h.1.2.2.2.1; cases eq⟩
  have noAsk : SituatedFitRow.requests view ready = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro id h
    have mem := SituatedNextMove.covers view ready ((SituatedFitRow.offered _ _ _).mp h) (by simp)
    rw [inOrder] at mem
    simp [old,fresh] at mem
  have idle : SituatedHandOver.attempts view ready = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro id h
    have mem := SituatedNextMove.covers view ready ((SituatedHandOver.offered _ _ _).mp h).1 (by simp)
    rw [inOrder] at mem
    simp [old,fresh] at mem
  have full : ¬SituatedRetyping.special view ready := by
    rintro (⟨r,h,_,_,ok⟩|⟨k,mem,absent⟩|⟨i,m,_⟩)
    · rw [fits] at h
      rw [show r = row X from List.mem_singleton.mp h] at ok
      cases ok.2.2.2.2.1
    · rw [SituatedMove.names,inOrder] at mem
      refine absent ?_
      simp [old,fresh,SituatedMove.naming,key,p,other,pattern,alternative,LifecycleClick.patternOn] at mem
      rw [fits]
      rcases mem with rfl|rfl
      · exact ⟨note p Q,some ∅,List.mem_cons_self,rfl,rfl,rfl,⟨rfl,rfl⟩,by
          simp [SituatedRetyping.barred,SituatedRetyping.fault,state,notes,altNote]⟩
      · exact ⟨note other next,some ∅,List.mem_cons_of_mem _ (List.mem_singleton_self _),rfl,rfl,rfl,⟨rfl,rfl⟩,by
          simp [SituatedRetyping.barred,SituatedRetyping.fault,state,notes,altNote]⟩
    · simp [noAsk] at m
  have openRow : delivered ready = false := by
    rw [fits]
    simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  have less : 0 < SituatedPlanFuel.count (T := 4) view both ready := by
    rw [SituatedPlanFuel.count,if_pos plain,if_pos noAsk]
    apply List.length_pos_iff.mpr
    intro empty
    have ok := SituatedPlanFuel.coverage (SituatedMissionTrial.allowed view both ready)
      (SituatedPlanFuel.catalogueOrder both) (List.nodup_finRange _) (fun i => List.mem_finRange i)
      (SituatedMissionTrial.Provisional.habit view both ready 4)
      (SituatedMissionTrial.supported view both ready (SituatedHandOver.forecast view both ready)
        (by decide : 2 ≤ 4))
    have live := SituatedReachableStates.handLive (SituatedMissionTrial.allowed view both ready)
      (by simp [SituatedMissionTrial.allowed]) (by decide : 2 ≤ 4)
    obtain ⟨p,h⟩ := live
    have yes := (ok p).mpr h
    rw [empty] at yes
    contradiction
  have small := shortStart both onHand full openRow idle less
  refine ⟨?_,small.2.1,small.1,small.2.2.1⟩
  apply initialChoice both onHand full openRow plain noAsk idle
    (SituatedHandOver.noNeeds _ (by rw [fits]; simp [state,row,LifecycleStart.start])) inOrder rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    rw [fits]
    fin_cases i <;> simp [SituatedHandOver.yields,SituatedMissionTrial.credit,missing,LifecycleClick.finish,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,
      state,row,other,alternative,pattern,LifecycleClick.patternOn,LifecycleStart.start,both,p]
  · ext a
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl|rfl)
      · exact ⟨⟨0,by decide⟩,rfl⟩
      · exact ⟨⟨1,by decide⟩,rfl⟩

theorem onceMore (s : SavedOn Unit)
    (openRow : delivered s = false)
    (one : LifecycleClick.actions view s = {attempt,.stop})
    (half : LifecycleClick.prior s attempt = 1/2)
    (base : s.current = none) (plain : extra view s = []) (noFault : ∀ r ∈ s.mission.rows, ¬ SituatedRetyping.openFault view s r) :
    chose s 3 = .act attempt [] [] := by
  have no : SituatedMove.names view s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k h
    have mem := (SituatedMove.needed _ _ _).mp h
    simp [one,attempt] at mem
  have ok : ¬SituatedRetyping.special view s := by
    rintro (⟨r,_,old,i,h⟩|⟨k,mem,_⟩|⟨id,m,_⟩)
    · exact noFault _ (h.1.1) ⟨old,i,h⟩
    · simp [no] at mem
    · simp [SituatedFitRow.requests,one,attempt] at m
  have enough : SituatedReplan.Enough (T := 4) view s supply 3 := by
    refine ⟨ok,fun l h => ?_⟩
    rw [SituatedMove.catalogue,no] at h
    cases h
    rw [SituatedPlanFuel.count,if_pos plain,if_pos (show SituatedFitRow.requests view s = ∅ by
      simp [SituatedFitRow.requests,one,attempt])]
    simp [SituatedPlanFuel.plans,SituatedPlanFuel.sequences,SituatedPlanFuel.catalogueOrder,
      SituatedMissionTrial.allowed]
  exact (SituatedReplan.sufficient (by decide : 2 ≤ 4) view s supply 3 enough).trans
    (fillPlan s view supply "initial" openRow one half (by rw [base]; rfl) plain)

theorem triedAgain : chose typed 3 = .act attempt [] [] ∧ chose rewritten 3 = .act attempt [] [] := by
  have move (word : String) (l : List (EntryOn Unit)) (t : SavedOn Unit)
      (equal : t = state X (.typed word) (1/2) l)
      (noList : ∀ r ∈ t.mission.rows, LifecycleSplit.parentStatement t r = none)
      (clean : ∀ r ∈ t.mission.rows, ¬SituatedRetyping.openFault view t r)
      (no : ∀ r ∈ t.mission.rows, ¬LifecycleClick.workerReady view t r) :
      chose t 3 = .act attempt [] [] := by
    apply onceMore t _ _ _ (by rw [equal]; rfl) _ clean
    · rw [equal]
      simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
    · rw [equal]
      simp [LifecycleClick.actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
        LifecycleHoleRows.Available,attempt]
      exact Finset.pair_comm _ _
    · rw [equal]; rfl
    · apply SituatedNextMove.noTextList
      intro r hr
      exact ⟨noList _ hr,no _ hr⟩
  constructor
  · apply move _ _ _ initialTyping
    · rw [initialTyping]; simp [LifecycleSplit.parentStatement,state,trail,notes]
    · rw [initialTyping]
      simp [SituatedRetyping.openFault,openFor,LifecycleRetype.finding,LifecycleRetype.latest,
        LifecycleRetype.concerns,state,trail,notes,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]
    · rw [initialTyping]
      simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,
        LifecycleClick.answerFor,state,trail,notes,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]
  · apply move _ _ _ directWrite
    · rw [directWrite]; simp [LifecycleSplit.parentStatement,state,diagnoses,trail,notes]
    · rw [directWrite]
      simp [SituatedRetyping.openFault,openFor,LifecycleRetype.finding,LifecycleRetype.latest,
        LifecycleRetype.concerns,state,diagnoses,trail,notes,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]
    · rw [directWrite]
      simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,
        LifecycleClick.answerFor,state,diagnoses,trail,notes,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]

def alt : LifecycleFirstFit.Catalogue Unit := [(other,.fits)]

theorem active : extra view failed = [.inl "initial"] ∧ ordered view failed = [attempt,question] := by
  have work : LifecycleSplit.askNow view failed target := by
    refine ⟨.inr ⟨?_,waiting.2.2.1,waiting.2.2.2.1,?_,?_⟩,?_,?_,?_⟩
    · rw [bad]
      simp [LifecycleClick.canFill,state,target,row,LifecycleStart.start,LifecycleHoleRows.Available]
    · rw [bad]
      simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,state,target,row,LifecycleStart.start,LifecycleHoleContext.contextOf]
    · refine .inr ⟨Q,fail,1/2,1/10,[],⟨fail,claim .statement,LifecycleRetype.Example.x.text.contentHash,some (1/2),none⟩,
        ⟨.statement,"judge","second receipt","The wrong thing was checked."⟩,?_,rfl,rfl,rfl,rfl⟩
      rw [bad]
      simp [LifecycleClick.workerHistory,state,diagnoses,trail,notes,target,judge,faultEntry,claim,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]
      exact ⟨rfl,rfl⟩
    · rw [bad]; simp [LifecycleSplit.pending,state,diagnoses,trail,notes,altNote,faultEntry]
    · rw [bad]; rfl
    · rw [bad]; simp [LifecycleClick.closed,state,diagnoses,trail,notes,altNote,faultEntry]
  have no : ¬LifecycleHoleWork.CanWork failed.mission.rows target (.typeHole "initial" "") := by
    rw [bad]
    simp [LifecycleHoleWork.CanWork,state,LifecycleHoleRows.Available,target,row,LifecycleStart.start]
  have one : failed.mission.rows = [target] := by rw [bad]; rfl
  have can : LifecycleClick.canFill failed target target.hole.id := by
    rw [bad]
    simp [LifecycleClick.canFill,state,target,row,LifecycleStart.start,LifecycleHoleRows.Available]
  have few : extra view failed = [.inl "initial"] := by
    rw [extra,one]
    simp [work,show target.hole.id = "initial" from rfl]
  refine ⟨few,?_⟩
  rw [ordered,one,few]
  have nt : ¬LifecycleHoleWork.CanWork [target] target (.typeHole target.hole.id "") := by rw [← one]; exact no
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg waiting.2.2.1,if_neg nt,if_pos can]
  rfl

theorem singleName : SituatedRetyping.names view failed = [("initial",key other)] := by
  have ordinary : SituatedMove.names view failed = [] := by
    rw [SituatedMove.names,active.2]
    rfl
  have opened : SituatedRetyping.openFault view failed target := ⟨Q,3,waiting⟩
  have mem : key other ∈ LifecycleClick.typingKeys view (withdraw failed "initial")
      (clear "initial" target) :=
    List.mem_filter.mpr ⟨LifecycleClick.inHand view useSecond.1.1.2.1 useSecond.1.1.2.2,
      decide_eq_true useSecond.1.2⟩
  have shape : failed.mission.rows = [target] := by rw [bad]; rfl
  have one : SituatedRetyping.ordinaryName view failed ("initial",key other) :=
    ⟨note other next,some ∅,by rw [bad]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
      rfl,rfl,rfl,⟨rfl,rfl⟩,useSecond.2⟩
  have same (k) (hk : SituatedRetyping.ordinaryName view failed ("initial",k)) : k = key other := by
    obtain ⟨f,comp,hit,_,_,eq,_posit,good⟩ := hk
    rw [bad] at hit
    simp [state,diagnoses,trail,notes,altNote,faultEntry] at hit
    rcases hit with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (good faulted).elim
    · exact eq.symm
  have list : SituatedRetyping.alternatives view failed target = [key other] := by
    rw [SituatedRetyping.alternatives,if_pos opened]
    have all : ∀ k ∈ (LifecycleClick.typingKeys view (withdraw failed target.hole.id)
        (clear target.hole.id target)).filter (fun k => Decidable.decide (SituatedRetyping.ordinaryName view failed (target.hole.id,k))),
        k = key other := fun k h => same k (of_decide_eq_true (List.mem_filter.mp h).2)
    have registered : key other ∈ (LifecycleClick.typingKeys view (withdraw failed target.hole.id)
        (clear target.hole.id target)).filter (fun k => Decidable.decide (SituatedRetyping.ordinaryName view failed (target.hole.id,k))) :=
      List.mem_filter.mpr ⟨mem,decide_eq_true one⟩
    refine SituatedPlanFuel.Example.single ?_ _ all registered
    rw [show target.hole.id = "initial" from rfl,withdrawn]
    have nd : (LifecycleClick.fitsInHand view (state X .untyped (1/10) diagnoses)
        (clear "initial" target)).Nodup := by
      simp only [LifecycleClick.fitsInHand,state,diagnoses,trail,notes,altNote,List.filterMap_append,
        List.filterMap_cons,List.filterMap_nil,faultEntry]
      split_ifs <;> simp [note,LifecycleClick.citation,p,pattern,alternative,LifecycleClick.patternOn]
    exact (nd.filter _).filter _
  rw [SituatedRetyping.names,ordinary,shape]
  simp [list,show target.hole.id = "initial" from rfl]

abbrev E := SituatedRetyping.Entries view failed alt
def fit : E := .inl (.inl ⟨0,by decide⟩)
def divide : E := .inr ⟨.inl "initial",by simp [active.1]⟩

theorem noRequest : SituatedRetyping.requests view failed = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  have src := (Finset.mem_filter.mp h).1
  rcases Finset.mem_union.mp src with old|new
  · have m := SituatedNextMove.covers _ _ ((SituatedFitRow.offered _ _ _).mp old) (by simp)
    rw [active.2] at m
    simp [attempt,question] at m
  · obtain ⟨r,hr,_⟩ := Finset.mem_image.mp new
    obtain ⟨mem,ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    rw [bad] at mem
    rw [show r = target from List.mem_singleton.mp mem] at ok
    have has := (of_decide_eq_true ok).2
    rw [show target.hole.id = "initial" from rfl] at has
    have one : SituatedRetyping.ordinaryName view failed ("initial",key other) :=
      ⟨note other next,some ∅,by rw [bad]; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),
        rfl,rfl,rfl,⟨rfl,rfl⟩,useSecond.2⟩
    exact has ⟨key other,List.mem_filter.mpr ⟨LifecycleClick.inHand view useSecond.1.1.2.1 useSecond.1.1.2.2,
      decide_eq_true useSecond.1.2⟩,one⟩

theorem twoEntries (i : E) : i = fit ∨ i = divide := by
  rcases i with (i|⟨r,h⟩)|⟨j,h⟩
  · have one : i = ⟨0,by decide⟩ := by fin_cases i; rfl
    rw [one]
    exact .inl rfl
  · simp [noRequest] at h
  · simp [active.1] at h
    subst j
    exact .inr rfl

theorem twoOptions :
    (∀ i, SituatedRetyping.allowed view failed alt {i} ∅) ∧
    (∀ sq, SituatedRetyping.allowed view failed alt sq ∅ → ∀ i ∈ sq, ∀ j ∈ sq, i = j) := by
  constructor
  · intro i
    rcases twoEntries i with rfl|rfl
    · refine ⟨?_,by simp [fit],by simp⟩
      intro j hj
      have eq := Sum.inl.inj (Sum.inl.inj (Finset.mem_singleton.mp hj))
      subst j
      exact .inr ⟨target,waiting.1.1,next,useSecond⟩
    · refine ⟨by simp [divide],?_,by simp⟩
      intro j hj
      have eq := Sum.inr.inj (Finset.mem_singleton.mp hj)
      subst j
      exact True.intro
  · intro sq ok i hi j hj
    apply ok.2.2 i hi j hj
    left
    rcases twoEntries i with rfl|rfl <;> rcases twoEntries j with rfl|rfl <;> rfl

theorem three : SituatedRetyping.count view failed supply alt 4 = 3 := by
  rw [SituatedRetyping.count,SituatedPlanFuel.lengthEq _ _ (SituatedRetyping.entriesOnce _ _ _ _)
    (SituatedRetyping.covers _ _ _ _)]
  exact twoPlans _ fit divide (by simp [fit,divide]) twoEntries
    (SituatedRetyping.hand _ _ _) twoOptions.1 twoOptions.2

theorem newCatalogue : SituatedRetyping.catalogue view failed supply = .inr alt := by
  have no : ¬ SituatedRetyping.qualifies view failed ("initial",key other) p :=
    fun h => (by decide : key p ≠ key other) (congrArg Prod.snd h.1)
  have yes : SituatedRetyping.qualifies view failed ("initial",key other) other :=
    ⟨rfl,.inr ⟨target,waiting.1.1,next,useSecond⟩⟩
  rw [SituatedRetyping.catalogue,singleName,SituatedMove.scan]
  simp [supply,no,yes,SituatedMove.scan,alt]

theorem menuOrder : SituatedRetyping.order view failed supply = [fresh,attempt,question] := by
  let ws := SituatedRetyping.withdrawals view failed supply
  have only := withdrawalsKnown.2
  have eq : (ws.filter (fun a => a.row == "initial")).map (fun r => Action.typeHole r.row r.fit) =
      ws.map (fun _ => fresh) := by
    rw [List.filter_eq_self.mpr fun a ha => by rw [only a ha];rfl]
    exact List.map_congr_left (fun a ha => by rw [only a ha];rfl)
  have empty : ws.filterMap
      (fun r => if some r.row ∈ [some "initial",some "initial"] then none else
        some (Action.typeHole r.row r.fit)) = [] :=
    List.filterMap_eq_nil_iff.mpr fun a ha => by rw [only a ha];simp [w]
  have no : failed.mission.rows.filterMap (fun r =>
      if SituatedRetyping.canRequest view failed r ∧ r.hole.id ∈ SituatedRetyping.requests view failed
      then some (Action.fitRow r.hole.id) else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun r _ => by simp [noRequest]
  have list : ws = List.replicate ws.length w := by
    suffices ∀ l : List LifecycleRetype.Withdrawal, (∀ a ∈ l, a = w) → l = List.replicate l.length w from this _ only
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro h
      rw [h x List.mem_cons_self,List.length_cons,List.replicate_succ,← ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
  have positive : ws.length ≠ 0 := (List.length_pos_of_mem withdrawalsKnown.1).ne'
  unfold SituatedRetyping.order
  rw [active.2,no]
  dsimp only
  simp only [attempt,question,List.filter_cons,List.filter_nil,if_true,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.append_nil]
  unfold ws at eq empty list
  rw [eq,empty,list,List.map_replicate]
  cases a : ws.length with
  | zero => exact (positive a).elim
  | succ n =>
    simp only [List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_assoc,List.cons_append]
    change (question :: (List.replicate (n+1) fresh ++ attempt :: List.replicate (n+1) fresh)).dedup.reverse =
      [fresh,attempt,question]
    have noAsk : question ∉ List.replicate (n+1) fresh ++ attempt :: List.replicate (n+1) fresh := by
      simp [fresh,question,attempt]
    have noWork : attempt ∉ List.replicate (n+1) fresh := by simp [fresh,attempt]
    have sub : List.replicate (n+1) fresh ⊆ attempt :: List.replicate (n+1) fresh :=
      fun _ hx => List.mem_cons_of_mem _ hx
    rw [List.dedup_cons_of_notMem noAsk,sub.dedup_append_right,
      List.dedup_cons_of_notMem noWork,List.replicate_dedup (Nat.succ_ne_zero n)]
    rfl

def law := SituatedRetyping.prediction view failed alt
open SituatedNoReturn (preserves)

theorem idle (none : SituatedHandOver.attempts view failed = ∅)
    (d : Partial E Empty) (y z : Finset Unit)
    (hp : d.phase ≠ .justHanded ∨ d.squares = ∅) :
    (law).mass d y z = if z = y then 1 else 0 := by
  rcases hp with a|a
  · simp [law,SituatedRetyping.prediction,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,a]
  · simp [law,SituatedRetyping.prediction,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,none,a,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
      SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
    split <;> simp

theorem positive (d : Partial E Empty) (y z : Finset Unit)
    (hp : 0 < (law).mass d y z) : y ⊆ z := by
  simp only [law,SituatedRetyping.prediction,SituatedSplitRow.prediction] at hp
  split at hp
  · exact preserves _ _ _ _ _ _ _ _ _ _ hp
  · split at hp
    · exact SituatedSplitRow.jointPreserves _ _ _ _ _ _ _ _ hp
    by_contra bad
    apply lt_irrefl (0:ℝ)
    apply hp.trans_le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro gains _
    have zero : (SituatedSplitRow.ordinary failed alt (SituatedRetyping.requests view failed)
        (SituatedSplitRow.retain (SituatedSplitRow.remaining view failed alt (SituatedRetyping.requests view failed)
          (extra view failed).toFinset d) (some (SituatedRetyping.displaced view failed alt))
          (SituatedSplitRow.project alt (SituatedRetyping.requests view failed) (extra view failed).toFinset d).squares)).mass
        (SituatedSplitRow.project alt (SituatedRetyping.requests view failed) (extra view failed).toFinset d)
        (y ∪ Finset.univ.biUnion gains) z = 0 := by
      apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
      apply le_of_not_gt
      intro hit
      exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
    rw [zero,mul_zero]

theorem ordinaryDist (none : SituatedHandOver.attempts view failed = ∅) (free : SituatedHandOver.free failed)
    (k : SituatedFitRow.Entry alt (SituatedRetyping.requests view failed)) (z : Finset Unit) :
    SplitExample.predictionAfter (law) (.inl k) z =
    SituatedTypingChoice.Forecast.mix
      (SituatedSplitRow.q failed alt (SituatedRetyping.requests view failed) k) ∅
      (SituatedFitRow.yields alt failed (SituatedRetyping.requests view failed) k) z := by
  simp [SplitExample.predictionAfter,law,SituatedRetyping.prediction,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,CascadeBuild.step,CascadeBuild.start,none,SituatedHandOver.contextFree _ _ free]
  rw [show ({x : SituatedFitRow.Entry alt (SituatedRetyping.requests view failed) | x = k} : Finset _) = {k} by ext; simp]
  rw [Finset.image_singleton,SituatedHandOver.one]
  rfl

theorem questionDist (none : SituatedHandOver.attempts view failed = ∅) (free : SituatedHandOver.free failed) (z : Finset Unit) :
    SplitExample.predictionAfter (law) (divide) z =
      SituatedSplitRow.chanceFor view failed (.inl "initial") z := by
  simp [SplitExample.predictionAfter,law,SituatedRetyping.prediction,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    divide,CascadeBuild.step,CascadeBuild.start,none,SituatedHandOver.contextFree _ _ free,SituatedSplitRow.simple,free,SituatedSplitRow.choices,SituatedSplitRow.active]
  have only (x : ↥(extra view failed).toFinset) : x = ⟨.inl "initial",by simp [active.1]⟩ :=
    Subtype.ext (by simpa [active.1] using x.property)
  rw [if_neg (by simp [active.1])]
  let ix := ({i ∈ ((extra view failed).toFinset : Finset (SituatedSplitRow.Candidate Unit)).attach | Sum.inr i ∈
      ({divide} : Finset (E))})
  have one (i j : ↥ix) : i = j := by
    apply Subtype.ext
    exact (only _).trans (only _).symm
  let k : ↥ix := ⟨⟨.inl "initial",by simp [active.1]⟩,by simp [ix,divide]⟩
  have union (x : ↥ix → Finset Unit) (i : ↥ix) : Finset.univ.biUnion x = x i := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => (one j i) ▸ h,fun h => ⟨i,h⟩⟩
  rw [Finset.sum_eq_single (fun _ => z)]
  · have u : Finset.univ.biUnion (fun _ : ↥ix => z) = z := union _ k
    split
    case isFalse h => exact (h u.symm).elim
    change (∏ x : ↥ix, SituatedSplitRow.chanceFor view failed x.val.val z) = _
    rw [Finset.prod_eq_single k]
    · intro i _ h; exact (h (one i k)).elim
    · simp
  · intro x _ ne
    have neq : z ≠ Finset.univ.biUnion x := by
      intro h
      apply ne
      funext i
      exact (union x i).symm.trans h.symm
    split
    · rename_i h; exact (neq h).elim
    · rfl
  · simp

theorem bottom : SituatedHandOver.attempts view failed = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have m := (SituatedHandOver.offered _ _ _).mp hi
  have rowId : i = "initial" := by
    have h := SituatedNextMove.covers _ _ m.1 (by simp)
    rw [active.2] at h
    simpa [attempt,question] using h
  subst i
  exact SituatedHandOver.retryOut _ _ (by rw [bad];rfl) _ facts.2.1 hi

theorem winner :
    (SituatedNextMove.tied failed (by decide : 2 ≤ 4)
      (SituatedRetyping.trial (by decide : 2 ≤ 4) view failed alt)).image
      (SituatedNextMove.translate (SituatedRetyping.action view failed alt)) =
      {some fresh,some question} := by
  have free := SituatedHandOver.noNeeds failed (by rw [bad]; simp [state,row,LifecycleStart.start])
  have begin : LifecycleClick.finish failed = ∅ := by
    rw [bad]
    simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,state,row,LifecycleStart.start,LifecycleHoleContext.contextOf]
  have equal : SplitExample.predictionAfter law fit = SplitExample.predictionAfter law divide := by
    funext z
    rw [fit,ordinaryDist bottom free,questionDist bottom free]
    have rate := LifecycleRetype.chanceAtFault failed "initial" facts.2.2.1
    have full : SituatedHandOver.yields alt failed ⟨0,by decide⟩ = {()} := by
      rw [bad]
      simp [SituatedHandOver.yields,SituatedMissionTrial.credit,missing,LifecycleClick.finish,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,
        state,row,other,alternative,pattern,LifecycleClick.patternOn,LifecycleStart.start,alt]
    have wanted : failed.mission.wantOf "initial" = {()} := by rw [bad];rfl
    simp only [SituatedSplitRow.q,SituatedFitRow.yields,Sum.elim_inl,SituatedSplitRow.typingChance,
      show (alt.get ⟨0,by decide⟩).1.rowId = "initial" from rfl,rate,full,SituatedSplitRow.chanceFor,
      SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh,wanted]
  have same (i j : E) : SplitExample.predictionAfter law i = SplitExample.predictionAfter law j := by
    rcases twoEntries i with rfl|rfl <;> rcases twoEntries j with rfl|rfl
    · rfl
    · exact equal
    · exact equal.symm
    · rfl
  change (SituatedNextMove.tied failed (by decide : 2 ≤ 4)
      (SituatedFitRow.buildTrial failed law (SituatedRetyping.allowed view failed alt) (by decide))).image
      (SituatedNextMove.translate (SituatedRetyping.action view failed alt)) = _
  rw [equalChoices _ _ _ begin (SituatedRetyping.hand _ _ _) twoOptions.1 twoOptions.2
    (idle bottom) positive same fit]
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    rcases twoEntries i with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨fit,rfl⟩
    · exact ⟨divide,rfl⟩

theorem picking (g : LifecycleFirstFit.Catalogue Unit)
    (openRow : delivered failed = false)
    (cat : SituatedRetyping.catalogue view failed supply = .inr g)
    (size : SituatedRetyping.count view failed supply g 4 = 3)
    (winner : (SituatedNextMove.tied failed (by decide : 2 ≤ plannedLength)
      (SituatedRetyping.trial (by decide : 2 ≤ plannedLength) view failed g)).image
      (SituatedNextMove.translate (SituatedRetyping.action view failed g)) =
      {some fresh,some question})
    (order : SituatedRetyping.order view failed supply = [fresh,attempt,question]) :
    chose failed 3 = .act fresh [some fresh,some question] [] ∧
    chose failed 2 = .returned (SituatedMove.reasons failed) := by
  have h := replaced.1
  have idle := bottom
  simp only [chose,plan,SituatedReplan.compare,SituatedReplan.decideMove,if_pos h,
    SituatedRetyping.resolve,openRow,Bool.false_eq_true,if_false,cat,Option.map_none]
  rw [SituatedRetyping.complete (by decide : 2 ≤ plannedLength) _ _ _ _ _ size.le,winner,
    (SituatedRetyping.short (by decide : 2 ≤ plannedLength) _ _ _ _ _ (show 2 < SituatedRetyping.count view failed supply g 4 from
      size.symm ▸ (by decide : 2 < 3))).1,(SituatedPlanFuel.exitReturn _ _).mpr idle]
  simp [SituatedRetyping.pick,order,first,SituatedMove.ties,fresh,question,attempt,SituatedPlanFuel.Exit.move]

/-- The selected move and both tie lists are read from the comparison
itself. The failed work is recorded once and the new work is distinct. -/
theorem transition (n : ℕ) (firstTies nextTies : List (Option Action))
    (startChoice : chose ready n = .act old firstTies [])
    (workChoice : chose typed n = .act attempt [] [])
    (changeChoice : chose failed n = .act fresh nextTies [])
    (passChoice : chose rewritten n = .act attempt [] [])
    (change : SituatedRetyping.withdrawal view failed supply fresh = some w)
    (onlyOld : SituatedRetyping.withdrawal view ready supply old = none)
    (firstWork : SituatedRetyping.withdrawal view typed supply attempt = none)
    (lastWork : SituatedRetyping.withdrawal view rewritten supply attempt = none) :
    (trace n).moves.map MoveOn.action = [old,attempt,fresh,attempt] ∧
    (trace n).moves.map MoveOn.withdrawal = [none,none,some w,none] ∧
    (trace n).moves.map MoveOn.verdict = [firstAnswer,finding,answer,passAnswer] ∧
    (trace n).ending = .delivered ∧ (trace n).last = endState ∧
    (trace n).moves.filterMap MoveOn.convention =
      (SituatedRetyping.byConvention (some w) nextTies).toList ∧
    store' (input n) reply "a" = some endState := by
  have v : reply typed view attempt = finding := by rw [initialTyping]; rfl
  have v' : reply rewritten view attempt = passAnswer := by rw [directWrite]; rfl
  have done := facts.2.2.2.2.2.2.1
  have same : (trace n).moves.map MoveOn.action = [old,attempt,fresh,attempt] ∧
      (trace n).moves.map MoveOn.withdrawal = [none,none,some w,none] ∧
      (trace n).moves.map MoveOn.verdict = [firstAnswer,finding,answer,passAnswer] ∧
      (trace n).ending = .delivered ∧ (trace n).last = endState ∧
      (trace n).moves.filterMap MoveOn.convention =
        (SituatedRetyping.byConvention (some w) nextTies).toList ∧
      (trace n).moves.length = 4 := by
    unfold chose at startChoice workChoice changeChoice passChoice
    simp only [trace,show plannedLength = 4 from rfl,driveStepDefault,driveZero,Option.map_none,Option.isSome_none,startChoice,workChoice,changeChoice,passChoice,
      performed,step,onlyOld,firstWork,change,lastWork,v,v',
      show reply ready view old = firstAnswer from rfl,show reply failed view fresh = answer from rfl,
      show resultOf ready view old firstAnswer none true = typed from rfl,
      show resultOf typed view attempt finding none true = failed from rfl,
      show resultOf failed view fresh answer (some w) true = rewritten from rfl,
      show resultOf rewritten view attempt passAnswer none true = endState from rfl,
      show (SituatedMove.step view ready old firstAnswer).2 = view from rfl,
      show (SituatedMove.step view typed attempt finding).2 = view from rfl,
      show (SituatedMove.step view failed fresh answer).2 = view from rfl,
      show (SituatedMove.step view rewritten attempt passAnswer).2 = view from rfl,
      show extend supply ready view old firstAnswer = supply from rfl,
      show extend supply typed view attempt finding = supply from rfl,
      show extend supply failed view fresh answer = supply from rfl,
      show extend supply rewritten view attempt passAnswer = supply from rfl,
      done,if_true,Ending.advance]
    refine ⟨rfl,rfl,rfl,trivial,trivial,?_,rfl⟩
    simp [List.filterMap_cons,SituatedRetyping.byConvention]
    by_cases h : some (Action.askSplit w.row) ∈ nextTies <;> simp [h]
  refine ⟨same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2.1,same.2.2.2.2.2.1,?_⟩
  rw [store',started,storeAt,closeStore]
  simp only [show plannedLength = 4 from rfl,same.2.2.2.2.2.2,le_refl,if_true,same.2.2.2.1]
  rw [List.take_of_length_le (by rw [same.2.2.2.2.2.2])]
  have saved := savedLast reply plannedLength ready view (input n).saved "a"
    supply none LifecycleCostLearning.initial LifecyclePreferenceTable.initial (some n)
  change saveMoves (input n).saved "a" (trace n).moves =
    (if (trace n).moves.isEmpty then (input n).saved else Function.update (input n).saved "a" (some (persisted (trace n).last))) at saved
  have work : (trace n).moves.isEmpty = false := by cases h : (trace n).moves <;> simp [h] at same ⊢
  rw [saved,work]
  simp only [Bool.false_eq_true,if_false,Function.update_self,same.2.2.2.2.1,persistedEq endState (by rw [lastFill,directWrite];rfl)]

theorem inactive (s : SavedOn Unit) (a : Action)
    (no : ∀ r ∈ s.mission.rows, ¬SituatedRetyping.openFault view s r) :
    SituatedRetyping.withdrawal view s supply a = none := by
  unfold SituatedRetyping.withdrawal
  apply List.find?_eq_none.mpr
  intro u h
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨p,q⟩,hp,_⟩ := List.mem_filterMap.mp mem
  obtain ⟨x,i,ok,_⟩ := ((LifecycleRetype.listed _ _ _ _ _ _).mp hp).2.1.1
  exact (no _ hr ⟨x,i,ok⟩).elim

theorem noFaults :
    SituatedRetyping.withdrawal view ready supply old = none ∧
    SituatedRetyping.withdrawal view typed supply attempt = none ∧
    SituatedRetyping.withdrawal view rewritten supply attempt = none := by
  refine ⟨inactive _ _ ?_,inactive _ _ ?_,inactive _ _ ?_⟩
  · rw [fits]
    rintro r hr ⟨_,_,h⟩
    rw [show r = row X from List.mem_singleton.mp hr] at h
    cases h.2.2.2.2.1
  · rw [initialTyping]
    simp [SituatedRetyping.openFault,openFor,LifecycleRetype.finding,LifecycleRetype.latest,
      LifecycleRetype.concerns,state,trail,notes,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]
  · rw [directWrite]
    simp [SituatedRetyping.openFault,openFor,LifecycleRetype.finding,LifecycleRetype.latest,
      LifecycleRetype.concerns,state,diagnoses,trail,notes,judge,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row]

theorem finalChoice :
    chose failed 3 = .act fresh [some fresh,some question] [] ∧
    chose failed 2 = .returned (SituatedMove.reasons failed) := by
  apply picking alt _ newCatalogue three winner menuOrder
  rw [bad]
  simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]

/-- Exactly the three plans suffice. The two fit judgments are already in
the store. There are two typing judgments and two separate fill judgments. -/
theorem whole :
    (trace 3).moves.map MoveOn.action = [old,attempt,fresh,attempt] ∧
    (trace 3).moves.map MoveOn.withdrawal = [none,none,some w,none] ∧
    (trace 3).moves.map MoveOn.verdict = [firstAnswer,finding,answer,passAnswer] ∧
    (trace 3).ending = .delivered ∧ (trace 3).last = endState ∧
    (trace 3).moves.filterMap MoveOn.convention = ["by convention"] ∧
    store' (input 3) reply "a" = some endState :=
  transition 3 _ _ firstPlan.1 triedAgain.1 finalChoice.1 triedAgain.2
    replaced.2.1 noFaults.1 noFaults.2.1 noFaults.2.2

theorem counted : (trace 3).conventions = 1 := by
  rw [TraceOn.conventions,whole.2.2.2.2.2.1]
  rfl

theorem noFuel :
    (trace 0).moves = [] ∧ (trace 0).ending = .returned (SituatedMove.reasons ready) ∧
    ((trace 0).terminal.bind Decision.record).isSome = true ∧
    store' (input 0) reply "a" =
      some (LifecycleClick.appendReturn ready (SituatedMove.reasons ready) false) := by
  refine ⟨firstPlan.2.2.1,firstPlan.2.1,firstPlan.2.2.2,?_⟩
  rw [store',started,storeAt,closeStore]
  have last : (trace 0).last = ready := by
    have e := firstPlan.2.2.1
    unfold trace at e ⊢
    rw [show plannedLength = 4 from rfl,driveStepDefault] at e ⊢
    cases t : plan ready view supply (some 0) <;> simp [t] at e ⊢
  simp [firstPlan.2.1,firstPlan.2.2.1,last,TraceOn.saved,saveMoves,persistedEq (LifecycleClick.appendReturn ready (SituatedMove.reasons ready) false) (by rw [fits];rfl)]

theorem shortOnFault :
    let t := drive reply 2 failed view supply none LifecycleCostLearning.initial LifecyclePreferenceTable.initial (some 2)
    t.moves = [] ∧ t.ending = .returned (SituatedMove.reasons failed) ∧
    (t.terminal.bind Decision.record).isSome = true := by
  dsimp only
  have stop := finalChoice.2
  unfold chose at stop
  have saved : (SituatedReplan.decideMove (by decide : 2 ≤ plannedLength) view failed supply 2).record.isSome = true := by
    have low : 2 < SituatedRetyping.count view failed supply alt plannedLength :=
      three.symm ▸ (by decide : 2 < 3)
    have openRow : delivered failed = false := by
      rw [bad]
      simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
    simp only [SituatedReplan.decideMove,if_pos replaced.1,SituatedRetyping.resolve,openRow,
      Bool.false_eq_true,if_false,newCatalogue,Option.map_none]
    rw [(SituatedRetyping.short (by decide : 2 ≤ plannedLength) view failed supply alt 2 low).2]
    rfl
  rw [driveStepDefault,stop]
  exact ⟨rfl,rfl,saved⟩

namespace Review
open SplitExample.Quoted (retry)
open SituatedRetyping (closedQuestion remember sameQuestion)

def after := remember SplitExample.Quoted.view SplitExample.Quoted.asked
  (.fitRow "initial") SplitExample.Quoted.fit retry

/-- The extra library key is still unjudged after the positive narrow
fit. Merely saving the draft does not exhaust the fit question. -/
theorem stillOpen :
    ¬closedQuestion SplitExample.Quoted.view SplitExample.Quoted.asked "initial" := by
  apply SituatedRetyping.notFinished
  · refine ⟨LifecycleClick.key SplitExample.Quoted.lemmaFit,?_⟩
    rw [SituatedRetyping.unjudgedKeys]
    constructor
    · simp [SplitExample.Quoted.view,LifecycleClick.samples]
    · simp [LifecycleClick.answered,LifecycleClick.refused,SplitExample.Quoted.onReview.2.2.2.2,
        SplitExample.Quoted.lemmaFit,SplitExample.Quoted.narrowPattern,LifecycleClick.note,
        LifecycleClick.citation,LifecycleClick.key,LifecycleClick.patternOn,LifecycleSplit.Example.pattern]
  · intro e he
    rw [SplitExample.Quoted.onReview.2.2.2.2] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> exact id

theorem kept :
    after = {SplitExample.Quoted.asked with trail := SplitExample.Quoted.asked.trail ++
      [SituatedRetyping.stamp (SituatedRetyping.asked SplitExample.Quoted.view SplitExample.Quoted.asked "initial")
        SplitExample.Quoted.duplicateFit]} := by
  have ok : SituatedRetyping.mechanical SplitExample.Quoted.view SplitExample.Quoted.asked "initial"
      SplitExample.Quoted.narrowPattern := by
    simp [SituatedRetyping.mechanical,SplitExample.Quoted.view,SplitExample.Quoted.narrowPattern,
      LifecycleClick.listedPattern,LifecycleClick.patternOn,LifecycleClick.samples,LifecycleClick.oneView,
      LifecycleClick.mayJudge,SplitExample.Quoted.onReview.2.2.2.2,LifecycleClick.listedWriter,
      LifecycleClick.writtenBy,LifecycleClick.key,LifecycleClick.independentSeats]
  simp [after,remember,SplitExample.Quoted.fit,SplitExample.Quoted.retrySave,ok,
    SplitExample.Quoted.duplicateFit]

theorem repeated :
    closedQuestion SplitExample.Quoted.view after "initial" := by
  let c := SplitExample.Quoted.view
  let s := SplitExample.Quoted.asked
  let q := SituatedRetyping.asked c s "initial"
  have fresh : SituatedRetyping.asked c after "initial" = q := by
    rw [kept]
    simp [SituatedRetyping.asked,SituatedRetyping.question,SituatedRetyping.faultEpoch,
        LifecycleClick.answered,LifecycleClick.refused,SplitExample.Quoted.duplicateFit,
        SituatedRetyping.stamp,SplitExample.Quoted.onReview.2.2.2.2,SituatedRetyping.fault,q,s]
  refine .inr ⟨SituatedRetyping.stamp q SplitExample.Quoted.duplicateFit,?_,?_⟩
  · rw [kept]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · rw [fresh]
    exact ⟨rfl,rfl,rfl⟩

theorem noSecond : "initial" ∉ SituatedRetyping.requests SplitExample.Quoted.view after :=
  fun h => (Finset.mem_filter.mp h).2 repeated

end Review

end
end DarkTower.WarMachine.WholeClick.Retype
