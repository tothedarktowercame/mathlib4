import DarkTower.WarMachine.WholeClickSplitMoves
import DarkTower.WarMachine.WholeClickSplitLayer
import DarkTower.WarMachine.SelectionFeasibilityClicks
namespace DarkTower.WarMachine.WholeClick.SplitExample
open scoped Classical
open DarkTower.AIF.CascadeBuild (factWeight factBase)
open LifecycleClick hiding answer
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults
open LifecycleSplit
open LifecycleSplit.Example (a b pattern reading)
open LifecycleSplit.Example.Refusal (input view parent conditions listedStart narrowPattern words onList refusedOnList
  offeredDraft writtenView q splitDraft proposal refusalOnList askOnList draftFits answer denied sent mark rejoined drafted accepted noFit wrote requestAgain batch pendingDraft ready validAnswer installed)
open SelectionRunRecord (run selected dispose)
noncomputable section



def startInput : ClickInputOn Bool :=
  ⟨freshRaw,fun _ => input.text,fun _ => none,fun _ => view,fun _ => true,fun _ => some conditions,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none,WholeClickTables.initial⟩
def laterInput : ClickInputOn Bool :=
  {startInput with saved := store' startInput reply, view := fun _ => afterWriting.2, patterns := fun _ => [narrowPattern,splitPattern]}

def firstTrace := drive reply 4 listedStart view []
def oldReply : ReplyOn Bool := fun s c a =>
  if a = ask then .proposals [offeredDraft] else if a = review then .review answer else reply s c a
def nextTrace := drive oldReply 4 rejoined sent.2 [narrowPattern,q]

theorem writerSupply :
    extend [narrowPattern] askedOnce view (.writePattern "initial") (.supply [.newPattern newDraft]) =
      [narrowPattern,splitPattern] := by
  have ok : usable view askedOnce "initial" newDraft := by
    simp [negative,firstNote,usable,copied,newDraft,splitDraft,splitPattern,samples,sampleParts,keys,
      LifecycleSplit.Example.pattern,parent,LifecycleStart.row,listedStart,resumeOn,conditions,JudgedList.issue,
      JudgedList.goals,LifecycleStart.start,answered,refused,narrowPattern,patternOn,note,citation,view,oneView]
  simp [extend,LifecycleClick.proposed,drafts,additions,ok]
  rfl

set_option maxHeartbeats 600000 in
theorem firstFour : firstTrace.moves.map MoveOn.action =
    [.fitRow "initial",ask,.writePattern "initial",ask] ∧
    firstTrace.last = afterDrafting ∧ firstTrace.view = afterWriting.2 ∧ firstTrace.patterns = [narrowPattern,splitPattern] ∧
    firstTrace.ending = .lengthReached 4 ∧ firstTrace.moves.any MoveOn.typed = false ∧
    firstTrace.moves.any MoveOn.heldResult = false ∧ firstTrace.planTies = 2 := by
  have v : reply afterWriting.1 afterWriting.2 ask = .proposals [proposed] := by
    simp [reply,ask,wrotePart.2,negative,firstNote]
  simp only [firstTrace,driveStepDefault,driveZero,performed,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,show plan onList view [narrowPattern] = _ from reasoned 0 _,
    show reply onList view ask = findNone by simp [reply,ask,firstNote],
    show (step onList view ask findNone [some ask,some (.fitRow "initial")]).after = askedOnce from rfl,
    show (SituatedMove.step view onList ask findNone).2 = view from rfl,
    show extend [narrowPattern] onList view ask findNone = [narrowPattern] from rfl,
    writing,show reply askedOnce view (.writePattern "initial") = .supply [.newPattern newDraft] by simp [reply,negative,firstNote],
    show (step askedOnce view (.writePattern "initial") (.supply [.newPattern newDraft])).after = afterWriting.1 from rfl,
    show (SituatedMove.step view askedOnce (.writePattern "initial") (.supply [.newPattern newDraft])).2 = afterWriting.2 from rfl,
    writerSupply,afterWrite,v,
    show (step afterWriting.1 afterWriting.2 ask (.proposals [proposed]) [some ask,some (.fitRow "initial")]).after = afterDrafting from rfl,
    show (SituatedMove.step afterWriting.2 afterWriting.1 ask (.proposals [proposed])).2 = afterWriting.2 from rfl,
    show extend [narrowPattern,splitPattern] afterWriting.1 afterWriting.2 ask (.proposals [proposed]) =
      [narrowPattern,splitPattern] from rfl,firstOpen,Bool.false_eq_true,if_false,Ending.advance]
  repeat' constructor

theorem lastFill : delivered filledB = true ∧
    (filledB.mission.rows.map (·.hole.id)) = ["initial","A","B"] ∧
    finish filledB = Finset.univ := by
  have trail : filledA.trail = drafted.trail ++
      [.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) []] := by
    rw [writtenA,restoreTrail]
    unfold writeFill
    dsimp only
    rw [show accepted.trail = drafted.trail by rw [installed,split,if_pos validAnswer,restoreTrail]; rfl]
  simp [trail,afterDraft.2,refusalOnList.1,mark,filledB,tryB,apply,writeFill,LifecycleSplit.Example.pass,firstFill.1,firstFill.2.1,firstFill.2.2.1,
    firstFill.2.2.2,entriesNow,readyParts.2.1,readyParts.2.2.1,child,partA,partB,a,b,passedA,
    LifecycleHoleContext.fill,canFill,Available,restoreCompleted,restoreRows,LifecycleSplit.complete,
    settled,answer,offeredDraft,fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
    Part.posterior,reading,update,provisional,LifecycleTurn.Examples.instrument,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,
    repeatedRevision,delivered,finish,absent,parentNow,joined,belief,LifecycleHoleContext.contextOf]

theorem acceptedCounts :
    (step drafted sent.2 review (.review answer)).typed = true ∧
    (step drafted sent.2 review (.review {answer with assembly := "different"})).typed = false := by
  have empty : drafted.splits = [] := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,rejoined,wrote.2,
      LifecycleSplit.Example.Refusal.noFit]
    simp only [appendPassive]
    rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,
      applySplits _ _ _ _ (by simp [reviewMove])]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  constructor
  · change (drafted.splits.length < accepted.splits.length && accepted.splits.getLast?.any (·.accepted)) = true
    rw [entriesNow,empty]
    rfl
  · have eq : (step drafted sent.2 review (.review {answer with assembly := "different"})).after.splits =
        drafted.splits := by
      change (apply sent.2 drafted (.splitBy "initial" offeredDraft.name)
        (.review {answer with assembly := "different"})).splits = _
      simp [apply,reviewReply,pendingDraft,show ∃ r, r.hole.id = "initial" ∧ canAsk sent.2 drafted r from
        ⟨parent,rfl,LifecycleSplit.Example.Refusal.ready⟩,Proposal.draft,answer,offeredDraft,
        LifecycleSplit.Example.Refusal.proposal,LifecycleSplit.Example.plan]
    change (drafted.splits.length < (step drafted sent.2 review (.review {answer with assembly := "different"})).after.splits.length && _) = false
    rw [eq]
    simp

theorem nextQuestionAfterWrite : WholeClick.plan rejoined sent.2 [narrowPattern,q] = .act ask [] [] :=
  (lengthPlan _ _ _ _ _ _ _ _).trans questionAgain

theorem nextFour : nextTrace.moves.map MoveOn.action = [ask,review,tryA,tryB] ∧ nextTrace.last = filledB ∧
    nextTrace.ending = .delivered := by
  have v : oldReply rejoined sent.2 ask = .proposals [offeredDraft] := by simp [oldReply]
  simp only [nextTrace,driveStepDefault,driveZero,performed,nextQuestionAfterWrite,v,show (step rejoined sent.2 ask (.proposals [offeredDraft])).after = drafted from rfl,
    show (SituatedMove.step sent.2 rejoined ask (.proposals [offeredDraft])).2 = sent.2 from rfl,
    show extend [narrowPattern,q] rejoined sent.2 ask (.proposals [offeredDraft]) = [narrowPattern,q] from rfl,
    reviewPlan,show oldReply drafted sent.2 review = .review answer from rfl,
    show (step drafted sent.2 review (.review answer)).after = accepted from rfl,
    show (SituatedMove.step sent.2 drafted review (.review answer)).2 = sent.2 from rfl,
    show extend [narrowPattern,q] drafted sent.2 review (.review answer) = [narrowPattern,q] from rfl,
    choices.1,show oldReply accepted sent.2 tryA = LifecycleSplit.Example.pass a from rfl,
    show (step accepted sent.2 tryA (LifecycleSplit.Example.pass a)).after = filledA from rfl,
    show (SituatedMove.step sent.2 accepted tryA (LifecycleSplit.Example.pass a)).2 = sent.2 from rfl,
    show extend [narrowPattern,q] accepted sent.2 tryA (LifecycleSplit.Example.pass a) = [narrowPattern,q] from rfl,
    choices.2,show oldReply filledA sent.2 tryB = LifecycleSplit.Example.pass b from rfl,
    show (step filledA sent.2 tryB (LifecycleSplit.Example.pass b)).after = filledB from rfl,lastFill.1,if_true,Ending.advance]
  exact ⟨rfl,trivial,trivial⟩

theorem starts : WholeClick.decide startInput =
    .work (run freshRaw) 1 mission input listedStart view (.act (.fitRow "initial") [] []) [] := by
  have fed : startInput.fed = freshRaw := by
    rfl
  have lookup : WholeClick.lookup startInput 1 = some mission := by
    simp [WholeClick.lookup,fed,disposed]
    rfl
  unfold WholeClick.decide
  dsimp only
  simp only [fed,pickedFirst,lookup]
  rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
  rw [if_neg (show ¬ ((startInput.text mission.id).source ≠ input.text.source ∨
    (startInput.text mission.id).contentHash ≠ input.text.source.sha256) by simp [startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
  simp only [WholeClick.working,show startInput.costs.seen = ∅ from rfl,
      show startInput.preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
  rw [WholeClick.clearChancesClean _ (by rfl)]
  rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (startInput.text mission.id) _)
    (startInput.fact mission.id) (startInput.saved mission.id) (startInput.conditions mission.id)).mission.entry.id ≠
    mission.id from not_not.mpr rfl)]
  change DecisionOn.work (run freshRaw) 1 mission input listedStart view (WholeClick.plan listedStart view []) [] = _
  rw [initialMove]

theorem firstClick : WholeClick.click startInput reply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {firstTrace with listIssue := none} := by
  rw [WholeClick.click,starts]
  rfl

def endMark : EntryOn Bool := .lengthReached 4 false false
  [.written "initial" view.textHash (key splitPattern),.draft "initial" view.textHash proposed.name] false
def endedSave := appendPassive afterDrafting endMark

theorem firstFitRecorded :
    firstTrace.last.trail[1]? = some (.fitted (note narrowPattern "One fact") .fits (some {false})) := by
  rw [firstFour.2.1,proposedTrail]
  rfl

theorem firstWorkLeft : firstTrace.left =
    [.written "initial" view.textHash (key splitPattern),.draft "initial" view.textHash proposed.name] := by
  have same : afterDrafting.mission = listedStart.mission := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
  have no := onlyNarrow _ afterWriting.2 same (by simp [proposedTrail])
  have menu := (narrowMenu _ afterWriting.2 same no (by simp [proposedTrail])).1
  have pend : pending afterWriting.2 afterDrafting "initial" = [proposed] := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩]
    exact pendingAfter readyBatch
  have openRow : ¬settled afterDrafting parent := by
    unfold settled; rw [same]
    have h := (asksAgain.1.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).1.2.2.2.1
    unfold settled at h; rw [wrotePart.2,negative,firstNote] at h; exact h
  have v : reply afterWriting.1 afterWriting.2 ask = .proposals [proposed] := by
    simp [reply,ask,wrotePart.2,negative,firstNote]
  have created : firstTrace.moves.flatMap MoveOn.created =
      [.fitted (note narrowPattern "One fact") .fits (some {false}),
        .written "initial" view.textHash [(key splitPattern,"writer")],
        .proposals "initial" view.textHash [proposed]] := by
    unfold firstTrace
    simp only [driveStepDefault,driveZero,performed,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
      show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
      show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
      show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,
      show plan onList view [narrowPattern] = _ from reasoned 0 _,
      show reply onList view ask = findNone by simp [reply,ask,firstNote],
      show (step onList view ask findNone [some ask,some (.fitRow "initial")]).after = askedOnce from rfl,
      show (SituatedMove.step view onList ask findNone).2 = view from rfl,
      show extend [narrowPattern] onList view ask findNone = [narrowPattern] from rfl,
      writing,show reply askedOnce view (.writePattern "initial") = .supply [.newPattern newDraft] by simp [reply,negative,firstNote],
      show (step askedOnce view (.writePattern "initial") (.supply [.newPattern newDraft])).after = afterWriting.1 from rfl,
      show (SituatedMove.step view askedOnce (.writePattern "initial") (.supply [.newPattern newDraft])).2 = afterWriting.2 from rfl,
      writerSupply,afterWrite,v,
      show (step afterWriting.1 afterWriting.2 ask (.proposals [proposed]) [some ask,some (.fitRow "initial")]).after = afterDrafting from rfl,
      show (SituatedMove.step afterWriting.2 afterWriting.1 ask (.proposals [proposed])).2 = afterWriting.2 from rfl,
      show extend [narrowPattern,splitPattern] afterWriting.1 afterWriting.2 ask (.proposals [proposed]) =
        [narrowPattern,splitPattern] from rfl,firstOpen,Bool.false_eq_true,if_false,Ending.advance]
    simp only [List.flatMap_cons,List.flatMap_nil,MoveOn.created,step]
    change (onList.trail.drop listedStart.trail.length ++ [] ++
      (afterWriting.1.trail.drop askedOnce.trail.length ++
      (afterDrafting.trail.drop afterWriting.1.trail.length ++ []))) = _
    rw [proposedTrail,wrotePart.2,negative,firstNote]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  rw [TraceOn.left,created,firstFour.2.1,firstFour.2.2.1]
  have noType : Action.typeHole "initial" (key narrowPattern) ∉ actions afterWriting.2 afterDrafting := by
    rw [menu]; split <;> simp
  have written : remaining afterDrafting afterWriting.2
      (.written "initial" view.textHash [(key splitPattern,"writer")]) =
        [.written "initial" view.textHash (key splitPattern)] := by
    have ok : view.textHash = afterWriting.2.textHash := by rw [wrotePart.1]; rfl
    have ready : (!needsWrite "initial" view.textHash afterDrafting.trail.reverse) = true := by
      simp [proposedTrail,needsWrite]
    have row : ∃ r ∈ afterDrafting.mission.rows, r.hole.id = "initial" ∧
        r.hole.place.reading.contentHash = view.textHash ∧ ¬settled afterDrafting r ∧
        (r.hole.typing = .untyped ∨ LifecycleSplit.canAsk afterWriting.2 afterDrafting r) :=
      ⟨parent,by rw [same,rowList.2.1]; simp,rfl,rfl,openRow,.inl rfl⟩
    rw [remaining,if_pos ⟨ok,ready,row⟩]
    simp [proposedTrail,answered,refused,note,citation,narrowPattern,patternOn,key,wrotePart.1,
      writtenView,view,oneView,keys,splitDraft,splitPattern,q,LifecycleSplit.Example.pattern]
  have noFit : remaining afterDrafting afterWriting.2 (.fitted (note narrowPattern "One fact") .fits (some {false})) = [] := by
    rw [remaining]
    split
    · rfl
    · rw [if_neg (fun h => noType h.2.2.2)]
  have offered : remaining afterDrafting afterWriting.2 (.proposals "initial" view.textHash [proposed]) =
      [.draft "initial" view.textHash proposed.name] := by
    rw [remaining,if_pos (show view.textHash = afterWriting.2.textHash by rw [wrotePart.1]; rfl)]
    simp [pend]
  simp only [List.flatMap_cons,List.flatMap_nil,noFit,written,offered]
  rfl

private theorem endedCurrent : endedSave.current = none := by
  change afterDrafting.current = none
  rw [afterDrafting,applyCurrent]
  change askedOnce.current = none
  rw [askedOnce,applyCurrent,onList,applyCurrent]
  rfl

theorem savedFirst : store' startInput reply = Function.update startInput.saved "a" (some endedSave) := by
  rw [store',firstClick]
  have four : firstTrace.moves.length = 4 := by simpa using congrArg List.length firstFour.1
  have ending : firstTrace.saved = endedSave := by
    simp only [TraceOn.saved,firstFour.2.2.2.2.1,TraceOn.lengthEntry,firstFour.2.1,firstFour.2.2.2.2.2.1,firstFour.2.2.2.2.2.2.1,firstWorkLeft]
    simp [endMark,endedSave,proposedTrail,previousBare]
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({firstTrace with listIssue := none} : TraceOn Bool).saved = endedSave := by
    rw [← ending,TraceOn.saved,TraceOn.saved]
    rfl
  dsimp only at e
  rw [firstFour.2.2.2.2.1] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startInput.saved "a" firstTrace.moves =
      if firstTrace.moves.isEmpty then startInput.saved else Function.update startInput.saved "a" (some (persisted firstTrace.last)) :=
    savedLast reply 4 listedStart view startInput.saved "a" []
  rw [w]
  split <;> simp [persistedEq endedSave endedCurrent]

theorem continues : laterInput.fed = freshRaw := by
  have st : laterInput.saved = Function.update startInput.saved "a" (some endedSave) := savedFirst
  have empty : SelectionFeasibility.fromSave (some endedSave) = freshRaw.feasible "a" := by
    apply Subtype.ext
    have h := SelectionFeasibility.empty afterDrafting (by simp [proposedTrail,SelectionFeasibility.observation])
    rw [show freshRaw.feasible "a" = SelectionFeasibility.fromSave (V := Unit) none from rfl, SelectionFeasibility.noSave]
    change SelectionFeasibility.chance (SelectionFeasibility.read endedSave) = 2/3
    rw [SelectionFeasibility.read,endedSave,endMark,SelectionFeasibility.lengthReading _ _ _ _ _ _,h.1]
    exact SelectionFeasibility.initial
  have no : WholeClickDelivered.pending endedSave = false := by
    simp [WholeClickDelivered.pending,endedSave,appendPassive,proposedTrail,judgments,endMark]
  unfold ClickInputOn.fed WholeClickDelivered.feedOn
  rw [st]
  · simp [laterInput,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,show delivered endedSave = false from firstOpen]
    apply And.intro
    · funext i
      by_cases h : i = "a"
      · subst i; simp [no]
      · simp [h]
    · funext i
      by_cases h : i = "a"
      · subst i; exact empty
      · simp [h]
        apply Subtype.ext
        rfl

namespace DeniedBatch
def ds := [offeredDraft,{offeredDraft with name := "second"}]
def reject : EntryOn Bool := .rejected ask .sharedPartIds (.proposals ds)
def again (n : ℕ) := {rejoined with trail := rejoined.trail ++ List.replicate n reject}
def v : ReplyOn Bool := fun _ _ _ => .proposals ds

theorem asksAgain (n : ℕ) :
    WholeClick.plan (again n) sent.2 [narrowPattern,q] = .act ask [] [] := by
  have row : (again n).mission.rows = [parent] := by
    change sent.1.mission.rows = _
    rw [hasWritten.1,rowList.1,rowList.2.1]
  have low' : typingBelief (again n) "initial" = 1/10 := by
    have old : typingBelief sent.1 "initial" = 1/10 :=
      (continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)).2.2
    simpa [typingBelief,again,rejoined,appendPassive,reject,mark] using old
  have clear : fitsInHand sent.2 (again n) parent = [] := by
    unfold fitsInHand
    simp only [again,rejoined,appendPassive,hasWritten.2,refusalOnList.1,List.filterMap_cons,
      List.filterMap_replicate,reject,mark,List.cons_append,List.nil_append]
    rw [if_neg]
    rintro ⟨p,h,_,good,_⟩
    have hash : p.patternHash = narrowPattern.patternHash := congrArg (fun z => z.cited.hash) h
    apply good
    rw [hash]
    simp [refused,narrowPattern,patternOn,view,oneView,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row,wrote.1,writtenView]

  have noWrite : needsWrite "initial" sent.2.textHash (again n).trail.reverse = false := by
    have h : ∀ (k : ℕ) (l : List (EntryOn Bool)), needsWrite "initial" sent.2.textHash (List.replicate k reject ++ l) =
        needsWrite "initial" sent.2.textHash l := by
      intro k l
      induction k with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,List.cons_append]; exact ih
    simp only [again,rejoined,appendPassive,List.reverse_append,List.reverse_replicate,h,
      hasWritten.2,mark]
    rw [wrote.1]
    rfl
  apply questionPlan (again n) sent.2 _ _ hasWritten.1 clear noWrite low' (by
    simp [again,rejoined,appendPassive,hasWritten.2,refusalOnList.1,reject,mark])
  have ready : askNow sent.2 (again n) parent := by
    refine ⟨?_,?_,noWrite,?_⟩
    · have h := (LifecycleSplit.Example.Refusal.requestResumed.1.resolve_right
        (by simp [workerReady,canFill,parent,LifecycleStart.row]))
      have narrowSame : narrow sent.2 (again n) parent = narrow sent.2 rejoined parent := by
        unfold narrow
        rw [show (again n).trail.reverse = List.replicate n reject ++ rejoined.trail.reverse by
          simp [again,List.reverse_replicate]]
        have take (f : EntryOn Bool → Bool) (ok : f reject = true) (k : ℕ) :
            (List.replicate k reject ++ rejoined.trail.reverse).takeWhile f =
              List.replicate k reject ++ rejoined.trail.reverse.takeWhile f := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [List.replicate_succ,List.cons_append,List.takeWhile_cons,if_pos ok,ih]
            rfl
        dsimp only
        rw [take _ (by rfl),List.reverse_append,List.reverse_replicate,List.filterMap_append]
        simp only [List.filterMap_replicate,reject,List.append_nil]
        rfl
      refine .inl ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,.inl ?_⟩,h.2.1,?_⟩
      · rw [narrowSame]
        simp [narrow,rejoined,appendPassive,mark,hasWritten.2,hasWritten.1,refusalOnList.1,refusalOnList.2.1,
          parent,LifecycleStart.row,LifecycleStart.start,narrowPattern,patternOn,view,wrote.1,writtenView,oneView,leavesOut,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,finish,LifecycleHoleContext.contextOf,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.disjoint_left]
      · simpa [parentStatement,again,rejoined,appendPassive,mark,hasWritten.2,refusalOnList.1] using h.2.2
    · simp [pending,again,rejoined,appendPassive,hasWritten.2,refusalOnList.1,reject,mark]
    · simp [again,rejoined,appendPassive,hasWritten.2,refusalOnList.1,reject,mark]
  rw [SituatedNextMove.extra,row]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos ready]
  rfl

theorem failed (n k : ℕ) :
    let t := drive v k (again n) sent.2 [narrowPattern,q]
    t.moves.map MoveOn.action = List.replicate k ask ∧
    t.last = again (n+k) ∧ t.ending = .lengthReached k ∧
    t.moves.any MoveOn.typed = false ∧ t.moves.any MoveOn.heldResult = false ∧
    t.moves.flatMap MoveOn.created = List.replicate k reject := by
  induction k generalizing n with
  | zero =>
    have openRow : delivered (again n) = false := by
      obtain ⟨x,y,_⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
      exact (noOffer _ _ hasWritten.1 x y (by simp [wrote.2,LifecycleSplit.Example.Refusal.noFit,refusalOnList.1])).2.1
    simp [drive,openRow]
  | succ k ih =>
    have step' : (step (again n) sent.2 ask (.proposals ds)).after = again (n+1) := by
      have h : askReply sent.2 (again n) "initial" ds = reject := by
        simp [askReply,draftBatch,batchReason,draftIds,ds,offeredDraft,a,b,reject,ask]
      change apply sent.2 (again n) (.askSplit "initial") (.proposals ds) = _
      rw [apply,h]
      simp [again,List.replicate_succ']
    rw [driveStepDefault,asksAgain]
    dsimp only [performed]
    simp only [show v (again n) sent.2 ask = .proposals ds from rfl,step',
      show (SituatedMove.step sent.2 (again n) ask (.proposals ds)).2 = sent.2 from rfl,
      show extend [narrowPattern,q] (again n) sent.2 ask (.proposals ds) = [narrowPattern,q] from rfl]
    obtain ⟨moves,save,ending,typed,result,created⟩ := ih (n+1)
    simp only [List.map_cons,moves,List.replicate_succ,save,ending,List.any_cons,typed,result,
      List.flatMap_cons,created,Ending.advance]
    rw [show n+1+k = n+(k+1) by omega]
    refine ⟨rfl,rfl,trivial,rfl,rfl,?_⟩
    change (step (again n) sent.2 ask (.proposals ds)).after.trail.drop (again n).trail.length ++ List.replicate k reject = _
    rw [step']
    rw [again,again,List.replicate_succ',← List.append_assoc,List.drop_left]
    rfl

theorem refusedTwice :
    let t := drive v 4 rejoined sent.2 [narrowPattern,q]
    t.moves.map MoveOn.action = List.replicate 4 ask ∧
    t.ending = .lengthReached 4 ∧ SelectionFeasibility.readings t.saved = [.recordedMismatch] ∧
    SelectionFeasibility.chance (SelectionFeasibility.read t.saved) = 2/11 := by
  have eq : again 0 = rejoined := by simp [again]; rfl
  have h := failed 0 4
  dsimp only at h
  rw [eq] at h
  have silent : SelectionFeasibility.readings (again 4) = [] :=
    (SelectionFeasibility.empty _ (by
      simp [again,rejoined,appendPassive,mark,hasWritten.2,refusalOnList.1,
        SelectionFeasibility.observation,oneLengthGrace,reject])).1
  dsimp only
  refine ⟨h.1,h.2.2.1,?_,?_⟩
  · rw [lengthReads _ _ h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,silent,TraceOn.left,h.2.2.2.2.2]
    rfl
  · rw [SelectionFeasibility.read,lengthReads _ _ h.2.2.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,silent,TraceOn.left,h.2.2.2.2.2]
    exact SelectionFeasibility.mismatch

end DeniedBatch

theorem countedStops :
    selected (run {freshRaw with feasible := WholeClick.Example.Changed.failedChance}) = none :=
  pickedAfterFailure

/- A negative division answer leaves the ordinary fit available. Only
the fitter's separate negative answer opens the question to the writer. -/
namespace NoList

def caseInput : ClickInputOn Bool := {startInput with fact := fun _ => false,conditions := fun _ => none}
def start := fresh input false
def held := apply view start (.fitRow "initial") fit
def noneLeft := apply view held (.fitRow "initial") findNone
def write := VerdictOn.supply [.newPattern newDraft]
def askFitter : ReplyOn Bool := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then fit else findNone
  | .writePattern _ => write
  | _ => .nothing

theorem oneFit : held = {start with trail := [.fitted (note narrowPattern "One fact") .fits (some {false})]} := by
  have named : askable view start "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,start,fresh,answered,refused]
  simp only [held,fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩]
  have empty : finish start = ∅ := by
    ext z
    simp [finish,LifecycleFirstFit.factsHeld,start,fresh,LifecycleStart.start,LifecycleStart.row,LifecycleHoleContext.Filled]
  rw [missing,empty]
  rw [show SDiff.sdiff (SDiff.sdiff (start.mission.wantOf "initial") ∅) narrowPattern.square.thenYields = {false} from
    (show (SDiff.sdiff (SDiff.sdiff ({false} : Finset Bool) ∅) {true}) = {false} from by decide)]
  rfl

theorem decision (s : SavedOn Bool) (eq : s.mission = start.mission)
    (noteOnly : ∀ f comparison, EntryOn.fitted f .fits comparison ∈ s.trail → f = note narrowPattern "One fact")
    (noList : parentStatement s parent = none)
    (openWrite : ¬ closed s "initial" view.textHash .write) :
    let a := if needsWrite "initial" view.textHash s.trail.reverse then
      Action.writePattern "initial" else .fitRow "initial"
    WholeClick.plan s view [narrowPattern] = .act a [] [] := by
  have rows : s.mission.rows = [parent] := by rw [eq]; rfl
  have empty : finish s = ∅ := by
    simp [finish,eq,start,fresh,LifecycleStart.start,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  have no : ¬fullInHand view s parent := by
    rintro ⟨f,comparison,mem,_,_,_,_,full⟩
    rw [noteOnly _ _ mem,owed,empty,eq,show start.mission.wantOf parent.hole.id = {false} from rfl] at full
    exact (by decide : ¬ ({false} : Finset Bool) \ ∅ ⊆ {true}) full
  have idle : ¬ settled s parent := by
    simp [settled,eq,start,fresh,LifecycleStart.start,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have openRow : delivered s = false := by rw [delivered,rows]; simp [idle,show parent.scope = .inScope from rfl]
  have menu : actions view s = {if needsWrite "initial" view.textHash s.trail.reverse then
      Action.writePattern "initial" else .fitRow "initial",.stop} := by
    rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg idle,offer,(typingKeysEmpty _ _ _).mpr no,
      if_neg no,show ¬ closed s parent.hole.id view.textHash .write from openWrite]
    simp [LifecycleHoleWork.CanWork,LifecycleClick.canFill,Available,parent,LifecycleStart.row]
    exact Finset.pair_comm _ _
  dsimp only
  cases h : needsWrite "initial" view.textHash s.trail.reverse
  · apply WholeClick.askPlan _ _ _ _ openRow (by simpa [h] using menu)
    apply SituatedNextMove.noTextList
    rw [rows]
    refine fun r hr => ?_
    rw [List.mem_singleton.mp hr]
    exact ⟨noList,by simp [workerReady,canFill,parent,LifecycleStart.row]⟩
  · apply WholeClick.writePlan _ _ _ _ openRow (by simpa [h] using menu)
    rw [rows]; exact fun r hr => by rw [List.mem_singleton.mp hr]; exact openWrite

theorem ownStore :
    let t := drive askFitter 4 start view []
    WholeClick.click caseInput askFitter = .work (run freshRaw) "a" (.act (.fitRow "initial") [] [])
      {t with listIssue := some .noList} ∧
    (t.moves.take 3).map MoveOn.action = [.fitRow "initial",.fitRow "initial",.writePattern "initial"] ∧
    store' caseInput askFitter "a" = some t.saved := by
  have first := WholeClick.freshPlan input false view []
  have second := decision held (by rw [oneFit]) (by simp [oneFit]) (by simp [oneFit,parentStatement]) (by simp [oneFit])
  have third := decision noneLeft (by rw [show noneLeft.mission = held.mission from rfl,oneFit])
    (by simp [noneLeft,apply,findNone,oneFit]) (by simp [noneLeft,apply,findNone,oneFit,parentStatement])
    (by simp [noneLeft,apply,findNone,oneFit])
  have chosen : WholeClick.decide caseInput =
      .work (run freshRaw) 1 mission input start view (.act (.fitRow "initial") [] []) [] := by
    have lookup : WholeClick.lookup caseInput 1 = some mission := by
      simp [WholeClick.lookup,show caseInput.fed = freshRaw from rfl,disposed]
      rfl
    unfold WholeClick.decide
    dsimp only
    simp only [show caseInput.fed = freshRaw from rfl,pickedFirst,lookup]
    rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
    rw [if_neg (show ¬ ((caseInput.text mission.id).source ≠ input.text.source ∨
      (caseInput.text mission.id).contentHash ≠ input.text.source.sha256) by simp [caseInput,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
    simp only [WholeClick.working,show caseInput.costs.seen = ∅ from rfl,
      show caseInput.preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
    rw [WholeClick.clearChancesClean _ (by rfl)]
    rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (caseInput.text mission.id) _)
      (caseInput.fact mission.id) (caseInput.saved mission.id) (caseInput.conditions mission.id)).mission.entry.id ≠
      mission.id from not_not.mpr rfl)]
    change DecisionOn.work (run freshRaw) 1 mission input start view (WholeClick.plan start view []) [] = _
    rw [show WholeClick.plan start view [] = _ from first]
  dsimp only
  have clickEq : WholeClick.click caseInput askFitter = .work (run freshRaw) "a" (.act (.fitRow "initial") [] [])
      {drive askFitter 4 start view [] with listIssue := some .noList} := by
    rw [WholeClick.click,chosen]
    rfl
  have secondMove : WholeClick.plan held view [narrowPattern] = .act (.fitRow "initial") [] [] := by
    simpa [oneFit,needsWrite] using second
  have thirdMove : WholeClick.plan noneLeft view [narrowPattern] = .act (.writePattern "initial") [] [] := by
    simpa [noneLeft,apply,findNone,oneFit,needsWrite] using third
  have firstThree : ((drive askFitter 4 start view []).moves.take 3).map MoveOn.action =
      [.fitRow "initial",.fitRow "initial",.writePattern "initial"] := by
    simp only [driveStepDefault,driveZero,performed,show WholeClick.plan start view [] = _ from first,
      show askFitter start view (.fitRow "initial") = fit from rfl,
      show (step start view (.fitRow "initial") fit).after = held from rfl,
      show (SituatedMove.step view start (.fitRow "initial") fit).2 = view from rfl,
      show extend [] start view (.fitRow "initial") fit = [narrowPattern] from rfl,secondMove,
      show askFitter held view (.fitRow "initial") = findNone by simp [askFitter,oneFit],
      show (step held view (.fitRow "initial") findNone).after = noneLeft from rfl,
      show (SituatedMove.step view held (.fitRow "initial") findNone).2 = view from rfl,
      show extend [narrowPattern] held view (.fitRow "initial") findNone = [narrowPattern] from rfl,thirdMove]
    rfl
  refine ⟨clickEq,firstThree,?_⟩
  rw [store',clickEq]
  let t := drive askFitter 4 start view []
  have length := (WholeClick.bounded askFitter 4 start view []).1
  have nonempty : t.moves.isEmpty = false := by
    cases h : t.moves with
    | nil => change (t.moves.take 3).map MoveOn.action = _ at firstThree; simp [h] at firstThree
    | cons => rfl
  have save := savedLast askFitter 4 start view caseInput.saved "a" []
  change saveMoves _ _ t.moves = _ at save
  rw [nonempty] at save
  simp only [Bool.false_eq_true,if_false] at save
  change closeStore (saveMoves caseInput.saved "a" (t.moves.take 4)) "a"
    {t with listIssue := some .noList} 4 "a" = _
  rw [List.take_of_length_le length,save]
  simp only [closeStore,TraceOn.saved]
  have base : t.last.current = none := SelectionFeasibility.Clicks.WithoutResult.currentDrive _ _ _ _ _ rfl
  cases t.ending <;> simp [show t.moves.length ≤ 4 from length,persistedReturn _ _ _ base,persistedPassive _ _ base]
  all_goals first | exact persistedEq _ base | rfl
end NoList

namespace NoDivision

def whyNot := VerdictOn.noAnswer (V := Bool) "drafter" "no division follows"
def done := apply view refusedOnList ask whyNot
def seek : ReplyOn Bool := fun s c a =>
  if a = ask then whyNot else if a = .fitRow "initial" ∧ s.trail.length ≠ 1 then
    .noneFits "no other pattern" "author" c.textHash
  else reply s c a
def askedAgain := apply view done (.fitRow "initial") (.noneFits "no other pattern" "author" view.textHash)
def report := drive seek 2 refusedOnList view [narrowPattern]
def recorded := appendPassive askedAgain (.lengthReached 2 false false)

theorem noDraft :
    done.mission = refusedOnList.mission ∧ done.splits = refusedOnList.splits ∧
    typingBelief done "initial" = typingBelief refusedOnList "initial" ∧
    ¬ askNow view done parent ∧ needsWrite "initial" view.textHash done.trail.reverse = false ∧
    plan done view [narrowPattern] = .act (.fitRow "initial") [] [] := by
  have stop := noDivision view refusedOnList "initial" "drafter" "no division follows"
  have no : ¬ askNow view done parent := stop.2.2.2.2 parent rfl
  have ready : needsWrite "initial" view.textHash done.trail.reverse = false :=
    stop.2.2.2.1.trans (by simp [refusalOnList.1,needsWrite])
  have clear : fitsInHand view done parent = [] := by
    simpa [done,ask,whyNot,apply,fitsInHand,refused,judgments] using clearFit
  have m := noOffer done view rfl clear ready (by simp [done,ask,whyNot,apply,refusalOnList.1])
  refine ⟨rfl,rfl,by simp [typingBelief,done,ask,whyNot,apply],no,ready,askPlan _ _ _ _ m.2.1 m.1 ?_⟩
  rw [SituatedNextMove.extra,show done.mission.rows = [parent] from (congrArg (·.rows) rowList.1).trans rowList.2.1]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg no]
  simp [pending,done,ask,whyNot,apply,refusalOnList.1]

theorem four :
    report.moves.map MoveOn.action = [ask,.fitRow "initial"] ∧
    report.ending = .lengthReached 2 ∧ report.last = askedAgain ∧ report.saved = recorded := by
  have openEnd : delivered askedAgain = false := by
    change delivered refusedOnList = false
    exact (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
  simp only [report,driveStepDefault,driveZero,performed,asks,
    show seek refusedOnList view ask = whyNot from rfl,
    show (step refusedOnList view ask whyNot).after = done from rfl,
    show (SituatedMove.step view refusedOnList ask whyNot).2 = view from rfl,
    show extend [narrowPattern] refusedOnList view ask whyNot = [narrowPattern] from rfl,noDraft.2.2.2.2.2,
    show seek done view (.fitRow "initial") = .noneFits "no other pattern" "author" view.textHash by
      simp [seek,ask,done,whyNot,apply,refusalOnList.1],
    show (step done view (.fitRow "initial") (.noneFits "no other pattern" "author" view.textHash)).after =
      askedAgain from rfl,show (SituatedMove.step view done (.fitRow "initial")
      (.noneFits "no other pattern" "author" view.textHash)).2 = view from rfl,
    show extend [narrowPattern] done view (.fitRow "initial")
      (.noneFits "no other pattern" "author" view.textHash) = [narrowPattern] from rfl,
    openEnd,Bool.false_eq_true,if_false,Ending.advance,TraceOn.saved]
  refine ⟨rfl,trivial,trivial,?_⟩
  simp [TraceOn.lengthEntry,TraceOn.left,MoveOn.created,recorded,askedAgain,done,ask,whyNot,apply,refusalOnList.1,previousBare]
  rfl

theorem onClick :
    ¬ askNow view recorded parent ∧ LifecycleClick.closed recorded "initial" view.textHash .split ∧
    needsWrite "initial" view.textHash recorded.trail.reverse = true := by
  have stop : LifecycleClick.closed recorded "initial" view.textHash .split := by
    exact ⟨"drafter","no division follows",by simp [recorded,appendPassive,askedAgain,done,ask,whyNot,apply]⟩
  refine ⟨fun h => h.2.2.2 stop,stop,?_⟩
  simp [recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,needsWrite,parent,LifecycleStart.row]

theorem onChanged (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ input.text.contentHash) :
    let t := resumeOn z true (some recorded)
    let v : ViewOn Bool := ⟨view.text,z.text.contentHash,view.entries⟩
    ¬ LifecycleClick.closed t "initial" v.textHash .split ∧
    ¬ askNow v t (LifecycleStart.row z) ∧ offer v t (LifecycleStart.row z) = [.fitRow "initial"] := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
    exact h
  · intro asked
    refine noList _ _ _ ?_ ?_ asked.1
    · simp [parentStatement,resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
        LifecycleStart.row,conditions,h]
    · simp [workerReady,canFill,LifecycleStart.row]
  · apply newText
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
      intro i f t _ _ e; exact (h e).elim
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
        note,citation,narrowPattern,patternOn,Ne.symm h]
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]

theorem changedClick (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ input.text.contentHash) :
    let t := resumeOn z true (some recorded)
    let v : ViewOn Bool := ⟨view.text,z.text.contentHash,view.entries⟩
    ¬ LifecycleClick.closed t "initial" v.textHash .split ∧ offer v t (LifecycleStart.row z) = [.fitRow "initial"] :=
  ⟨(onChanged z h).1,(onChanged z h).2.2⟩

/-- A negative division answer leaves the fit question. A written
pattern reopens fitting but does not erase the drafter's answer. -/
theorem onlyNarrowRoute :
    let t := apply view onList ask whyNot
    let u := apply view t (.fitRow "initial") findNone
    let w := SituatedMove.step view u (.writePattern "initial") (.supply [.newPattern newDraft])
    plan t view [narrowPattern] = .act (.fitRow "initial") [] [] ∧
    plan u view [narrowPattern] = .act (.writePattern "initial") [] [] ∧
    plan w.1 w.2 [narrowPattern,splitPattern] = .act (.fitRow "initial") [] [] ∧
    ¬ askNow w.2 w.1 parent := by
  dsimp only
  let t := apply view onList ask whyNot
  let u := apply view t (.fitRow "initial") findNone
  let w := SituatedMove.step view u (.writePattern "initial") (.supply [.newPattern newDraft])
  have tr : t.trail = onList.trail ++ [.noAnswer .split "initial" view.textHash "drafter" "no division follows"] := rfl
  have ur : u.trail = t.trail ++ [.noneFits "initial" view.textHash "author" "no fit"] := rfl
  have ok : usable view u "initial" newDraft := by
    simp [usable,copied,newDraft,splitDraft,splitPattern,samples,sampleParts,keys,LifecycleSplit.Example.pattern,parent,LifecycleStart.row,
      listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,answered,refused,narrowPattern,
      patternOn,note,citation,view,oneView,firstNote,u,t,ask,whyNot,apply,findNone]
  have free := ok.2.2.2.2
  have wr : w.2 = writtenView ∧ w.1 = {u with trail :=
      u.trail ++ [.written "initial" view.textHash [(key splitPattern,"writer")]]} := by
    simp [w,SituatedMove.step,publish,drafts,additions,apply,supplyTrail,copies,free,ok,writtenView]
    exact ⟨rfl,rfl⟩
  have ordinary (s : SavedOn Bool) (v : ViewOn Bool) (same : s.mission = listedStart.mission)
      (no : ¬fullInHand v s parent) (openWrite : ¬closed s "initial" v.textHash .write)
      (stop : closed s "initial" v.textHash .split) (ready : needsWrite "initial" v.textHash s.trail.reverse = false)
      (clear : pending v s "initial" = []) (ps : Supply Bool) :
      plan s v ps = .act (.fitRow "initial") [] [] := by
    have m := narrowMenu s v same no openWrite
    apply WholeClick.askPlan _ _ _ _ m.2.1 (by simpa [ready] using m.1)
    rw [SituatedNextMove.extra,show s.mission.rows = [parent] by rw [same,rowList.2.1]]
    have denied : ¬askNow v s parent := fun h => h.2.2.2 stop
    simp [denied,show parent.hole.id = "initial" from rfl,clear]
  have same : t.mission = listedStart.mission := by rw [show t.mission = onList.mission from rfl,firstNote]
  have has : u.mission = listedStart.mission := same
  have now : w.1.mission = listedStart.mission := by rw [wr.2]; exact has
  refine ⟨ordinary _ _ same (onlyNarrow _ _ same (by simp [tr,firstNote])) (by simp [tr,firstNote])
      (by simp [tr,firstNote]) (by simp [tr,firstNote,needsWrite]) (by simp [pending,tr,firstNote]) _,?_,
    ordinary _ _ now (onlyNarrow _ _ now (by simp [wr.2,ur,tr,firstNote])) (by simp [wr.2,ur,tr,firstNote])
      (by rw [wr.1,wr.2]; simp [ur,tr,firstNote,writtenView]) (by rw [wr.1,wr.2]; simp [ur,tr,firstNote,needsWrite,writtenView])
      (by simp [pending,wr.2,ur,tr,firstNote]) _,?_⟩
  · have m := narrowMenu u view has (onlyNarrow _ _ has (by simp [ur,tr,firstNote])) (by simp [ur,tr,firstNote])
    apply WholeClick.writePlan _ _ _ _ m.2.1 _ (by simp [ur,tr,firstNote])
    simpa [ur,tr,firstNote,needsWrite] using m.1
  · exact fun h => h.2.2.2 (by rw [wr.1,wr.2]; simp [ur,tr,firstNote,writtenView,parent,LifecycleStart.row])

end NoDivision

/-- The older continuation begins at a saved refusal, separately from this run. -/
theorem onResume : WholeClick.plan endedSave afterWriting.2 [narrowPattern,splitPattern] =
    .act (.fitRow "initial") [] [] :=
  (lengthPlan _ _ _ _ _ _ _ _).trans nextQuestion

theorem nextDecision : WholeClick.decide laterInput =
    .work (run freshRaw) 1 mission input endedSave afterWriting.2
      (.act (.fitRow "initial") [] []) [narrowPattern,splitPattern] := by
  have lookup : WholeClick.lookup laterInput 1 = some mission := by
    simp [WholeClick.lookup,continues,disposed]
    rfl
  have resume : resumeOn input true (laterInput.saved "a") (some conditions) = endedSave := by
    rw [show laterInput.saved "a" = some endedSave by simp [laterInput,savedFirst]]
    rw [resumeOn,if_neg (by simp [skimOnly,endedSave,appendPassive,proposedTrail])]
    have rows : endedSave.mission.rows = [parent] := by
      rw [endedSave,appendPassive,afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,
        wrotePart.2,negative,firstNote]
      exact rowList.2.1
    exact refreshSame _ _ (by rw [rows]; simp [parent,LifecycleStart.row])
  unfold WholeClick.decide
  dsimp only
  simp only [continues,pickedFirst,lookup]
  rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
  rw [if_neg (show ¬ ((laterInput.text mission.id).source ≠ input.text.source ∨
    (laterInput.text mission.id).contentHash ≠ input.text.source.sha256) by
      simp [laterInput,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
  change (if (WholeClick.clearChances (resumeOn input true (laterInput.saved "a") (some conditions))).mission.entry.id ≠ "a" then _
    else DecisionOn.work (run freshRaw) 1 mission input (WholeClick.clearChances (resumeOn input true (laterInput.saved "a") (some conditions)))
      afterWriting.2 (plan (WholeClick.clearChances (resumeOn input true (laterInput.saved "a") (some conditions))) afterWriting.2
        [narrowPattern,splitPattern]) _) = _
  rw [resume,WholeClick.clearChancesClean _ (by simp [endedCurrent]),if_neg (not_not.mpr (show endedSave.mission.entry.id = "a" by rw [endedSave,appendPassive,afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]; rfl)),onResume]
  rfl

def follow := drive reply 4 endedSave afterWriting.2 [narrowPattern,splitPattern]

theorem nextClick : WholeClick.click laterInput reply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {follow with listIssue := some .alreadySaved} := by
  rw [WholeClick.click,nextDecision]
  simp only [complete,startIssue,show mission.id = "a" from rfl,show laterInput.saved "a" = some endedSave by simp [laterInput,savedFirst]]
  rw [show laterInput.conditions "a" = some conditions from rfl]
  dsimp only
  rw [if_pos (show begun (some endedSave) = true by simp [begun,skimOnly,endedSave,appendPassive,proposedTrail])]
  rfl

/-- The fitter could supply a full fit at the second question. The first
click spends its other three moves on the division, writing and drafting. -/
def fullNext : ReplyOn Bool := fun s c a =>
  if a = .fitRow "initial" ∧ s.trail.length ≠ 1 then .fit [(splitPattern,"Both facts",.fits)]
  else reply s c a

theorem delayedFit :
    WholeClick.click startInput fullNext = WholeClick.click startInput reply ∧
    store' startInput fullNext = laterInput.saved ∧
    WholeClick.click laterInput fullNext =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [] [])
        {drive fullNext 4 endedSave afterWriting.2 [narrowPattern,splitPattern] with listIssue := some .alreadySaved} ∧
    fullNext endedSave afterWriting.2 (.fitRow "initial") = .fit [(splitPattern,"Both facts",.fits)] := by
  have same : drive fullNext 4 listedStart view [] = firstTrace := by
    have v : reply afterWriting.1 afterWriting.2 ask = .proposals [proposed] := by
      simp [reply,ask,wrotePart.2,negative,firstNote]
    simp only [firstTrace,driveStepDefault,driveZero,performed,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
      show fullNext listedStart view (.fitRow "initial") = fit from rfl,
      show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
      show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
      show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,show plan onList view [narrowPattern] = _ from reasoned 0 _,
      show reply onList view ask = findNone by simp [reply,ask,firstNote],
      show fullNext onList view ask = findNone by simp [fullNext,reply,ask,firstNote],
      show (step onList view ask findNone [some ask,some (.fitRow "initial")]).after = askedOnce from rfl,
      show (SituatedMove.step view onList ask findNone).2 = view from rfl,
      show extend [narrowPattern] onList view ask findNone = [narrowPattern] from rfl,
      writing,show reply askedOnce view (.writePattern "initial") = .supply [.newPattern newDraft] by simp [reply,negative,firstNote],
      show fullNext askedOnce view (.writePattern "initial") = .supply [.newPattern newDraft] by simp [fullNext,reply,negative,firstNote],
      show (step askedOnce view (.writePattern "initial") (.supply [.newPattern newDraft])).after = afterWriting.1 from rfl,
      show (SituatedMove.step view askedOnce (.writePattern "initial") (.supply [.newPattern newDraft])).2 = afterWriting.2 from rfl,
      writerSupply,afterWrite,v,
      show fullNext afterWriting.1 afterWriting.2 ask = .proposals [proposed] by simpa [fullNext,ask] using v]
  have eq : WholeClick.click startInput fullNext = WholeClick.click startInput reply := by
    rw [WholeClick.click,starts,firstClick]
    change ClickRecordOn.work _ _ _ {drive fullNext 4 listedStart view [] with listIssue := none} = _
    rw [same]
    rfl
  refine ⟨eq,by rw [store',eq]; rfl,?_,by simp [fullNext,endedSave,appendPassive,proposedTrail]⟩
  rw [WholeClick.click,nextDecision]
  simp only [complete,startIssue,show mission.id = "a" from rfl,show laterInput.saved "a" = some endedSave by simp [laterInput,savedFirst]]
  rw [show laterInput.conditions "a" = some conditions from rfl]
  dsimp only
  rw [if_pos (show begun (some endedSave) = true by simp [begun,skimOnly,endedSave,appendPassive,proposedTrail])]
  rfl

/-- The extra fit request is real. Its answer leaves a full typing
available alongside the draft. No typing answer is needed to show that. -/
theorem fullAtSecond :
    let t := apply afterWriting.2 endedSave (.fitRow "initial")
      (fullNext endedSave afterWriting.2 (.fitRow "initial"))
    Action.typeHole "initial" (key splitPattern) ∈ actions afterWriting.2 t := by
  dsimp only
  let t := apply afterWriting.2 endedSave (.fitRow "initial")
    (fullNext endedSave afterWriting.2 (.fitRow "initial"))
  have same : t.mission = listedStart.mission := by
    unfold t
    rw [delayedFit.2.2.2]
    change afterDrafting.mission = _
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
  have listed : listedPattern afterWriting.2 "initial" splitPattern := by
    rw [wrotePart.1]
    exact ⟨rfl,rfl,List.mem_cons_self⟩
  have saved : t.trail = endedSave.trail ++ [.fitted (note splitPattern "Both facts") .fits (some ∅)] := by
    have named : askable afterWriting.2 endedSave "initial" splitPattern := by
      refine ⟨listed,?_⟩
      simp [wrotePart.1,writtenView,endedSave,appendPassive,proposedTrail,
        answered,refused,key,splitPattern,LifecycleSplit.Example.pattern,view,oneView,parent,LifecycleStart.row,
        narrowPattern,patternOn,note,citation,endMark]
    have good : (note splitPattern "Both facts").independent ∧
        mayJudge afterWriting.2 endedSave splitPattern.patternHash splitPattern.judge := by
      simp [note,citation,splitPattern,LifecycleSplit.Example.pattern,wrotePart.1,writtenView,
        endedSave,appendPassive,proposedTrail,endMark,listedWriter,writtenBy,view,oneView,samples,keys,patternOn,splitDraft,Draft.listing,q,key]
    unfold t
    rw [delayedFit.2.2.2]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,
      acceptedFit _ _ _ _ _ named good]
    rw [show missing endedSave "initial" splitPattern = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
  have named : heldFit afterWriting.2 t "initial" splitPattern "Both facts" := by
    refine ⟨listed,
      ⟨splitPattern.judge,.fits,some ∅,by simp [saved],⟨rfl,rfl⟩,?_⟩,?_⟩
    · simp [saved,wrotePart.1,writtenView,endedSave,appendPassive,proposedTrail,endMark,listedWriter,view,oneView,samples,keys,patternOn,splitDraft,Draft.listing,q,key,
        writtenBy,note,citation,splitPattern,LifecycleSplit.Example.pattern]
    · simp [saved,endedSave,appendPassive,proposedTrail,endMark,refused,note,citation,
        splitPattern,LifecycleSplit.Example.pattern]
  have ok : LifecycleFirstFit.EligibleIndex afterWriting.2.text t.mission (judgments t.trail)
      (LifecycleClick.single splitPattern) (only splitPattern) parent := by
    rw [same,saved,wrotePart.1]
    simp only [endedSave,appendPassive,proposedTrail]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,?_,rfl,?_,?_⟩,
      e.work,?_,e.fresh,?_⟩
    · refine ⟨rfl,rfl,?_,by decide,by decide,by decide⟩
      intro _ _
      simp [LifecycleClick.single,only,splitPattern,LifecycleSplit.Example.pattern]; decide
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · exact ⟨⟨true,by simp [LifecycleClick.single,only,splitPattern,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        splitPattern,LifecycleSplit.Example.pattern]
    · intro u hu _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hu))).elim
  have full : missing t "initial" splitPattern = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  have openRow : ¬settled t parent := by
    simp [settled,same,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleStart.row,LifecycleStart.start,Finset.subset_iff,parent]
  have unique : (t.mission.rows.map (·.hole.id)).Nodup := by rw [same,rowList.2.1]; simp
  exact ((offers _ _ _ (ok.work "") openRow unique).1 _).mpr
    ((offersTyping _ _ _ _ _).mp (restoredTyping _ named ok full)).2

namespace Continue

def v := afterWriting.2
def ps := [narrowPattern,splitPattern]
def requested := apply v endedSave (.fitRow "initial") findNone
def declineWrite : VerdictOn Bool := .noAnswer "writer" "no other pattern"
def shut := apply v requested (.writePattern "initial") declineWrite

theorem same : shut.mission = listedStart.mission ∧ requested.mission = listedStart.mission := by
  have eq : afterDrafting.mission = listedStart.mission := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
  exact ⟨eq,eq⟩

theorem trails : requested.trail = afterDrafting.trail ++
    [endMark,.noneFits "initial" view.textHash "author" "no fit"] ∧ shut.trail = requested.trail ++
    [.noAnswer .write "initial" view.textHash "writer" "no other pattern"] := by
  simp [requested,shut,apply,findNone,declineWrite,v,wrotePart.1,writtenView,endedSave,appendPassive]

theorem ordinaryWrite : WholeClick.plan requested v ps = .act (.writePattern "initial") [] [] := by
  have m := narrowMenu _ v same.2 (onlyNarrow _ _ same.2 (by simp [trails.1,proposedTrail,endMark]))
    (by simp [trails.1,proposedTrail,endMark])
  apply WholeClick.writePlan _ _ _ _ m.2.1 _ (by simp [trails.1,proposedTrail,endMark])
  simpa [trails.1,proposedTrail,endMark,v,wrotePart.1,writtenView,needsWrite] using m.1

theorem available : canAsk v shut parent := by
  have old := asksAgain.1
  rw [wrotePart.2,negative,firstNote] at old
  have copy : shut = {afterWriting.1 with trail := shut.trail} := by
    rw [shut,requested,endedSave,appendPassive,afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩]
    simp [apply,findNone,declineWrite,show v.textHash = view.textHash by rw [v,wrotePart.1]; rfl]
  rw [copy,trails.2,trails.1,proposedTrail,wrotePart.2,negative,firstNote]
  simp [canAsk,listedAsk,workerReady,canFill,parent,LifecycleStart.row,parentStatement,narrow,
    inHandParts,fitsInHand,refused,judgments,writtenBy,mayJudge,endMark,v,singleMiss] at old ⊢
  exact old

theorem ready : pending v shut "initial" = [proposed] ∧ SituatedSplitRow.readyEntry shut (.inr proposed) := by
  have m := (readyBatch.2.2.2.2 proposed (by simp)).2.2.2.2.2.shares
  have ok : sharesMatch shut proposed := by
    simpa [sharesMatch,prior,same.1,wrotePart.2,negative,firstNote] using m
  refine ⟨?_,ok⟩
  have nothing : shut.splits = [] := by
    rw [shut,requested,endedSave,appendPassive,afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,
      wrotePart.2,negative,firstNote]
    simp [apply,declineWrite,findNone,show v.textHash = view.textHash by rw [v,wrotePart.1]; rfl,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  simp [pending,v,wrotePart.1,writtenView,trails.2,trails.1,proposedTrail,endMark,reviewedName,nothing,ok]
  simp [used,mentioned,Ledger.splits,nothing,same.1,rowList.2.1,parent,LifecycleStart.row,
    proposed,offeredDraft,a,b,trails.2,trails.1,proposedTrail,endMark,note,narrowPattern,patternOn,citation]
  have valid := (readyBatch.2.2.2.2 proposed (by simp)).2.2.2.2.2
  simpa [availableParent,parentOn,parentStatement,same.1,trails.2,trails.1,proposedTrail,
    wrotePart.2,negative,firstNote,namesPresent,proposed,offeredDraft,parent,LifecycleStart.row] using valid.available

theorem reviewNext : WholeClick.plan shut v ps = .act review [] [] := by
  have rows : shut.mission.rows = [parent] := by rw [same.1,rowList.2.1]
  have no := onlyNarrow _ v same.1 (by simp [trails.2,trails.1,proposedTrail,endMark])
  have work := (available.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row]))
  have menu : actions v shut = {.stop} := by
    rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg work.1.2.2.2.1,
      offer,(typingKeysEmpty _ _ _).mpr no,if_neg no]
    simp [trails.2,trails.1,proposedTrail,endMark,canFill,parent,LifecycleStart.row,v,wrotePart.1,writtenView,LifecycleHoleWork.CanWork,Available,conditions]
  have extra : SituatedNextMove.extra v shut = [Sum.inr proposed] := by
    rw [SituatedNextMove.extra,rows]
    have p : pending v shut parent.hole.id = [proposed] := ready.1
    have deny : ¬askNow v shut parent := by simp [askNow,p]
    have ok : canAsk v shut parent ∧ needsWrite parent.hole.id v.textHash shut.trail.reverse = false :=
      ⟨available,by simp [trails.2,trails.1,proposedTrail,endMark,needsWrite,parent,LifecycleStart.row,v,wrotePart.1,writtenView]⟩
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg deny,if_pos ok,p]
    rfl
  apply onlySplit _ _ _ (.inr proposed) _ _ _ extra _ ready.2
  · have e : SituatedMove.names v shut = [] := by
      cases h : SituatedMove.names v shut with
      | nil => rfl
      | cons k ks =>
        have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at mem
    rw [SituatedMove.catalogue,e]; rfl
  · rw [delivered,rows]; simp [work.1.2.2.2.1,show parent.scope = .inScope from rfl]
  · ext i; simp [SituatedHandOver.offered,menu]
  · ext i; simp [SituatedFitRow.offered,menu]

def installedNew := apply v shut review (.review proofReply)
def firstA := apply v installedNew tryA (LifecycleSplit.Example.pass a)
def lastB := apply v firstA tryB (LifecycleSplit.Example.pass b)

theorem noRecord : shut.splits = [] := by
  rw [shut,requested,endedSave,appendPassive,afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,
    wrotePart.2,negative,firstNote]
  simp [apply,declineWrite,findNone,show v.textHash = view.textHash by rw [v,wrotePart.1]; rfl,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]

theorem reviewOK : accepts ⟨shut⟩ proofReply := by
  have valid := (readyBatch.2.2.2.2 proposed (by simp)).2.2.2.2.2
  refine ⟨?_,?_,?_⟩
  · refine {valid with available := ?_, parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_}
    · simpa [availableParent,parentOn,parentStatement,same.1,trails.2,trails.1,proposedTrail,
        wrotePart.2,negative,firstNote,namesPresent,proofReply,answer,proposed] using valid.available
    · simp [proofReply,answer,offeredDraft,a,b,used,noRecord,mentioned,Ledger.splits,trails.2,trails.1,
        proposedTrail,same.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
        LifecycleStart.start,note,citation,parent,LifecycleStart.row,narrowPattern,patternOn,endMark,fromList]
      norm_num; decide
    · intro v hv; cases v <;> simp [proofReply,answer,a,b]
    · simpa [Fitted,splitFit,citedAt,sourceText,proofReply,answer,proposed,offeredDraft,a,b,
        wrotePart.2,negative,firstNote,trails.2,trails.1,proposedTrail,same.1,endMark] using valid.fitted
    · simp [proofReply,answer,a,b,BuiltOK]
    · simp [proofReply,answer,a,b]
    · apply noSpare
      · simp [reservedNames,noRecord]
      · simp [rowFacts,same.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
          proofReply,answer,a,b,LifecycleStart.start,LifecycleStart.row]
  · simp [approved,LifecycleSplit.Example.reviewed,patternName,LifecycleSplit.Example.pattern,LifecycleFirstFit.proposal,
      proofReply,answer,offeredDraft,LifecycleSplit.Example.Refusal.proposal,LifecycleSplit.Example.plan,
      LifecycleSplit.Example.whole,LifecycleStart.row,LifecycleStart.Example.single,a,b,LifecycleSplit.Example.ballot,
      reading,voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,fromList,parent,
      splitPattern,input]
  · exact validAnswer.2.2

theorem installedHere : installedNew = (split ⟨shut⟩ proofReply).saved := by
  have listed : listedSplit v proofReply := (readyBatch.2.2.2.2 proposed (by simp)).2.2.2.2.1
  have eq : proofReply.draft = proposed := rfl
  simp [installedNew,review,apply,reviewReply,ready.1,proposed,show ∃ r, r.hole.id = "initial" ∧ canAsk v shut r from
    ⟨parent,rfl,available⟩,eq,listed,reviewOK]

theorem entriesNow : installedNew.splits = [⟨{shut with current := none},proofReply,true,[partA.posterior,partB.posterior],false⟩] := by
  rw [installedHere,split,if_pos reviewOK,restoreSplits,
    show (Ledger.mk shut).splits = [] from noRecord,decide_eq_true reviewOK]
  rfl

theorem readyParts : installedNew.mission.rows = [child proofReply partA,child proofReply partB] ∧
    installedNew.mission.wantOf "A" = {true} ∧ installedNew.mission.wantOf "B" = {false} ∧ installedNew.mission.stated.holds = ∅ := by
  have original : shut.mission.rows = [parent] := by rw [same.1,rowList.2.1]
  have openParts : ¬ LifecycleSplit.complete (install shut proofReply) proofReply := by
    intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h partA (by simp [proofReply,answer,partA])
    simp [install,replace,original,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row] at hr
    rcases hr with rfl|rfl
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,install,replace,proofReply,answer,offeredDraft,fromList,
        parent,LifecycleStart.row,goals,child,a,b,same.1,listedStart,resumeOn,conditions,
        JudgedList.issue,JudgedList.goals,LifecycleStart.start] at ready
    · contradiction
  rw [installedHere,splitOpen _ _ reviewOK openParts (by simp [Ledger.splits,noRecord])]
  simp [install,replace,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,goals,a,b,
    same.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
    partA,partB]

@[local simp] private theorem installedCurrent : installedNew.current = none := by
  rw [installedHere,splitReadout,shut,WholeClick.applyCurrent,requested,WholeClick.applyCurrent]
  change afterDrafting.current = none
  rw [afterDrafting,WholeClick.applyCurrent]
  change (apply view askedOnce (.writePattern "initial") (.supply [.newPattern newDraft])).current = none
  rw [WholeClick.applyCurrent,askedOnce,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
  simp only [listedStart,resumeOn]
  split <;> rfl

@[local simp] theorem firstACurrent : firstA.current = none := by
  rw [firstA,WholeClick.applyCurrent,installedCurrent]

theorem writtenA : firstA = restoreCompleted (writeFill installedNew passedA
    (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
      (27/28) (243/244) [])) := by
  have trail : installedNew.trail = shut.trail := by
    rw [installedHere,split,if_pos reviewOK,restoreTrail]; rfl
  simp [trail,trails.2,trails.1,proposedTrail,endMark,firstA,tryA,apply,prior,writeFill,LifecycleSplit.Example.pass,readyParts.1,entriesNow,
    child,partA,partB,a,b,passedA,LifecycleHoleContext.fill,canFill,Available,proofReply,answer,offeredDraft,
    fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,
    reading,update,provisional,LifecycleTurn.Examples.instrument,repeatedRevision]
  norm_num

theorem firstFill : firstA.mission.rows = [passedA,child proofReply partB] ∧
    firstA.mission.wantOf = installedNew.mission.wantOf ∧ firstA.mission.stated.holds = ∅ ∧
    firstA.splits = installedNew.splits := by
  refine ⟨?_,?_,?_,applySplits _ _ tryA _ (by simp [reviewMove,tryA,LifecycleSplit.Example.pass])⟩
  · rw [writtenA]
    have openPart : ¬ LifecycleSplit.complete (writeFill installedNew passedA
        (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
          (27/28) (243/244) [])) proofReply := by
      intro h
      obtain ⟨r,hr,id,_,ok⟩ := h partB (by simp [proofReply,answer,partB])
      simp [writeFill,readyParts.1,child,partA,partB,a,b,passedA,LifecycleHoleContext.fill] at hr
      rcases hr with rfl|rfl
      · contradiction
      · simp [settled,writeFill,readyParts.1,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2,child,
          partA,partB,a,b,passedA,LifecycleHoleContext.fill,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff] at ok
    unfold restoreCompleted
    rw [show (writeFill installedNew passedA
      (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) [])).splits = _ from entriesNow]
    simp only [List.foldr_cons,List.foldr_nil,restoreRows,if_neg (not_and_of_not_left _ openPart)]
    unfold writeFill
    simp [readyParts.1,child,partA,partB,a,b,passedA,LifecycleHoleContext.fill]
  · rw [writtenA,restoreGoals]
    rfl
  · rw [writtenA]
    have keep (s : SavedOn Bool) : (restoreCompleted s).mission.stated = s.mission.stated := by
      unfold restoreCompleted
      induction s.splits with
      | nil => rfl
      | cons e l ih =>
        rw [List.foldr_cons]
        split
        · unfold restoreRows; split <;> exact ih
        · exact ih
    rw [keep]
    exact readyParts.2.2.2

theorem choices :
    WholeClick.plan installedNew v ps = .act tryA [] [] ∧
    WholeClick.plan firstA v ps = .act tryB [] [] := by
  have one : actions v installedNew = {tryA,tryB,.stop} := by
    simp [actions,LifecycleClick.menu,readyParts.1,child,partA,partB,a,b,settled,canFill,Available,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2,LifecycleHoleWork.CanWork,tryA,tryB]
    ext x; simp; tauto
  have two : actions v firstA = {tryB,.stop} := by
    simp [actions,LifecycleClick.menu,firstFill.1,child,partA,partB,a,b,settled,canFill,Available,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,passedA,
      LifecycleHoleContext.fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,
      firstFill.2.2.1,LifecycleHoleWork.CanWork,tryB]
    exact Finset.pair_comm _ _
  have x : prior installedNew tryA = 27/28 := by
    norm_num [prior,readyParts.1,tryA,child,partA,a,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have y : prior installedNew tryB = 18/19 := by
    norm_num [prior,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,List.find?_cons,readyParts.1,tryB,child,partA,partB,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have z : prior firstA tryB = 18/19 := by
    norm_num [prior,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,List.find?_cons,firstFill.1,tryB,child,passedA,LifecycleHoleContext.fill,partA,partB,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have savedTrail : installedNew.trail = shut.trail := by
    rw [installedHere,split,if_pos reviewOK,restoreTrail]; rfl
  have last : firstA.trail = shut.trail ++
      [.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) []] := by
    rw [writtenA,restoreTrail]; simp [writeFill,savedTrail]
  have noReport (r : Row) (_hr : r ∈ installedNew.mission.rows) : ¬ reported v installedNew r := by
    rintro (⟨_,_,_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,_,h,_⟩)
    all_goals
      have entry := fromTrail _ _ _ h
      simp [savedTrail,trails.2,trails.1,proposedTrail,endMark] at entry
  have noReportAfter (r : Row) (_hr : r ∈ firstA.mission.rows) : ¬ reported v firstA r := by
    rintro (⟨_,_,_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,_,h,_⟩)
    all_goals
      have entry := fromTrail _ _ _ h
      simp [last,trails.2,trails.1,proposedTrail,endMark] at entry
  have base : installedNew.current = none := by
    rw [installedNew,applyCurrent,shut,applyCurrent,requested,applyCurrent]
    change afterDrafting.current = none
    rw [afterDrafting,applyCurrent]
    change askedOnce.current = none
    rw [askedOnce,applyCurrent,onList,applyCurrent]
    rfl
  constructor
  · refine noEntries _ _ _ ?_ ?_ (by
      intro r hr
      refine SituatedNextMove.oneFactNoSplit _ _ _ ?_ (noReport r hr) ?_
      swap
      · rw [readyParts.1] at hr; simp at hr; rcases hr with rfl|rfl <;> left <;> simp [child,partA,partB,a,b]
      rw [readyParts.1] at hr
      simp at hr
      rcases hr with rfl|rfl
      · rw [show (child proofReply partA).hole.id = "A" by rfl,readyParts.2.1]; simp
      · rw [show (child proofReply partB).hole.id = "B" by rfl,readyParts.2.2.1]; simp) tryA (by simp [one]) ⟨_,rfl⟩ base ?_
    · simp [delivered,readyParts.1,child,partA,partB,a,b,settled,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2]
    · intro k h; simp [one] at h; rcases h with rfl|rfl|rfl <;> simp [tryA,tryB]
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,x]
      simp [one] at h
      rcases h with h|rfl|rfl
      · exact (ne h).elim
      · rw [y]
        exact attemptOrder
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 27/28) winsHalf
  · refine noEntries _ _ _ ?_ ?_ (by
      intro r hr
      refine SituatedNextMove.oneFactNoSplit _ _ _ ?_ (noReportAfter r hr) ?_
      swap
      · rw [firstFill.1] at hr; simp at hr; rcases hr with rfl|rfl <;> left <;> simp [passedA,child,partA,partB,a,b,LifecycleHoleContext.fill]
      rw [firstFill.1] at hr
      simp at hr
      rcases hr with rfl|rfl
      · rw [firstFill.2.1,show passedA.hole.id = "A" by rfl,readyParts.2.1]; simp
      · rw [firstFill.2.1,show (child proofReply partB).hole.id = "B" by rfl,readyParts.2.2.1]; simp) tryB (by simp [two]) ⟨_,rfl⟩ (by rw [firstA,applyCurrent]; exact base) ?_
    · simp [delivered,firstFill.1,child,partA,partB,a,b,settled,passedA,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleHoleContext.fill,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,firstFill.2.2.1]
    · intro k h; simp [two] at h; rcases h with rfl|rfl <;> simp [tryB]
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,z]
      simp [two] at h
      rcases h with h|rfl
      · exact (ne h).elim
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 18/19) winsHalf


theorem finalTrail : firstA.trail = shut.trail ++
    [.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
      (27/28) (243/244) []] := by
  rw [writtenA,restoreTrail]
  unfold writeFill
  dsimp only
  rw [show installedNew.trail = shut.trail by rw [installedHere,split,if_pos reviewOK,restoreTrail];rfl]

theorem lastFill : delivered lastB = true ∧
    (lastB.mission.rows.map (·.hole.id)) = ["initial","A","B"] ∧
    finish lastB = Finset.univ := by
  simp [finalTrail,trails.2,trails.1,proposedTrail,endMark,lastB,tryB,apply,writeFill,LifecycleSplit.Example.pass,firstFill.1,firstFill.2.1,firstFill.2.2.1,
    firstFill.2.2.2,entriesNow,readyParts.2.1,readyParts.2.2.1,child,partA,partB,a,b,passedA,
    LifecycleHoleContext.fill,canFill,Available,restoreCompleted,restoreRows,LifecycleSplit.complete,
    settled,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
    Part.posterior,reading,update,provisional,LifecycleTurn.Examples.instrument,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,
    repeatedRevision,delivered,finish,absent,parentNow,joined,belief,LifecycleHoleContext.contextOf]

theorem secondFour : follow.moves.map MoveOn.action =
    [.fitRow "initial",.writePattern "initial",review,tryA] ∧ follow.last = firstA ∧
    follow.ending = .lengthReached 4 ∧ follow.moves.any MoveOn.typed = true ∧
    follow.moves.any MoveOn.heldResult = true := by
  have openRow : delivered firstA = false := by
    simp [delivered,firstFill.1,child,partA,partB,a,b,settled,passedA,proofReply,answer,offeredDraft,
      fromList,parent,LifecycleStart.row,LifecycleHoleContext.fill,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,firstFill.2.2.1]
  have no : reply requested v (.writePattern "initial") = declineWrite := by
    simp [reply,declineWrite,trails.1,proposedTrail]
  change (drive reply 4 endedSave v ps).moves.map MoveOn.action = _ ∧ (drive reply 4 endedSave v ps).last = _ ∧ (drive reply 4 endedSave v ps).ending = _ ∧ (drive reply 4 endedSave v ps).moves.any MoveOn.typed = _ ∧ (drive reply 4 endedSave v ps).moves.any MoveOn.heldResult = _
  simp only [driveStepDefault,driveZero,performed,show plan endedSave v ps = _ from onResume,show reply endedSave v (.fitRow "initial") = findNone by
      simp [reply,endedSave,appendPassive,proposedTrail],
    show (step endedSave v (.fitRow "initial") findNone).after = requested from rfl,
    show (SituatedMove.step v endedSave (.fitRow "initial") findNone).2 = v from rfl,
    show extend ps endedSave v (.fitRow "initial") findNone = ps from rfl,ordinaryWrite,no,
    show (step requested v (.writePattern "initial") declineWrite).after = shut from rfl,
    show (SituatedMove.step v requested (.writePattern "initial") declineWrite).2 = v from rfl,
    show extend ps requested v (.writePattern "initial") declineWrite = ps from rfl,reviewNext,
    show reply shut v review = .review proofReply from rfl,
    show (step shut v review (.review proofReply)).after = installedNew from rfl,
    show (SituatedMove.step v shut review (.review proofReply)).2 = v from rfl,
    show extend ps shut v review (.review proofReply) = ps from rfl,
    choices.1,show reply installedNew v tryA = LifecycleSplit.Example.pass a from rfl,
    show (step installedNew v tryA (LifecycleSplit.Example.pass a)).after = firstA from rfl,
    show (SituatedMove.step v installedNew tryA (LifecycleSplit.Example.pass a)).2 = v from rfl,
    show extend ps installedNew v tryA (LifecycleSplit.Example.pass a) = ps from rfl,
    openRow,Bool.false_eq_true,if_false,Ending.advance]
  have typed : (step shut v review (.review proofReply)).typed = true := by
    change (shut.splits.length < installedNew.splits.length && installedNew.splits.getLast?.any (·.accepted)) = true
    rw [entriesNow,noRecord]; rfl
  have filled : (step installedNew v tryA (LifecycleSplit.Example.pass a)).heldResult = true := by
    simp only [MoveOn.heldResult,show (step installedNew v tryA (LifecycleSplit.Example.pass a)).after = firstA from rfl]
    rw [writtenA]
    have same : (restoreCompleted (writeFill installedNew passedA
      (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) []))).trail =
        (writeFill installedNew passedA (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
          (27/28) (243/244) [])).trail := restoreTrail _
    rw [same]
    simp [writeFill,tryA,step]
  simp only [List.any_cons,typed,filled]
  repeat' constructor

def thirdInput : ClickInputOn Bool := {laterInput with saved := store' laterInput reply}

private theorem followSavedCurrent : follow.saved.current = none := by
  rw [TraceOn.saved,secondFour.2.2.1]
  exact SelectionFeasibility.Clicks.WithoutResult.currentDrive _ _ _ _ _ endedCurrent

theorem savedSecond : thirdInput.saved = Function.update startInput.saved "a" (some follow.saved) := by
  have four : follow.moves.length = 4 := by simpa using congrArg List.length secondFour.1
  unfold thirdInput
  dsimp only
  rw [store',nextClick]
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have eq : ({follow with listIssue := some .alreadySaved} : TraceOn Bool).saved = follow.saved := by
    rw [TraceOn.saved,TraceOn.saved,secondFour.2.2.1]
    rfl
  have m : ({follow with listIssue := some .alreadySaved} : TraceOn Bool).ending = .lengthReached 4 :=
    secondFour.2.2.1
  change (match ({follow with listIssue := some .alreadySaved} : TraceOn Bool).ending with
    | .returned _ | .reviewerInstructions _ | .lengthReached _ => Function.update (saveMoves laterInput.saved "a" follow.moves) "a"
      (some (persisted ({follow with listIssue := some .alreadySaved} : TraceOn Bool).saved))
    | _ => _) = _
  rw [m,eq]
  dsimp only
  funext i
  by_cases h : i = "a"
  · subst i
    simp [persistedEq follow.saved followSavedCurrent]
  · rw [Function.update_of_ne h,Function.update_of_ne h,untouched _ _ _ h]
    simp [laterInput,savedFirst,h]


theorem afterPass : SelectionFeasibility.chance (SelectionFeasibility.read follow.saved) = 18/19 := by
  rw [SelectionFeasibility.read,WholeClick.lengthReads _ _ secondFour.2.2.1,secondFour.2.1,
    secondFour.2.2.2.1,secondFour.2.2.2.2,finalTrail,trails.2,trails.1,proposedTrail]
  simp only [Bool.true_or,if_true,List.append_nil,SelectionFeasibility.readings,finalTrail,trails.2,trails.1,proposedTrail]
  change SelectionFeasibility.chance (SelectionFeasibility.belief [.passingWitness]) = 18/19
  simp (disch := decide) [SelectionFeasibility.chance,SelectionFeasibility.belief,DarkTower.AIF.SlowUpdate.update,
    DarkTower.AIF.SlowUpdate.post,DarkTower.AIF.SlowUpdate.evid,SelectionFeasibility.prior,SelectionFeasibility.states,
    Finset.sum_insert,DarkTower.AIF.SlowUpdate.lik,SelectionFeasibility.channel,CascadeEFE.finiteKernel,
    SelectionFeasibility.likelihood,LifecycleTurn.instrumentLikelihood,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument]
  norm_num

def thirdChance (id : String) := if id = "a" then SelectionFeasibility.fromSave (some follow.saved)
  else SelectionFeasibility.fromSave (V := Bool) none
theorem thirdFeed : thirdInput.fed = {freshRaw with feasible := thirdChance} := by
  have openRow : delivered follow.saved = false := by
    rw [TraceOn.saved,secondFour.2.2.1]
    exact (WholeClick.bounded reply 4 endedSave afterWriting.2 [narrowPattern,splitPattern]).2.2.2.mp secondFour.2.2.1 |>.1
  have no : WholeClickDelivered.pending follow.saved = false := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1]
    simp only [appendPassive,finalTrail,trails.2,trails.1,proposedTrail]
    simp [WholeClickDelivered.pending,judgments,endMark,TraceOn.lengthEntry]
  unfold ClickInputOn.fed WholeClickDelivered.feedOn
  rw [savedSecond]
  · simp [thirdInput,laterInput,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
    apply And.intro
    · funext i
      by_cases h : i = "a"
      · subst i; simp [no]
      · simp [h]
    · funext i
      by_cases h : i = "a" <;> simp [h,thirdChance]

open SelectionSurvivors SelectionGOverCascades
theorem pickedThird : selected (run thirdInput.fed) = some 1 := by
  rw [thirdFeed]
  have pass := SelectionFeasibility.Clicks.OpenRow.passScore
  refine (pickedWith _ _ ?_).trans (if_pos pass.2)
  intro j
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  let m := WholeClick.Example.m
  let a := WholeClick.Example.account
  let u := SelectionRunRecord.menu {WholeClick.Example.raw with feasible := thirdChance} a
  have h := List.mem_map_of_mem (f := fun z : Fin (SelectionRunRecord.cs a).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs m) j)
  rw [WholeClick.Example.pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq a WholeClick.Example.shape) ((pairs m).get j).1
  dsimp only
  rw [show u.policies ((pairs u).get j).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get j).2 = 1 from (Prod.mk.inj h).2]
  have prob : (thirdChance "a").val = 18/19 := afterPass
  change SelectionFeasibility.score SelectionFeasibility.preference (thirdChance "a").val
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) .focused true 1 = _
  rw [SelectionMissionReading.priorQ,prob]
  exact pass.1

theorem thirdDecision : WholeClick.decide thirdInput =
    .work (run thirdInput.fed) 1 mission input follow.saved v (.act tryB [] []) ps := by
  have lookup : WholeClick.lookup thirdInput 1 = some mission := by
    simp only [WholeClick.lookup,thirdFeed]
    rw [show dispose {freshRaw with feasible := thirdChance} = .ok account from disposed]
    rfl
  have resume : resumeOn input true (thirdInput.saved "a") (some conditions) = follow.saved := by
    rw [show thirdInput.saved "a" = some follow.saved by rw [savedSecond]; simp]
    have done : skimOnly follow.saved = false := by
      unfold skimOnly
      rw [TraceOn.saved,secondFour.2.2.1]
      simp only [secondFour.2.1,appendPassive,writtenA,restoreTrail]
      simp [writeFill]
      intro h
      have work := preamblePassive _ _ h _ (List.mem_append_right installedNew.trail List.mem_cons_self)
      simp [Passive] at work
    rw [resumeOn,if_neg (by simp [done])]
    have rows : follow.saved.mission.rows = [passedA,child proofReply partB] := by
      rw [TraceOn.saved,secondFour.2.2.1]
      simp only [secondFour.2.1]; exact firstFill.1
    exact refreshSame _ _ (by rw [rows]; simp [passedA,child,partA,partB,a,b,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleHoleContext.fill])
  unfold WholeClick.decide
  dsimp only
  simp only [pickedThird,lookup]
  rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
  rw [if_neg (show ¬ ((thirdInput.text mission.id).source ≠ input.text.source ∨
    (thirdInput.text mission.id).contentHash ≠ input.text.source.sha256) by
      simp [thirdInput,laterInput,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
  change (if (WholeClick.clearChances (resumeOn input true (thirdInput.saved "a") (some conditions))).mission.entry.id ≠ "a" then _
    else DecisionOn.work (run thirdInput.fed) 1 mission input (WholeClick.clearChances (resumeOn input true (thirdInput.saved "a") (some conditions)))
      v (plan (WholeClick.clearChances (resumeOn input true (thirdInput.saved "a") (some conditions))) v ps) _) = _
  have final : plan follow.saved v ps = .act tryB [] [] := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,TraceOn.lengthEntry]
    exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
  rw [resume,WholeClick.clearChancesClean _ (by simp [followSavedCurrent]),if_neg (not_not.mpr (show follow.saved.mission.entry.id = "a" by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,appendPassive,writtenA]
    have entry (s : SavedOn Bool) : (restoreCompleted s).mission.entry = s.mission.entry := by
      unfold restoreCompleted
      induction s.splits with
      | nil => rfl
      | cons e l ih =>
        rw [List.foldr_cons]
        split
        · unfold restoreRows; split <;> exact ih
        · exact ih
    rw [entry]
    change installedNew.mission.entry.id = "a"
    rw [installedHere,split,if_pos reviewOK,entry]
    change shut.mission.entry.id = "a"
    rw [same.1]; rfl)),final]
  rfl

set_option maxHeartbeats 400000 in
theorem third : WholeClick.click thirdInput reply =
    .work (run thirdInput.fed) "a" (.act tryB [] [])
      {drive reply 4 follow.saved v ps with listIssue := some .alreadySaved} ∧
    (drive reply 4 follow.saved v ps).moves.map MoveOn.action = [tryB] ∧
    (drive reply 4 follow.saved v ps).ending = .delivered ∧
    (drive reply 4 follow.saved v ps).last.mission = lastB.mission := by
  have move : plan follow.saved v ps = .act tryB [] [] := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,TraceOn.lengthEntry]
    exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
  have act : (step follow.saved v tryB (LifecycleSplit.Example.pass b)).after.mission = lastB.mission := by
    change (apply v follow.saved tryB (LifecycleSplit.Example.pass b)).mission = _
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1]
    simp [finalTrail,trails.2,trails.1,proposedTrail,endMark,lastB,tryB,apply,writeFill,LifecycleSplit.Example.pass,firstFill.1,firstFill.2.1,firstFill.2.2.1,
      firstFill.2.2.2,entriesNow,readyParts.2.1,readyParts.2.2.1,child,partA,partB,a,b,passedA,
      LifecycleHoleContext.fill,canFill,Available,restoreCompleted,restoreRows,LifecycleSplit.complete,
      settled,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
      Part.posterior,reading,update,provisional,LifecycleTurn.Examples.instrument,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,appendPassive,TraceOn.lengthEntry,
      repeatedRevision,prior,absent,parentNow,joined,belief,LifecycleHoleContext.contextOf]
  have done : delivered (step follow.saved v tryB (LifecycleSplit.Example.pass b)).after = true := by
    unfold delivered settled
    rw [act]
    exact lastFill.1
  constructor
  · rw [WholeClick.click,thirdDecision]
    simp only [complete,startIssue,show mission.id = "a" from rfl,show thirdInput.saved "a" = some follow.saved by rw [savedSecond]; simp]
    rw [show thirdInput.conditions "a" = some conditions from rfl]
    dsimp only
    rw [if_pos (show begun (some follow.saved) = true by
      unfold begun skimOnly
      rw [TraceOn.saved,secondFour.2.2.1]
      simp only [secondFour.2.1,appendPassive,writtenA,restoreTrail]
      simp [writeFill]
      intro h
      have work := preamblePassive _ _ h _ (List.mem_append_right installedNew.trail List.mem_cons_self)
      simp [Passive] at work)]
    rfl
  · simp only [driveStepDefault,driveZero,performed,move,show reply follow.saved v tryB = LifecycleSplit.Example.pass b from rfl,
      show (SituatedMove.step v follow.saved tryB (LifecycleSplit.Example.pass b)).2 = v from rfl,
      show extend ps follow.saved v tryB (LifecycleSplit.Example.pass b) = ps from rfl]
    have stop (n : ℕ) (s : SavedOn Bool) (c : ViewOn Bool) (qs : Supply Bool) (d : delivered s = true) :
        (drive reply n s c qs).moves = [] ∧ (drive reply n s c qs).ending = .delivered ∧
          (drive reply n s c qs).last = s := by
      cases n
      · simp [drive,d]
      · simp [driveStepDefault,WholeClick.plan,SituatedReplan.compare,SituatedMove.decideMove,d]
    have h := stop 3 _ v ps done
    change (List.cons _ (drive reply 3 _ v ps).moves).map _ = _ ∧ (drive reply 3 _ v ps).ending.advance = _ ∧ (drive reply 3 _ v ps).last.mission = _
    rw [h.1,h.2.1,h.2.2]
    exact ⟨rfl,rfl,act⟩

end Continue

theorem twoClicks :
    firstTrace.moves.map MoveOn.action = [.fitRow "initial",ask,.writePattern "initial",ask] ∧
    firstTrace.ending = .lengthReached 4 ∧ laterInput.saved "a" = some endedSave ∧
    laterInput.fed = freshRaw ∧ typingBelief endedSave "initial" = 1/2 ∧
    nextTrace.ending = .delivered ∧ finish nextTrace.last = Finset.univ ∧
    nextTrace.last.mission.rows.map (·.hole.id) = ["initial","A","B"] := by
  refine ⟨firstFour.1,firstFour.2.2.2.2.1,?_,continues,?_,nextFour.2.2,?_,?_⟩
  · simp [laterInput,savedFirst]
  · simp [endedSave,appendPassive,proposedTrail,typingBelief,provisional,endMark]
  · rw [nextFour.2.1]; exact lastFill.2.2
  · rw [nextFour.2.1]; exact lastFill.2.1

namespace Worker
open LifecycleSplit.Example.Refusal (input conditions listedStart)
def startCase : ClickInputOn Bool := {startInput with view := fun _ => catalog}
def workerReply : ReplyOn Bool := fun _ _ move => match move with
  | .fitRow _ => fitBoth
  | .typeHole .. => typeBoth
  | .attemptFill "initial" => report
  | .askSplit _ => .proposals [draft]
  | .splitBy .. => .review divided
  | .attemptFill "A" => LifecycleSplit.Example.pass a
  | .attemptFill "B" => LifecycleSplit.Example.pass b
  | _ => .nothing

def trace := drive workerReply 4 listedStart catalog []
def savedCase := appendPassive asked (.lengthReached 4 true true [.draft "initial" catalog.textHash draft.name])
def laterCase : ClickInputOn Bool :=
  {startCase with saved := store' startCase workerReply, patterns := fun _ => [both]}

theorem firstWork : trace.moves.map MoveOn.action =
    [.fitRow "initial",.typeHole "initial" (key both),.attemptFill "initial",ask] ∧
    trace.last = asked ∧ trace.ending = .lengthReached 4 ∧ trace.saved = savedCase := by
  have openRow : delivered asked = false := by
    rw [draftSaved]
    change delivered afterReport = false
    rw [delivered,reportOpens.1]
    simp [settled,reportOpens.1,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,beforeAsk.2.1,beforeAsk.2.2.1]
  have supply : extend [] listedStart catalog (.fitRow "initial") fitBoth = [both] := by
    simp [extend,fitBoth]
  have typedOK : (step checked catalog (.typeHole "initial" (key both)) typeBoth).typed = true := by
    unfold MoveOn.typed
    rw [show (step checked catalog (.typeHole "initial" (key both)) typeBoth).after = typed from rfl,typedSaved]
    rfl
  have reportOK : (step typed catalog (.attemptFill "initial") report).heldResult = true := by
    unfold MoveOn.heldResult
    rw [show (step typed catalog (.attemptFill "initial") report).after = afterReport from rfl,beforeAsk.1]
    rfl
  simp only [trace,TraceOn.saved,driveStepDefault,driveZero,performed,firstChoice,show workerReply listedStart catalog (.fitRow "initial") = fitBoth from rfl,
    show (step listedStart catalog (.fitRow "initial") fitBoth).after = checked from rfl,
    show (SituatedMove.step catalog listedStart (.fitRow "initial") fitBoth).2 = catalog from rfl,supply,typeChoice,
    show workerReply checked catalog (.typeHole "initial" (key both)) = typeBoth from rfl,
    show (step checked catalog (.typeHole "initial" (key both)) typeBoth).after = typed from rfl,
    show (SituatedMove.step catalog checked (.typeHole "initial" (key both)) typeBoth).2 = catalog from rfl,
    show extend [both] checked catalog (.typeHole "initial" (key both)) typeBoth = [both] from rfl,tryChoice,
    show workerReply typed catalog (.attemptFill "initial") = report from rfl,
    show (step typed catalog (.attemptFill "initial") report).after = afterReport from rfl,
    show (SituatedMove.step catalog typed (.attemptFill "initial") report).2 = catalog from rfl,
    show extend [both] typed catalog (.attemptFill "initial") report = [both] from rfl,afterChoice.1,
    show workerReply afterReport catalog ask = .proposals [draft] from rfl,
    show (step afterReport catalog ask (.proposals [draft])).after = asked from rfl,
    show (SituatedMove.step catalog afterReport ask (.proposals [draft])).2 = catalog from rfl,
    openRow,Bool.false_eq_true,if_false,Ending.advance]
  have created : (step listedStart catalog (.fitRow "initial") fitBoth).created =
      [.fitted (note both "Both facts") .fits (some ∅)] := by
    change checked.trail.drop listedStart.trail.length = _
    rw [fitSaved]
    rfl
  have submitted : (step afterReport catalog ask (.proposals [draft])).created =
      [.proposals "initial" catalog.textHash [draft]] := by
    change asked.trail.drop afterReport.trail.length = _
    rw [draftSaved]
    exact List.drop_left
  have waiting : pending catalog asked "initial" = [draft] := by
    rw [draftSaved]
    exact pendingAfter batchOK
  have gone : remaining asked catalog (.fitted (note both "Both facts") .fits (some ∅)) = [] := by
    have none : Action.typeHole "initial" (key both) ∉ actions catalog asked := by
      rw [actions,LifecycleClick.menu,draftSaved,reportOpens.1]
      simp [LifecycleHoleWork.CanWork,hole,parent,LifecycleStart.row]
    rw [remaining]
    split <;> try rfl
    rw [if_neg]
    exact fun h => none h.2.2.2
  have still : remaining asked catalog (.proposals "initial" catalog.textHash [draft]) =
      [.draft "initial" catalog.textHash draft.name] := by
    simp [remaining,waiting]
  simp only [TraceOn.lengthEntry,TraceOn.left,List.any_cons,typedOK,reportOK,List.flatMap_cons,List.flatMap_nil,created,submitted,
    show (step checked catalog (.typeHole "initial" (key both)) typeBoth).created = [] from rfl,
    show (step typed catalog (.attemptFill "initial") report).created = [] from rfl,
    List.cons_append,List.nil_append,List.append_nil,gone,still]
  rw [savedCase,draftSaved,beforeAsk.1]
  exact ⟨rfl,trivial,trivial,rfl⟩

theorem startDecision :
    WholeClick.decide startCase =
      .work (run freshRaw) 1 mission input listedStart catalog (.act (.fitRow "initial") [] []) [] := by
  have fed : startCase.fed = freshRaw := rfl
  have lookup : WholeClick.lookup startCase 1 = some mission := by
    simp [WholeClick.lookup,fed,disposed]
    rfl
  have decision : WholeClick.decide startCase =
      .work (run freshRaw) 1 mission input listedStart catalog (.act (.fitRow "initial") [] []) [] := by
    unfold WholeClick.decide
    dsimp only
    simp only [fed,pickedFirst,lookup]
    rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
    rw [if_neg (show ¬ ((startCase.text mission.id).source ≠ input.text.source ∨
      (startCase.text mission.id).contentHash ≠ input.text.source.sha256) by simp [startCase,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
    simp only [WholeClick.working,show startCase.costs.seen = ∅ from rfl,
      show startCase.preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
    rw [WholeClick.clearChancesClean _ (by rfl)]
    rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (startCase.text mission.id) _)
      (startCase.fact mission.id) (startCase.saved mission.id) (startCase.conditions mission.id)).mission.entry.id ≠
      mission.id from not_not.mpr rfl)]

    change DecisionOn.work (run freshRaw) 1 mission input listedStart catalog (WholeClick.plan listedStart catalog []) [] = _
    rw [firstChoice]
  exact decision

theorem firstClickWork : WholeClick.click startCase workerReply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {trace with listIssue := none} := by
  have decision := startDecision
  rw [WholeClick.click, decision]
  rfl

theorem savedFirstWork : store' startCase workerReply = Function.update startCase.saved "a" (some savedCase) := by
  rw [store',firstClickWork]
  have four : trace.moves.length = 4 := by simpa using congrArg List.length firstWork.1
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({trace with listIssue := none} : TraceOn Bool).saved = savedCase := firstWork.2.2.2
  dsimp only at e ⊢
  rw [firstWork.2.2.1] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startCase.saved "a" trace.moves =
      if trace.moves.isEmpty then startCase.saved else Function.update startCase.saved "a" (some (persisted trace.last)) :=
    savedLast workerReply 4 listedStart catalog startCase.saved "a" []
  rw [w]
  split <;> simp [persistedEq savedCase (show savedCase.current = none by
    change asked.current = none
    rw [asked,applyCurrent,afterReport,applyCurrent,typed,applyCurrent,applyCurrent]
    rfl)]

theorem stopped : WholeClick.click laterCase workerReply = .noMission (run laterCase.fed) ∧
    store' laterCase workerReply = laterCase.saved := by
  have st : laterCase.saved = Function.update startCase.saved "a" (some savedCase) := savedFirstWork
  have empty : SelectionFeasibility.fromSave (some savedCase) = WholeClick.Example.Changed.failedChance "a" := by
    apply Subtype.ext
    change SelectionFeasibility.chance (SelectionFeasibility.read savedCase) = 2/11
    rw [SelectionFeasibility.read,savedCase,SelectionFeasibility.lengthReading _ _ _ _ _ _,draftSaved]
    simp only [Bool.true_or,if_true,List.append_nil]
    rw [SelectionFeasibility.readings,beforeAsk.1]
    exact SelectionFeasibility.mismatch
  have openRow : delivered savedCase = false := by
    rw [savedCase,draftSaved]
    change delivered afterReport = false
    rw [delivered,reportOpens.1]
    simp [settled,reportOpens.1,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,beforeAsk.2.1,beforeAsk.2.2.1]
  have no : WholeClickDelivered.pending savedCase = true := by
    simp [WholeClickDelivered.pending,savedCase,appendPassive,draftSaved,beforeAsk.1,judgments,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have fed : laterCase.fed = {freshRaw with pending := (· == "a"), feasible := WholeClick.Example.Changed.failedChance} := by
    unfold ClickInputOn.fed WholeClickDelivered.feedOn
    rw [st]
    · simp [laterCase,startCase,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
        SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
        SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
      apply And.intro
      · funext i
        by_cases h : i = "a"
        · subst i; simp [no]
        · simp [h,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      · funext i
        by_cases h : i = "a"
        · subst i; exact empty
        · simp [h,WholeClick.Example.Changed.failedChance]
          apply Subtype.ext
          rfl
  apply WholeClick.noMission
  rw [fed,pickedAfterReport]

theorem resumeChoice : WholeClick.plan savedCase catalog [both] =
    .act (.splitBy "initial" "divide") [] [] :=
  (lengthPlan _ _ _ _ _ _ _ _).trans afterChoice.2
def faultRun : ReplyOn Bool := fun _ _ move => match move with
  | .fitRow _ => fitBoth
  | .typeHole .. => typeBoth
  | .attemptFill _ => faultReply
  | _ => .nothing

theorem afterDiagnosis :
    let t := drive faultRun 4 listedStart catalog []
    WholeClick.click startCase faultRun =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {t with listIssue := none} ∧
    t.moves.map MoveOn.action =
      [.fitRow "initial",.typeHole "initial" (key both),.attemptFill "initial",ask] ∧
    (store' startCase faultRun "a").map SelectionFeasibility.readings = some [.recordedMismatch] ∧
    (store' startCase faultRun "a").map (fun s => SelectionFeasibility.chance (SelectionFeasibility.read s)) =
      some (2/11) := by
  let t := drive faultRun 4 listedStart catalog []
  have work : WholeClick.click startCase faultRun =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {t with listIssue := none} := by
    rw [WholeClick.click,startDecision]; rfl
  have openRow : delivered (apply catalog faulty ask .nothing) = false := by
    have goals : faulty.mission.wantOf "initial" = Finset.univ ∧ faulty.mission.stated.holds = ∅ := by
      rw [faulty,typedSaved,fitSaved]
      simp [apply,faultReply,faultNote,LifecycleClick.validReview,finalVerdict,writeFill,canFill,Available,
        waitingNeed,hole,parent,LifecycleStart.row,evidence,LifecycleTurn.Examples.obs,JudgeIndependent,
        provisional,LifecycleTurn.Examples.instrument,listedStart,resumeOn,conditions,JudgedList.issue,
        JudgedList.goals,LifecycleStart.start]
    change delivered {faulty with trail := _} = false
    simp [delivered,settled,diagnosed.1,goals,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have traceEq : t =
      ⟨[step listedStart catalog (.fitRow "initial") fitBoth, step checked catalog (.typeHole "initial" (key both)) typeBoth,
        step typed catalog (.attemptFill "initial") faultReply, step faulty catalog ask .nothing],
        apply catalog faulty ask .nothing,catalog,.lengthReached 4,some .noList,[both],none,none,false⟩ := by
    simp only [t,driveStepDefault,driveZero,performed,firstChoice,show faultRun listedStart catalog (.fitRow "initial") = fitBoth from rfl,
      show (step listedStart catalog (.fitRow "initial") fitBoth).after = checked from rfl,
      show (SituatedMove.step catalog listedStart (.fitRow "initial") fitBoth).2 = catalog from rfl,
      show extend [] listedStart catalog (.fitRow "initial") fitBoth = [both] from rfl,typeChoice,
      show faultRun checked catalog (.typeHole "initial" (key both)) = typeBoth from rfl,
      show (step checked catalog (.typeHole "initial" (key both)) typeBoth).after = typed from rfl,
      show (SituatedMove.step catalog checked (.typeHole "initial" (key both)) typeBoth).2 = catalog from rfl,
      show extend [both] checked catalog (.typeHole "initial" (key both)) typeBoth = [both] from rfl,tryChoice,
      show faultRun typed catalog (.attemptFill "initial") = faultReply from rfl,
      show (step typed catalog (.attemptFill "initial") faultReply).after = faulty from rfl,
      show (SituatedMove.step catalog typed (.attemptFill "initial") faultReply).2 = catalog from rfl,
      show extend [both] typed catalog (.attemptFill "initial") faultReply = [both] from rfl,faultChoice,
      show faultRun faulty catalog ask = .nothing from rfl,
      show (step faulty catalog ask .nothing).after = apply catalog faulty ask .nothing from rfl,
      openRow,Bool.false_eq_true,if_false,Ending.advance]
    rfl
  have moves : t.moves.map MoveOn.action =
      [.fitRow "initial",.typeHole "initial" (key both),.attemptFill "initial",ask] := by
    rw [traceEq]; rfl
  have stored : store' startCase faultRun "a" = some t.saved := by
    rw [store',work]
    rw [traceEq]
    have base : t.saved.current = none := by
      rw [TraceOn.saved,traceEq]
      change (apply catalog faulty ask .nothing).current = none
      rw [applyCurrent,faulty,applyCurrent,typed,applyCurrent,applyCurrent]
      rfl
    rw [show t.saved = _ from congrArg TraceOn.saved traceEq] at base
    exact congrArg some (persistedEq _ base)
  have reading : SelectionFeasibility.readings t.saved = [.recordedMismatch] := by
    have length : t.ending = .lengthReached 4 := by rw [traceEq]
    have typedOK : (step checked catalog (.typeHole "initial" (key both)) typeBoth).typed = true := by
      unfold MoveOn.typed
      rw [show (step checked catalog (.typeHole "initial" (key both)) typeBoth).after = typed from rfl,typedSaved]
      rfl
    rw [lengthAfterWork t 4 length (step checked catalog (.typeHole "initial" (key both)) typeBoth)
      (by rw [traceEq]; simp) (.inl typedOK),traceEq]
    change SelectionFeasibility.readings (apply catalog faulty ask .nothing) = _
    rw [faulty,typedSaved,fitSaved]
    simp [SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation,
      SelectionFeasibility.keep,SelectionFeasibility.reset,apply,ask,faultReply,faultNote,LifecycleClick.validReview,
      finalVerdict,auditOf,effectiveReview,omittedFault,writeFill,canFill,Available,waitingNeed,hole,parent,LifecycleStart.row,evidence,
      LifecycleTurn.Examples.obs,JudgeIndependent,provisional,LifecycleTurn.Examples.instrument]
  dsimp only
  rw [stored]
  have chance : SelectionFeasibility.chance (SelectionFeasibility.read t.saved) = 2/11 := by
    rw [SelectionFeasibility.read,reading,SelectionFeasibility.mismatch]
  exact ⟨work,moves,congrArg some reading,congrArg some chance⟩

end Worker

namespace SkimCitation

def noteBefore := WholeClick.SkimExample.freshNote
def withList := resumeOn input true (some (saveReading (fresh input true) noteBefore)) (some conditions)
def withSkim := {afterWriting.1 with trail := .skim noteBefore :: afterWriting.1.trail}
def citing := {proposed with source := fun _ => .condition 1 0}

theorem firstList :
    withList.trail = [.skim noteBefore,.conditions conditions] ∧
    withSkim.trail.take 2 = withList.trail ∧
    sourceText withSkim citing.parent citing.text (.condition 0 0) = none ∧
    sourceText withSkim citing.parent citing.text (.condition 1 0) = some "Name" := by
  have clear : noteBefore.raised = none := by
    simp [noteBefore,WholeClick.SkimExample.freshNote,skimNote,skimChecked,WholeClick.SkimExample.reply]
  rw [withList,saveReading,clear,withSkim,wrotePart.2,negative,firstNote]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem takesDraft :
    askReply afterWriting.2 withSkim "initial" [citing] =
      .proposals "initial" afterWriting.2.textHash [citing] := by
  have fits := readyBatch
  have ask : askNow afterWriting.2 withSkim parent := by
    have old := fits.1.1.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])
    have ready := fits.1
    unfold withSkim
    rw [wrotePart.2,negative,firstNote] at old ready ⊢
    refine ⟨.inl ?_,?_,?_,?_⟩
    · simpa [listedAsk,parentStatement,narrow,inHandParts,fitsInHand,
        refused,judgments,mayJudge,writtenBy,owed,finish,settled,singleMiss] using old
    · simp [pending]
    · simpa [needsWrite] using ready.2.2.1
    · simp [LifecycleClick.closed]
  have old := fits.2.2.2.2 proposed (by simp)
  have valid := old.2.2.2.2.2
  have checked : Valid ⟨withSkim⟩ citing := by
    refine { valid with available := ?_, parts := ?_, fitted := ?_ }
    · have h := valid.available
      unfold withSkim
      rw [wrotePart.2,negative,firstNote] at h ⊢
      simpa [availableParent,parentOn,parentStatement,citing,namesPresent] using h
    · have h := valid.parts
      unfold withSkim
      rw [wrotePart.2,negative,firstNote] at h ⊢
      simpa [used,mentioned,citing,Ledger.splits,ancestor] using h
    · obtain ⟨q,v,fit,author,⟨nonempty,cites,judge⟩,rest⟩ := valid.fitted
      refine ⟨q,v,fit,author,⟨nonempty,?_,judge⟩,rest⟩
      intro i hi
      obtain ⟨text,read,ok⟩ := cites i hi
      have eq : text = "Name" := Option.some.inj (read.symm.trans (by
        rw [wrotePart.2,negative,firstNote]; rfl))
      exact ⟨text,firstList.2.2.2.trans (congrArg some eq.symm),ok⟩
  have batch : draftBatch afterWriting.2 withSkim parent [citing] := by
    refine ⟨ask,by simp,by simp,by simp [citing,proposed,offeredDraft,a,b],?_⟩
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨old.1,old.2.1,old.2.2.1,by simpa [reviewedName,withSkim,citing] using old.2.2.2.1,
      old.2.2.2.2.1,checked⟩
  exact if_pos ⟨parent,rfl,batch⟩

end SkimCitation

namespace SkimAnswer
open SelectionFeasibility.Clicks.Answer (returnedRow receipt)
open SelectionMissionField.Example (pin)

def readingAfter := skimNote (WholeClick.Example.atSave returnedRow) WholeClick.Example.account 1
  SelectionMissionField.Example.a pin (by decide) WholeClick.SkimExample.reply
def savedReturn := saveReading returnedRow readingAfter
def said := EntryOn.operatorAnswer (V := Unit) 0 SelectionFeasibility.Clicks.Answer.words receipt true []

theorem atReturn :
    answerTarget savedReturn 0 = some [("initial",[.operator])] ∧
    answerTarget savedReturn 1 = none ∧
    LifecycleClick.answer savedReturn 1 SelectionFeasibility.Clicks.Answer.words receipt true = savedReturn ∧
    let s := LifecycleClick.answer savedReturn 0 SelectionFeasibility.Clicks.Answer.words receipt true
    s.trail = savedReturn.trail ++ [said] ∧ answerFor s "initial" said = true ∧
    workerHistory s (LifecycleStart.row WholeClick.Example.x) = [said] := by
  have quiet : readingAfter.raised = none := by
    simp [readingAfter,skimNote,skimChecked,WholeClick.SkimExample.reply]
  rw [savedReturn,saveReading,quiet]
  refine ⟨returnBeforeSkim returnedRow 0 _ false rfl _,(skimTarget _ 1 readingAfter rfl).1,
    (skimTarget _ 1 readingAfter rfl).2 _ _ _,?_⟩
  simp [LifecycleClick.answer,answerTarget,mayAnswer,appendPassive,restore,returnedRow,said,
    answerFor,workerHistory,LifecycleStart.row,restoredIds,putsBack,
    SelectionFeasibility.Clicks.Answer.heldByOperator,SituatedMove.Example.operator,
    SituatedMove.Example.initial,resume,resumeOn,fresh,freshFor,LifecycleClick.appendReturn,quiet]

end SkimAnswer

end
end DarkTower.WarMachine.WholeClick.SplitExample
