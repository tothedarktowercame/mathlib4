import DarkTower.WarMachine.WholeClickSplit
import DarkTower.WarMachine.LifecyclePartRefuted

/-! A judged impossibility on the third click of the split example.
The first two clicks and their store are exactly the ones in SplitExample.
The extra judgment is attached to the worker's report, never a new action.
The first fit leaves false outstanding. The second click reviews the
division and records A's pass. The third retains A, removes B and returns:
there is no new fitting pattern in this run and the writer declined.
The only failure for the mission is the worker's report. -/
namespace DarkTower.WarMachine.WholeClick.SplitExample.Continue.RefutePart
open scoped Classical
open LifecycleClick hiding answer
open LifecycleSplit LifecycleHole LifecycleHoleRows LifecycleHoleContext LifecycleTurn
open LifecycleSplit.Example (a b)
open LifecycleSplit.Example.Refusal (input parent narrowPattern view conditions offeredDraft answer)
open LifecycleSplit.Refuted.Cases (freeRevise leafOnly)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleSplit.Refuted
noncomputable section

def report : VerdictOn Bool :=
  .notDone "B" partB.statement "worker" "cannot produce this part" "work-B" []
def diagnosis : HoleObservation :=
  {evidence .recordedMismatch with holeId := "B",artifactRevision := "judge-B"}
def response : VerdictOn Bool := .withReading report 0 diagnosis

def answers : ReplyOn Bool := fun s c a =>
  if a = tryB then response else reply s c a

def afterReport := apply v follow.saved tryB report
def afterWrite := recorded afterReport "B" 0 diagnosis

set_option maxHeartbeats 850000

theorem sameStart :
    WholeClick.click thirdInput answers =
      .work (SelectionRunRecord.run thirdInput.fed) "a" (.act tryB [] [])
        {drive answers 4 follow.saved v ps with listIssue := some .alreadySaved} := by
  rw [WholeClick.click,thirdDecision]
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

theorem firstMoves :
    (drive answers 4 follow.saved v ps).moves.head?.map MoveOn.action = some tryB ∧
    (drive answers 4 follow.saved v ps).moves.head?.map MoveOn.verdict = some response := by
  have move : plan follow.saved v ps = .act tryB [] [] := by
    have final : plan follow.saved v ps = .act tryB [] [] := by
      rw [TraceOn.saved,secondFour.2.2.1]
      simp only [secondFour.2.1,TraceOn.lengthEntry]
      exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
    exact final
  rw [driveStepDefault,move]
  simp [answers,step,performed]

def partRow := child proofReply partB
def failed := {partRow with belief := some (2/3)}
def attempt := EntryOn.notDone (V := Bool) "B" partB.statement "worker" "cannot produce this part" "work-B" (18/19) (2/3) [] partRow.hole.place.reading.contentHash

theorem attempted : afterReport = writeFill follow.saved failed attempt := by
  have rows : follow.saved.mission.rows = [passedA,partRow] := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,appendPassive]
    exact firstFill.1
  have want : follow.saved.mission.wantOf "A" = {true} ∧ follow.saved.mission.wantOf "B" = {false} ∧
      follow.saved.mission.stated.holds = ∅ := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,appendPassive,firstFill.2.1,firstFill.2.2.1]
    exact ⟨readyParts.2.1,readyParts.2.2.1,trivial⟩
  have seen : seenReport follow.saved "B" "worker" "work-B" = false := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp [secondFour.2.1,appendPassive,finalTrail,trails.2,trails.1,proposedTrail,seenReport,TraceOn.lengthEntry,endMark]
  have no : ¬settled follow.saved partRow := by
    simp [settled,rows,want.1,want.2.1,want.2.2,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      partRow,passedA,child,partA,partB,a,b,LifecycleHoleContext.fill,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  have ok : canFill follow.saved partRow "B" := by
    simp [canFill,Available,waitingNeed,rows,partRow,child,partB,a,b,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  have found : follow.saved.mission.rows.find? (fun t => t.hole.id == partRow.hole.id) = some partRow := by
    rw [rows]; rfl
  have empty : assumed follow.saved partRow = [] := by
    simp [assumed,partRow,child,partB,b,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  have h := wroteNotDone v follow.saved partRow partB.statement "worker" "cannot produce this part" "work-B" found ok rfl no seen
  rw [empty] at h
  change apply v follow.saved tryB report = _
  rw [show tryB = .attemptFill partRow.hole.id from rfl,show report = .notDone "B" partB.statement "worker" "cannot produce this part" "work-B" [] from rfl]
  refine h.trans ?_
  have plain : chanceReading follow.saved = none := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,appendPassive,chanceReading]
    rw [firstACurrent]; rfl
  rw [priorWithoutReading _ _ plain,storedPrior,found]
  norm_num [show ObservationValue.recordedMismatch ≠ .passingWitness by decide,partRow,partB,b,child,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
    update,provisional,LifecycleTurn.Examples.instrument,evidence,Part.posterior,LifecycleSplit.Example.reading,failed,attempt]

theorem stepTaken :
    (SituatedMove.step v follow.saved tryB response).1 = afterWrite ∧
    (replay "a" [(tryB,response)] thirdInput.saved follow.saved v).2.1 = afterWrite := by
  have work : failedAttempt afterReport "B" = true := by
    rw [attempted]
    simp [writeFill,failedAttempt,attempt]
  have next : apply v follow.saved tryB response = afterWrite := by
    unfold tryB response report
    rw [apply]
    change (if failedAttempt afterReport "B" then _ else _) = _
    rw [if_pos work]
    rfl

  exact ⟨next,next⟩

theorem throughStore :
    let t := drive answers 4 follow.saved v ps
    (replay "a" [(tryB,response)] thirdInput.saved follow.saved v).1 =
      saveMoves thirdInput.saved "a" (t.moves.take 1) ∧
    (t.moves.head?.map MoveOn.after) = some afterWrite := by
  have move : plan follow.saved v ps = .act tryB [] [] := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,TraceOn.lengthEntry]
    exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
  simp only [driveStepDefault,performed,move,answers,if_true]
  exact ⟨rfl,congrArg some stepTaken.1⟩

def entry : LifecycleSplit.Entry Bool := ⟨{shut with current := none},proofReply,true,[partA.posterior,partB.posterior],false⟩
def parentAgain := {parent with belief := some (81/122)}
theorem afterRows : afterReport.mission.rows = [passedA,failed] ∧
    afterReport.mission.wantOf "A" = {true} ∧ afterReport.mission.wantOf "B" = {false} ∧
    afterReport.mission.stated.holds = ∅ ∧ afterReport.splits = [entry] := by
  rw [attempted,writeFill,TraceOn.saved,secondFour.2.2.1]
  simp only [secondFour.2.1,appendPassive,firstFill.1,firstFill.2.1,firstFill.2.2.1,firstFill.2.2.2,
    entriesNow,readyParts.2.1,readyParts.2.2.1]
  exact ⟨rfl,trivial,trivial,trivial,rfl⟩

theorem afterTrail : afterReport.trail = firstA.trail ++
    [follow.lengthEntry 4,attempt] := by
  rw [attempted,writeFill,TraceOn.saved,secondFour.2.2.1]
  simp only [secondFour.2.1,appendPassive,List.append_assoc]
  rfl

theorem judgeReading : LifecycleSplit.Refuted.refusal afterReport entry diagnosis = none := by
  have openB : ¬settled afterReport failed := by
    simp [settled,afterRows.1,afterRows.2.1,afterRows.2.2.1,afterRows.2.2.2.1,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecyclePlanBoundary.freeCredit,held,Filled,Finset.subset_iff,
      passedA,failed,partRow,child,partA,partB,a,b,LifecycleHoleContext.fill,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  have ok : openPart afterReport entry "B" :=
    ⟨partB,by simp [entry,proofReply,answer,partB],rfl,failed,by rw [afterRows.1];simp,rfl,rfl,openB⟩
  unfold LifecycleSplit.Refuted.refusal
  simp only [show diagnosis.holeId = "B" from rfl,ok,not_true_eq_false,if_false]
  simp [standing,afterRows.1,afterRows.2.2.2.2,entry,absent,proofReply,answer,offeredDraft,
    fromList,parent,LifecycleStart.row,passedA,failed,partRow,child,partA,partB,a,b,
    LifecycleHoleContext.fill,diagnosis,JudgeIndependent,usedReading,repeatedRevision,afterTrail,
    finalTrail,trails.2,trails.1,proposedTrail,TraceOn.lengthEntry,endMark,attempt,evidence,
    LifecycleSplit.Example.ballot,LifecycleSplit.Example.reading,LifecycleTurn.Examples.obs,provisional]

theorem returnedPart : afterWrite.mission.rows = [parentAgain,passedA] ∧
    afterWrite.splits = [{entry with ended := true}] ∧
    (afterWrite.trail.getLast?).map (fun e => match e with
      | .partRefuted n => (n.reason,n.parent,n.stayed,n.removed,n.ended,n.credited)
      | _ => (none,none,[],[],[],[])) =
      some (none,some "initial",["A"],["B"],[0],["A"]) := by
  have low : lower afterReport proofReply = [] := flat _ _ (by
    simp [afterRows.2.2.2.2,entry,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,a,b])
  have history : ∀ r, previousNeeds afterReport r = [] := by
    intro r
    apply noPrevious
    simp [afterTrail,finalTrail,trails.2,trails.1,proposedTrail,TraceOn.lengthEntry,endMark,attempt]

  have leaf (i : String) : gone afterReport proofReply i ↔ leaves afterReport proofReply i := by
    apply leafOnly
    intro j
    simp [depends,relied,history,current,beforeSplit,basis,lastPass,afterRows.1,afterTrail,finalTrail,
      trails.2,trails.1,proposedTrail,TraceOn.lengthEntry,endMark,attempt,passedA,failed,partRow,
      child,partA,partB,a,b,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
      LifecycleHoleContext.fill,Filled,evidence,LifecycleTurn.Examples.obs]
  have lost : gone afterReport proofReply "B" ∧ ¬gone afterReport proofReply "A" := by
    rw [leaf,leaf]
    simp [leaves,lostNeed,history,division,afterRows.1,proofReply,answer,a,b,passedA,
      failed,partRow,child,partA,partB,LifecycleHoleContext.fill,Filled]
  have restored : parentBack afterReport proofReply = parentAgain := by
    rw [parentBack,low]
    norm_num [List.find?_cons,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,LifecycleSplit.returnNeeds,belief,prior,afterRows.1,proofReply,answer,offeredDraft,
      fromList,parentAgain,parent,LifecycleStart.row,passedA,failed,partRow,child,partA,partB,
      a,b,LifecycleHoleContext.fill]
  have kept := freeRevise afterReport proofReply passedA lost.2 rfl
  have tables : (returned afterReport proofReply).mission.rows = [parentAgain,passedA] := by
    simp [returned,restored,afterRows.1,retained,division,low,lost,kept,
      show proofReply.parts.map Part.id = ["A","B"] from rfl,
      show passedA.hole.id = "A" from rfl,show failed.hole.id = "B" from rfl]
  have index : afterReport.splits[0]? = some entry := by rw [afterRows.2.2.2.2]; rfl
  unfold afterWrite recorded
  simp only [show diagnosis.holeId = "B" from rfl,ne_eq,not_true_eq_false,if_false,index,
    retire,write,judgeReading,show entry.proposal = proofReply from rfl]
  have saved : (returned afterReport proofReply).splits = [entry] := afterRows.2.2.2.2
  have openParent : ¬LifecyclePlanBoundary.credited (returned afterReport proofReply).mission parentAgain := by
    intro h
    exact (show ¬Filled parentAgain from by simp [Filled,parentAgain,parent,LifecycleStart.row])
      (LifecyclePlanBoundary.creditFilled _ _ h)
  simp only [mark,tables,saved,afterRows.2.2.2.2,low,division,
    show proofReply.parts.map Part.id = ["A","B"] from rfl,show proofReply.parent.hole.id = "initial" from rfl,
    List.flatMap_nil,List.append_nil,LifecyclePlanBoundary.creditedRows]
  simp [lost,openParent,show passedA.hole.id = "A" from rfl,
    show Filled passedA from ⟨rfl,partA.statement,rfl⟩,show passedA.needs = some [] from rfl]
  rfl

theorem noSecondObservation (s : SavedOn Bool) (id : String) (i : ℕ) (o : HoleObservation) :
    SelectionFeasibility.readings (recorded s id i o) = SelectionFeasibility.readings s := by
  obtain ⟨n,h,_,_⟩ := writtenNote s id i o
  unfold SelectionFeasibility.readings
  rw [h]
  suffices ∀ es seen, SelectionFeasibility.scan seen (es ++ [.partRefuted n]) =
      SelectionFeasibility.scan seen es from this s.trail []
  intro es
  induction es with
  | nil => intro seen; rfl
  | cons e es ih =>
    intro seen
    simp only [List.cons_append,SelectionFeasibility.scan,SelectionFeasibility.keep,List.any_append,
      List.any_cons,List.any_nil,SelectionFeasibility.reset,Bool.or_false]
    split <;> simp [ih]

theorem currentFacts : finish afterWrite = {true} ∧
    afterWrite.mission.wantOf "initial" = {true,false} ∧
    afterWrite.mission.wantOf "A" = {true} ∧ afterWrite.mission.stated.holds = ∅ := by
  have parents : afterReport.mission.wantOf "initial" = {true,false} := by
    rw [attempted,writeFill,TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,appendPassive,firstFill.2.1,installedHere]
    rw [show (split ⟨shut⟩ proofReply).saved.mission.wantOf "initial" = _ from
      splitKeepsGoal reviewOK "initial" (.inl (by simp [same.1,rowList.2.1,parent,LifecycleStart.row]))]
    exact (congrArg (fun m => m.wantOf "initial") same.1).trans rowList.2.2
  have goals := recordedGoal afterReport "B" 0 diagnosis
  have h : afterWrite.mission.wantOf = afterReport.mission.wantOf := goals.1
  have facts : afterWrite.mission.stated.holds = ∅ := by
    unfold afterWrite recorded
    rw [if_neg (by simp [diagnosis]),afterRows.2.2.2.2]
    simp only [List.getElem?_cons_zero,retire,write,judgeReading]
    exact afterRows.2.2.2.1
  refine ⟨?_,by rw [h];exact parents,by rw [h];exact afterRows.2.1,facts⟩
  simp [finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecyclePlanBoundary.freeCredit,contextOf,Filled,
    returnedPart.1,passedA,parentAgain,parent,LifecycleStart.row,LifecycleHoleContext.fill,child,partA,a,h,afterRows.2.1,facts,answer,offeredDraft,fromList]
  decide

theorem currentTrail : ∃ n, afterWrite.trail = shut.trail ++
    [.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) [],follow.lengthEntry 4,attempt,.partRefuted n] := by
  obtain ⟨n,h,_,_⟩ := writtenNote afterReport "B" 0 diagnosis
  exact ⟨n,by rw [afterWrite,h,afterTrail,finalTrail];simp⟩

theorem nextMove : plan afterWrite v ps = .returned (SituatedMove.reasons afterWrite) := by
  obtain ⟨n,log⟩ := currentTrail
  have aim : owed afterWrite parentAgain = {false} := by
    simp [owed,currentFacts.1,parentAgain,parent,LifecycleStart.row,currentFacts.2.1]
    decide
  have no : ¬fullInHand v afterWrite parentAgain := by
    rintro ⟨f,comp,mem,_,_,_,_,full⟩
    rw [aim] at full
    simp [log,trails.2,trails.1,proposedTrail,endMark,TraceOn.lengthEntry,attempt] at mem
    obtain ⟨rfl,_⟩ := mem
    simp [note,narrowPattern,patternOn] at full
  have closedWrite : closed afterWrite "initial" v.textHash .write := by
    exact ⟨"writer","no other pattern",by
      simp [log,trails.2,show v.textHash = view.textHash by rw [v,wrotePart.1];rfl]⟩
  have openRow : ¬settled afterWrite parentAgain := by
    simp [settled,returnedPart.1,currentFacts.2.1,currentFacts.2.2.1,currentFacts.2.2.2,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      passedA,parentAgain,parent,LifecycleStart.row,child,partA,a,LifecycleHoleContext.fill]
  have full : settled afterWrite passedA := by
    simp [settled,returnedPart.1,currentFacts.2.2.1,currentFacts.2.2.2,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecyclePlanBoundary.freeCredit,held,Filled,Finset.subset_iff,
      passedA,child,partA,a,LifecycleHoleContext.fill,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  have menu : actions v afterWrite = {.stop} := by
    rw [actions,LifecycleClick.menu,returnedPart.1]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg openRow,if_pos full,offer,
      (typingKeysEmpty _ _ _).mpr no,if_neg no,show closed afterWrite parentAgain.hole.id v.textHash .write from closedWrite]
    simp [parentAgain,parent,LifecycleStart.row,canFill,LifecycleHoleWork.CanWork,Available]
  have extra : SituatedNextMove.extra v afterWrite = [] := by
    apply SituatedNextMove.noExtra
    intro r hr
    rw [returnedPart.1] at hr
    simp at hr
    rcases hr with rfl|rfl
    · have none : inHandParts v afterWrite parentAgain = [] := by
        simp [inHandParts,aim,log,trails.2,trails.1,proposedTrail,endMark,TraceOn.lengthEntry,
          attempt,narrowPattern,patternOn,note]
      simp only [canAsk,listedAsk,none,not_true_eq_false,not_false_eq_true,ne_eq,openRow,not_false_eq_true]
      simp [workerReady,canFill,parentAgain,parent,LifecycleStart.row,
        narrow,log,trails.2,trails.1,proposedTrail,endMark,TraceOn.lengthEntry,attempt,
        singleMiss,currentFacts.2.1]
    · simp [canAsk,listedAsk,workerReady,canFill,passedA,LifecycleHoleContext.fill,child,partA,a]
  have openMission : delivered afterWrite = false := by
    rw [delivered,returnedPart.1]
    simp [openRow,show parentAgain.scope = .inScope from rfl]
  have noNames : SituatedMove.names v afterWrite = [] := by
    cases h : SituatedMove.names v afterWrite with
    | nil => rfl
    | cons k ks =>
      have mem := (SituatedMove.needed _ _ k).mp (by rw [h];simp)
      rcases k with ⟨id,k⟩
      simp [menu] at mem
  have catalog : SituatedMove.catalogue v afterWrite ps = .inr [] := by
    rw [SituatedMove.catalogue,noNames]; rfl
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openMission catalog]
  exact SituatedMove.returning _ _ _ _ openMission (.inl menu) (by simp [menu]) extra

theorem thirdMoves :
    (drive answers 4 follow.saved v ps).moves.map MoveOn.action = [tryB] ∧
    (drive answers 4 follow.saved v ps).ending = .returned (SituatedMove.reasons afterWrite) ∧
    (drive answers 4 follow.saved v ps).last = afterWrite := by
  have move : plan follow.saved v ps = .act tryB [] [] := by
    rw [TraceOn.saved,secondFour.2.2.1]
    simp only [secondFour.2.1,TraceOn.lengthEntry]
    exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
  simp only [driveStepDefault,performed,move,show answers follow.saved v tryB = response by simp [answers],
    show (step follow.saved v tryB response).after = afterWrite from stepTaken.1,
    show (SituatedMove.step v follow.saved tryB response).2 = v from rfl,
    show extend ps follow.saved v tryB response = ps from rfl,nextMove,Ending.advance]
  exact ⟨rfl,trivial,trivial⟩

theorem savedAfter :
    store' thirdInput answers "a" = some (persisted (appendReturn afterWrite (SituatedMove.reasons afterWrite) true)) := by
  let t := drive answers 4 follow.saved v ps
  have count : t.moves.length = 1 := by simpa [t] using congrArg List.length thirdMoves.1
  have result : t.moves.any MoveOn.heldResult = true := by
    have move : plan follow.saved v ps = .act tryB [] [] := by
      rw [TraceOn.saved,secondFour.2.2.1]
      simp only [secondFour.2.1,TraceOn.lengthEntry]
      exact (lengthPlan _ _ _ _ _ _ _ _).trans choices.2
    obtain ⟨n,h,_,_⟩ := writtenNote afterReport "B" 0 diagnosis
    rw [show t = drive answers 4 follow.saved v ps from rfl,driveStepDefault,move]
    simp only [List.any_cons,performed,show answers follow.saved v tryB = response by simp [answers]]
    have first : (step follow.saved v tryB response).heldResult = true := by
      unfold MoveOn.heldResult
      rw [show (step follow.saved v tryB response).after = afterWrite from stepTaken.1,afterWrite,h]
      simp [tryB,step]
    simp [first]

  rw [store',sameStart]
  let atEnd := {t with listIssue := some .alreadySaved}
  change closeStore (saveMoves thirdInput.saved "a" (atEnd.moves.take plannedLength)) "a"
    atEnd plannedLength "a" = _
  rw [closeStore,if_pos (show atEnd.moves.length ≤ plannedLength from
    show t.moves.length ≤ 4 by omega),show atEnd.ending = _ from thirdMoves.2.1]
  dsimp only
  rw [Function.update_self]
  simp only [TraceOn.saved,show atEnd.ending = _ from thirdMoves.2.1,
    show atEnd.last = _ from thirdMoves.2.2,show atEnd.moves.any MoveOn.heldResult = true from result]

theorem threeClicks :
    WholeClick.click startInput reply =
      .work (SelectionRunRecord.run freshRaw) "a" (.act (.fitRow "initial") [] [])
        {firstTrace with listIssue := none} ∧
    WholeClick.click laterInput reply =
      .work (SelectionRunRecord.run freshRaw) "a" (.act (.fitRow "initial") [] [])
        {follow with listIssue := some .alreadySaved} ∧
    WholeClick.click thirdInput answers =
      .work (SelectionRunRecord.run thirdInput.fed) "a" (.act tryB [] [])
        {drive answers 4 follow.saved v ps with listIssue := some .alreadySaved} ∧
    firstTrace.moves.map MoveOn.action = [.fitRow "initial",ask,.writePattern "initial",ask] ∧
    follow.moves.map MoveOn.action = [.fitRow "initial",.writePattern "initial",review,tryA] ∧
    (drive answers 4 follow.saved v ps).moves.map MoveOn.action = [tryB] :=
  ⟨firstClick,nextClick,sameStart,firstFour.1,secondFour.1,thirdMoves.1⟩

theorem observed :
    SelectionFeasibility.readings afterWrite = [.passingWitness,.recordedMismatch] ∧
    SelectionFeasibility.chance (SelectionFeasibility.read afterWrite) = 2/3 := by
  have seq : SelectionFeasibility.readings afterWrite = [.passingWitness,.recordedMismatch] := by
    rw [afterWrite,noSecondObservation,SelectionFeasibility.readings,afterTrail,finalTrail,trails.2,trails.1,proposedTrail]
    simp only [TraceOn.lengthEntry,secondFour.2.2.2.1,secondFour.2.2.2.2]
    rfl
  refine ⟨seq,?_⟩
  rw [SelectionFeasibility.read,seq]
  simp (disch := decide) [SelectionFeasibility.chance,SelectionFeasibility.belief,DarkTower.AIF.SlowUpdate.update,
    DarkTower.AIF.SlowUpdate.post,DarkTower.AIF.SlowUpdate.evid,SelectionFeasibility.prior,SelectionFeasibility.states,
    Finset.sum_insert,DarkTower.AIF.SlowUpdate.lik,SelectionFeasibility.channel,CascadeEFE.finiteKernel,
    SelectionFeasibility.likelihood,LifecycleTurn.instrumentLikelihood,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument]
  norm_num

theorem chances :
    (startInput.fed.feasible "a").val = 2/3 ∧ (laterInput.fed.feasible "a").val = 2/3 ∧
    (thirdInput.fed.feasible "a").val = 18/19 ∧
    (SelectionFeasibility.fromSave (store' thirdInput answers "a")).val = 2/3 := by
  have initial : (freshRaw.feasible "a").val = 2/3 :=
    SelectionFeasibility.noSave (V := Unit)
  refine ⟨initial,by rw [continues];exact initial,by rw [thirdFeed];exact afterPass,?_⟩
  rw [savedAfter]
  change SelectionFeasibility.chance (SelectionFeasibility.read
    (persisted (appendReturn afterWrite (SituatedMove.reasons afterWrite) true))) = _
  rw [← observed.2]
  unfold SelectionFeasibility.read SelectionFeasibility.readings
  change SelectionFeasibility.chance (SelectionFeasibility.belief
    (SelectionFeasibility.scan [] (afterWrite.trail ++ [.returned (SituatedMove.reasons afterWrite) true]))) = _
  suffices ∀ es seen, SelectionFeasibility.scan seen (es ++ [.returned (SituatedMove.reasons afterWrite) true]) =
      SelectionFeasibility.scan seen es by rw [this]
  intro es
  induction es with
  | nil => intro seen; rfl
  | cons e es ih =>
    intro seen
    simp only [List.cons_append,SelectionFeasibility.scan,SelectionFeasibility.keep,List.any_append,
      List.any_cons,List.any_nil,SelectionFeasibility.reset,Bool.or_false]
    split <;> simp [ih]

/-- If no part judgment accompanies the reply the ordinary step cannot
introduce a new such note. The other questions use these same saves. -/
theorem ordinaryTrail (s : SavedOn Bool) (c : ViewOn Bool) (a : Action) (v : VerdictOn Bool)
    (plain : v.plain) (n : LifecycleClick.Refuted.Note Bool) :
    EntryOn.partRefuted n ∈ (apply c s a v).trail ↔ EntryOn.partRefuted n ∈ s.trail := by
  have batch (id : String) (xs : List (LifecyclePatternInput.FittedPattern Bool × String × FitReply))
      (t : SavedOn Bool) : EntryOn.partRefuted n ∈ (xs.foldl (recordFit c id) t).trail ↔
        EntryOn.partRefuted n ∈ t.trail := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      simp only [recordFit,List.mem_append,List.mem_singleton]
      split_ifs <;> simp
  cases a <;> cases v <;> dsimp only [apply] <;> try exact (plain : False).elim
  all_goals try (unfold LifecycleSplit.reviewReply; split_ifs <;> simp [LifecycleSplit.split])
  all_goals try (simp [supplyTrail]; split_ifs <;> simp)
  all_goals repeat' first | exact batch _ _ _ | rfl | split
  all_goals simp [LifecycleSplit.restoreTrail,LifecycleSplit.install,writeFill,LifecycleSplit.askReply]
  split <;> simp

theorem ordinaryResult (s : SavedOn Bool) (c : ViewOn Bool) (a : Action) (v : VerdictOn Bool)
    (plain : v.plain) (clean : ∀ n, EntryOn.partRefuted n ∉ s.trail) :
    let m := step s c a v
    m.heldResult = (match a,m.after.trail.getLast? with
      | .attemptFill _, some (.fill ..) | .attemptFill _, some (.notDone ..) => true
      | _,_ => false) := by
  dsimp only [MoveOn.heldResult,step]
  cases a <;> try rfl
  rename_i id
  cases h : (SituatedMove.step c s (.attemptFill id) v).1.trail.getLast? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    rename_i n
    exact ((clean n) ((ordinaryTrail _ _ _ _ plain n).mp (List.mem_of_getLast? h))).elim

theorem refusedReading (s : SavedOn Bool) (id : String) (i : ℕ) (o : HoleObservation)
    (wrong : o.holeId ≠ id) :
    (recorded s id i o).mission = s.mission ∧ (recorded s id i o).splits = s.splits ∧
    (recorded s id i o).trail = s.trail ++ [.partRefuted
      ⟨i,o,some .notOpen,none,[],[],[],[],[],[],[],[]⟩] := by
  simp [recorded,wrong,refusedNote]

theorem attached (s : SavedOn Bool) (c : ViewOn Bool) (id q worker reason receipt : String)
    (ids : List String) (i : ℕ) (o : HoleObservation) :
    let a := Action.attemptFill id
    let v := VerdictOn.notDone (V := Bool) id q worker reason receipt ids
    let t := apply c s a v
    (replay "a" [(a,.withReading v i o)] (fun _ => none) s c).2.1 =
      if failedAttempt t id then recorded t id i o else t := by
  dsimp only [replay,SituatedMove.step]
  rw [apply]
  rfl

theorem handBack :
    SituatedMove.reasons afterWrite = [("initial",[.noAnswer .write view.textHash "writer" "no other pattern"])] := by
  obtain ⟨n,h⟩ := currentTrail
  have openRow : ¬settled afterWrite parentAgain := by
    simp [settled,returnedPart.1,currentFacts.2.1,currentFacts.2.2.1,currentFacts.2.2.2,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      passedA,parentAgain,parent,LifecycleStart.row,child,partA,a,LifecycleHoleContext.fill,answer,offeredDraft,fromList]
  have full : settled afterWrite passedA := by
    simp [settled,returnedPart.1,currentFacts.2.2.1,currentFacts.2.2.2,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecyclePlanBoundary.freeCredit,held,Filled,Finset.subset_iff,
      passedA,child,partA,a,LifecycleHoleContext.fill,answer,offeredDraft,fromList,parent,LifecycleStart.row]
  simp only [SituatedMove.reasons,returnedPart.1,List.filter_cons,List.filter_nil,
    show parentAgain.scope = .inScope from rfl,openRow,full]
  simp [SituatedMove.why,SituatedMove.given,SituatedMove.lackingList,parentStatement,preamble,h,
    trails.2,trails.1,proposedTrail,endMark,attempt,TraceOn.lengthEntry,canFill,waitingNeed,
    LifecycleHoleWork.CanWork,Available,returnedPart.1,Filled,parentAgain,parent,LifecycleStart.row,
    passedA,child,partA,a,LifecycleHoleContext.fill,conditions]

theorem freshLimit (n : LifecycleClick.Refuted.Note Bool) (h : n.parent = some "initial") :
    beforeFailures "initial" ([.notDone "initial" "old" "w" "old" "a" (1/2) (1/10),
      .partRefuted n,.notDone "initial" "new" "w" "new" "b" (9/20) (1/12),
      .notDone "initial" "new" "w" "again" "c" (1/12) (1/100)] : List (EntryOn Bool)) =
      some (9/20) := by
  simp [beforeFailures,closesFailures,failurePrior,h]

theorem unchanged (s : SavedOn Bool) (r : Row) (c : ViewOn Bool) (sup : Supply Bool)
    (q worker reason receipt : String)
    (found : s.mission.rows.find? (fun t => t.hole.id == r.hole.id) = some r)
    (openRow : canFill s r r.hole.id) (typed : r.hole.typing = .typed q) (outstanding : ¬settled s r)
    (fresh : seenReport s r.hole.id worker receipt = false)
    (plain : chanceReading s = none) :
    let b := r.belief.getD provisional.adequacy
    let next := update b .recordedMismatch
    let t := writeFill s {r with belief := some next}
      (.notDone r.hole.id q worker reason receipt b next (assumed s r) r.hole.place.reading.contentHash)
    let u := apply c s (.attemptFill r.hole.id) (.notDone r.hole.id q worker reason receipt (assumed s r))
    u = t ∧
    SituatedNextMove.planMenu c u = SituatedNextMove.planMenu c t ∧
    HEq (LifecycleClick.trial c u) (LifecycleClick.trial c t) ∧
    WholeClick.plan u c sup = WholeClick.plan t c sup ∧
    ∀ (m : Finset Action) (a : ↥m), forecast u a = forecast t a ∧
      scoreOn u m a = scoreOn t m a := by
  dsimp only
  rw [wroteNotDone c s r q worker reason receipt found openRow typed outstanding fresh,
    priorWithoutReading _ _ plain,storedPrior,found]
  exact ⟨rfl,rfl,HEq.rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem operatorReset (s : SavedOn Bool) (n : LifecycleClick.Refuted.Note Bool)
    (parent : n.parent = some "initial") :
    let r := {LifecycleStart.row input with hole := {(LifecycleStart.row input).hole with typing := .typed "new"},belief := some (1/100)}
    let t := {s with current := none, mission := {s.mission with rows := [r]}, trail :=
      [.partRefuted n,.notDone "initial" "new" "w" "new" "b" (9/20) (1/12),
       .notDone "initial" "new" "w" "again" "c" (1/12) (1/100),
       .returned [("initial",[.notBetter])] true]}
    let a := LifecycleClick.answer t 3 "The missing input arrived" "operator" true
    (a.mission.rows.map (·.belief)) = [some (9/20)] := by
  dsimp only
  have stop : ¬wins (1/100) := fun h => losesRetry (monotoneWin (by norm_num) h)
  simp [LifecycleClick.answer,answerTarget,appendPassive,restore,resetRow,putsBack,
    beforeFailures,closesFailures,failurePrior,parent,beats,prior,show ¬wins 100⁻¹ by simpa [one_div] using stop,LifecycleStart.row,
    Filled]

theorem changes :
    update (9/20) .recordedMismatch = 1/12 ∧ update (1/12) .recordedMismatch = 1/100 := by
  norm_num [update,provisional,LifecycleTurn.Examples.instrument,show ObservationValue.recordedMismatch ≠ .passingWitness by decide]

end
end DarkTower.WarMachine.WholeClick.SplitExample.Continue.RefutePart

namespace DarkTower.WarMachine.SituatedNextMove.SharedName
open LifecycleClick LifecycleSplit
open scoped Classical
noncomputable section

/-- At the installation boundary, before any work on a part, B has
taken X. The other draft remains readable but cannot be reviewed. -/
theorem takenName :
    let t := install both right
    EntryOn.proposals "A" "hash" [left] ∈ t.trail ∧ pending view t "A" = [] := by
  dsimp only
  constructor
  · simp [install,both,firstSave]
  · have x : "X" ∈ used ⟨install both right⟩ := by
      simp [used,Ledger.splits,install,replace,both,firstSave,startSave,a,b,typedRow,right,draft,part,child]
    have gone : left ∉ pending view (install both right) "A" :=
      superseded (a := part "X" 0 (3/4)) (by simp [left,draft]) x
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨⟨ds,inTrail,mem⟩,_⟩ := pendingOnly hp
    simp [install,both,firstSave,startSave,report,view] at inTrail
    subst ds
    exact gone (List.mem_singleton.mp mem ▸ hp)
end
end DarkTower.WarMachine.SituatedNextMove.SharedName
