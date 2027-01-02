import DarkTower.WarMachine.SituatedSplitOrder
import DarkTower.WarMachine.WholeClickRuntime
namespace DarkTower.WarMachine.LifecycleSplit.Example.Refusal
open LifecycleClick hiding answer
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults
open scoped Classical
noncomputable section

def denied := apply view refusedOnList (.askSplit "initial") (.noneFits "no fit" "author" view.textHash)
def sent := SituatedMove.step view denied (.writePattern "initial") (.supply [.newPattern splitDraft])
def mark : EntryOn Bool := .lengthReached 4 false false [.written "initial" view.textHash (key q)] false
def rejoined := appendPassive sent.1 mark
def drafted := apply sent.2 rejoined (.askSplit "initial") (.proposals [offeredDraft])
def answer := {offeredDraft with review := plan.review,parts := [{a with share := 3/4},{b with share := 2/3}]}
def accepted := apply sent.2 drafted (.splitBy "initial" offeredDraft.name) (.review answer)

theorem noFit : denied = {refusedOnList with trail := refusedOnList.trail ++
    [.noneFits "initial" view.textHash "author" "no fit"]} := by
  simp [denied,apply,show ∃ r, r.hole.id = "initial" ∧ askNow view refusedOnList r from
    ⟨parent,rfl,askOnList, by simp [pending,refusalOnList.1],by simp [needsWrite,refusalOnList.1,parent,LifecycleStart.row],by simp [refusalOnList.1]⟩]

theorem wrote : sent.2 = writtenView ∧ sent.1 = {denied with trail := denied.trail ++
    [.written "initial" view.textHash [(key q,"writer")]]} := by
  have ok : usable view denied "initial" splitDraft := by
    simp [noFit,usable,copied,splitDraft,samples,sampleParts,keys,q,pattern,parent,LifecycleStart.row,refusalOnList.1,refusalOnList.2.1,
      LifecycleStart.start,answered,refused,narrowPattern,patternOn,note,citation,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,oneView]
  have free := ok.2.2.2.2
  simp [sent,SituatedMove.step,publish,drafts,additions,apply,supplyTrail,copies,free,ok,writtenView]
  rfl

theorem draftedCurrent : drafted.current = none := by
  rw [drafted,WholeClick.applyCurrent,rejoined,show (appendPassive sent.1 mark).current = sent.1.current from rfl,
    wrote.2,noFit]
  change refusedOnList.current = none
  rw [refusedOnList,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
  simp only [listedStart,resumeOn]
  split <;> rfl

theorem requestAgain : askNow sent.2 sent.1 parent := by
  rw [wrote.1,wrote.2,noFit]
  refine ⟨?_,?_,?_,by simp [refusalOnList.1,parent,LifecycleStart.row,writtenView]⟩
  · have old := askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])
    have keep : narrow writtenView refusedOnList parent ≠ [] := by
      simp [narrow,refusalOnList.1,refusalOnList.2.1,conditions,JudgedList.goals,
        parent,LifecycleStart.row,LifecycleStart.start,narrowPattern,patternOn,view,writtenView,oneView,leavesOut,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,finish,LifecycleHoleContext.contextOf,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.disjoint_left]
    refine .inl ⟨⟨old.1.1,old.1.2.1,old.1.2.2.1,old.1.2.2.2.1,.inl ?_⟩,?_⟩
    · simpa [narrow,refusalOnList.1,finish] using keep
    · simpa [refusalOnList.1,parentStatement,writtenView] using old.2
  · simp [pending,refusalOnList.1]
  · simp [needsWrite,writtenView,parent,LifecycleStart.row,refusalOnList.1]

theorem requestResumed : askNow sent.2 rejoined parent := by
  have quiet : Passive mark := .inr (.inl ⟨_,_,_,_,_,rfl⟩)
  have old := requestAgain
  refine ⟨?_,?_,?_,?_⟩
  · simp only [rejoined,canAsk,listedAsk,passiveWorker _ _ _ quiet,
      passiveNarrow _ _ _ quiet,passiveParts _ _ _ quiet,passiveParent _ _ quiet,passiveSingleMiss _ _ _ quiet]
    exact old.1
  · rw [rejoined,wrote.2,noFit]
    simp [pending,refusalOnList.1,appendPassive,mark]
  · exact (passiveNeeds _ _ quiet _ _).trans old.2.2.1
  · exact fun h => old.2.2.2 ((passiveClosed _ _ quiet _ _ _).mp h)

theorem batch : draftBatch sent.2 rejoined parent [offeredDraft] := by
  obtain ⟨_,ne,nd,ids,ok⟩ := draftFits
  refine ⟨requestResumed,ne,nd,ids,?_⟩
  intro p mem
  obtain ⟨name,id,un,unused,listed,valid⟩ := ok p mem
  rw [wrote.1,rejoined,wrote.2,noFit]
  refine ⟨name,id,un,?_,listed,?_⟩
  · simpa [reviewedName,appendPassive,mark] using unused
  refine {valid with available := ?_, parts := ?_, fitted := ?_}
  · simpa [availableParent,parentOn,parentStatement,refusalOnList.1,appendPassive,mark,namesPresent] using valid.available
  · intro part hp
    have old := valid.parts part hp
    rw [List.mem_singleton.mp mem] at *
    have empty : refusedOnList.splits = [] := by
      rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
      simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
    rcases (show part = _ ∨ part = _ from by simpa [offeredDraft] using hp) with rfl|rfl <;>
      simpa [empty,used,mentioned,a,b,Ledger.splits,refusalOnList.1,appendPassive,mark,note,citation,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row,narrowPattern,patternOn] using old
  · simpa [Fitted,splitFit,citedAt,sourceText,refusalText,refusalOnList.1,appendPassive,mark,show p = offeredDraft from List.mem_singleton.mp mem,offeredDraft,proposal,q,pattern] using valid.fitted

theorem pendingDraft : pending sent.2 drafted "initial" = [offeredDraft] := by
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
  exact pendingAfter batch

theorem refusedDraft : let s := apply sent.2 drafted (.splitBy "initial" offeredDraft.name) (.review {answer with assembly := "different"})
    s.mission = drafted.mission ∧ s.trail = drafted.trail ++ [.rejected (.splitBy "initial" offeredDraft.name)
      .wrongDraft (.review {answer with assembly := "different"})] := by
  have ok := requestResumed.1
  have ready : canAsk sent.2 drafted parent := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
    rw [wrote.1,rejoined,wrote.2,noFit] at ok ⊢
    simp [canAsk,listedAsk,workerReady,canFill,parent,LifecycleStart.row,parentStatement,narrow,refusalOnList.1,appendPassive,mark,singleMiss] at ok ⊢
    exact ok
  simp [apply,reviewReply,pendingDraft,show ∃ r, r.hole.id = "initial" ∧ canAsk sent.2 drafted r from
    ⟨parent,rfl,ready⟩,Proposal.draft,answer,offeredDraft,proposal,plan]

theorem ready : canAsk sent.2 drafted parent := by
  have ok := requestResumed.1
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
  rw [wrote.1,rejoined,wrote.2,noFit] at ok ⊢
  simp [canAsk,listedAsk,workerReady,canFill,parent,LifecycleStart.row,parentStatement,narrow,refusalOnList.1,appendPassive,mark,singleMiss] at ok ⊢
  exact ok

theorem validAnswer : accepts ⟨drafted⟩ answer := by
  have valid := (batch.2.2.2.2 offeredDraft (by simp)).2.2.2.2.2
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,rejoined,wrote.2,noFit] at *
  refine ⟨?_,?_,?_⟩
  · refine {valid with available := ?_, parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_}
    · simpa [availableParent,parentOn,parentStatement,refusalOnList.1,appendPassive,mark,namesPresent,answer] using valid.available
    · have h := valid.parts
      have empty : refusedOnList.splits = [] := by
        rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
        simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
      simp [answer,offeredDraft,a,b,used,empty,mentioned,Ledger.splits,refusalOnList.1,appendPassive,mark,note,citation,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row,
        narrowPattern,patternOn] at h ⊢
      exact h
    · intro v hv; cases v <;> simp [answer,a,b]
    · have saved : drafted = {rejoined with trail := rejoined.trail ++ [.proposals "initial" sent.2.textHash [offeredDraft]]} := by
        rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
      simpa [Fitted,splitFit,citedAt,sourceText,refusalText,refusalOnList.1,appendPassive,mark,answer,offeredDraft,a,b,
        saved,rejoined,wrote.2,noFit,q,pattern] using valid.fitted
    · simp [answer,a,b,BuiltOK]
    · simp [answer,a,b]
    · apply noSpare
      · have empty : refusedOnList.splits = [] := by
          rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
          simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
        simp [reservedNames,appendPassive,empty]
      · simp [rowFacts,refusalOnList.2.1,appendPassive,answer,a,b,LifecycleStart.start,LifecycleStart.row,conditions,JudgedList.goals]
  · simp [approved,reviewed,patternName,pattern,LifecycleFirstFit.proposal,answer,offeredDraft,proposal,plan,whole,
      LifecycleStart.row, LifecycleStart.Example.single,a,b,ballot,reading,voteOK,observedBy,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional,fromList,parent,q,input]
  · norm_num [after,before,answer,plan,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem installed : accepted = (split ⟨drafted⟩ answer).saved := by
  have listed : listedSplit sent.2 answer := (batch.2.2.2.2 offeredDraft (by simp)).2.2.2.2.1
  have same : answer.draft = offeredDraft := rfl
  simp [accepted,apply,reviewReply,pendingDraft,show ∃ r, r.hole.id = "initial" ∧ canAsk sent.2 drafted r from
    ⟨parent,rfl,ready⟩,same,listed,validAnswer]

theorem shared : askReply sent.2 sent.1 "initial" [offeredDraft,{offeredDraft with name := "second"}] =
    .rejected (.askSplit "initial") .sharedPartIds (.proposals [offeredDraft,{offeredDraft with name := "second"}]) := by
  simp [askReply,draftBatch,batchReason,draftIds,offeredDraft,a,b]

end
end DarkTower.WarMachine.LifecycleSplit.Example.Refusal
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

def ask := Action.askSplit "initial"
def review := Action.splitBy "initial" offeredDraft.name
def fit := VerdictOn.fit [(narrowPattern,"One fact",.fits)]
def typeIn := Action.typeHole "initial" (key narrowPattern)
def decline := VerdictOn.typing narrowPattern "One fact" "receipt" .inadequate {false} words
def findNone : VerdictOn Bool := .noneFits "no fit" "author" view.textHash
def writeOne := VerdictOn.supply [.newPattern splitDraft]
def splitPattern := pattern parent true Finset.univ
def newDraft := {splitDraft with pattern := splitPattern}
def proposed := {offeredDraft with fit := some (splitPattern,.fits),source := fun _ => .condition 0 0}
def proofReply := {answer with fit := some (splitPattern,.fits),source := fun _ => .condition 0 0}

def reply : ReplyOn Bool := fun s _ a => match a with
  | .fitRow _ => if s.trail.length = 1 then fit else findNone
  | .typeHole .. => decline
  | .askSplit _ => if s.trail.length = 2 then findNone else .proposals [proposed]
  | .writePattern _ => if s.trail.length = 3 then .supply [.newPattern newDraft] else .noAnswer "writer" "no other pattern"
  | .splitBy .. => .review proofReply
  | .attemptFill i => if i = "A" then LifecycleSplit.Example.pass LifecycleSplit.Example.a
      else LifecycleSplit.Example.pass LifecycleSplit.Example.b
  | _ => .nothing

theorem rowList : refusedOnList.mission = listedStart.mission ∧
    listedStart.mission.rows = [parent] ∧ listedStart.mission.wantOf "initial" = {true,false} := by
  rw [refusalOnList.2.1]
  simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.start,LifecycleStart.row]

theorem clearFit : fitsInHand view refusedOnList parent = [] := by
  have denied : narrowPattern.patternHash ∈ refused "initial" view.textHash refusedOnList := by
    simp [refusalOnList.1,refused,narrowPattern,patternOn,view,oneView,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row]
  unfold fitsInHand
  rw [refusalOnList.1]
  simp only [List.filterMap_cons,List.filterMap_nil]
  rw [if_neg]
  rintro ⟨p,h,_,good,_⟩
  have hash : p.patternHash = narrowPattern.patternHash := congrArg (fun z => z.cited.hash) h
  exact good (hash.symm ▸ denied)

theorem noOffer (t : SavedOn Bool) (c : ViewOn Bool) (eq : t.mission = refusedOnList.mission)
    (clear : fitsInHand c t parent = [])
    (ready : needsWrite "initial" c.textHash t.trail.reverse = false)
    (openWrite : ¬ closed t "initial" c.textHash .write) :
    actions c t = {.fitRow "initial",.stop} ∧ delivered t = false ∧ finish t = ∅ ∧
    SituatedMissionTrial.wanted t = Finset.univ ∧ SituatedHandOver.attempts c t = ∅ ∧
    SituatedFitRow.requests c t = oneSet := by
  have rows : t.mission.rows = [parent] := by rw [eq,rowList.1,rowList.2.1]
  have no : ¬settled t parent := by
    simp [settled,eq,rowList.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,
      LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have m : actions c t = {.fitRow "initial",.stop} := by
    rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg no,emptyOffer _ _ _ clear,show ¬ closed t parent.hole.id c.textHash .write from openWrite]
    simp [LifecycleHoleWork.CanWork,
      LifecycleClick.canFill,Available,parent,LifecycleStart.row,ready]
    exact Finset.pair_comm _ _
  refine ⟨m,by rw [delivered,rows]; simp [no,show parent.scope = .inScope from rfl],?_,?_,?_,?_⟩
  · simp [LifecycleClick.finish,eq,rowList.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
      LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  · rw [SituatedMissionTrial.wanted,rows,eq,rowList.1]
    simp [parent,LifecycleStart.row,rowList.2.2]
  · ext i; simp [SituatedHandOver.offered,m]
  · ext i; simp [SituatedFitRow.offered,m,oneSet]

theorem initialMove : WholeClick.plan listedStart view [] = .act (.fitRow "initial") [] [] := by
  apply WholeClick.askPlan
  · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,delivered,
      settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleStart.row,LifecycleStart.start,Finset.subset_iff]
  · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,actions,LifecycleClick.menu,
      offer,typingKeys,fullInHand,fitsInHand,needsWrite,settled,canFill,Available,LifecycleHoleWork.CanWork,LifecycleStart.row,
      LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,canAsk,listedAsk,workerReady,canFill,singleMiss,narrow,inHandParts,LifecycleStart.start,LifecycleStart.row]

theorem firstNote : onList = {listedStart with trail := [.conditions conditions,
    .fitted (note narrowPattern "One fact") .fits (some {false})]} := by
  have ok : conditions.issue input.text.contentHash = none := by
    simp [conditions,JudgedList.issue,JudgedList.goals]
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,ok,
      answered,refused]
  rw [onList]
  simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩,LifecycleSplit.Example.Refusal.narrowComparison]
  simp [listedStart,resumeOn,ok]

def duplicateFit : EntryOn Bool := .rejected (.fitRow "initial") .refusedBefore
    (.unjudged (citation narrowPattern) narrowPattern.fitter)
def repeated (n : ℕ) := {onList with trail := onList.trail ++ List.replicate n duplicateFit}

theorem fitAgain (n : ℕ) :
    apply view (repeated n) (.fitRow "initial") fit = repeated (n+1) := by
  have old : narrowPattern.patternHash ∈ answered "initial" view.textHash (repeated n) := by
    have first : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false})] := by
      rw [firstNote]
    rw [answered,List.mem_append]
    right
    apply List.mem_filterMap.mpr
    refine ⟨.fitted (note narrowPattern "One fact") .fits (some {false}),by simp [repeated,first],?_⟩
    rfl
  simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [refusedFitAgain _ _ _ _ old]
  simp [repeated,List.replicate_succ',duplicateFit]

def firstLength : EntryOn Bool :=
  .lengthReached 4 false false [.fitted "initial" view.textHash (key narrowPattern)] false

set_option maxHeartbeats 600000 in
theorem reasonedTail (es : List (EntryOn Bool)) (ps : WholeClick.Supply Bool)
    (quiet : ∀ a ∈ es, a = duplicateFit ∨ a = firstLength) :
    WholeClick.plan {onList with trail := onList.trail ++ es} view ps = .act ask
      [some ask,some (.fitRow "initial")] [] := by
  have ok : conditions.issue input.text.contentHash = none := by
    simp [conditions,JudgedList.issue,JudgedList.goals]
  have base : listedStart = {freshFor input conditions.goals with trail := [.conditions conditions]} := by
    simp [listedStart,resumeOn,ok]
  have first := firstNote
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,ok,
      answered,refused]
  have first : onList = {listedStart with trail := [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false})]} := by
    rw [onList]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩,LifecycleSplit.Example.Refusal.narrowComparison]
    simp [listedStart,resumeOn,ok]
  let t := {onList with trail := onList.trail ++ es}
  have trail : t.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false})] ++
      es := by rw [show t = {onList with trail := onList.trail ++ es} from rfl,first]
  have silent {m : Type} (f : EntryOn Bool → Option m) (a : f duplicateFit = none)
      (b : f firstLength = none) : es.filterMap f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    rcases quiet x hx with rfl|rfl <;> assumption
  have rows : t.mission.rows = [parent] := by change onList.mission.rows = _; rw [first]; exact rowList.2.1
  have whole : t.mission = listedStart.mission := by change onList.mission = _; rw [first]
  have blank : finish t = ∅ := by
    simp [finish,whole,base,conditions,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  have goal : t.mission.wantOf "initial" = {true,false} := by rw [whole,rowList.2.2]
  have history : judgments t.trail = [] := by
    simp only [trail,judgments,List.filterMap_append]
    rw [silent _ rfl rfl]; rfl
  have denied : refused "initial" view.textHash t = [] := by
    simp only [refused,trail,List.filterMap_append]
    rw [silent _ rfl rfl]; rfl
  have held : heldFit view t "initial" narrowPattern "One fact" := by
    exact ⟨named.1,⟨narrowPattern.judge,.fits,some {false},by simp [trail],⟨rfl,rfl⟩,by simp [mayJudge,writtenBy,trail,view,oneView,samples]; intro x h; rcases quiet x h with rfl|rfl <;> rfl⟩,by rw [denied]; simp⟩
  have eligible : LifecycleFirstFit.EligibleIndex view.text t.mission (judgments t.trail)
      (LifecycleClick.single narrowPattern) (only narrowPattern) parent := by
    rw [whole,history]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        narrowPattern,patternOn]
    · intro u hu _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hu))).elim
  have row : ¬settled t parent := by
    unfold settled
    rw [whole]
    have h := (askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).1.2.2.2.1
    unfold settled at h
    rw [refusalOnList.2.1] at h
    exact h
  have eq : fitsInHand view t parent = [key narrowPattern] := by
    unfold fitsInHand
    rw [trail,List.filterMap_append]
    simp only [List.filterMap_cons,List.filterMap_nil]
    have okFit : ∃ p : LifecyclePatternInput.FittedPattern Bool, note p (note narrowPattern "One fact").statement
        (note narrowPattern "One fact").judge (note narrowPattern "One fact").judgment = note narrowPattern "One fact" ∧
        listedPattern view parent.hole.id p ∧ p.patternHash ∉ refused parent.hole.id view.textHash t ∧
        LifecycleFirstFit.EligibleIndex view.text t.mission (judgments t.trail) (LifecycleClick.single p) (only p) parent :=
      ⟨narrowPattern,rfl,held.1,held.2.2,eligible⟩
    rw [trail] at okFit
    rw [if_pos okFit]
    rw [if_pos (show (note narrowPattern "One fact").positive ∧ mayJudge view t (note narrowPattern "One fact").cited.hash (note narrowPattern "One fact").judge from ⟨⟨rfl,rfl⟩,by simp [mayJudge,writtenBy,trail,view,oneView,samples]; intro x h; rcases quiet x h with rfl|rfl <;> rfl⟩)]
    rw [List.filterMap_eq_nil_iff.mpr]
    · rfl
    · intro a ha
      rcases quiet a ha with rfl|rfl <;> rfl
  have openRow : delivered t = false := by rw [delivered,rows]; simp [row,show parent.scope = .inScope from rfl]
  have need : needsWrite "initial" view.textHash t.trail.reverse = false := by
    rw [trail,List.reverse_append]
    have q : ∀ a ∈ es.reverse, a = duplicateFit ∨ a = firstLength :=
      fun x hx => quiet x (List.mem_reverse.mp hx)
    clear quiet
    generalize es.reverse = xs at q ⊢
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      rw [List.cons_append]
      have rest := ih (fun x hx => q x (by simp [hx]))
      rcases q h (by simp) with rfl|rfl <;> exact rest
  have narrowNow : inHandParts view t parent =
      [(note narrowPattern "One fact",{true})] := by
    unfold inHandParts
    rw [trail,eq,List.filterMap_append]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [List.filterMap_eq_nil_iff.mpr,List.append_nil]
    · have want : owed t parent = {true,false} := by
        rw [owed,blank,show parent.hole.id = "initial" from rfl,goal,Finset.sdiff_empty]
      rw [want,if_pos]
      · rfl
      · exact ⟨List.mem_singleton_self _,rfl,rfl,⟨rfl,rfl⟩,by decide,by decide⟩
    · intro a ha
      rcases quiet a ha with rfl|rfl <;> rfl
  have entry : askNow view t parent := by
    refine ⟨.inl ⟨⟨by simp [rows],rfl,rfl,row,.inr (by simp [narrowNow])⟩,
      ⟨⟨by simp [rows],rfl⟩,by simp [parent,LifecycleStart.row],rfl,rfl⟩,conditions,?_,?_,?_⟩,?_,need,by simp [trail]; intro x w h; rcases quiet _ h with h|h <;> cases h⟩
    · simp [parentStatement,trail,parent,LifecycleStart.row,conditions]
    · exact ok
    · rw [whole]; rfl
    · simp [pending,trail]
      intro x h
      rcases quiet x h with rfl|rfl <;> rfl
  have extra : SituatedNextMove.extra view t = [Sum.inl "initial"] := by
    rw [SituatedNextMove.extra,rows]
    simp only [List.flatMap_cons,if_pos entry,List.flatMap_nil,List.append_nil]; rfl
  have no : ¬fullInHand view t parent := by
    rintro ⟨f,comparison,mem,_,_,_,_,full⟩
    rw [trail] at mem
    rcases List.mem_append.mp mem with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or] at h
      cases h
      rw [owed,blank,show parent.hole.id = "initial" from rfl,goal] at full
      exact (by decide : ¬ ({true,false} : Finset Bool) ⊆ {true}) full
    · rcases quiet _ h with h|h <;> cases h
  have work := eligible.work ""
  rw [rows] at work
  have noFill : ¬canFill t parent parent.hole.id := by simp [canFill,parent,LifecycleStart.row]
  have menu : offer view t parent = [.fitRow "initial"] := by
    rw [offer,(typingKeysEmpty _ _ _).mpr no,if_neg no,if_neg (show ¬closed t parent.hole.id view.textHash .write by simp [trail]; intro x w h; rcases quiet _ h with h|h <;> cases h)]
    rw [show parent.hole.id = "initial" from rfl,need]; rfl
  have order : SituatedNextMove.ordered view t = [ask,.fitRow "initial"] := by
    rw [SituatedNextMove.ordered,rows,extra]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg row,if_pos work,if_neg noFill,menu]
    rfl
  have cat : SituatedMove.catalogue view t ps = .inr [] := by
    simp [SituatedMove.catalogue,SituatedMove.names,order,SituatedMove.naming,ask,SituatedMove.scan]
  have m : actions view t = {.fitRow "initial",.stop} := by
    rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg row,if_pos work,if_neg noFill,menu]
    ext x; simp; tauto
  have none : SituatedHandOver.attempts view t = ∅ := by ext i; simp [SituatedHandOver.offered,m]
  have requests : SituatedFitRow.requests view t = {"initial"} := by ext i; simp [SituatedFitRow.offered,m]
  have fresh : SituatedSplitRow.typingChance t "initial" = SituatedHandOver.added := by
    apply SituatedSplitRow.fresh
    · simp [trail]
      intro q o p b ids a h
      rcases quiet _ h with h|h <;> cases h
    · simp [trail]
      intro b a d j k w _ h
      rcases quiet _ h with h|h <;> cases h
  exact narrowChoice view t narrowPattern ps cat openRow none (by simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]) fresh blank extra requests order

theorem reasoned (n : ℕ) (ps : WholeClick.Supply Bool) :
    WholeClick.plan (repeated n) view ps = .act ask [some ask,some (.fitRow "initial")] [] :=
  reasonedTail _ _ (fun _ h => .inl (List.eq_of_mem_replicate h))

theorem narrowMenu (s : SavedOn Bool) (v : ViewOn Bool)
    (same : s.mission = listedStart.mission) (no : ¬fullInHand v s parent)
    (openWrite : ¬ closed s "initial" v.textHash .write) :
    actions v s = {if needsWrite "initial" v.textHash s.trail.reverse then
      .writePattern "initial" else .fitRow "initial",.stop} ∧ delivered s = false ∧ finish s = ∅ := by
  have rows : s.mission.rows = [parent] := by rw [same,rowList.2.1]
  have idle : ¬settled s parent := by
    simp [settled,same,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,
      LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  refine ⟨?_,by rw [delivered,rows]; simp [idle,show parent.scope = .inScope from rfl],?_⟩
  · rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg idle,offer,(typingKeysEmpty _ _ _).mpr no,
      if_neg no,show ¬ closed s parent.hole.id v.textHash .write from openWrite]
    simp [LifecycleHoleWork.CanWork,LifecycleClick.canFill,Available,parent,LifecycleStart.row]
    exact Finset.pair_comm _ _
  · simp [LifecycleClick.finish,same,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
      LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]

theorem onlyNarrow (s : SavedOn Bool) (v : ViewOn Bool)
    (same : s.mission = listedStart.mission) (notes : ∀ f comparison, EntryOn.fitted f .fits comparison ∈ s.trail →
      f = note narrowPattern "One fact") :
    ¬ fullInHand v s parent := by
  rintro ⟨f,comparison,mem,_,_,_,_,full⟩
  rw [notes _ _ mem,owed,show parent.hole.id = "initial" from rfl,same,rowList.2.2] at full
  have empty : finish s = ∅ := by
    simp [finish,same,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
      LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  rw [empty] at full
  exact (by decide : ¬ ({true,false} : Finset Bool) \ ∅ ⊆ {true}) full

def askedOnce := apply view onList ask findNone
def afterWriting := SituatedMove.step view askedOnce (.writePattern "initial") (.supply [.newPattern newDraft])
def afterDrafting := apply afterWriting.2 afterWriting.1 (.askSplit "initial") (.proposals [proposed])

theorem firstPart : askNow view onList parent := by
  have goal : onList.mission.wantOf "initial" = {true,false} := by rw [firstNote,rowList.2.2]
  have ok : conditions.issue input.text.contentHash = none := by simp [conditions,JudgedList.issue,JudgedList.goals]
  have hand : key narrowPattern ∈ fitsInHand view onList parent := by
    have named : heldFit view onList "initial" narrowPattern "One fact" := by
      simp [firstNote,heldFit,listedPattern,view,oneView,keys,narrowPattern,patternOn,refused,note,citation,samples]
    have e := oneEligible input true
    apply inHand _ named
    rw [firstNote]
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        narrowPattern,patternOn]
    · intro u hu _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp hu))).elim
  have old := askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])
  have same : onList.mission = refusedOnList.mission := by rw [firstNote,rowList.1]
  have openRow : ¬ settled onList parent := by unfold settled; rw [same]; exact old.1.2.2.2.1
  refine ⟨.inl ⟨⟨by rw [same]; exact old.1.1,rfl,rfl,openRow,.inr (.inl ?_)⟩,
    by rw [same]; exact old.2.1,conditions,?_,ok,?_⟩,?_,?_,?_⟩
  · have mem : (note narrowPattern "One fact",{true}) ∈ inHandParts view onList parent := by
      apply List.mem_filterMap.mpr
      refine ⟨.fitted (note narrowPattern "One fact") .fits (some {false}),by simp [firstNote],?_⟩
      have empty := (narrowMenu onList view (by rw [firstNote]) (onlyNarrow _ _ (by rw [firstNote])
        (by simp [firstNote])) (by simp [firstNote])).2.2
      dsimp only
      rw [owed,empty,show parent.hole.id = "initial" from rfl,goal,if_pos ⟨hand,rfl,rfl,⟨rfl,rfl⟩,by decide,by decide⟩]
      rfl
    exact List.ne_nil_of_mem mem
  · simp [firstNote,parentStatement,parent,LifecycleStart.row,conditions]
  · rw [same,rowList.1]; rfl
  · simp [pending,firstNote]
  · simp [firstNote,needsWrite]
  · simp [firstNote]

theorem negative : askedOnce = {onList with trail := onList.trail ++
    [.noneFits "initial" view.textHash "author" "no fit"]} := by
  simp [askedOnce,ask,findNone,apply,show ∃ r, r.hole.id = "initial" ∧ askNow view onList r from
    ⟨parent,rfl,firstPart⟩]

theorem writing : WholeClick.plan askedOnce view [narrowPattern] = .act (.writePattern "initial") [] [] := by
  have same : askedOnce.mission = listedStart.mission := by rw [negative,firstNote]
  have m := narrowMenu askedOnce view same (onlyNarrow _ _ same (by simp [negative,firstNote]))
    (by simp [negative,firstNote])
  apply WholeClick.writePlan _ _ _ _ m.2.1 _ (by simp [negative,firstNote])
  simpa [negative,firstNote,needsWrite] using m.1

theorem wrotePart : afterWriting.2 = writtenView ∧ afterWriting.1 = {askedOnce with trail :=
    askedOnce.trail ++ [.written "initial" view.textHash [(key splitPattern,"writer")]]} := by
  have ok : usable view askedOnce "initial" newDraft := by
    simp [negative,firstNote,usable,copied,newDraft,splitDraft,splitPattern,samples,sampleParts,keys,LifecycleSplit.Example.pattern,parent,LifecycleStart.row,
      listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,answered,refused,narrowPattern,
      patternOn,note,citation,view,oneView]
  have free := ok.2.2.2.2
  simp [afterWriting,SituatedMove.step,publish,drafts,additions,apply,supplyTrail,copies,free,ok,writtenView]
  exact ⟨rfl,rfl⟩

theorem asksAgain : askNow afterWriting.2 afterWriting.1 parent := by
  rw [wrotePart.1,wrotePart.2,negative,firstNote]
  have atFirst := firstPart.1.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])
  rw [firstNote] at atFirst
  have keyHere : key narrowPattern ∈ fitsInHand writtenView
      {listedStart with trail := [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false}),
        .noneFits "initial" view.textHash "author" "no fit",.written "initial" view.textHash [(key splitPattern,"writer")]]} parent := by
    have keyOld : key narrowPattern ∈ fitsInHand view onList parent := by
      have old := (firstPart.1.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).1.2.2.2.2.resolve_left
        (by simp [narrow,firstNote])
      have miss : ¬ singleMiss view onList parent := by
        simp [singleMiss,firstNote,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row]
      have old := old.resolve_right miss
      rw [firstNote] at old
      unfold inHandParts at old
      simp only [List.filterMap_cons,List.filterMap_nil] at old
      by_contra no
      rw [firstNote] at no
      apply old
      rw [if_neg (fun h => no h.1)]
    obtain ⟨p,z,eq,held,ok⟩ := (inHand_iff _ _ _ _).mp keyOld
    rw [← eq]
    apply inHand _ (q := z)
    · refine ⟨⟨held.1.1,held.1.2.1,?_⟩,?_,?_⟩
      · exact List.mem_cons_of_mem _ held.1.2.2
      · obtain ⟨j,d,comparison,mem,good⟩ := held.2.1
        rw [firstNote] at mem
        refine ⟨j,d,comparison,by simp at mem ⊢; exact mem,good.1,?_⟩
        have h := good.2
        rw [firstNote] at h
        have hash : p.patternHash = narrowPattern.patternHash := congrArg Prod.snd eq
        simp [mayJudge,writtenBy,listedWriter,writtenView,splitDraft,splitPattern,q,LifecycleSplit.Example.pattern,
          note,citation,hash,narrowPattern,patternOn,view,oneView,keys,samples,key]
      · simp [refused,writtenView]
    · simpa [firstNote,judgments,writtenView] using ok
  refine ⟨.inl ⟨⟨atFirst.1.1,rfl,rfl,atFirst.1.2.2.2.1,.inr (.inl ?_)⟩,
    atFirst.2.1,conditions,?_,?_,?_⟩,?_,?_,?_⟩
  · have owe : owed listedStart parent = {true,false} := by
      simp [owed,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row,
        finish,LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
    apply List.ne_nil_of_mem (a := (note narrowPattern "One fact",{true}))
    apply List.mem_filterMap.mpr
    refine ⟨.fitted (note narrowPattern "One fact") .fits (some {false}),by simp,?_⟩
    dsimp only
    rw [if_pos ⟨keyHere,rfl,rfl,⟨rfl,rfl⟩,by change (owed listedStart parent \ {true}).Nonempty; rw [owe]; decide,
        by change (owed listedStart parent ∩ {true}).Nonempty; rw [owe]; decide⟩]
    change some (note narrowPattern "One fact",owed listedStart parent ∩ {true}) = _
    rw [owe]
    rfl
  · simp [parentStatement,parent,LifecycleStart.row,conditions]
  · simp [writtenView,conditions,JudgedList.issue,JudgedList.goals]; rfl
  · rw [show parent.hole.id = "initial" from rfl,rowList.2.2]; rfl
  · simp [pending]
  · simp [needsWrite,writtenView,parent,LifecycleStart.row]
  · simp [parent,LifecycleStart.row,writtenView]

theorem afterWrite : WholeClick.plan afterWriting.1 afterWriting.2 [narrowPattern,splitPattern] =
    .act ask [some ask,some (.fitRow "initial")] [] := by
  have same : afterWriting.1.mission = listedStart.mission := by rw [wrotePart.2,negative,firstNote]
  have rows : afterWriting.1.mission.rows = [parent] := by rw [same,rowList.2.1]
  have m := narrowMenu _ afterWriting.2 same (onlyNarrow _ _ same (by simp [wrotePart.2,negative,firstNote]))
    (by simp [wrotePart.2,negative,firstNote])
  have ready : needsWrite "initial" afterWriting.2.textHash afterWriting.1.trail.reverse = false := by
    simp [wrotePart.2,wrotePart.1,negative,firstNote,needsWrite,writtenView]
  have menu : actions afterWriting.2 afterWriting.1 = {.fitRow "initial",.stop} := by simpa [ready] using m.1
  have extra : SituatedNextMove.extra afterWriting.2 afterWriting.1 = [Sum.inl "initial"] := by
    rw [SituatedNextMove.extra,rows]
    simp only [List.flatMap_cons,if_pos asksAgain,List.flatMap_nil,List.append_nil]; rfl
  have order : SituatedNextMove.ordered afterWriting.2 afterWriting.1 = [ask,.fitRow "initial"] := by
    have openRow := (asksAgain.1.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).1.2.2.2.1
    have no := onlyNarrow _ afterWriting.2 same (by simp [wrotePart.2,negative,firstNote])
    rw [SituatedNextMove.ordered,rows,extra]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg openRow,offer,(typingKeysEmpty _ _ _).mpr no,if_neg no]
    simp [wrotePart.2,negative,firstNote,parent,LifecycleStart.row,canFill,LifecycleHoleWork.CanWork,Available,
      listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,needsWrite,SituatedNextMove.beforeFit,
      SituatedNextMove.splitAction,ask]
  apply narrowChoice _ _ narrowPattern _ _ m.2.1 _ (by simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]) _ m.2.2 extra _ order
  · simp [SituatedMove.catalogue,SituatedMove.names,order,SituatedMove.naming,ask,SituatedMove.scan]
  · ext i; simp [SituatedHandOver.offered,menu]
  · apply SituatedSplitRow.fresh <;> simp [wrotePart.2,negative,firstNote]
  · ext i; simp [SituatedFitRow.offered,menu,show narrowPattern.rowId = "initial" from rfl]

theorem readyBatch : draftBatch afterWriting.2 afterWriting.1 parent [proposed] := by
  refine ⟨asksAgain,by simp,by simp,by simp [proposed,offeredDraft,a,b],?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  have ok := (draftFits.2.2.2.2 offeredDraft (by simp)).2.2.2.2.2
  rw [wrotePart.2,wrotePart.1,negative,firstNote]
  refine ⟨by decide,rfl,by simp [unreviewed,proposed,offeredDraft,LifecycleSplit.Example.Refusal.proposal,LifecycleSplit.Example.plan],
    by simp [reviewedName,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals],
    ⟨rfl,splitPattern,.fits,rfl,⟨rfl,rfl,List.mem_cons_self⟩,rfl⟩,?_⟩
  refine {ok with available := ?_, unique := ?_, parts := ?_, covers := ?_, fitted := ?_, names := ?_}
  · refine ⟨⟨parent,⟨by rw [rowList.2.1]; simp,rfl⟩,.inr ⟨rfl,conditions,rfl,?_,?_,parent.hole.place.reading,rfl,rfl⟩⟩,?_⟩
    · simp [conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row]
    · rw [show parent.hole.id = "initial" from rfl,rowList.2.2]; rfl
    · simp [namesPresent,rowList.2.1,parent,LifecycleStart.row]
  · rw [show listedStart.mission.rows = [parent] from rowList.2.1]; simp
  · intro part hp
    rcases (show part = _ ∨ part = _ from by simpa [proposed,offeredDraft] using hp) with rfl|rfl <;>
      simp [proposed,offeredDraft,a,b,used,mentioned,Ledger.splits,fromList,listedStart,resumeOn,conditions,
        JudgedList.issue,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,narrowPattern,patternOn,note,citation] <;>
      norm_num <;> decide
  · intro i hi; cases i <;> simp [proposed,offeredDraft,a,b]
  · refine ⟨splitPattern,.fits,rfl,rfl,⟨by simp [splitPattern,LifecycleSplit.Example.pattern],?_,rfl⟩,?_,?_⟩
    · intro i hi
      refine ⟨"Name",rfl,rfl,by simp [proposed,offeredDraft,fromList,LifecycleHoleContext.Filled],
        ⟨rfl,rfl,?_,by simp [splitPattern,LifecycleSplit.Example.pattern],by simp [splitPattern,LifecycleSplit.Example.pattern],by simp [splitPattern,LifecycleSplit.Example.pattern]⟩,
        rfl,?_,⟨⟨true,by simp [splitPattern,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _; exact (by decide : 0 < 4 ∧ 4 ≤ "Name".utf8ByteSize)
      · simp [listedStart,resumeOn,proposed,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleStart.start,conditions,
          JudgedList.issue,JudgedList.goals,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · intro i _
      cases i <;> simp [proposed,offeredDraft,a,b]
    · intro i _ _
      simp [splitPattern,LifecycleSplit.Example.pattern]
  · apply noSpare
    · simp [reservedNames,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
    · simp [rowFacts,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
        proposed,offeredDraft,a,b,LifecycleStart.start,parent,LifecycleStart.row]

theorem proposedTrail : afterDrafting.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {false}),
    .noneFits "initial" view.textHash "author" "no fit",.written "initial" view.textHash [(key splitPattern,"writer")],
    .proposals "initial" view.textHash [proposed]] := by
  rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.1,wrotePart.2,negative,firstNote]; rfl

theorem firstOpen : delivered afterDrafting = false := by
  have same : afterDrafting.mission = listedStart.mission := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
  have m := narrowMenu onList view (by rw [firstNote]) (onlyNarrow _ _ (by rw [firstNote]) (by simp [firstNote]))
    (by simp [firstNote])
  unfold delivered settled at m ⊢
  rw [same]
  exact m.2.1

/-- A new proposal is waiting. The ordinary request still has its
starting chance, so at length four it wins by the existing forecast. -/
theorem nextQuestion : WholeClick.plan afterDrafting afterWriting.2 [narrowPattern,splitPattern] =
    .act (.fitRow "initial") [] [] := by
  have same : afterDrafting.mission = listedStart.mission := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
  have rows : afterDrafting.mission.rows = [parent] := by rw [same,rowList.2.1]
  have m := narrowMenu _ afterWriting.2 same (onlyNarrow _ _ same (by simp [proposedTrail]))
    (by simp [proposedTrail])
  have menu : actions afterWriting.2 afterDrafting = {.fitRow "initial",.stop} := by
    simpa [proposedTrail,wrotePart.1,writtenView,needsWrite] using m.1
  have none : SituatedHandOver.attempts afterWriting.2 afterDrafting = ∅ := by
    ext i; simp [SituatedHandOver.offered,menu]
  have ordinary : SituatedFitRow.requests afterWriting.2 afterDrafting = oneSet := by
    ext i; simp [SituatedFitRow.offered,menu,oneSet]
  have cat : SituatedMove.catalogue afterWriting.2 afterDrafting [narrowPattern,splitPattern] = .inr [] := by
    have e : SituatedMove.names afterWriting.2 afterDrafting = [] := by
      cases h : SituatedMove.names afterWriting.2 afterDrafting with
      | nil => rfl
      | cons k ks =>
        have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at mem
    rw [SituatedMove.catalogue,e]; rfl
  have pendingHere : pending afterWriting.2 afterDrafting "initial" = [proposed] := by
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩]
    exact pendingAfter readyBatch
  have can : canAsk afterWriting.2 afterDrafting parent := by
    have old := asksAgain.1
    rw [wrotePart.2,negative,firstNote] at old
    rw [afterDrafting,apply,askReply,if_pos ⟨parent,rfl,readyBatch⟩,wrotePart.2,negative,firstNote]
    simp [canAsk,listedAsk,workerReady,canFill,parent,LifecycleStart.row,parentStatement,narrow,
      inHandParts,fitsInHand,refused,judgments,writtenBy,mayJudge,singleMiss] at old ⊢
    exact old
  have extra : SituatedNextMove.extra afterWriting.2 afterDrafting = [Sum.inr proposed] := by
    rw [SituatedNextMove.extra,rows]
    have ready : needsWrite parent.hole.id afterWriting.2.textHash afterDrafting.trail.reverse = false := by
      simp [proposedTrail,wrotePart.1,writtenView,needsWrite,parent,LifecycleStart.row]
    have no : ¬askNow afterWriting.2 afterDrafting parent := by simp [askNow,show parent.hole.id = "initial" from rfl,pendingHere]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg no,if_pos (And.intro can ready)]
    rw [show parent.hole.id = "initial" from rfl,pendingHere]
    rfl
  have q : SituatedSplitRow.typingChance afterDrafting "initial" = 1/4 := by
    rw [SituatedSplitRow.fresh _ _ (by simp [proposedTrail]) (by simp [proposedTrail])]
    norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.passing,
      SituatedTypingChoice.Forecast.adequateValue,provisional,LifecycleTurn.Examples.instrument]
  have wanted : SituatedMissionTrial.wanted afterDrafting = Finset.univ := by
    rw [SituatedMissionTrial.wanted,rows,same]
    simp [parent,LifecycleStart.row,rowList.2.2]
  let item : SituatedSplitRow.Candidate Bool := .inr proposed
  have planOK : SituatedSplitRow.readyEntry afterDrafting item := by
    have ok := (readyBatch.2.2.2.2 proposed (by simp)).2.2.2.2.2.shares
    unfold SituatedSplitRow.readyEntry item
    simpa [sharesMatch,prior,same,wrotePart.2,negative,firstNote] using ok
  apply pickedBy _ _ item _ cat firstOpen none extra ordinary rfl planOK m.2.2
    (request item) (choice item) (fun k => (entries item k).symm)
  rw [wanted]
  apply lowerRequest _ _ (requestFull _ _ _ none (by simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]) q (by rw [same,rowList.2.2]))
  intro z
  have free : SituatedSplitRow.simple afterDrafting (items item) := by
    simp [SituatedSplitRow.simple,SituatedHandOver.free,rows,items,item,proposed,offeredDraft,Example.Refusal.proposal,
      SituatedSplitRow.flatPart,fromList,parent,LifecycleStart.row,a,b]
  rw [choiceDist _ _ _ none free]
  have h := SituatedSplitRow.Example.masses _ rfl SituatedSplitRow.Example.noParent.1 z
  have flat : SituatedSplitRow.flatPart SituatedSplitRow.Example.named := by
    simp [SituatedSplitRow.flatPart,SituatedSplitRow.Example.named,SituatedSplitRow.Example.r,LifecycleStart.row,a,b]
  have ok : SituatedSplitRow.flatPart proposed := by
    simp [SituatedSplitRow.flatPart,proposed,offeredDraft,Example.Refusal.proposal,fromList,parent,LifecycleStart.row,a,b]
  simp only [SituatedSplitRow.chanceFor,item,SituatedSplitRow.forecast,SituatedSplitRow.Example.refusedIdle _ _ _ none,
    SituatedSplitRow.Example.refusedIdle _ _ _ SituatedSplitRow.Example.noParent.1,SituatedSplitRow.accepted,if_pos flat,if_pos ok] at h ⊢
  rw [show afterDrafting.current = Option.none from by
    unfold afterDrafting
    rw [WholeClick.applyCurrent]
    change askedOnce.current = _
    rw [askedOnce,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
    rfl]
  exact h

theorem questionPlan (s : SavedOn Bool) (v : ViewOn Bool) (ps : Supply Bool)
    (extra : SituatedNextMove.extra v s = [Sum.inl "initial"])
    (eq : s.mission = refusedOnList.mission)
    (clear : fitsInHand v s parent = [])
    (ready : needsWrite "initial" v.textHash s.trail.reverse = false)
    (low : typingBelief s "initial" = 1/10)
    (openWrite : ¬ closed s "initial" v.textHash .write) :
    WholeClick.plan s v ps = .act ask [] [] := by
  obtain ⟨m,openRow,fixed,wants,none,ordinary⟩ := noOffer s v eq clear ready openWrite
  have cat : SituatedMove.catalogue v s ps = .inr [] := by
    have e : SituatedMove.names v s = [] := by
      cases h : SituatedMove.names v s with
      | nil => rfl
      | cons k ks =>
        have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [m] at mem
    rw [SituatedMove.catalogue,e]; rfl
  have facts : s.mission.wantOf "initial" = {true,false} := by rw [eq,rowList.1,rowList.2.2]
  have q : SituatedSplitRow.typingChance s "initial" = 9/100 := by
    simp only [SituatedSplitRow.typingChance,SituatedFitRow.requestChance,SituatedHandOver.requestChance,low]
    norm_num [SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.adequateValue,
      SituatedTypingChoice.Forecast.passing,SituatedHandOver.bound]
  apply picked v s (.inl "initial") ps cat openRow none extra ordinary rfl trivial fixed wants facts q
    (by simp [SituatedSplitRow.simple,SituatedHandOver.free,items,eq,rowList.1,rowList.2.1,parent,LifecycleStart.row])
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost SituatedNoReturn.visibleCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),Finset.sum_pair (by decide +kernel)]
  norm_num [SituatedSplitRow.chanceFor,SituatedTypingChoice.Forecast.mix,SituatedHandOver.added,
    SituatedTypingChoice.Forecast.fresh,facts,factWeight,factBase,show (∅ : Fct) ≠ {true,false} by decide +kernel,
    show ({true} : Fct) ≠ {true,false} by decide +kernel,show ({false} : Fct) ≠ {true,false} by decide +kernel]
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 1/4/9) (by norm_num : (1:ℝ)/4/9 < 1/16)
  rw [Real.log_div one_ne_zero (by norm_num : (16:ℝ) ≠ 0),Real.log_one,show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/4),Real.log_two_gt_d9]

theorem low : typingBelief refusedOnList "initial" = 1/10 := by
  norm_num [typingBelief,refusalOnList.1,refusalOnList.2.1,listedStart,resumeOn,conditions,JudgedList.issue,
    JudgedList.goals,parent,LifecycleStart.row,LifecycleStart.start,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,narrowPattern,patternOn,provisional,LifecycleTurn.Examples.instrument]
  decide

theorem asks : WholeClick.plan refusedOnList view [narrowPattern] = .act ask [] [] := by
  apply questionPlan _ _ _ _ rfl clearFit (by simp [refusalOnList.1,needsWrite]) low (by simp [refusalOnList.1])
  have here : askNow view refusedOnList parent :=
    ⟨askOnList,by simp [pending,refusalOnList.1],by simp [needsWrite,refusalOnList.1,parent,LifecycleStart.row],by simp [refusalOnList.1]⟩
  rw [SituatedNextMove.extra,show refusedOnList.mission.rows = [parent] by rw [rowList.1,rowList.2.1]]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos here]
  rfl

theorem continued (t : SavedOn Bool) (v : ViewOn Bool)
    (same : t.mission = refusedOnList.mission) (pin : v.textHash = view.textHash)
    (trail : t.trail = refusedOnList.trail ++
      [.noneFits "initial" view.textHash "author" "no fit",.written "initial" view.textHash [(key q,"writer")]] ∨
      t.trail = refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
        .written "initial" view.textHash [(key q,"writer")],mark,.proposals "initial" view.textHash [offeredDraft]]) :
    fitsInHand v t parent = [] ∧ needsWrite "initial" v.textHash t.trail.reverse = false ∧
    typingBelief t "initial" = 1/10 := by
  have denied : narrowPattern.patternHash ∈ refused "initial" v.textHash t := by
    rcases trail with h|h <;> simp [h,pin,refusalOnList.1,refused,narrowPattern,patternOn,view,oneView,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row]
  refine ⟨?_,?_,?_⟩
  · unfold fitsInHand
    rcases trail with h|h <;> rw [h,refusalOnList.1] <;> simp only [List.cons_append,List.nil_append,List.filterMap_cons,List.filterMap_nil,mark] <;> rw [if_neg]
    all_goals rintro ⟨p,h,_,good,_⟩
    all_goals have hash : p.patternHash = narrowPattern.patternHash := congrArg (fun z => z.cited.hash) h
    all_goals exact good (hash.symm ▸ denied)
  · rcases trail with h|h <;> simp [h,pin,mark,needsWrite]
  · have eq : typingBelief t "initial" = typingBelief refusedOnList "initial" := by
      rcases trail with h|h <;> simp [typingBelief,h,same,mark]
    exact eq.trans low

theorem hasWritten : sent.1.mission = refusedOnList.mission ∧
    sent.1.trail = refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
      .written "initial" view.textHash [(key q,"writer")]] := by
  rw [wrote.2,noFit]; simp

theorem questionAgain : WholeClick.plan sent.1 sent.2 [narrowPattern,q] = .act ask [] [] := by
  obtain ⟨clear,write,q⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
  apply questionPlan _ _ _ _ hasWritten.1 clear write q (by simp [wrote.2,noFit,refusalOnList.1])
  rw [SituatedNextMove.extra,show sent.1.mission.rows = [parent] by rw [hasWritten.1,rowList.1,rowList.2.1]]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos requestAgain]
  rfl

theorem writePlan : WholeClick.plan denied view [narrowPattern] = .act (.writePattern "initial") [] [] := by
  have clear : fitsInHand view denied parent = [] := by
    have deny : narrowPattern.patternHash ∈ refused "initial" view.textHash denied := by
      simp [noFit,refusalOnList.1,refused,narrowPattern,patternOn,view,oneView,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row]
    unfold fitsInHand
    rw [noFit,refusalOnList.1]
    simp only [List.cons_append,List.nil_append,List.filterMap_cons,List.filterMap_nil]
    rw [if_neg]
    rintro ⟨p,h,_,good,_⟩
    have hash : p.patternHash = narrowPattern.patternHash := congrArg (fun z => z.cited.hash) h
    rw [LifecycleSplit.Example.Refusal.noFit,refusalOnList.1] at deny
    exact good (hash.symm ▸ deny)
  have openRow : ¬settled denied parent := by
    rw [LifecycleSplit.Example.Refusal.noFit]
    exact (askOnList.resolve_right (by simp [workerReady,canFill,parent,LifecycleStart.row])).1.2.2.2.1
  have rows : denied.mission.rows = [parent] := by rw [LifecycleSplit.Example.Refusal.noFit]; exact congrArg (·.rows) rowList.1 |>.trans rowList.2.1
  apply WholeClick.writePlan _ _ _ _ (by rw [delivered,rows]; simp [openRow,show parent.scope = .inScope from rfl]) _ (by simp [noFit,refusalOnList.1])
  rw [actions,LifecycleClick.menu,rows]
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg openRow,emptyOffer _ _ _ clear,show ¬ closed denied parent.hole.id view.textHash .write by simp [noFit,refusalOnList.1]]
  simp [LifecycleHoleWork.CanWork,canFill,Available,parent,LifecycleStart.row,LifecycleSplit.Example.Refusal.noFit,needsWrite]
  exact Finset.pair_comm _ _

theorem afterDraft : drafted.mission = refusedOnList.mission ∧ drafted.trail =
    refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
      .written "initial" view.textHash [(key q,"writer")],mark,.proposals "initial" view.textHash [offeredDraft]] := by
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,wrote.1]
  simp [rejoined,appendPassive,hasWritten.1,hasWritten.2,writtenView]

theorem reviewPlan : WholeClick.plan drafted sent.2 [narrowPattern,q] = .act review [] [] := by
  obtain ⟨clear,write,q'⟩ := continued drafted sent.2 afterDraft.1 (by rw [wrote.1]; rfl) (.inr afterDraft.2)
  obtain ⟨m,openRow,fixed,wants,none,ordinary⟩ := noOffer drafted sent.2 afterDraft.1 clear write (by simp [afterDraft.2,refusalOnList.1,mark])
  have cat : SituatedMove.catalogue sent.2 drafted [narrowPattern,q] = .inr [] := by
    have e : SituatedMove.names sent.2 drafted = [] := by
      cases h : SituatedMove.names sent.2 drafted with
      | nil => rfl
      | cons k ks =>
        have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [m] at mem
    rw [SituatedMove.catalogue,e]; rfl
  have facts : drafted.mission.wantOf "initial" = {true,false} := by rw [afterDraft.1,rowList.1,rowList.2.2]
  have low : SituatedSplitRow.typingChance drafted "initial" = 9/100 := by
    simp only [SituatedSplitRow.typingChance,SituatedFitRow.requestChance,SituatedHandOver.requestChance,q']
    norm_num [SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.adequateValue,
      SituatedTypingChoice.Forecast.passing,SituatedHandOver.bound]
  have extra : SituatedNextMove.extra sent.2 drafted = [Sum.inr offeredDraft] := by
    rw [SituatedNextMove.extra,show drafted.mission.rows = [parent] by rw [afterDraft.1,rowList.1,rowList.2.1]]
    have p : pending sent.2 drafted parent.hole.id = [offeredDraft] := pendingDraft
    have no : ¬askNow sent.2 drafted parent := by simp [askNow,p]
    have ok : canAsk sent.2 drafted parent ∧ needsWrite parent.hole.id sent.2.textHash drafted.trail.reverse = false :=
      ⟨ready,write⟩
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg no,if_pos ok,p]
    rfl
  have ok : SituatedSplitRow.readyEntry drafted (.inr offeredDraft) := by
    change SituatedSplitRow.sharesMatch drafted offeredDraft
    rw [SituatedSplitRow.sharesMatch,LifecycleSplit.sharesMatch,storedPrior,show drafted.mission.rows = [parent] by rw [afterDraft.1,rowList.1,rowList.2.1]]
    norm_num [offeredDraft,a,b,SituatedSplitRow.parent,before,parent,fromList,LifecycleStart.row]
    simp
  apply picked sent.2 drafted (.inr offeredDraft) _ cat openRow none extra ordinary rfl ok fixed wants facts low
    (by simp [SituatedSplitRow.simple,SituatedHandOver.free,items,afterDraft.1,rowList.1,rowList.2.1,offeredDraft,
      Example.Refusal.proposal,SituatedSplitRow.flatPart,fromList,parent,LifecycleStart.row,a,b])
  apply splitCost
  intro z
  have forecast := SituatedSplitRow.Example.masses _ rfl SituatedSplitRow.Example.noParent.1 z
  have flat : SituatedSplitRow.flatPart SituatedSplitRow.Example.named := by
    simp [SituatedSplitRow.flatPart,SituatedSplitRow.Example.named,SituatedSplitRow.Example.r,LifecycleStart.row,a,b]
  have easy : SituatedSplitRow.flatPart offeredDraft := by
    simp [SituatedSplitRow.flatPart,offeredDraft,Example.Refusal.proposal,fromList,parent,LifecycleStart.row,a,b]
  simp only [SituatedSplitRow.chanceFor,SituatedSplitRow.forecast,SituatedSplitRow.Example.refusedIdle _ _ _ none,
    SituatedSplitRow.Example.refusedIdle _ _ _ SituatedSplitRow.Example.noParent.1,SituatedSplitRow.accepted,if_pos flat,if_pos easy] at forecast ⊢
  rw [show drafted.current = Option.none from by
    unfold drafted
    rw [WholeClick.applyCurrent]
    change Example.Refusal.denied.current = _
    rw [Example.Refusal.denied,WholeClick.applyCurrent,refusedOnList,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
    rfl]
  exact forecast

theorem attemptOrder : (direct (27/28)).expectedFreeEnergy LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 <
    (direct (18/19)).expectedFreeEnergy LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 := by
  rw [attemptScore,attemptScore,EReal.coe_lt_coe_iff]
  let a := attemptChance (18/19)
  let b := attemptChance (27/28)
  have lo : 0 < a ∧ a < b ∧ b < 1 ∧ b * (33/8) < (1-b) * 33 := by
    norm_num [a,b,attemptChance,clampBelief,SituatedTypingChoice.Forecast.passing]
  have tangent (u v k : ℝ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
      u * (Real.log (v*k) - Real.log (u*k)) ≤ v - u := by
    have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    rw [Real.log_mul hv.ne' hk.ne', Real.log_mul hu.ne' hk.ne',add_sub_add_right_eq_sub]
    simpa [mul_sub,mul_div_cancel₀ _ hu.ne'] using mul_le_mul_of_nonneg_left h hu.le
  obtain ⟨al,ab,bh,lt⟩ := lo
  have x := tangent a b (33/8) al (al.trans ab) (by norm_num)
  have y := tangent (1-a) (1-b) 33 (by linarith) (by linarith) (by norm_num)
  have r := Real.log_lt_log (show 0 < b*(33/8) by linarith) lt
  change b * _ + (1-b) * _ - _ < a * _ + (1-a) * _ - _
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr r)]

def tryA := Action.attemptFill "A"
def tryB := Action.attemptFill "B"
def partA := {a with share := 3/4}
def partB := {b with share := 2/3}
def filledA := apply sent.2 accepted tryA (LifecycleSplit.Example.pass a)
def filledB := apply sent.2 filledA tryB (LifecycleSplit.Example.pass b)

theorem fromTrail (s : SavedOn Bool) (r : Row) (e : EntryOn Bool)
    (h : e ∈ workerHistory s r) : e ∈ s.trail := by
  unfold workerHistory at h
  split at h
  · exact List.mem_reverse.mp (List.takeWhile_subset _ (List.mem_reverse.mp (List.mem_filter.mp h).1))
  · exact (List.mem_filter.mp h).1

theorem noEntries (s : SavedOn Bool) (v : ViewOn Bool) (ps : Supply Bool) (openRow : delivered s = false)
    (menu : ∀ a ∈ actions v s, (∀ i, a ≠ .fitRow i) ∧ (∀ i k, a ≠ .typeHole i k) ∧ (∀ i, a ≠ .writePattern i))
    (free : ∀ r ∈ s.mission.rows, ¬ canAsk v s r)
    (which : Action) (mem : which ∈ actions v s) (active : ∃ i, which = .attemptFill i)
    (base : s.current = none)
    (least : ∀ a ∈ actions v s, a ≠ which →
      ∀ p : Work v s, ∀ b : Work v s, p.val = which → b.val = a → G v s p < G v s b) :
    WholeClick.plan s v ps = .act which [] [] := by
  let ht : 2 ≤ 4 := by decide
  have plain := SituatedNextMove.noExtra v s free
  have no : SituatedMove.names v s = [] := by
    cases h : SituatedMove.names v s with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
      exact ((menu _ m).2.1 _ _ rfl).elim
  have table : SituatedMove.catalogue v s ps = .inr [] := by rw [SituatedMove.catalogue,no]; rfl
  let hand := SituatedMove.inHand v s ps [] table
  have empty : SituatedNextMove.additions v [] s ht hand = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a h
    have win := (SituatedNextMove.addition _ _ _ _ hand _).mp h
    have off := SituatedNextMove.planOffered _ _ _ _ hand win
    rw [SituatedNextMove.ordinaryMenu _ _ plain] at off
    rcases SituatedNextMove.planKind _ _ _ _ hand win plain with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (menu _ off).1 _ rfl
    · exact Fin.elim0 i
  have miss : SituatedNextMove.first (SituatedNextMove.ordered v s)
      (SituatedNextMove.additions v [] s ht hand) = none := by rw [empty]; simp [SituatedNextMove.first]
  have idle : which ≠ .stop := by obtain ⟨_,rfl⟩ := active; simp
  have only (a : Action) (h : a ∈ SituatedNextMove.holeTies v s) : a = which := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    have m := (Finset.mem_filter.mp b.property).1
    have h' := (Finset.mem_filter.mp hb).2
    have here : which ∈ SituatedNextMove.holeMenu v s := by
      simp only [SituatedNextMove.holeMenu,Finset.mem_filter,mem,true_and]
      exact .inr active
    have win := h' ⟨_,here⟩
    rw [SituatedNextMove.startingOrder _ _ _ _ base] at win
    by_contra ne
    exact not_lt_of_ge win (least _ m ne _ _ rfl rfl)
  obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty v s
  have hit : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.holeTies v s) = some which := by
    cases e : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.holeTies v s) with
    | none => exact (SituatedNextMove.firstMiss e (SituatedNextMove.covers v s mem idle)
        (only a ha ▸ ha)).elim
    | some a => exact congrArg some (only _ (SituatedNextMove.member e))
  rw [WholeClick.plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow table]
  change SituatedMove.move v s ht hand = _
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,miss,
    SituatedNextMove.handOver,hit,Option.getD_some,if_neg idle,SituatedNextMove.handChosen _ _ _ _ hand miss]
  rw [WholeClick.noTies _ _ (by simp),WholeClick.noTies _ _ (fun a ha b hb => (only a ha).trans (only b hb).symm)]
  simp [idle]

theorem readyParts : accepted.mission.rows = [child answer partA,child answer partB] ∧
    accepted.mission.wantOf "A" = {true} ∧ accepted.mission.wantOf "B" = {false} ∧ accepted.mission.stated.holds = ∅ := by
  have original : drafted.mission.rows = [parent] := by rw [afterDraft.1,rowList.1,rowList.2.1]
  have noRecord : drafted.splits = [] := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,rejoined,wrote.2, LifecycleSplit.Example.Refusal.noFit]
    simp only [appendPassive]
    rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  have openParts : ¬ LifecycleSplit.complete (install drafted answer) answer := by
    intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h partA (by simp [answer,partA])
    simp [install,replace,original,answer,offeredDraft,fromList,parent,LifecycleStart.row] at hr
    rcases hr with rfl|rfl
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,install,replace,answer,offeredDraft,fromList,
        parent,LifecycleStart.row,goals,child,a,b,afterDraft.1,rowList.1,listedStart,resumeOn,conditions,
        JudgedList.issue,JudgedList.goals,LifecycleStart.start] at ready
    · contradiction
  rw [installed,splitOpen _ _ validAnswer openParts (by simp [Ledger.splits,noRecord])]
  simp [install,replace,answer,offeredDraft,fromList,parent,LifecycleStart.row,goals,a,b,
    afterDraft.1,rowList.1,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
    partA,partB]

/- A review uses the submitted draft, including the old citation. Only
the row's current place moved. The saved batch is the one being reviewed. -/
namespace MovedDraft

def moved : LifecycleStart.StartInput :=
  {input with text := {input.text with source := {input.text.source with path := "elsewhere"}, receiptHash := "new"}}
def row := LifecycleStart.row moved
def resumed := refresh moved drafted

theorem resumedOn : LifecycleClick.resumeOn moved true (some drafted) (some conditions) = resumed := by
  simp [resumeOn,skimOnly,afterDraft.2,refusalOnList.1,resumed]

theorem rows : resumed.mission.rows = [row] := by
  change drafted.mission.rows.map (reanchor moved) = _
  rw [afterDraft.1,rowList.1,rowList.2.1]
  simp [parent,row,moved,input,LifecycleStart.row,LifecycleStart.Example.single,
    LifecycleStart.Example.text,reanchor]

theorem same : resumed.trail = drafted.trail ∧ resumed.splits = drafted.splits ∧
    resumed.mission.wantOf = drafted.mission.wantOf := ⟨rfl,rfl,rfl⟩

theorem onOffer :
    pending sent.2 resumed "initial" = [offeredDraft] ∧ canAsk sent.2 resumed row := by
  have h := LifecycleSplit.Example.Refusal.ready
  have old : drafted.mission.rows = [parent] := by rw [afterDraft.1,rowList.1,rowList.2.1]
  have clear : ¬ workerReady sent.2 drafted parent := by simp [workerReady,canFill,parent,LifecycleStart.row]
  have listed := h.resolve_right clear
  have listed' : listedAsk sent.2 resumed row := by
    have read : narrow sent.2 resumed row ≠ [] := by
      have word : narrow sent.2 drafted parent ≠ [] := by
        simp [narrow,mark,afterDraft.2,afterDraft.1,refusalOnList.1,refusalOnList.2.1,conditions,JudgedList.goals,
          parent,LifecycleStart.row,LifecycleStart.start,narrowPattern,patternOn,view,wrote.1,writtenView,oneView,leavesOut,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,finish,LifecycleHoleContext.contextOf,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.disjoint_left]
      have facts : finish resumed = finish drafted := refreshFacts moved drafted
      simpa only [narrow,same.1,facts,show row.hole.id = parent.hole.id from rfl] using word
    refine ⟨⟨by simp [rows],rfl,rfl,?_,.inl read⟩,?_,?_⟩
    · have eq : reanchor moved parent = row := by
        simp [parent,row,moved,input,LifecycleStart.row,LifecycleStart.Example.single,LifecycleStart.Example.text,reanchor]
      rw [← eq,show resumed = refresh moved drafted from rfl,refreshSettled]
      exact listed.1.2.2.2.1
    · simp [LifecycleHoleWork.CanWork,Available,rows,row,LifecycleStart.row]
    · simpa [parentStatement,same.1,same.2.2,row,parent,LifecycleStart.row,moved] using listed.2.2
  have present : availableParent resumed offeredDraft.parent := by
    obtain ⟨ls,statement,issue,eq⟩ := listed'.2.2
    have first : parentStatement resumed row = some conditions := by
      simp [parentStatement,same.1,afterDraft.2,refusalOnList.1,mark,row,LifecycleStart.row,moved,conditions]
    rw [first] at statement
    cases statement
    refine ⟨⟨row,⟨by simp [rows],rfl⟩,.inr
      ⟨rfl,conditions,first,issue,eq,parent.hole.place.reading,rfl,rfl⟩⟩,?_⟩
    simp [namesPresent,rows,row,LifecycleStart.row]
  have p : pending sent.2 resumed "initial" = pending sent.2 drafted "initial" := by
    have eq (i : String) : storedPrior resumed i = storedPrior drafted i := by
      have plain : chanceReading drafted = none := by simp [LifecycleSplit.Example.Refusal.draftedCurrent]
      have movedPlain : chanceReading resumed = none := plain
      exact (priorWithoutReading resumed i movedPlain).symm.trans
        ((refreshPrior moved drafted (.attemptFill i)).trans (priorWithoutReading drafted i plain))
    have ids : used ⟨resumed⟩ = used ⟨drafted⟩ := by
      simp [used,Ledger.splits,resumed,refresh,List.map_map,Function.comp_def,(reanchorFields moved _).1]
    rw [pendingDraft]
    simp only [pending,same.1,afterDraft.2,refusalOnList.1,mark,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.nil_append,List.append_nil]
    have fresh : ∀ a ∈ offeredDraft.parts, a.id ∉ used ⟨resumed⟩ := by
      rw [ids]
      have earlier := pendingDraft
      have mem : offeredDraft ∈ pending sent.2 drafted "initial" := by rw [earlier];simp
      exact ((pendingIff _ _ _ _).mp mem).2.2.2.1
    have can : sharesMatch resumed offeredDraft := by
      unfold sharesMatch
      rw [eq]
      exact ((pendingIff _ _ _ _).mp (by rw [pendingDraft];simp : offeredDraft ∈ pending sent.2 drafted "initial")).2.2.1
    simp [reviewedName,same.1,same.2.1,present,can,afterDraft.2,refusalOnList.1,mark,wrote.1,writtenView]
    have mem : offeredDraft ∈ pending sent.2 drafted "initial" := by rw [pendingDraft]; simp
    have history := ((pendingIff _ _ _ _).mp mem).2.1
    exact ⟨fun x h id name => history (.inl ⟨x,h,id,name⟩),fresh⟩
  refine ⟨p.trans pendingDraft,?_⟩
  exact .inl listed'

theorem valid : accepts ⟨resumed⟩ answer := by
  have old : drafted.mission.rows = [parent] := by rw [afterDraft.1,rowList.1,rowList.2.1]
  refine ⟨{validAnswer.1 with available := ?_, unique := ?_,parts := ?_,fitted := ?_,names := ?_},
    validAnswer.2.1,validAnswer.2.2⟩
  · have h := (onOffer.2.resolve_right (by simp [workerReady,canFill,row,LifecycleStart.row])).2.2
    have goals := h
    obtain ⟨ls,statement,issue,eq⟩ := goals
    have first : parentStatement resumed row = some conditions := by
      simp [parentStatement,same.1,afterDraft.2,refusalOnList.1,mark,row,LifecycleStart.row,moved,conditions]
    rw [first] at statement
    cases statement
    refine ⟨⟨row,⟨by simp [rows],rfl⟩,.inr
      ⟨rfl,conditions,first,issue,eq,parent.hole.place.reading,rfl,rfl⟩⟩,?_⟩
    simp [namesPresent,rows,row,LifecycleStart.row]
  · simp [rows]
  · have h := validAnswer.1.parts
    simpa [used,ancestor,Ledger.splits,rows,old,same.1,same.2.1,same.2.2,row,parent,LifecycleStart.row,moved] using h
  · have h := validAnswer.1.fitted
    have a : LifecyclePlanBoundary.creditedRows resumed.mission = [] := by
      simp [LifecyclePlanBoundary.creditedRows,rows,row,LifecycleStart.row,LifecycleHoleContext.Filled]
    have b : LifecyclePlanBoundary.creditedRows drafted.mission = [] := by
      simp [LifecyclePlanBoundary.creditedRows,old,parent,LifecycleStart.row,LifecycleHoleContext.Filled]
    have facts : LifecycleFirstFit.facts resumed.mission = LifecycleFirstFit.facts drafted.mission := by
      rw [LifecycleFirstFit.facts,LifecycleFirstFit.facts,a,b,same.2.2]
      rfl
    simpa only [Fitted,splitFit,citedAt,sourceText,refusalText,refusalOnList.1,same.1,same.2.2,facts] using h
  · apply noSpare
    · have empty : drafted.splits = [] := by
        rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,rejoined,wrote.2,noFit]
        simp only [appendPassive]
        rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
        simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
      simp [reservedNames,same.2.1,empty]
    · simp [rowFacts,rows,same.2.2,afterDraft.1,rowList.1,rowList.2.2,answer,a,b,row,LifecycleStart.row,moved]

theorem reviewed :
    let t := apply sent.2 resumed (.splitBy "initial" offeredDraft.name) (.review answer)
    t = (split ⟨resumed⟩ answer).saved ∧
    t.splits = resumed.splits ++ [⟨{resumed with current := none},answer,true,[partA.posterior,partB.posterior],false⟩] := by
  have listed : listedSplit sent.2 answer := (batch.2.2.2.2 offeredDraft (by simp)).2.2.2.2.1
  have eq : answer.draft = offeredDraft := rfl
  have atRow : ∃ r, r.hole.id = "initial" ∧ canAsk sent.2 resumed r := ⟨row,rfl,onOffer.2⟩
  simp [apply,reviewReply,onOffer.1,atRow,eq,listed,valid]
  rw [show (split ⟨resumed⟩ answer).saved.splits = _ from splitEntries ⟨resumed⟩ answer]
  simp [valid]
  rfl

end MovedDraft

theorem entriesNow : accepted.splits = [⟨{drafted with current := none},answer,true,[partA.posterior,partB.posterior],false⟩] := by
  rw [installed,show (LifecycleSplit.split ⟨drafted⟩ answer).saved.splits = _ from splitEntries ⟨drafted⟩ answer]
  have noRecord : drafted.splits = [] := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,rejoined,wrote.2,LifecycleSplit.Example.Refusal.noFit]
    simp only [appendPassive]
    rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  rw [show (Ledger.mk drafted).splits = [] from noRecord,decide_eq_true validAnswer]
  rfl

@[local simp] private theorem acceptedCurrent : accepted.current = none := by
  rw [installed,splitReadout]
  exact LifecycleSplit.Example.Refusal.draftedCurrent

@[local simp] private theorem filledACurrent : filledA.current = none := by
  rw [filledA,WholeClick.applyCurrent,acceptedCurrent]

def passedA := {LifecycleHoleContext.fill (child answer partA) with belief := some (243/244)}

theorem writtenA : filledA = restoreCompleted (writeFill accepted passedA
    (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
      (27/28) (243/244) [])) := by
  have trail : accepted.trail = drafted.trail := by
    rw [installed,split,if_pos validAnswer,restoreTrail]; rfl
  simp [filledA,tryA,apply,prior,writeFill,LifecycleSplit.Example.pass,readyParts.1,entriesNow,trail,
    afterDraft.2,refusalOnList.1,mark,
    child,partA,partB,a,b,passedA,LifecycleHoleContext.fill,canFill,Available,answer,offeredDraft,
    fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,
    reading,update,provisional,LifecycleTurn.Examples.instrument,repeatedRevision]
  norm_num

theorem firstFill : filledA.mission.rows = [passedA,child answer partB] ∧
    filledA.mission.wantOf = accepted.mission.wantOf ∧ filledA.mission.stated.holds = ∅ ∧
    filledA.splits = accepted.splits := by
  refine ⟨?_,?_,?_,applySplits _ _ tryA _ (by simp [reviewMove,tryA,LifecycleSplit.Example.pass])⟩
  · rw [writtenA]
    have openPart : ¬ LifecycleSplit.complete (writeFill accepted passedA
        (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
          (27/28) (243/244) [])) answer := by
      intro h
      obtain ⟨r,hr,id,_,ok⟩ := h partB (by simp [answer,partB])
      simp [writeFill,readyParts.1,child,partA,partB,a,b,passedA,LifecycleHoleContext.fill] at hr
      rcases hr with rfl|rfl
      · contradiction
      · simp [settled,writeFill,readyParts.1,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2,child,
          partA,partB,a,b,passedA,LifecycleHoleContext.fill,answer,offeredDraft,fromList,parent,LifecycleStart.row,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff] at ok
    unfold restoreCompleted
    rw [show (writeFill accepted passedA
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
    WholeClick.plan accepted sent.2 [narrowPattern,q] = .act tryA [] [] ∧
    WholeClick.plan filledA sent.2 [narrowPattern,q] = .act tryB [] [] := by
  have one : actions sent.2 accepted = {tryA,tryB,.stop} := by
    simp [actions,LifecycleClick.menu,readyParts.1,child,partA,partB,a,b,settled,canFill,Available,answer,offeredDraft,fromList,parent,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2,LifecycleHoleWork.CanWork,tryA,tryB]
    ext x; simp; tauto
  have two : actions sent.2 filledA = {tryB,.stop} := by
    simp [actions,LifecycleClick.menu,firstFill.1,child,partA,partB,a,b,settled,canFill,Available,answer,offeredDraft,fromList,parent,LifecycleStart.row,passedA,
      LifecycleHoleContext.fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,
      firstFill.2.2.1,LifecycleHoleWork.CanWork,tryB]
    exact Finset.pair_comm _ _
  have x : prior accepted tryA = 27/28 := by
    norm_num [prior,readyParts.1,tryA,child,partA,a,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have y : prior accepted tryB = 18/19 := by
    norm_num [prior,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,List.find?_cons,readyParts.1,tryB,child,partA,partB,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have z : prior filledA tryB = 18/19 := by
    norm_num [prior,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,List.find?_cons,firstFill.1,tryB,child,passedA,LifecycleHoleContext.fill,partA,partB,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  have savedTrail : accepted.trail = drafted.trail := by
    rw [installed,split,if_pos validAnswer,restoreTrail]; rfl
  have last : filledA.trail = drafted.trail ++
      [.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
        (27/28) (243/244) []] := by
    rw [writtenA,restoreTrail]; simp [writeFill,savedTrail]
  have noReport (r : Row) (_hr : r ∈ accepted.mission.rows) : ¬ reported sent.2 accepted r := by
    rintro (⟨_,_,_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,_,h,_⟩)
    all_goals
      have entry := fromTrail _ _ _ h
      simp [savedTrail,afterDraft.2,refusalOnList.1,mark] at entry
  have noReportAfter (r : Row) (_hr : r ∈ filledA.mission.rows) : ¬ reported sent.2 filledA r := by
    rintro (⟨_,_,_,_,_,_,_,_,h⟩|⟨_,_,_,_,_,_,_,h,_⟩)
    all_goals
      have entry := fromTrail _ _ _ h
      simp [last,afterDraft.2,refusalOnList.1,mark] at entry
  have base : accepted.current = none := by
    rw [accepted,WholeClick.applyCurrent,drafted,WholeClick.applyCurrent]
    change Example.Refusal.denied.current = _
    rw [Example.Refusal.denied,WholeClick.applyCurrent,refusedOnList,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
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
      · rw [show (child answer partA).hole.id = "A" by rfl,readyParts.2.1]; simp
      · rw [show (child answer partB).hole.id = "B" by rfl,readyParts.2.2.1]; simp) tryA (by simp [one]) ⟨_,rfl⟩ ?_ ?_
    · simp [delivered,readyParts.1,child,partA,partB,a,b,settled,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,readyParts.2.1,readyParts.2.2.1,readyParts.2.2.2]
    · intro k h; simp [one] at h; rcases h with rfl|rfl|rfl <;> simp [tryA,tryB]
    · exact base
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
      · rw [firstFill.2.1,show (child answer partB).hole.id = "B" by rfl,readyParts.2.2.1]; simp) tryB (by simp [two]) ⟨_,rfl⟩ ?_ ?_
    · simp [delivered,firstFill.1,child,partA,partB,a,b,settled,passedA,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleHoleContext.fill,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,firstFill.2.2.1]
    · intro k h; simp [two] at h; rcases h with rfl|rfl <;> simp [tryB]
    · rw [filledA,WholeClick.applyCurrent]; exact base
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,z]
      simp [two] at h
      rcases h with h|rfl
      · exact (ne h).elim
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 18/19) winsHalf


open SituatedNoReturn DarkTower.AIF DarkTower.AIF.CascadeBuild
namespace Worker
open LifecycleSplit.Example.Refusal (listedStart parent view input q conditions)
def both := {LifecycleSplit.Example.pattern parent true Finset.univ with patternId := "both", patternHash := "both-v1"}
def catalog : ViewOn Bool := {view with entries := samples [key both,key q]}
def fitBoth := VerdictOn.fit [(both,"Both facts",.fits)]
def typeBoth := VerdictOn.typing both "Both facts" "receipt" .adequate
def typed := apply catalog (apply catalog listedStart (.fitRow "initial") fitBoth)
  (.typeHole "initial" (key both)) typeBoth
def report : VerdictOn Bool := .notDone "initial" "Both facts" "worker" "One part at a time" "worker receipt"
def afterReport := apply catalog typed (.attemptFill "initial") report
def hole : Row := {parent with hole := {parent.hole with typing := .typed "Both facts"}, belief := some (1/10)}

def checked := apply catalog listedStart (.fitRow "initial") fitBoth
theorem fitSaved : checked = {listedStart with trail := [.conditions conditions,.fitted (note both "Both facts") .fits (some ∅)]} := by
  have named : askable catalog listedStart "initial" both := by
    simp [askable,listedPattern,catalog,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
      answered,refused,key,both,LifecycleSplit.Example.pattern,view,oneView,parent,LifecycleStart.row]
  simp only [checked,apply,fitBoth,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit catalog _ _ _ _ named ⟨rfl,rfl⟩,show missing listedStart "initial" both = ∅ from
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
  simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
theorem typedSaved : typed =
    ⟨{listedStart.mission with
      rows := [{hole with belief := some (1/2)}],
      wantOf := Function.update listedStart.mission.wantOf "initial" Finset.univ},
      checked.trail ++ [.typing (LifecycleFirstFit.breadcrumb parent both (fun _ => "Both facts") "receipt" .adequate)],
      [],none⟩ := by
  have named : heldFit catalog checked "initial" both "Both facts" := by
    rw [fitSaved]
    refine ⟨⟨rfl,rfl,by simp [catalog,key]⟩,⟨both.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex catalog.text checked.mission (judgments checked.trail)
      (LifecycleClick.single both) (only both) parent := by
    rw [fitSaved]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,?_,rfl,?_,?_⟩,
      e.work,?_,e.fresh,?_⟩
    · refine ⟨rfl,rfl,?_,by decide,by decide,by decide⟩
      intro _ _
      simp [LifecycleClick.single,only,both,LifecycleSplit.Example.pattern]; decide
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · exact ⟨⟨true,by simp [LifecycleClick.single,only,both,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        both,LifecycleSplit.Example.pattern]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have full : missing checked "initial" both = ∅ := by
    exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  change apply catalog checked (.typeHole parent.hole.id (key both)) (.typing both "Both facts" "receipt" .adequate) = _
  rw [applyTyping catalog _ _ _ named ok full]
  simp only [LifecycleFirstFit.write]
  rw [fitSaved]
  simp [LifecycleFirstFit.replaceRow,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,
    LifecycleStart.start,parent,LifecycleStart.row,hole,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,only,LifecycleClick.single,both,LifecycleSplit.Example.pattern]
theorem beforeReport : typed.mission.rows =
    [{hole with belief := some (1/2)}] ∧ prior typed (.attemptFill "initial") = 1/2 := by
  rw [typedSaved]
  exact ⟨rfl,rfl⟩

theorem reportOpens : afterReport.mission.rows = [hole] ∧
    prior afterReport (.attemptFill "initial") = 1/10 ∧ askNow catalog afterReport hole ∧
    LifecycleClick.Action.attemptFill "initial" ∈ actions catalog afterReport := by
  have row := beforeReport.1
  have before : typed.mission.wantOf "initial" = Finset.univ := by
    rw [typedSaved]; simp
  have no : ¬settled typed {hole with belief := some (1/2)} := by
    rw [typedSaved]
    simp [settled,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have next : afterReport = writeFill typed hole (.notDone "initial" "Both facts" "worker" "One part at a time"
      "worker receipt" (1/2) (1/10) [] catalog.textHash) := by
    have ok : canFill typed {hole with belief := some (1/2)} "initial" := by
      simp [canFill,Available,row,waitingNeed,hole,parent,LifecycleStart.row]
    have h := wroteNotDone catalog typed {hole with belief := some (1/2)} "Both facts" "worker" "One part at a time"
      "worker receipt" (by rw [row]; rfl) ok rfl no (by rw [typedSaved,fitSaved]; rfl)
    have ids : assumed typed {hole with belief := some (1/2)} = [] := assumedEmpty _ _ rfl
    rw [ids] at h
    change afterReport = _ at h
    have read : prior typed (.attemptFill hole.hole.id) = 1/2 := by
      have plain : chanceReading typed = none := by
        rw [typedSaved,fitSaved]
        simp
      rw [priorWithoutReading typed _ plain,storedPrior,row]
      simp
    rw [h,read]
    norm_num [show ObservationValue.recordedMismatch ≠ .passingWitness by decide,hole,parent,LifecycleStart.row,update,provisional,LifecycleTurn.Examples.instrument]
    rfl
  rw [next,typedSaved,fitSaved]
  simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,catalog,view,oneView,writeFill,prior,askNow,canAsk,listedAsk,workerReady,reported,workerHistory,settled,finish,LifecycleHoleContext.contextOf,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    canFill,Available,waitingNeed,actions,LifecycleClick.menu,needsWrite,pending,LifecycleClick.closed,hole,parent,LifecycleStart.row,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.Filled,Finset.subset_iff]

def divide := {LifecycleSplit.Example.pattern parent true Finset.univ with
  square := ⟨{true},{false},{true},Finset.univ,∅,1,zero_le_one,le_rfl⟩
  cite := fun _ _ => ⟨0,4⟩
  tension := fun _ i w => i = {true} ∧ w = {false}}
def divided := {LifecycleSplit.Example.plan with
  parent := hole, name := "divide", text := catalog.text,
  fit := some (divide,.fits), source := fun x => if x then .reason 3 else .mission,
  parts := [{a with share := 11/20},{b with share := 2/11}]}
def draft := divided.draft
def asked := apply catalog afterReport ask (.proposals [draft])

theorem beforeAsk : afterReport.trail =
    [.conditions conditions,.fitted (note both "Both facts") .fits (some ∅),
      .typing (LifecycleFirstFit.breadcrumb parent both (fun _ => "Both facts") "receipt" .adequate),
      .notDone "initial" "Both facts" "worker" "One part at a time" "worker receipt" (1/2) (1/10) [] catalog.textHash] ∧
    afterReport.mission.wantOf "initial" = Finset.univ ∧ afterReport.mission.stated.holds = ∅ ∧
    afterReport.splits = [] := by
  have t := beforeReport.1
  have can : canFill typed {hole with belief := some (1/2)} "initial" := by
    simp [canFill,Available,t,waitingNeed,hole,parent,LifecycleStart.row]
  have no : ¬settled typed {hole with belief := some (1/2)} := by
    rw [typedSaved]
    simp [settled,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,hole,
      parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have h := wroteNotDone catalog typed {hole with belief := some (1/2)} "Both facts" "worker" "One part at a time"
    "worker receipt" (by rw [t]; rfl) can rfl no (by rw [typedSaved,fitSaved]; rfl)
  rw [assumedEmpty _ _ rfl] at h
  change afterReport = _ at h
  rw [h,typedSaved,fitSaved]
  simp [writeFill,prior,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
    show ObservationValue.recordedMismatch ≠ .passingWitness by decide,update,provisional,LifecycleTurn.Examples.instrument,
    hole,parent,LifecycleStart.row,catalog,view,oneView]
  norm_num

theorem shareValues : shares (1/10) 2 = [11/20,2/11] := by
  have no : ¬ ∃ x : ℚ, 0 ≤ x ∧ x ^ 2 = 1/10 := by
    rintro ⟨x,h,e⟩
    have eq : (x:ℝ)^2 = 1/10 := by simpa using congrArg (fun z : ℚ => (z:ℝ)) e
    have irrational : Irrational (Real.sqrt 10) := irrational_sqrt_ofNat_iff.mpr (by decide +kernel)
    apply irrational
    refine ⟨10*x,?_⟩
    push_cast
    rw [← Real.sqrt_sq (show 0 ≤ 10*(x:ℝ) by positivity)]
    congr 1
    nlinarith
  rw [shares,if_neg (by decide),dif_neg no,if_neg (by norm_num)]
  norm_num [ratios,cut]

theorem batchOK : draftBatch catalog afterReport hole [draft] := by
  have row := reportOpens.1
  have facts := beforeAsk.2.1
  have stated := beforeAsk.2.2.1
  have trail := beforeAsk.1
  have entries := beforeAsk.2.2.2
  refine ⟨reportOpens.2.2.1,by simp,by simp,by simp [draft,Proposal.draft,divided,a,b],?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  refine ⟨by decide,rfl,by simp [unreviewed,draft,Proposal.draft,divided,a,b],
    by simp [reviewedName,entries,trail],⟨rfl,divide,.fits,rfl,⟨rfl,rfl,by simp [catalog,divide,key,q,LifecycleSplit.Example.pattern]⟩,rfl⟩,?_⟩
  refine ⟨?_,rfl,?_,by decide,by decide,by simp [row],by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact typedParent _ _ ⟨by rw [row]; exact List.mem_singleton_self _,rfl⟩ (by simp [namesPresent,row,hole,parent,LifecycleStart.row])
  · norm_num [before,draft,Proposal.draft,divided,a,b,hole]
  · simp [draft,Proposal.draft,divided,a,b,used,mentioned,row,entries,trail,Ledger.splits,
      hole,parent,LifecycleStart.row, facts, LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,both,LifecycleSplit.Example.pattern,note,citation]
    norm_num
    decide
  · intro v _
    cases v <;> simp [draft,Proposal.draft,divided,a,b]
  · rw [show before draft = 1/10 by norm_num [before,draft,Proposal.draft,divided,a,b],
      show draft.parts.length = 2 from rfl,shareValues]
    rfl
  · refine ⟨divide,.fits,rfl,rfl,⟨by simp [divide],?_,by rw [trail]; rfl⟩,?_,?_⟩
    · intro i hi
      refine ⟨if i then "One part at a time" else catalog.text,?_,rfl,by simp [draft,Proposal.draft,divided,hole,LifecycleHoleContext.Filled],
        ⟨rfl,rfl,?_,by simp [divide,LifecycleSplit.Example.pattern],by simp [divide,LifecycleSplit.Example.pattern],by simp [divide,LifecycleSplit.Example.pattern]⟩,rfl,?_,⟨⟨false,by simp [divide]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · cases i <;> simp [draft,Proposal.draft,divided,sourceText,trail,hole,parent,LifecycleStart.row,catalog,view,oneView]
        decide
      · intro _ _; cases i <;> simp [divide] <;> decide
      · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          row,stated,hole,parent,LifecycleStart.row,LifecycleHoleContext.Filled,Finset.subset_iff,draft,Proposal.draft,divided,facts]
    · intro v _; cases v <;> simp [draft,Proposal.draft,divided,a,b]
    · intro v _ _; simp [divide]
  · simp [draft,Proposal.draft,divided,a,b,BuiltOK]
  · simp [draft,Proposal.draft,divided,hole,parent,LifecycleStart.row]
  · simp [draft,Proposal.draft,divided,a,b]
  · apply noSpare
    · simp [reservedNames,entries]
    · simp [rowFacts,row,hole,parent,LifecycleStart.row,facts,draft,Proposal.draft,divided,a,b]
theorem draftSaved : asked =
    {afterReport with trail := afterReport.trail ++ [.proposals "initial" catalog.textHash [draft]]} := by
  simp [asked,ask,apply,askReply,show ∃ r, r.hole.id = "initial" ∧ draftBatch catalog afterReport r [draft] from
    ⟨hole,rfl,batchOK⟩]

theorem validReview : accepts ⟨asked⟩ divided := by
  have v := (batchOK.2.2.2.2 draft (by simp)).2.2.2.2.2
  have ok : Valid ⟨asked⟩ divided := by
    rw [draftSaved]
    refine ⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact typedParent _ _ ⟨by rw [reportOpens.1]; exact List.mem_singleton_self _,rfl⟩
        (by simp [namesPresent,reportOpens.1,hole,parent,LifecycleStart.row])
    · norm_num [divided,hole,a,b,before]
    · simp [reportOpens.1]
    · simp [divided,a,b,used,mentioned,reportOpens.1,beforeAsk.2.2.2,beforeAsk.1,Ledger.splits,
        hole,parent,LifecycleStart.row, beforeAsk.2.1, LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        both,LifecycleSplit.Example.pattern,note,citation]
      norm_num
      decide
    · intro v _
      cases v <;> simp [divided,a,b]
    · rw [show before divided = 1/10 by norm_num [before,divided,a,b],
        show divided.parts.length = 2 from rfl,shareValues]
      rfl
    · have fit := v.fitted
      obtain ⟨f,w,eq,author,⟨nonempty,cites,okAuthor⟩,cover,goal⟩ := fit
      refine ⟨f,w,eq,author,⟨nonempty,?_,?_⟩,?_,goal⟩
      · intro x hx
        obtain ⟨text,source,ok⟩ := cites x hx
        refine ⟨text,?_,ok⟩
        cases x <;> simp [draft,Proposal.draft,divided,sourceText,beforeAsk.1,hole,parent,LifecycleStart.row,catalog,view,oneView] at source ⊢ <;> exact source
      · simpa [writtenBy] using okAuthor
      · intro x _
        cases x <;> simp [divided,a,b]
    · simp [divided,a,b,BuiltOK]
    · simp [divided,hole,parent,LifecycleStart.row]
    · simp [divided,a,b]
    · apply noSpare
      · simp [reservedNames,beforeAsk.2.2.2]
      · simp [rowFacts,reportOpens.1,hole,parent,LifecycleStart.row,beforeAsk.2.1,divided,a,b]
  refine ⟨ok,?_,?_⟩
  · simp [approved, LifecycleSplit.Example.reviewed,patternName,LifecycleSplit.Example.pattern,divide,
      LifecycleFirstFit.proposal,divided,LifecycleSplit.Example.plan,LifecycleSplit.Example.whole,LifecycleStart.row,
      LifecycleStart.Example.single,a,b,LifecycleSplit.Example.ballot,LifecycleSplit.Example.reading,voteOK,observedBy,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,hole,parent]
  · norm_num [after,before,divided,LifecycleSplit.Example.plan,a,b,Part.posterior,LifecycleSplit.Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
theorem firstChoice : WholeClick.plan listedStart catalog [] = .act (.fitRow "initial") [] [] := by
  apply WholeClick.askPlan
  · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,delivered,
      settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleStart.row,LifecycleStart.start,Finset.subset_iff]
  · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,actions,LifecycleClick.menu,
      offer,typingKeys,fullInHand,fitsInHand,needsWrite,settled,canFill,Available,LifecycleHoleWork.CanWork,LifecycleStart.row,
      LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,canAsk,listedAsk,workerReady,canFill,singleMiss,narrow,inHandParts,LifecycleStart.start,LifecycleStart.row]

theorem typeChoice : WholeClick.plan checked catalog [both] = .act (.typeHole "initial" (key both)) [] [] := by
  have named : heldFit catalog checked "initial" both "Both facts" := by
    rw [fitSaved]
    refine ⟨⟨rfl,rfl,by simp [catalog,key]⟩,⟨both.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex catalog.text checked.mission (judgments checked.trail)
      (LifecycleClick.single both) (only both) parent := by
    rw [fitSaved]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,?_,rfl,?_,?_⟩,
      e.work,?_,e.fresh,?_⟩
    · refine ⟨rfl,rfl,?_,by decide,by decide,by decide⟩
      intro _ _
      simp [LifecycleClick.single,only,both,LifecycleSplit.Example.pattern]; decide
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · exact ⟨⟨true,by simp [LifecycleClick.single,only,both,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    · simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        both,LifecycleSplit.Example.pattern]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have eq : fitsInHand catalog checked parent = [key both] :=
    lastFit catalog named ok [.conditions conditions] (congrArg SavedOn.trail fitSaved) (by simp)
  have no : ¬settled checked parent := by
    rw [fitSaved]
    simp [settled,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
      parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  have row : checked.mission.rows = [parent] := by rw [fitSaved]; exact rowList.2.1
  have full : fullInHand catalog checked parent :=
    fullFit _ named ok (by rw [missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
  have ready : inHandParts catalog checked parent = [] := by
    unfold inHandParts
    rw [fitSaved]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_neg]
    rintro ⟨_,_,_,_,miss,_⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.sdiff_eq_empty_iff_subset.mpr
      (show owed checked parent ⊆ (note both "Both facts").thenFacts from Finset.subset_univ _))) miss
  apply WholeClick.typePlan _ _ _ both (by rw [delivered,row]; simp [no,show parent.scope = .inScope from rfl]) _
    (by simp) ⟨rfl,⟨_,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,_,ok⟩
  swap
  · rw [actions,LifecycleClick.menu,row]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg no,offer,oneKey _ _ _ _ eq full,if_pos full]
    simp [LifecycleHoleWork.CanWork,canFill,Available,parent,LifecycleStart.row,both,LifecycleSplit.Example.pattern]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    rw [row]
    intro r hr
    rw [List.mem_singleton.mp hr]
    simp only [canAsk,listedAsk,ready]
    rw [fitSaved]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,workerReady,canFill,narrow,singleMiss,
      parent,LifecycleStart.start,LifecycleStart.row]

theorem tryChoice : WholeClick.plan typed catalog [both] = .act (.attemptFill "initial") [] [] := by
  refine WholeClick.fillPlan _ _ _ "initial" ?_ ?_ beforeReport.2 (by rw [typedSaved,fitSaved]; rfl) ?_
  · rw [typedSaved]
    simp [delivered,settled,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
      hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  · rw [typedSaved]
    simp [actions,LifecycleClick.menu,settled,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,LifecycleStart.start,
      hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available]
    exact Finset.pair_comm _ _
  · rw [typedSaved,fitSaved]
    apply SituatedNextMove.noExtra
    simp [canAsk,listedAsk,workerReady,reported,workerHistory,hole,parent,LifecycleStart.row,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

theorem singleSplit (s : SavedOn Bool) (base : s.current = none) (x : SituatedSplitRow.Candidate Bool) (m : actions catalog s = {.attemptFill "initial",.stop})
      (openRow : delivered s = false) (belief : prior s (.attemptFill "initial") = 1/10)
      (entries : SituatedNextMove.extra catalog s = [x]) (ready : SituatedSplitRow.readyEntry s x) :
      WholeClick.plan s catalog [both] = .act (SituatedNextMove.splitAction x) [] [] := by
    apply onlySplit _ _ _ _ _ openRow _ entries _ ready
    · have e : SituatedMove.names catalog s = [] := by
        cases h : SituatedMove.names catalog s with
        | nil => rfl
        | cons k ks =>
          have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
          rcases k with ⟨i,k⟩
          simp [m] at mem
      rw [SituatedMove.catalogue,e]; rfl
    · ext i
      rw [SituatedHandOver.offered]
      simp [m]
      intro h
      subst i
      exact fun win => SituatedHandOver.retryOut catalog s base _ belief
        ((SituatedHandOver.offered _ _ _).mpr ⟨by simp [m],win⟩)
    · ext i; simp [SituatedFitRow.offered,m]

theorem afterChoice : WholeClick.plan afterReport catalog [both] = .act ask [] [] ∧
    WholeClick.plan asked catalog [both] = .act (.splitBy "initial" "divide") [] [] := by
  have row := reportOpens.1
  have empty : delivered afterReport = false := by
    rw [delivered,row]
    simp [settled,row, hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,beforeAsk.2.1,beforeAsk.2.2.1]
  have menu : actions catalog afterReport = {.attemptFill "initial",.stop} := by
    rw [actions,LifecycleClick.menu,row]
    simp [settled,row,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,beforeAsk.2.1,beforeAsk.2.2.1,
      LifecycleHoleWork.CanWork,canFill,Available]
    exact Finset.pair_comm _ _
  have base : afterReport.current = none := by
    rw [afterReport,WholeClick.applyCurrent,typed,WholeClick.applyCurrent,WholeClick.applyCurrent]
    rfl
  constructor
  · apply singleSplit _ base (.inl "initial") menu empty reportOpens.2.1 _ trivial
    rw [SituatedNextMove.extra,row]; simp [reportOpens.2.2.1]; rfl
  · have eq : actions catalog asked = actions catalog afterReport := by
      rw [draftSaved]
      simp [actions,LifecycleClick.menu,row,hole,parent,LifecycleStart.row,LifecycleHoleWork.CanWork,canFill,Available]
      rfl
    apply singleSplit _ (by rw [asked,WholeClick.applyCurrent]; exact base) (.inr draft) (eq.trans menu) (by rw [draftSaved]; exact empty) (by rw [draftSaved]; exact reportOpens.2.1) _
      (batchOK.2.2.2.2 _ (by simp)).2.2.2.2.2.shares
    have pending := pendingAfter batchOK
    rw [draftSaved,SituatedNextMove.extra]
    have active : canAsk catalog {afterReport with trail := afterReport.trail ++ [.proposals "initial" catalog.textHash [draft]]} hole := by
      refine .inr ⟨?_,?_,rfl,?_,?_⟩
      · exact (reportOpens.2.2.1.1.resolve_left (by simp [listedAsk,hole])).1
      · exact (reportOpens.2.2.1.1.resolve_left (by simp [listedAsk,hole])).2.1
      · exact (reportOpens.2.2.1.1.resolve_left (by simp [listedAsk,hole])).2.2.2.1
      · simp [reported,workerHistory,beforeAsk.1,hole,parent,LifecycleStart.row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,catalog,view,oneView]
    have clear := reportOpens.2.2.1.2.2.1
    have no : ¬askNow catalog {afterReport with trail := afterReport.trail ++ [.proposals "initial" catalog.textHash [draft]]} hole := by
      intro y; exact (List.cons_ne_nil _ _) (pending.symm.trans y.2.1)
    have clearNew : needsWrite hole.hole.id catalog.textHash (afterReport.trail ++ [EntryOn.proposals "initial" catalog.textHash [draft]]).reverse = false := by
      simpa [needsWrite] using clear
    simp only [row,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg no,if_pos (And.intro active clearNew)]
    exact congrArg (List.map Sum.inr) pending

def faultNote : Diagnosis := ⟨.statement,"judge","receipt 2","The claim joins two independent facts."⟩
def faultReply : VerdictOn Bool := .fill "Both facts" (evidence .recordedMismatch) []
  (some {diagnosis := some faultNote})
def faulty := apply catalog typed (.attemptFill "initial") faultReply

theorem diagnosed :
    faulty.mission.rows = [hole] ∧ prior faulty (.attemptFill "initial") = 1/10 ∧
    typingBelief typed "initial" = 9/10 ∧ typingBelief faulty "initial" = 1/2 ∧
    askNow catalog faulty hole ∧ sourceText faulty hole catalog.text (.reason 3) = some faultNote.words := by
  rw [faulty,typedSaved,fitSaved]
  simp [apply,faultReply,faultNote,LifecycleClick.validReview,finalVerdict,auditOf,effectiveReview,omittedFault,typingBelief,both,
    LifecycleSplit.Example.pattern,writeFill,prior,askNow,
    canAsk,listedAsk,workerReady,reported,workerHistory,sourceText,canFill,Available,waitingNeed,
    pending,LifecycleClick.closed,needsWrite,settled,finish,LifecycleHoleContext.contextOf,
    LifecycleStart.start,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,catalog,view,
    oneView,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,evidence,LifecycleTurn.Examples.obs,JudgeIndependent,
    provisional,LifecycleTurn.Examples.instrument,update,repeatedRevision]
  norm_num

theorem faultChoice : WholeClick.plan faulty catalog [both] = .act ask [] [] := by
  have same : faulty.mission = afterReport.mission := by
    rw [faulty,afterReport,typedSaved,fitSaved]
    simp [apply,faultReply,faultNote,LifecycleClick.validReview,finalVerdict,auditOf,effectiveReview,omittedFault,report,writeFill,
      canFill,Available,waitingNeed,settled,LifecycleHoleContext.contextOf,listedStart,resumeOn,
      conditions,JudgedList.issue,JudgedList.goals,hole,parent,LifecycleStart.row,
      LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.Filled,Finset.subset_iff,evidence,LifecycleTurn.Examples.obs,JudgeIndependent,
      provisional,LifecycleTurn.Examples.instrument,update,repeatedRevision]
  have goals := congrArg (·.wantOf) same
  have facts := congrArg (·.stated) same
  have empty : delivered faulty = false := by
    rw [delivered,diagnosed.1]
    simp [settled,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,diagnosed.1,goals,facts,beforeAsk.2.1,beforeAsk.2.2.1]
  have menu : actions catalog faulty = {.attemptFill "initial",.stop} := by
    rw [actions,LifecycleClick.menu,diagnosed.1]
    simp [settled,diagnosed.1,goals,facts,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,beforeAsk.2.1,beforeAsk.2.2.1,
      LifecycleHoleWork.CanWork,canFill,Available]
    exact Finset.pair_comm _ _
  apply singleSplit _ (by rw [faulty,WholeClick.applyCurrent,typed,WholeClick.applyCurrent,WholeClick.applyCurrent]; rfl) (.inl "initial") menu empty diagnosed.2.1 _ trivial
  rw [SituatedNextMove.extra,diagnosed.1]
  simp [diagnosed.2.2.2.2.1]
  rfl

end Worker
end
end DarkTower.WarMachine.WholeClick.SplitExample
