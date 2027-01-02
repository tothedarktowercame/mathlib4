import DarkTower.WarMachine.WholeClickSplitLayer

/-! A judged single quotation. It supplies the parent statement without
a typing. The fitter misses the entire fact. The two questions tie, and
the named draft competes with the next fit request on the actual trial.
The count in ruling 80(a) is three missions with one open condition and
four with none, out of 116. The example uses the prepared Name mission. -/
namespace DarkTower.WarMachine.WholeClick.SplitExample.Quoted
open scoped Classical
open LifecycleClick hiding answer
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults LifecycleSplit
open LifecycleSplit.Example (a b reviewed reading)
open LifecycleSplit.Example.Refusal (input parent)
open SelectionRunRecord (run selected dispose)
noncomputable section

def conditions : JudgedList Bool :=
  ⟨input.text.contentHash,"lister","reviewer","list receipt",[⟨"Name",⟨0,4⟩,false,true⟩]⟩
def narrowPattern := patternOn input false
def lemmaFit := LifecycleSplit.Example.pattern parent true {true}
def view : ViewOn Bool := {oneView input false with entries := samples [key narrowPattern,key lemmaFit]}
def listedStart := resumeOn input true none (some conditions)
def fit := VerdictOn.fit [(narrowPattern,"One fact",.fits)]
def onList := apply view listedStart (.fitRow "initial") fit
def ask := Action.askSplit "initial"
def hole := fromList parent conditions
def lem := {b with share := 3/4}
def last := {a with share := 2/3, needs := ["B"]}
def proposal : Proposal Bool :=
  let text := "Use the lemma to show true"
  ⟨hole,"author",text,some (reviewed parent true {true} text),[lem,last],
    view.text,some (lemmaFit,.fits),fun _ => .condition 0 0,"lemma",[],""⟩
def draft := proposal.draft
def asked := apply view onList ask (.proposals [draft])
def duplicateFit : EntryOn Bool := .rejected (.fitRow "initial") .refusedBefore
    (.unjudged (citation narrowPattern) narrowPattern.fitter)
def retry := apply view asked (.fitRow "initial") fit
def again := apply view retry (.fitRow "initial") fit
def startInput : ClickInputOn Bool :=
  ⟨freshRaw,fun _ => input.text,fun _ => none,fun _ => view,fun _ => true,fun _ => some conditions,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none,WholeClickTables.initial⟩
def reply : ReplyOn Bool := fun _ _ m => match m with
  | .fitRow _ => fit
  | .askSplit _ => .proposals [draft]
  | _ => .nothing

/-- A second open goal leaves both the quoted text and the question
test as before. The test for an empty list is LifecycleSplit.emptyList. -/
theorem several (s : SavedOn Bool) (r : Row) (l : JudgedList Bool)
    (many : 2 ≤ l.goals.card) (goal : l.goals = s.mission.wantOf r.hole.id) :
    (fromList r l).hole.typing = .typed (String.intercalate "\n" (l.conditions.map (·.words))) ∧
    (listedAsk view s r ↔ maySplit view s r ∧
      LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") ∧
      ∃ q, parentStatement s r = some q ∧ q.issue view.textHash = none ∧
        q.goals = s.mission.wantOf r.hole.id) := by
  have notOne : l.goals.card ≠ 1 := by omega
  have no : ¬ singleMiss view s r := fun h => notOne (congrArg Finset.card goal |>.trans h.1)
  simp [fromList,notOne,listedAsk,maySplit,no]

theorem quote : listedStart.trail = [.conditions conditions] ∧
    listedStart.mission = (fresh input true).mission ∧
    parentStatement listedStart parent = some conditions ∧ hole.hole.typing = .typed "Name" := by
  simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,parentStatement,parent,
    LifecycleStart.row,fresh,freshFor,hole,fromList]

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
    .fitted (note narrowPattern "One fact") .fits (some {true})]} := by
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,conditions,
      JudgedList.issue,JudgedList.goals,answered,refused,key]
  simp only [onList,fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩]
  have zero : finish listedStart = ∅ := by
    simp [finish,quote.2.1,fresh,LifecycleStart.start,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  rw [missing,zero,show listedStart.mission.wantOf "initial" = {true} from rfl,quote.1]
  rfl

theorem canDivide : askNow view onList parent := by
  rw [firstNote]
  simp [askNow,canAsk,listedAsk,workerReady,canFill,Available,singleMiss,narrow,inHandParts,settled,owed,finish,quote.2.1,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,fresh,LifecycleStart.start,parent,LifecycleStart.row,
    needsWrite,pending,view,oneView,conditions,JudgedList.issue,JudgedList.goals,parentStatement,
    narrowPattern,patternOn,note,citation,LifecycleHoleWork.CanWork]

theorem onlyFit (s : SavedOn Bool) (ps : Supply Bool) (eq : s.mission = listedStart.mission)
    (log : s.trail = onList.trail ∨ s.trail = onList.trail ++ [.proposals "initial" view.textHash [draft]] ∨
      s.trail = onList.trail ++ [.proposals "initial" view.textHash [draft],duplicateFit] ∨
      s.trail = onList.trail ++ [.proposals "initial" view.textHash [draft],duplicateFit,duplicateFit]) :
    actions view s = {.fitRow "initial",.stop} ∧ delivered s = false ∧ finish s = ∅ ∧
    SituatedMove.catalogue view s ps = .inr [] ∧
    SituatedHandOver.attempts view s = ∅ ∧ SituatedFitRow.requests view s = {"initial"} ∧
    SituatedSplitRow.typingChance s "initial" = 1/4 ∧ SituatedMissionTrial.wanted s = {true} := by
  have rows : s.mission.rows = [parent] := by rw [eq]; rfl
  have zero : finish s = ∅ := by
    simp [finish,eq,quote.2.1,fresh,LifecycleStart.start,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled]
  have no : ¬fullInHand view s parent := by
    rintro ⟨f,comparison,mem,_,_,_,_,full⟩
    rw [firstNote] at log
    rcases log with h|h|h|h <;> rw [h] at mem <;> simp [duplicateFit] at mem <;> rcases mem with ⟨rfl,rfl⟩ <;>
      rw [owed,zero,eq,show listedStart.mission.wantOf parent.hole.id = {true} from rfl] at full <;>
      exact (by decide : ¬ ({true} : Finset Bool) \ ∅ ⊆ {false}) full
  have idle : ¬ settled s parent := by
    simp [settled,eq,quote.2.1,fresh,LifecycleStart.start,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have menu : offer view s parent = [.fitRow "initial"] := by
    rw [offer,(typingKeysEmpty _ _ _).mpr no,if_neg no]
    rw [firstNote] at log
    rcases log with h|h|h|h <;> simp [h,needsWrite,parent,LifecycleStart.row,duplicateFit]
  have m : actions view s = {.fitRow "initial",.stop} := by
    rw [actions,LifecycleClick.menu,rows]
    have can : LifecycleHoleWork.CanWork [parent] parent (.typeHole parent.hole.id "") := by
      simp [LifecycleHoleWork.CanWork,parent,LifecycleStart.row,Available]
    have cannot : ¬canFill s parent parent.hole.id := by simp [canFill,parent,LifecycleStart.row]
    simp [idle,menu,can,cannot]
    ext x; simp; tauto
  refine ⟨m,by rw [delivered,rows]; simp [idle,show parent.scope = .inScope from rfl],zero,?_,?_,?_,?_,?_⟩
  · have empty : SituatedMove.names view s = [] := by
      cases h : SituatedMove.names view s with
      | nil => rfl
      | cons k ks =>
        have a := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [m] at a
    rw [SituatedMove.catalogue,empty]; rfl
  · ext i; simp [SituatedHandOver.offered,m]
  · ext i; simp [SituatedFitRow.offered,m]
  · rw [show (1/4:ℝ) = SituatedHandOver.added from by norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]]
    apply SituatedSplitRow.fresh
    all_goals rw [firstNote] at log; rcases log with h|h|h|h <;> simp [h,duplicateFit]
  · rw [SituatedMissionTrial.wanted,rows,eq]
    simp [parent,LifecycleStart.row,show listedStart.mission.wantOf "initial" = {true} from rfl]

theorem question : plan onList view [narrowPattern] =
    .act ask [some ask,some (.fitRow "initial")] [] := by
  have h := onlyFit onList [narrowPattern] (by rw [firstNote]) (.inl rfl)
  have extra : SituatedNextMove.extra view onList = [Sum.inl "initial"] := by
    rw [SituatedNextMove.extra,show onList.mission.rows = [parent] by rw [firstNote]; rfl]
    simp only [List.flatMap_cons,if_pos canDivide,List.flatMap_nil,List.append_nil]; rfl
  have rows : onList.mission.rows = [parent] := by rw [firstNote]; rfl
  have rate : SituatedSplitRow.typingChance onList narrowPattern.rowId = SituatedHandOver.added := by
    rw [show narrowPattern.rowId = "initial" from rfl,h.2.2.2.2.2.2.1]
    norm_num [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]
  apply narrowChoice view onList narrowPattern _ h.2.2.2.1 h.2.1 h.2.2.2.2.1
    (by simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]) rate h.2.2.1 extra h.2.2.2.2.2.1
  have menu : offer view onList parent = [.fitRow "initial"] := by
    rw [offer]
    have no : ¬fullInHand view onList parent := by
      rintro ⟨f,comp,mem,_,_,_,_,full⟩
      rw [firstNote] at mem
      simp at mem
      obtain ⟨rfl,rfl⟩ := mem
      rw [owed,h.2.2.1,show onList.mission.wantOf parent.hole.id = {true} by rw [firstNote]; rfl] at full
      exact (by decide : ¬ ({true} : Finset Bool) \ ∅ ⊆ {false}) full
    rw [(typingKeysEmpty _ _ _).mpr no,if_neg no]
    simp [firstNote,needsWrite,parent,LifecycleStart.row]
  have idle : ¬ settled onList parent := by
    simp [settled,firstNote,quote.2.1,fresh,LifecycleStart.start,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have work : LifecycleHoleWork.CanWork [parent] parent (.typeHole parent.hole.id "") := by
    simp [LifecycleHoleWork.CanWork,parent,LifecycleStart.row,Available]
  have notTyped : ¬canFill onList parent parent.hole.id := by simp [canFill,parent,LifecycleStart.row]
  rw [SituatedNextMove.ordered,rows,extra]
  simp [idle,work,menu,notTyped,SituatedNextMove.beforeFit,SituatedNextMove.splitAction]
  all_goals rfl

theorem sharesHere : shares (1/2) 2 = [3/4,2/3] := by
  exact LifecycleSplit.Example.halfShares

theorem reviewedBeliefs : before proposal = 1/2 ∧ after proposal = 27/28 * (18/19) ∧
    lem.posterior = 27/28 ∧ last.posterior = 18/19 := by
  norm_num [before,after,proposal,lem,last,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem onHand : onList.mission.rows = [parent] ∧ onList.mission.wantOf "initial" = {true} ∧
    onList.mission.stated.holds = ∅ ∧ onList.splits = [] := by
  rw [firstNote]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A direct typing reply can be checked even when the ordinary menu
withholds the key. Its own saved comparison suffices for the question. -/
def declined := apply view onList (.typeHole "initial" (key narrowPattern))
  (.typing narrowPattern "One fact" "review" .adequate)

theorem comparison : declined.mission = onList.mission ∧
    narrowPattern.patternHash ∈ LifecycleClick.refused "initial" view.textHash declined ∧
    askNow view declined parent ∧
    Action.typeHole "initial" (key narrowPattern) ∉ actions view onList := by
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,conditions,
      JudgedList.issue,JudgedList.goals,answered,LifecycleClick.refused,key]
  have h := onlyFit onList [narrowPattern] (by rw [firstNote]) (.inl rfl)
  have held : heldFit view onList "initial" narrowPattern "One fact" :=
    ⟨named.1,⟨narrowPattern.judge,.fits,some {true},by rw [firstNote]; simp,⟨rfl,rfl⟩,by simp [firstNote,view,oneView,mayJudge,writtenBy,samples]⟩,by simp [firstNote,LifecycleClick.refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex view.text onList.mission (judgments onList.trail)
      (LifecycleClick.single narrowPattern) (only narrowPattern) parent := by
    rw [firstNote,quote.2.1]
    have e := oneEligible input false
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [fresh,LifecycleStart.start,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [fresh,LifecycleStart.start,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,narrowPattern,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have answer := typingFacts view "One fact" "review" .adequate ∅ held ok (Finset.empty_subset _)
  dsimp only at answer
  have miss : missing onList parent.hole.id narrowPattern = {true} := by
    rw [missing,h.2.2.1,show parent.hole.id = "initial" from rfl,onHand.2.1]
    rfl
  have result := answer.2.2 (by rw [miss]; simp [typingRead])
  refine ⟨result.1,result.2,?_,by rw [h.1]; simp⟩
  have log := answer.1
  change declined.trail = _ at log
  have same : declined.mission = onList.mission := result.1
  rw [miss,firstNote] at log
  simp [askNow,canAsk,listedAsk,workerReady,canFill,Available,singleMiss,narrow,inHandParts,settled,owed,finish,same,firstNote,quote.2.1,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,fresh,LifecycleStart.start,parent,LifecycleStart.row,
    needsWrite,pending,view,oneView,conditions,JudgedList.issue,JudgedList.goals,parentStatement,
    narrowPattern,patternOn,note,citation,LifecycleHoleWork.CanWork,log,typingRead,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

theorem validDraft (s : SavedOn Bool) (rows : s.mission.rows = [parent])
    (goal : s.mission.wantOf "initial" = {true}) (facts : s.mission.stated.holds = ∅)
    (log : s.splits = []) (cite : sourceText s hole view.text (.condition 0 0) = some "Name")
    (pure : writtenBy lemmaFit.patternHash lemmaFit.judge s.trail = false)
    (ids : "A" ∉ used ⟨s⟩ ∧ "B" ∉ used ⟨s⟩)
    (read : parentStatement s parent = some conditions) : Valid ⟨s⟩ draft := by
  refine ⟨⟨⟨parent,⟨by rw [rows]; simp,rfl⟩,.inr ⟨rfl,conditions,?_,?_,?_,parent.hole.place.reading,rfl,rfl⟩⟩,
      by simp [namesPresent,rows,parent,LifecycleStart.row]⟩,
    rfl,?_,by decide,by decide,by simp [rows],by decide,by decide,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact read
  · simp [conditions,JudgedList.issue,JudgedList.goals,parent,LifecycleStart.row]
  · rw [show parent.hole.id = "initial" from rfl,goal]; rfl
  · norm_num [draft,Proposal.draft,proposal,lem,last,a,b,before,hole,fromList,parent,LifecycleStart.row,provisional]
  · simp [draft,Proposal.draft,proposal,lem,last,a,b,rows,log,Ledger.splits,ids,
       hole,fromList,conditions,parent,LifecycleStart.row,goal]
    norm_num
  · intro x hx
    rw [show draft.parent.hole.id = "initial" from rfl,goal] at hx
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),hx⟩
  · rw [show before draft = 1/2 by norm_num [draft,Proposal.draft,proposal,lem,last,a,b,before],
       show draft.parts.length = 2 from rfl,sharesHere]
    rfl
  · refine ⟨lemmaFit,.fits,rfl,rfl,⟨by simp [lemmaFit,LifecycleSplit.Example.pattern],?_,pure⟩,?_,?_⟩
    · intro i _
      refine ⟨"Name",cite,rfl,by simp [draft,Proposal.draft,proposal,hole,fromList,parent,LifecycleStart.row,LifecycleHoleContext.Filled],
        ⟨rfl,rfl,?_,by simp [lemmaFit,LifecycleSplit.Example.pattern],by simp [lemmaFit,LifecycleSplit.Example.pattern],by simp [lemmaFit,LifecycleSplit.Example.pattern]⟩,
        rfl,?_,⟨⟨true,by simp [lemmaFit,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _; exact (by decide : 0 < 4 ∧ 4 ≤ "Name".utf8ByteSize)
      · simp [draft,Proposal.draft,proposal,hole,fromList,conditions,parent,LifecycleStart.row,rows,goal,facts,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
          LifecycleHoleContext.Filled,Finset.subset_iff]
    · intro x h
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),h⟩
    · intro x hx _
      simpa [draft,Proposal.draft,proposal,hole,fromList,conditions,parent,LifecycleStart.row,goal,lemmaFit,LifecycleSplit.Example.pattern] using hx
  · simp [draft,Proposal.draft,proposal,lem,last,a,b,BuiltOK]
  · simp [draft,Proposal.draft,proposal,hole,fromList,conditions,parent,LifecycleStart.row]
  · simp [draft,Proposal.draft,proposal,lem,last,a,b]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,draft,Proposal.draft,proposal,
      lem,last,a,b,rows,log,goal,facts,hole,fromList,conditions,parent,LifecycleStart.row,spareNames]


theorem batch : draftBatch view onList parent [draft] := by
  refine ⟨canDivide,by simp,by simp,by simp [draft,Proposal.draft,proposal,lem,last,a,b],?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  refine ⟨by decide,rfl,by simp [unreviewed,draft,Proposal.draft,proposal],?_,
    ⟨rfl,lemmaFit,.fits,rfl,⟨rfl,rfl,by simp [view,oneView,keys,key,lemmaFit,LifecycleSplit.Example.pattern]⟩,rfl⟩,
    validDraft _ onHand.1 onHand.2.1 onHand.2.2.1 onHand.2.2.2 ?_ ?_ ?_ ?_⟩
  all_goals rw [firstNote]; simp [reviewedName,sourceText,used,mentioned,Ledger.splits,show listedStart.splits = [] from rfl,quote.2.1,fresh,
    LifecycleStart.start,LifecycleStart.row,lemmaFit,LifecycleSplit.Example.pattern,narrowPattern,patternOn,
    note,citation,input,LifecycleStart.Example.single,LifecycleStart.Example.text,conditions,hole,fromList,parent,parentStatement]

theorem savedDraft : asked = {onList with trail := onList.trail ++ [.proposals "initial" view.textHash [draft]]} ∧
    pending view asked "initial" = [draft] := by
  simp only [asked,ask,apply,askReply,if_pos (show ∃ r, r.hole.id = "initial" ∧ draftBatch view onList r [draft] from ⟨parent,rfl,batch⟩)]
  exact ⟨trivial,pendingAfter batch⟩

theorem onReview : asked.mission.rows = [parent] ∧ asked.mission.wantOf "initial" = {true} ∧
    asked.mission.stated.holds = ∅ ∧ asked.splits = [] ∧
    asked.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits (some {true}),
      .proposals "initial" view.textHash [draft]] := by
  rw [savedDraft.1,firstNote]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def item : SituatedSplitRow.Candidate Bool := .inr draft

open DarkTower.AIF.CascadeBuild (factWeight factBase)
open SituatedNoReturn (visibleCost)
open SituatedSplitRow (approval fillChance prob post monotoneWin)
open SituatedHandOver (weight bound)
open SituatedTypingChoice.Forecast (passing)

theorem twoPasses : SituatedSplitRow.wins (post (draft.parts.get ⟨0,by decide⟩)) ∧
    SituatedSplitRow.wins (post (draft.parts.get ⟨1,by decide⟩)) :=
  ⟨SituatedSplitRow.monotoneWin (by decide +kernel) winsHalf,SituatedSplitRow.monotoneWin (by decide +kernel) winsHalf⟩

open SituatedSplitRow (joint branch freshWork partRate installAll grants selectedRows success)
open SituatedHandOver (massBy result mark written)

abbrev K := String ⊕ SituatedSplitRow.Base (V := Bool) [] oneSet
def slots : Finset K := {.inl "B",.inl "A"}

theorem outcomes (u : Finset K)
    (h : u = ∅ ∨ u = {.inl "B"} ∨ u = {.inl "A"} ∨ u = slots) :
    let t := install asked draft
    let hit := u.biUnion fun k => Sum.elim (fun i => {i}) (fun _ => ∅) k
    let new := grants [] oneSet asked (items item) (u.biUnion fun k => Sum.elim (fun _ => ∅) (fun j => {j}) k)
    result asked t hit new ∅ = if (.inl "B" : K) ∈ u then
        if (.inl "A" : K) ∈ u then {true,false} else {false}
      else ∅ := by
  have zero := (onlyFit asked [narrowPattern] (by rw [savedDraft.1,firstNote]) (.inr (.inl (by rw [savedDraft.1])))).2.2.1
  have rows : (install asked draft).mission.rows = [child draft (draft.parts.get ⟨0,by decide⟩),
      child draft (draft.parts.get ⟨1,by decide⟩)] := by
    simp [install,replace,onReview.1,draft,Proposal.draft,proposal,hole,fromList,parent,LifecycleStart.row]
  have no : ∀ i, grants [] oneSet asked (items item) ∅ i = none := by simp [grants,items,item,selectedRows]
  have goalB : (install asked draft).mission.wantOf "B" = {false} := rfl
  have goalA : (install asked draft).mission.wantOf "A" = {true} := rfl
  have facts : (install asked draft).mission.stated.holds = ∅ := onReview.2.2.1
  let l := child draft (draft.parts.get ⟨0,by decide⟩)
  let r := child draft (draft.parts.get ⟨1,by decide⟩)
  have deps : r.needs.getD [] = ["B"] := rfl
  have noNeeds : l.needs.getD [] = [] := rfl
  have cover (hit : Finset String) : finish (written (install asked draft) hit (fun _ => none)) =
      if "B" ∈ hit then if "A" ∈ hit then {true,false} else {false} else ∅ := by
    let m := (written (install asked draft) hit (fun _ => none)).mission
    let lb := mark (V := Bool) l hit (fun _ => none)
    let ra := mark (V := Bool) r hit (fun _ => none)
    have rs : m.rows = [lb,ra] := by simp [m,written,rows,lb,ra,l,r]
    have idB : lb.hole.id = "B" := by simp [lb,mark]; split <;> rfl
    have idA : ra.hole.id = "A" := by simp [ra,mark]; split <;> rfl
    have gf : m.wantOf lb.hole.id = {false} := by rw [idB]; exact goalB
    have gt : m.wantOf ra.hole.id = {true} := by rw [idA]; exact goalA
    have source : m.stated.holds = ∅ := facts
    have nf : lb.needs.getD [] = [] := by simp [lb,mark]; split <;> exact noNeeds
    have needed : ra.needs.getD [] = ["B"] := by simp [ra,mark]; split <;> exact deps
    have f : LifecycleHoleContext.Filled lb ↔ "B" ∈ hit := by
      unfold lb mark
      simp only [Option.isSome_none,Bool.false_eq_true,if_false,show l.hole.id = "B" from rfl]
      split <;> simp [l,draft,Proposal.draft,proposal,lem,b,child,LifecycleHoleContext.Filled,LifecycleHoleContext.fill] <;> assumption
    have g : LifecycleHoleContext.Filled ra ↔ "A" ∈ hit := by
      unfold ra mark
      simp only [Option.isSome_none,Bool.false_eq_true,if_false,show r.hole.id = "A" from rfl]
      split <;> simp [r,draft,Proposal.draft,proposal,last,a,child,LifecycleHoleContext.Filled,LifecycleHoleContext.fill] <;> assumption
    have haveB : LifecyclePlanBoundary.credited m lb ↔ "B" ∈ hit :=
      (LifecyclePlanBoundary.freeCredit m lb nf).trans f
    have haveA : LifecyclePlanBoundary.credited m ra ↔ "B" ∈ hit ∧ "A" ∈ hit := by
      constructor
      · intro h
        refine ⟨?_,g.mp (LifecyclePlanBoundary.creditFilled _ _ h)⟩
        by_contra miss
        let keep := fun t => t ≠ lb ∧ t ≠ ra
        have impossible : keep ra := by
          apply h keep
          intro t full need
          refine ⟨fun e => miss (f.mp (e ▸ full)),fun e => ?_⟩
          subst t
          obtain ⟨t,here,_,good⟩ := need "B" (by simp [needed])
          rcases good with old|⟨_,facts⟩
          · rw [rs] at here
            simp at here
            rcases here with rfl|rfl
            · exact old.1 rfl
            · exact old.2 rfl
          · have want : false ∈ m.wantOf "B" := by rw [← idB,gf]; simp
            rcases facts false want with old|⟨u,hu,old,_⟩
            · simp [source] at old
            · rw [rs] at hu
              simp at hu
              rcases hu with rfl|rfl
              · exact old.1 rfl
              · exact old.2 rfl
        exact impossible.2 rfl
      · rintro ⟨hb,ha⟩
        apply LifecyclePlanBoundary.creditRule _ _ (g.mpr ha)
        simp [LifecyclePlanBoundary.supports,needed]
        exact ⟨lb,by rw [rs]; simp,idB,.inl (haveB.mpr hb)⟩
    change (LifecycleFirstFit.facts m).holds = _
    ext v
    rw [LifecycleFirstFit.factsHeld]
    simp [rs,source,haveB,haveA,gf,gt]
    split_ifs <;> simp_all
  dsimp only
  rw [result,zero]
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [slots,show grants [] oneSet asked (items item) ∅ = fun _ => none from funext no,cover]

theorem jointTable (z : Fct) :
    joint [] oneSet asked ∅ ∅ (items item) ∅ z =
      (if z = ∅ then 48410/60000 else 0) +
      (if z = {false} then 549/20000 else 0) +
      (if z = {true,false} then 9943/60000 else 0) := by
  let k := items item
  have before : branch [] oneSet asked ∅ ∅ k ∅ ∅ z = if z = ∅ then 1 else 0 := by
    simp [branch,SituatedSplitRow.work,freshWork,installAll,SituatedHandOver.massBy,weight,
      show grants [] oneSet asked ∅ ∅ = fun _ => none from by funext i; simp [grants,selectedRows], SituatedHandOver.idleResult]
  have after : branch [] oneSet asked ∅ ∅ k k ∅ z =
      (if z = ∅ then 9/70 else 0) +
      (if z = {false} then (61/70)*(27/190) else 0) +
      (if z = {true,false} then 9943/13300 else 0) := by
    have ids : freshWork k = {"B","A"} := by
      ext i
      simp [freshWork,k,items,item,draft,Proposal.draft,proposal,lem,last,a,b]
      aesop
    have wk : SituatedSplitRow.work ∅ k k = {"B","A"} := by simp [SituatedSplitRow.work,ids]
    have rates : partRate asked k "B" = 61/70 ∧ partRate asked k "A" = 163/190 := by
      have j : fillChance (draft.parts.get ⟨0,by decide⟩) = 61/70 ∧
          fillChance (draft.parts.get ⟨1,by decide⟩) = 163/190 := by
        have a0 : LifecycleClick.liveWins none (post (draft.parts.get ⟨0,by decide⟩)) := twoPasses.1
        have a1 : LifecycleClick.liveWins none (post (draft.parts.get ⟨1,by decide⟩)) := twoPasses.2
        simp only [fillChance,if_pos a0,if_pos a1]
        norm_num [prob,passing,bound,post,update,provisional,LifecycleTurn.Examples.instrument,
          draft,Proposal.draft,proposal,lem,last,a,b]
      simp [partRate,show asked.current = none by rw [asked,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]; rfl,k,items,item,draft,Proposal.draft,proposal,lem,last,a,b]
      exact j
    have table : installAll asked k.toList = install asked draft := by simp [installAll,k,items,item]
    let out := fun u : Finset K => result asked (install asked draft)
      (u.biUnion fun i => Sum.elim (fun x => {x}) (fun _ => ∅) i)
      (grants [] oneSet asked k (u.biUnion fun i => Sum.elim (fun _ => ∅) (fun j => {j}) i)) ∅
    have base : out ∅ = ∅ := by simpa [out,k] using outcomes ∅ (.inl rfl)
    have one : out {.inl "B"} = {false} := by simpa [out,k] using outcomes {.inl "B"} (.inr (.inl rfl))
    have other : out {.inl "A"} = ∅ := by simpa [out,k] using outcomes {.inl "A"} (.inr (.inr (.inl rfl)))
    have both : out slots = {true,false} := by simpa [out,k,slots] using outcomes slots (.inr (.inr (.inr rfl)))
    unfold branch
    rw [table,wk]
    let q := Sum.elim (fun i => if i ∈ freshWork k then partRate asked k i else SituatedHandOver.rate asked i)
      (SituatedSplitRow.q asked [] oneSet)
    change massBy q _ out z = _
    have n : (.inl "B" : K) ≠ .inl "A" := by simp
    rw [show (({"B","A"} : Finset String).image Sum.inl ∪ (∅ : Finset (SituatedSplitRow.Base [] oneSet)).image Sum.inr : Finset K) = slots by simp [slots]]
    unfold massBy
    rw [slots,show ({.inl "A"} : Finset K) = insert (.inl "A") ∅ by simp,
      Finset.sum_powerset_insert (show (.inl "B" : K) ∉ insert (.inl "A") ∅ by simp),
      Finset.sum_powerset_insert (show (.inl "A" : K) ∉ ∅ by simp),
      Finset.sum_powerset_insert (show (.inl "A" : K) ∉ ∅ by simp)]
    have pair : out {.inl "B",.inl "A"} = {true,false} := both
    have d : ({.inl "A"} : Finset K) \ {.inl "B"} = {.inl "A"} := by simp [n.symm]
    have e : ({.inl "A"} : Finset K) \ {.inl "B",.inl "A"} = ∅ := by simp
    simp [base,one,other,pair,weight,q,ids,rates.1,rates.2,n,d,e]
    split_ifs <;> ring
  have value : success item = 133/600 := by
    change approval draft = _
    have eq : (Finset.univ : Finset (Fin draft.parts.length)) = {⟨0,by decide⟩,⟨1,by decide⟩} := by decide +kernel
    rw [approval,eq,Finset.prod_pair (by decide +kernel)]
    norm_num [prob,passing,bound,proposalAdequacy,draft,Proposal.draft,proposal,lem,last,a,b]
  change joint [] oneSet asked ∅ ∅ k ∅ z = _
  rw [joint,show k = insert item ∅ by simp [k,items],Finset.sum_powerset_insert (by simp)]
  simp only [Finset.powerset_empty,Finset.sum_singleton,weight,Finset.sdiff_empty,Finset.sdiff_self,
    Finset.prod_empty,Finset.prod_insert (by simp : item ∉ (∅ : Finset _)),value]
  rw [show insert item ∅ = k from rfl,before,after]
  split_ifs <;> ring

theorem requestOne (s : SavedOn Bool) (item : SituatedSplitRow.Candidate Bool) (none : SituatedHandOver.attempts view s = ∅)
    (free : SituatedHandOver.free s) (q : SituatedSplitRow.typingChance s "initial" = 1/4)
    (facts : s.mission.wantOf "initial" = {true}) (z : Fct) :
    predictionAfter (planDist view s item) (request item) z =
      (if z = ∅ then 3/4 else 0) + (if z = {true} then 1/4 else 0) := by
  simp [predictionAfter,planDist,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    SituatedSplitRow.q,SituatedFitRow.yields,request,DarkTower.AIF.CascadeBuild.step,DarkTower.AIF.CascadeBuild.start,none,SituatedHandOver.contextFree _ _ free]
  rw [show ({x : SituatedSplitRow.Base [] oneSet | x = Sum.inr ⟨"initial",by simp⟩} : Finset _) = {Sum.inr ⟨"initial",by simp⟩} by ext; simp]
  rw [Finset.image_singleton,show ({Sum.inr (Sum.inr ⟨"initial",by simp⟩)} : Finset (String ⊕ SituatedSplitRow.Base [] oneSet)) =
    insert (Sum.inr (Sum.inr ⟨"initial",by simp⟩)) ∅ by simp,Finset.sum_powerset_insert (by simp)]
  simp [q,facts]
  split_ifs <;> ring

theorem lowerFit (l r : Fct → ℝ)
    (left : ∀ z, l z = (if z = ∅ then 3/4 else 0) + (if z = {true} then 1/4 else 0))
    (right : ∀ z, r z = (if z = ∅ then 48410/60000 else 0) +
      (if z = {false} then 549/20000 else 0) + (if z = {true,false} then 9943/60000 else 0)) :
    endCost {true} l < endCost {true} r := by
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost visibleCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),Finset.sum_pair (by decide +kernel)]
  simp only [left,right]
  norm_num [factWeight,factBase,show (∅ : Fct) ≠ {true,false} by decide +kernel,
    show ({true} : Fct) ≠ {true,false} by decide +kernel,show ({false} : Fct) ≠ {true,false} by decide +kernel,
    show ({true,false} : Fct) ≠ {true} by decide +kernel]
  have h0 := (abs_le.mp (logRange (3/4) (-1/7) 0 (by norm_num) (by norm_num) (by norm_num))).2
  have h1 := (abs_le.mp (logRange (1/4/3) (1/7) 4 (by norm_num) (by norm_num) (by norm_num))).2
  have h2 := (abs_le.mp (logRange (48410/60000) (-1159/10841) 0 (by norm_num) (by norm_num) (by norm_num))).1
  have h4 := (abs_le.mp (logRange (549/20000) (-38/587) 5 (by norm_num) (by norm_num) (by norm_num))).1
  have h5 := (abs_le.mp (logRange (9943/60000/3) (-1307/21193) 4 (by norm_num) (by norm_num) (by norm_num))).1
  norm_num at h0 h1 h2 h4 h5
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem jointChoice (t : SavedOn Bool) (none : SituatedHandOver.attempts view t = ∅) (z : Fct) :
    predictionAfter (planDist view t item) (choice item) z =
      joint [] oneSet t ∅ ∅ (items item) ∅ z := by
  have no : ¬ SituatedSplitRow.simple t (items item) := by
    simp [SituatedSplitRow.simple,items,item,SituatedSplitRow.flatPart,draft,Proposal.draft,proposal,lem,last,a,b]
  let i : ↥(items item) := ⟨item,by simp [items]⟩
  let d : DarkTower.AIF.CascadeBuild.Partial (options item) Empty := DarkTower.AIF.CascadeBuild.step .handOver
    (DarkTower.AIF.CascadeBuild.step (.addSquare (choice item)) DarkTower.AIF.CascadeBuild.start)
  have active : SituatedSplitRow.active [] oneSet (items item) d = {i} := by
    ext x; simp [SituatedSplitRow.active,d,DarkTower.AIF.CascadeBuild.step,DarkTower.AIF.CascadeBuild.start,choice,i]
    exact fun _ => Subsingleton.elim _ _
  have proj : (SituatedSplitRow.project [] oneSet (items item) d).squares = ∅ := by
    ext x; simp [SituatedSplitRow.project,d,DarkTower.AIF.CascadeBuild.step,DarkTower.AIF.CascadeBuild.start,choice]
  have yes : SituatedSplitRow.choices [] oneSet (items item) d = items item := by
    rw [SituatedSplitRow.choices,active,Finset.image_singleton]
  change (SituatedSplitRow.prediction view t [] oneSet (items item)).mass d ∅ z = _
  simp only [SituatedSplitRow.prediction,SituatedSplitRow.retain,active,Finset.singleton_ne_empty,show d.phase = .justHanded from rfl,
    ne_eq,not_true_eq_false,or_false,if_false,yes,if_pos no,none,proj]

theorem nextFit (t : SavedOn Bool) (ps : Supply Bool)
    (same : t.mission = asked.mission)
    (log : t.trail = asked.trail ∨ t.trail = asked.trail ++ [duplicateFit])
    (splitLog : t.splits = asked.splits) (cost : t.current = asked.current) :
    plan t view ps = .act (.fitRow "initial") [] [] := by
  have h := onlyFit t ps (by rw [same,savedDraft.1,firstNote]) (by
    right
    rw [savedDraft.1] at log
    rcases log with e|e
    · exact .inl e
    · exact .inr (.inl (by rw [e]; rfl)))
  have rows : t.mission.rows = [parent] := by rw [same]; exact onReview.1
  have wait : pending view t "initial" = [draft] := by
    have old := savedDraft.2
    unfold pending at old ⊢
    have reviewSame : reviewedName t "initial" draft.name ↔ reviewedName asked "initial" draft.name := by
      simp only [reviewedName,splitLog]
      rcases log with e|e <;> simp [e,duplicateFit]
    have matchShares : sharesMatch t draft ↔ sharesMatch asked draft := by
      simp only [sharesMatch,storedPrior,same]
    rw [onReview.2.2.2.2] at log old
    rcases log with e|e <;> rw [e] <;> simp [duplicateFit,used,mentioned,Ledger.splits,
      same,splitLog,onReview.2.2.2.2,onReview.2.2.2.1,draft,Proposal.draft,proposal,lem,last,a,b,
      narrowPattern,patternOn,note,citation] at old ⊢
    all_goals refine ⟨reviewSame.not.mpr old.1,matchShares.mpr old.2.1,?_⟩
    all_goals rw [e]
    all_goals simp [duplicateFit,narrowPattern,patternOn,note,citation]
    all_goals refine ⟨old.2.2.1,?_⟩
    all_goals
      have parentEq : parentStatement t = parentStatement asked := by
        funext row
        simp [parentStatement,e,onReview.2.2.2.2]
      unfold availableParent parentOn namesPresent
      simp only [same,parentEq]
      exact old.2.2.2
  have extra : SituatedNextMove.extra view t = [item] := by
    have ready : canAsk view t parent := by
      rw [onReview.2.2.2.2] at log
      rcases log with e|e <;>
        simp [canAsk,listedAsk,workerReady,canFill,Available,narrow,inHandParts,singleMiss,owed,finish,settled,
          e,same,savedDraft.1,firstNote,quote.2.1,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,Finset.subset_iff,fresh,LifecycleStart.start,
          parent,LifecycleStart.row,view,oneView,conditions,JudgedList.issue,JudgedList.goals,parentStatement,
          narrowPattern,patternOn,note,citation,LifecycleHoleWork.CanWork,duplicateFit]
    have write : needsWrite "initial" view.textHash t.trail.reverse = false := by
      rw [onReview.2.2.2.2] at log
      rcases log with e|e <;> simp [e,needsWrite,duplicateFit]
    rw [SituatedNextMove.extra,rows]
    simp [item,askNow,wait,ready,write,show parent.hole.id = "initial" from rfl]
  have shares : SituatedSplitRow.readyEntry t item := by
    have ok := (batch.2.2.2.2 draft (by simp)).2.2.2.2.2.shares
    simpa [SituatedSplitRow.readyEntry,item,sharesMatch,prior,same,savedDraft.1] using ok
  have none := h.2.2.2.2.1
  apply pickedBy view t item ps h.2.2.2.1 h.2.1 none extra h.2.2.2.2.2.1 rfl shares h.2.2.1
    (request item) (choice item) (fun k => (entries item k).symm)
  have eqTable : joint [] oneSet t ∅ ∅ (items item) ∅ = joint [] oneSet asked ∅ ∅ (items item) ∅ := by
    have tables : SituatedHandOver.SameTable t asked := ⟨by rw [same],by rw [same],by rw [same]⟩
    funext z
    unfold joint
    apply Finset.sum_congr rfl
    intro yes _
    have ts := SituatedSplitRow.installSame tables yes.toList
    have grant : grants [] oneSet t yes = grants [] oneSet asked yes := by
      funext u i
      have yields : SituatedFitRow.yields [] t oneSet = SituatedFitRow.yields [] asked oneSet := by
        funext x
        rcases x with x|x
        · exact Fin.elim0 x
        · simp [SituatedFitRow.yields,same]
      simp only [grants,same,yields]
    simp only [branch,grant,tables.resultEq ts,Finset.image_empty,Finset.union_empty,massBy]
    refine congrArg (fun x => weight success (items item) yes * x) ?_
    apply Finset.sum_congr rfl
    intro u hu
    have ok : ∀ i ∈ ((SituatedSplitRow.work ∅ (items item) yes).image Sum.inl : Finset K),
        Sum.elim (fun i => if i ∈ freshWork yes then partRate t yes i else SituatedHandOver.rate t i)
          (SituatedSplitRow.q t [] oneSet) i =
        Sum.elim (fun i => if i ∈ freshWork yes then partRate asked yes i else SituatedHandOver.rate asked i)
          (SituatedSplitRow.q asked [] oneSet) i := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      simp [SituatedHandOver.rate,prior,same,partRate,cost]
    simp only [SituatedHandOver.weight]
    rw [Finset.prod_congr rfl (fun i h => ok i ((Finset.mem_powerset.mp hu) h)),
      Finset.prod_congr rfl (fun i h => congrArg (fun v => 1 - v) (ok i (Finset.mem_sdiff.mp h).1))]
  rw [h.2.2.2.2.2.2.2,show predictionAfter (planDist view t item) (choice item) = _ from funext (jointChoice t none),eqTable]
  exact lowerFit _ _ (requestOne _ _ none (by simp [SituatedHandOver.free,rows,parent,LifecycleStart.row]) h.2.2.2.2.2.2.1 (by rw [same]; exact onReview.2.1)) jointTable

def firstTrace := drive reply 4 listedStart view []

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
    show startInput.preferences.lower.history.isEmpty = true from rfl, true_and, if_true]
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



theorem repeats (t : SavedOn Bool) (h : t.trail = asked.trail ∨ t.trail = asked.trail ++ [duplicateFit]) :
    apply view t (.fitRow "initial") fit = {t with trail := t.trail ++ [duplicateFit]} := by
  have old : narrowPattern.patternHash ∈ answered "initial" view.textHash t := by
    rw [answered,List.mem_append]
    right
    apply List.mem_filterMap.mpr
    refine ⟨.fitted (note narrowPattern "One fact") .fits (some {true}),?_,rfl⟩
    rw [onReview.2.2.2.2] at h
    rcases h with e|e <;> simp [e]
  simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [refusedFitAgain _ _ _ _ old]
  rfl

theorem retrySave : retry = {asked with trail := asked.trail ++ [duplicateFit]} :=
  repeats _ (.inl rfl)

theorem againSave : again = {asked with trail := asked.trail ++ [duplicateFit,duplicateFit]} := by
  rw [again,repeats _ (.inr (by rw [retrySave])),retrySave]
  simp

def endMark : EntryOn Bool := .lengthReached 4 false false [.draft "initial" view.textHash draft.name] false
def endedSave := appendPassive again endMark

set_option maxHeartbeats 800000 in
theorem firstFour : firstTrace.moves.map MoveOn.action =
    [.fitRow "initial",ask,.fitRow "initial",.fitRow "initial"] ∧
    firstTrace.last = again ∧ firstTrace.ending = .lengthReached 4 ∧
    firstTrace.saved = endedSave ∧ firstTrace.planTies = 1 := by
  have openRow : delivered again = false := by
    rw [againSave]
    exact (onlyFit asked [narrowPattern] (by rw [savedDraft.1,firstNote]) (.inr (.inl (by rw [savedDraft.1])))).2.1
  have first : plan asked view [narrowPattern] = .act (.fitRow "initial") [] [] :=
    nextFit _ _ rfl (.inl rfl) rfl rfl
  have second : plan retry view [narrowPattern,narrowPattern] = .act (.fitRow "initial") [] [] :=
    nextFit _ _ (by rw [retrySave]) (.inr (by rw [retrySave])) (by rw [retrySave]) (by rw [retrySave])
  simp only [firstTrace,driveStepDefault,driveZero,performed,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,
    question,show reply onList view ask = .proposals [draft] from rfl,
    show (step onList view ask (.proposals [draft]) [some ask,some (.fitRow "initial")]).after = asked from rfl,
    show (SituatedMove.step view onList ask (.proposals [draft])).2 = view from rfl,
    show extend [narrowPattern] onList view ask (.proposals [draft]) = [narrowPattern] from rfl,
    first,show reply asked view (.fitRow "initial") = fit from rfl,
    show (step asked view (.fitRow "initial") fit).after = retry from rfl,
    show (SituatedMove.step view asked (.fitRow "initial") fit).2 = view from rfl,
    show extend [narrowPattern] asked view (.fitRow "initial") fit = [narrowPattern,narrowPattern] from rfl,
    second,show reply retry view (.fitRow "initial") = fit from rfl,
    show (step retry view (.fitRow "initial") fit).after = again from rfl,
    show (SituatedMove.step view retry (.fitRow "initial") fit).2 = view from rfl,
    openRow,Bool.false_eq_true,if_false,Ending.advance]
  refine ⟨rfl,trivial,trivial,?_,rfl⟩
  have openDraft : pending view again "initial" = [draft] := by
    have q := savedDraft.2
    rw [againSave]
    simp [pending,onReview.2.2.2.2,onReview.2.2.2.1,reviewedName,duplicateFit,sharesMatch,used,mentioned,Ledger.splits,draft,Proposal.draft,proposal,lem,last,a,b,narrowPattern,patternOn,note,citation] at q ⊢
    exact q
  have noType : Action.typeHole "initial" (key narrowPattern) ∉ actions view again := by
    have h := onlyFit again [] (by rw [againSave,savedDraft.1,firstNote])
      (.inr (.inr (.inr (by rw [againSave,savedDraft.1]; rfl))))
    rw [h.1]; simp
  have noFit : remaining again view (.fitted (note narrowPattern "One fact") .fits (some {true})) = [] := by
    rw [remaining]
    split
    · rfl
    · rw [if_neg (fun h => noType h.2.2.2)]
  have pendingWork : remaining again view (.proposals "initial" view.textHash [draft]) =
      [.draft "initial" view.textHash draft.name] := by simp [remaining,openDraft]
  have created : (step listedStart view (.fitRow "initial") fit).created =
      [.fitted (note narrowPattern "One fact") .fits (some {true})] := by
    change onList.trail.drop listedStart.trail.length = _
    rw [firstNote,quote.1]; rfl
  have submitted : (step onList view ask (.proposals [draft]) [some ask,some (.fitRow "initial")]).created =
      [.proposals "initial" view.textHash [draft]] := by
    change asked.trail.drop onList.trail.length = _
    rw [savedDraft.1]; exact List.drop_left
  have third : (step asked view (.fitRow "initial") fit).created = [duplicateFit] := by
    change retry.trail.drop asked.trail.length = _
    rw [retrySave]; exact List.drop_left
  have fourth : (step retry view (.fitRow "initial") fit).created = [duplicateFit] := by
    change again.trail.drop retry.trail.length = _
    rw [again,repeats _ (.inr (by rw [retrySave]))]; exact List.drop_left
  simp only [TraceOn.saved,TraceOn.lengthEntry,TraceOn.left,List.any_cons,List.flatMap_cons,List.flatMap_nil,
    created,submitted,third,fourth,List.cons_append,List.nil_append,List.append_nil,noFit,pendingWork]
  simp [endedSave,endMark,againSave,onReview.2.2.2.2,previousBare,duplicateFit,remaining,MoveOn.typed,MoveOn.heldResult,step,ask]

theorem savedFirst : store' startInput reply = Function.update startInput.saved "a" (some endedSave) := by
  rw [store',firstClick]
  have four : firstTrace.moves.length = 4 := by simpa using congrArg List.length firstFour.1
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({firstTrace with listIssue := none} : TraceOn Bool).saved = endedSave := firstFour.2.2.2.1
  dsimp only at e ⊢
  rw [firstFour.2.2.1] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startInput.saved "a" firstTrace.moves =
      if firstTrace.moves.isEmpty then startInput.saved else Function.update startInput.saved "a" (some (persisted firstTrace.last)) :=
    savedLast reply 4 listedStart view startInput.saved "a" []
  rw [w]
  split <;> simp [persistedEq endedSave (show endedSave.current = none by
    change again.current = none
    rw [again,WholeClick.applyCurrent,retry,WholeClick.applyCurrent,asked,WholeClick.applyCurrent,onList,WholeClick.applyCurrent]
    rfl)]


theorem remains : delivered endedSave = false ∧ pending view endedSave "initial" = [draft] ∧
    (SelectionFeasibility.fromSave (some endedSave)).val = 2/3 := by
  refine ⟨?_,?_,?_⟩
  · rw [endedSave,againSave]
    exact (onlyFit asked [narrowPattern] (by rw [savedDraft.1,firstNote]) (.inr (.inl (by rw [savedDraft.1])))).2.1
  · have h := savedDraft.2
    rw [endedSave,againSave]
    simp [pending,appendPassive,onReview.2.2.2.2,onReview.2.2.2.1,reviewedName,duplicateFit,sharesMatch,endMark,used,mentioned,Ledger.splits,draft,Proposal.draft,proposal,lem,last,a,b,narrowPattern,patternOn,note,citation] at h ⊢
    exact h
  · have h := SelectionFeasibility.empty again (by simp [againSave,onReview.2.2.2.2,duplicateFit,SelectionFeasibility.observation])
    change SelectionFeasibility.chance (SelectionFeasibility.read endedSave) = _
    rw [SelectionFeasibility.read,endedSave,endMark,SelectionFeasibility.lengthReading _ _ _ _ _ _,h.1]
    exact SelectionFeasibility.initial

end
end DarkTower.WarMachine.WholeClick.SplitExample.Quoted
