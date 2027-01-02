import DarkTower.WarMachine.WholeClickSplit

/-! A single condition on a fresh save. SituatedSplitRow forecasts
the last step's credit only with its lemma. The click checks the recorded need.
The second attempt has its own receipt. A positive answer between clicks
restores the chance to one half. The plan retries, and the original draft
is pending again here when its shares match the new belief, the
parent still matches and the part names are still free. -/
namespace DarkTower.WarMachine.WholeClick.SplitExample.LemmaRun
open scoped Classical
open LifecycleClick hiding answer
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults LifecycleSplit
open LifecycleSplit.Example (a b reviewed reading)
open LifecycleSplit.Example.Refusal (input parent)
open SelectionRunRecord (run selected dispose)
noncomputable section

def full := patternOn input true
def lemmaFit := LifecycleSplit.Example.pattern parent true {true}
def view : ViewOn Bool := {oneView input true with entries := samples [key full,key lemmaFit]}
def sentence := "Show true"
def fit := VerdictOn.fit [(full,sentence,.fits)]
def typing := VerdictOn.typing full sentence "type" .adequate
def typeAction := Action.typeHole "initial" (key full)
def attempt := Action.attemptFill "initial"
def question := Action.askSplit "initial"
def propose := Action.splitBy "initial" "lemma"
def initial := fresh input true
def checked := apply view initial (.fitRow "initial") fit
def typed := apply view checked typeAction typing
def hole : Row := {parent with hole := {parent.hole with typing := .typed sentence}, belief := some (1/10)}
def blocked (ticket : String) : VerdictOn Bool := .notDone "initial" sentence "worker" "Need the lemma" ticket
def low := apply view typed attempt (blocked "first")
def lem := {b with share := 11/20}
def last := {a with share := 2/11, needs := ["B"]}
def proposal : Proposal Bool :=
  let text := "Use the lemma to show true"
  ⟨hole,"author",text,some (reviewed parent true {true} text),[lem,last],
    view.text,some (lemmaFit,.fits),fun _ => .reason 2,"lemma",[],""⟩
def draft := proposal.draft
def asked := apply view low question (.proposals [draft])
def mark := EntryOn.lengthReached (V := Bool) 4 true true [.draft "initial" view.textHash draft.name]
def saved := appendPassive asked mark
def answerStore' (store : StoreOn Bool) := answerStore store "a" 4 "The missing input is ready." "answer" true
def restoredSave := LifecycleClick.answer saved 4 "The missing input is ready." "answer" true
def again := apply view restoredSave attempt (blocked "second")
def installed := apply view again propose (.review proposal)
def fillLemma := Action.attemptFill "B"
def fillLast := Action.attemptFill "A"
def proofLemma := LifecycleSplit.Example.pass lem
def proofLast : VerdictOn Bool := .fill last.statement
  {evidence .passingWitness with holeId := "A",artifactRevision := "finish"}
def proved := apply view installed fillLemma proofLemma
def finished := apply view proved fillLast proofLast
def startCase : ClickInputOn Bool :=
  ⟨freshRaw,fun _ => input.text,fun _ => none,fun _ => view,fun _ => true,fun _ => none,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none,WholeClickTables.initial⟩
def reply : ReplyOn Bool := fun s _ m => match m with
  | .fitRow _ => fit
  | .typeHole .. => typing
  | .attemptFill "initial" => blocked (if s.trail.length = 2 then "first" else "second")
  | .askSplit _ => .proposals [draft]
  | .splitBy .. => .review proposal
  | .attemptFill "B" => proofLemma
  | .attemptFill "A" => proofLast
  | _ => .nothing

theorem fitted : checked = {initial with trail := [.fitted (note full sentence) .fits (some ∅)]} := by
  have named : askable view initial "initial" full := by
    simp [askable,listedPattern,view,oneView,keys,full,patternOn,initial,fresh,answered,refused,key]
  simp only [checked,fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩]
  simp [missing,finish,initial,fresh,LifecycleStart.start,LifecycleStart.row,full,patternOn]

def row := {hole with belief := some (1/2)}
def typedTrail : List (EntryOn Bool) :=
  [.fitted (note full sentence) .fits (some ∅),
   .typing (LifecycleFirstFit.breadcrumb parent full (fun _ => sentence) "type" .adequate)]

theorem typedSave : typed = ⟨{initial.mission with rows := [row], wantOf := Function.update initial.mission.wantOf "initial" {true}},typedTrail,[],none⟩ := by
  have named : heldFit view checked "initial" full sentence := by
    rw [fitted]
    refine ⟨⟨rfl,rfl,by simp [view,key]⟩,⟨full.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex view.text checked.mission (judgments checked.trail)
      (LifecycleClick.single full) (only full) parent := by
    rw [fitted]
    exact oneEligible input true
  have covers : missing checked "initial" full = ∅ := by
    rw [fitted]
    simp [missing,initial,fresh,LifecycleStart.start,LifecycleStart.row,full,patternOn]
  change apply view checked (.typeHole parent.hole.id (key full)) (.typing full sentence "type" .adequate) = _
  rw [applyTyping view _ _ _ named ok covers]
  simp only [LifecycleFirstFit.write]
  rw [fitted]
  simp [LifecycleFirstFit.replaceRow,initial,fresh,LifecycleStart.start,parent,LifecycleStart.row,hole,row,
    typedTrail,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    only,LifecycleClick.single,full,patternOn]

def reportedEntry (ticket : String) := EntryOn.notDone (V := Bool)
  "initial" sentence "worker" "Need the lemma" ticket (1/2) (1/10) [] view.textHash

theorem reportedSave : low.mission.rows = [hole] ∧ low.trail = typedTrail ++ [reportedEntry "first"] ∧
    low.mission.wantOf "initial" = {true} ∧ low.splits = [] ∧ low.mission.stated.holds = ∅ := by
  rw [low,typedSave]
  simp [attempt,blocked,apply,prior,writeFill,canFill,Available,waitingNeed,assumed,settled,seenReport,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,Finset.subset_iff,
    initial,fresh,LifecycleStart.start,LifecycleStart.row,row,hole,parent,typedTrail,reportedEntry,
    update,provisional,LifecycleTurn.Examples.instrument]
  norm_num
  rfl

theorem sharesHere : shares (1/10) 2 = [11/20,2/11] := Worker.shareValues

theorem reviewedBeliefs : before proposal = 1/10 ∧ after proposal = 11/18 ∧
    lem.posterior = 11/12 ∧ last.posterior = 2/3 := by
  norm_num [before,after,proposal,lem,last,a,b,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem firstReport : askNow view low hole := by
  obtain ⟨rows,trail,goal,_,facts⟩ := reportedSave
  simp [askNow,canAsk,listedAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,settled,
    finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,rows,trail,goal,facts,hole,parent,LifecycleStart.row,
    needsWrite,pending,typedTrail,reportedEntry,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,view,oneView]
theorem validDraft (s : SavedOn Bool) (rows : s.mission.rows = [hole])
    (goal : s.mission.wantOf "initial" = {true}) (facts : s.mission.stated.holds = ∅)
    (log : s.splits = []) (cite : sourceText s hole view.text (.reason 2) = some "Need the lemma")
    (pure : writtenBy lemmaFit.patternHash lemmaFit.judge s.trail = false)
    (ids : "A" ∉ used ⟨s⟩ ∧ "B" ∉ used ⟨s⟩) :
    Valid ⟨s⟩ draft := by
  refine ⟨typedParent _ _ ⟨by rw [rows]; simp [draft,Proposal.draft,proposal],rfl⟩
      (by simp [namesPresent,rows,hole,parent,LifecycleStart.row]),
    rfl,?_,by decide,by decide,by simp [rows],by decide,by decide,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [draft,Proposal.draft,proposal,lem,last,a,b,before,hole]
  · simp [draft,Proposal.draft,proposal,lem,last,a,b,rows,log,Ledger.splits,ids,
       hole,parent,LifecycleStart.row,goal]
    norm_num
  · intro x hx
    rw [show draft.parent.hole.id = "initial" from rfl,goal] at hx
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),hx⟩
  · rw [show before draft = 1/10 by norm_num [draft,Proposal.draft,proposal,lem,last,a,b,before],
       show draft.parts.length = 2 from rfl,sharesHere]
    rfl
  · refine ⟨lemmaFit,.fits,rfl,rfl,⟨by simp [lemmaFit,LifecycleSplit.Example.pattern],?_,pure⟩,?_,?_⟩
    · intro i _
      refine ⟨"Need the lemma",cite,rfl,by simp [draft,Proposal.draft,proposal,hole,LifecycleHoleContext.Filled],
        ⟨rfl,rfl,?_,by simp [lemmaFit,LifecycleSplit.Example.pattern],by simp [lemmaFit,LifecycleSplit.Example.pattern],by simp [lemmaFit,LifecycleSplit.Example.pattern]⟩,
        rfl,?_,⟨⟨true,by simp [lemmaFit,LifecycleSplit.Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _; exact (by decide : 0 < 4 ∧ 4 ≤ "Need the lemma".utf8ByteSize)
      · simp [draft,Proposal.draft,proposal,hole,parent,LifecycleStart.row,rows,goal,facts,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
          LifecycleHoleContext.Filled,Finset.subset_iff]
    · intro x h
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),h⟩
    · intro x hx _
      simpa [draft,Proposal.draft,proposal,hole,parent,LifecycleStart.row,goal,lemmaFit,LifecycleSplit.Example.pattern] using hx
  · simp [draft,Proposal.draft,proposal,lem,last,a,b,BuiltOK]
  · simp [draft,Proposal.draft,proposal,hole,parent,LifecycleStart.row]
  · simp [draft,Proposal.draft,proposal,lem,last,a,b]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,draft,Proposal.draft,proposal,
      lem,last,a,b,rows,log,goal,facts,hole,parent,LifecycleStart.row,spareNames]

theorem sameFacts (s : SavedOn Bool) (rows : s.mission.rows = [hole])
    (goal : s.mission.wantOf "initial" = {true}) (facts : s.mission.stated.holds = ∅)
    (log : s.splits = []) (cite : sourceText s hole view.text (.reason 2) = some "Need the lemma")
    (pure : writtenBy lemmaFit.patternHash lemmaFit.judge s.trail = false)
    (ids : "A" ∉ used ⟨s⟩ ∧ "B" ∉ used ⟨s⟩) :
    accepts ⟨s⟩ proposal := by
  have v := validDraft s rows goal facts log cite pure ids
  refine ⟨{v with parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_},?_,?_⟩
  · simp [proposal,lem,last,a,b,rows,log,Ledger.splits,ids,hole,parent,LifecycleStart.row,goal]
    norm_num
  · intro x h
    exact ⟨last,by simp [proposal],by simpa [proposal,hole,parent,LifecycleStart.row,goal,last,a] using h⟩
  · obtain ⟨f,w,e,writer,cites,coverage,out⟩ := v.fitted
    have eq : f = lemmaFit := congrArg Prod.fst (Option.some.inj e.symm)
    subst f
    refine ⟨lemmaFit,w,e,writer,cites,?_,out⟩
    intro x h
    exact ⟨last,by simp [proposal],by simpa [draft,Proposal.draft,proposal,lemmaFit,LifecycleSplit.Example.pattern,last,a] using h⟩
  · simp [proposal,lem,last,a,b,BuiltOK]
  · simp [proposal,lem,last,a,b]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,proposal,
      lem,last,a,b,rows,log,goal,facts,hole,parent,LifecycleStart.row,spareNames]
  · simp [approved,reviewed,patternName,LifecycleSplit.Example.pattern,lemmaFit,LifecycleFirstFit.proposal,proposal,lem,last,
      a,b,LifecycleSplit.Example.ballot,reading,voteOK,observedBy,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional,hole,parent,LifecycleStart.row,input,LifecycleStart.Example.single]
  · rw [reviewedBeliefs.1,reviewedBeliefs.2.1]; norm_num
def panel : List (EntryOn Bool) := [.proposals "initial" view.textHash [draft]]
def continued := EntryOn.operatorAnswer (V := Bool) 4 "The missing input is ready." "answer" true ["initial"]
def firstLog := typedTrail ++ [reportedEntry "first"]
def secondLog := firstLog ++ panel ++ [mark,continued,reportedEntry "second"]

theorem batch (s : SavedOn Bool) (rows : s.mission.rows = [hole])
    (goal : s.mission.wantOf "initial" = {true}) (facts : s.mission.stated.holds = ∅)
    (log : s.splits = []) (cite : sourceText s hole view.text (.reason 2) = some "Need the lemma")
    (pure : writtenBy lemmaFit.patternHash lemmaFit.judge s.trail = false)
    (ids : "A" ∉ used ⟨s⟩ ∧ "B" ∉ used ⟨s⟩)
    (ready : askNow view s hole) (unused : ¬ reviewedName s "initial" draft.name) :
    draftBatch view s hole [draft] := by
  refine ⟨ready,by simp,by simp,by simp [draft,Proposal.draft,proposal,lem,last,a,b],?_⟩
  intro p hp
  rw [List.mem_singleton.mp hp]
  exact ⟨by decide,rfl,by simp [unreviewed,draft,Proposal.draft,proposal,lem,last,a,b],
    unused,⟨rfl,lemmaFit,.fits,rfl,⟨rfl,rfl,by simp [view,lemmaFit,key,LifecycleSplit.Example.pattern]⟩,rfl⟩,
    validDraft _ rows goal facts log cite pure ids⟩

theorem batchFirst : draftBatch view low hole [draft] := by
  obtain ⟨rows,trail,goal,log,facts⟩ := reportedSave
  apply batch _ rows goal facts log _ _ _ firstReport
  all_goals simp [trail,log,rows,typedTrail,reportedEntry,sourceText,reviewedName,used,mentioned,Ledger.splits,
    full,patternOn,hole,parent,LifecycleStart.row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal,view,oneView,lemmaFit,LifecycleSplit.Example.pattern,note,citation,input,LifecycleStart.Example.single,LifecycleStart.Example.text]

theorem askedSave : asked = {low with trail := firstLog ++ panel} := by
  rw [asked,question,apply,askReply,if_pos ⟨hole,rfl,batchFirst⟩,reportedSave.2.1]
  rfl

theorem lowCurrent : low.current = none := by
  rw [low,applyCurrent,typed,applyCurrent,checked,applyCurrent]
  rfl

theorem savedCurrent : saved.current = none := by
  change asked.current = none
  rw [asked,applyCurrent,lowCurrent]

theorem restoredCurrent : restoredSave.current = none := by
  unfold restoredSave LifecycleClick.answer
  split
  · split <;> exact savedCurrent
  · exact savedCurrent

theorem installedCurrent : installed.current = none := by
  rw [installed,applyCurrent,again,applyCurrent,restoredCurrent]

private theorem againCurrent : again.current = none := by
  rw [again,applyCurrent,restoredCurrent]

private theorem provedCurrent : proved.current = none := by
  rw [proved,applyCurrent,installedCurrent]


theorem reopened : restoredSave.mission.rows = [row] ∧ restoredSave.trail = firstLog ++ panel ++ [mark,continued] ∧
    prior restoredSave attempt = 1/2 ∧ pending view restoredSave "initial" = [] := by
  obtain ⟨rows,trail,goal,log,facts⟩ := reportedSave
  simp [restoredSave,saved,askedSave,firstLog,panel,mark,continued,LifecycleClick.answer,answerTarget,
    lowCurrent,retryReasons,restore,resetRow,restoredIds,appendPassive,putsBack,beats,prior,attempt,beforeFailures,
    closesFailures,failurePrior,canFill,Available,waitingNeed,settled,rows,goal,log,facts,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,typedTrail,reportedEntry,reviewedName,pending,
    sharesMatch,draft,Proposal.draft,proposal,lem,last,a,b,before,row,hole,parent,LifecycleStart.row]
  norm_num

theorem againSave : again.mission = low.mission ∧ again.splits = [] ∧ again.trail = secondLog := by
  obtain ⟨rows,trail,goal,log,facts⟩ := reportedSave
  have eq : restoredSave.mission = {low.mission with rows := [row]} := by
    have shape := reopened.1
    rw [restoredSave,saved,askedSave] at shape ⊢
    simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,rows] at shape ⊢
    exact shape
  have h : restoredSave.splits = [] := by
    rw [restoredSave,saved,askedSave]
    simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,log]
  rw [again]
  simp [attempt,blocked,apply,prior,restoredCurrent,writeFill,canFill,Available,waitingNeed,assumed,settled,seenReport,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,eq,reopened.2.1,goal,facts,
    row,hole,parent,LifecycleStart.row,typedTrail,reportedEntry,firstLog,panel,mark,continued,secondLog,
    update,provisional,LifecycleTurn.Examples.instrument]
  norm_num
  exact ⟨by cases e : low.mission; rw [e] at rows; simp at rows; simp [rows,hole,parent,LifecycleStart.row],h,rfl⟩

theorem againReview : accepts ⟨again⟩ proposal ∧ pending view again "initial" = [draft] ∧ canAsk view again hole := by
  obtain ⟨rows,trail,goal,log,facts⟩ := reportedSave
  obtain ⟨eq,nos,history⟩ := againSave
  have ok : accepts ⟨again⟩ proposal := by
    apply sameFacts _ (by rw [eq]; exact rows) (by rw [eq]; exact goal) (by rw [eq]; exact facts) nos
    all_goals simp [history,nos,eq,rows,typedTrail,reportedEntry,sourceText,used,mentioned,Ledger.splits,
      full,patternOn,hole,parent,LifecycleStart.row,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,view,oneView,lemmaFit,LifecycleSplit.Example.pattern,note,citation,input,LifecycleStart.Example.single,LifecycleStart.Example.text,secondLog,firstLog,panel,mark,continued]
  refine ⟨ok,?_,?_⟩
  · have matchShares : sharesMatch again draft := by
      have q := (batchFirst.2.2.2.2 draft (by simp)).2.2.2.2.2.shares
      simpa [sharesMatch,prior,eq] using q
    simp [pending,history,nos,secondLog,firstLog,panel,mark,continued,typedTrail,reportedEntry,
      reviewedName,draft,Proposal.draft,proposal]
    refine ⟨matchShares,?_,ok.1.available⟩
    simpa [draft,Proposal.draft,proposal,lem,last,a,b] using
      (show "B" ∉ used ⟨again⟩ ∧ "A" ∉ used ⟨again⟩ from by
        simp [used,mentioned,Ledger.splits,nos,eq,rows,history,secondLog,firstLog,panel,mark,continued,
          typedTrail,reportedEntry,hole,parent,LifecycleStart.row,LifecycleFirstFit.breadcrumb,
          LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,note,citation,full,patternOn])
  · right
    simp [workerReady,reported,workerHistory,canFill,Available,waitingNeed,settled,
      finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
      LifecycleHoleContext.Filled,Finset.subset_iff,eq,rows,history,goal,facts,hole,parent,LifecycleStart.row,
      secondLog,firstLog,panel,mark,continued,typedTrail,reportedEntry,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,view,oneView]
    exact ⟨"initial",sentence,"worker","Need the lemma","first",2⁻¹,10⁻¹,[],.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem installedSave : installed = (split ⟨again⟩ proposal).saved := by
  have good : ∃ r, r.hole.id = "initial" ∧ canAsk view again r := ⟨hole,rfl,againReview.2.2⟩
  have named : listedSplit view proposal := by
    exact (batchFirst.2.2.2.2 draft (by simp)).2.2.2.2.1
  simp [installed,propose,apply,reviewReply,good,againReview.2.1,draft,againReview.1,named]
  rfl

def left := child proposal lem
def rightPart := child proposal last
theorem table : installed.mission.rows = [left,rightPart] ∧
    installed.mission.wantOf "B" = {false} ∧ installed.mission.wantOf "A" = {true} ∧
    installed.mission.stated.holds = ∅ ∧ installed.splits =
    [⟨{again with current := none},proposal,true,[lem.posterior,last.posterior],false⟩] ∧ installed.trail = secondLog := by
  have ok := againReview.1
  have no : ¬ LifecycleSplit.complete (install again proposal) proposal := by
    simp [LifecycleSplit.complete,install,replace,proposal,lem,last,a,b,child,settled,goals,againSave.1,reportedSave.1,
      reportedSave.2.2.2.2,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,Finset.subset_iff]
  rw [installedSave]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [splitOpen _ _ ok no (by simp [Ledger.splits,againSave.2.1])]
  · simp [install,replace,proposal,lem,last,a,b,left,rightPart,againSave.1,reportedSave.1,hole,parent,LifecycleStart.row]
  · rfl
  · rfl
  · rw [install,againSave.1]; exact reportedSave.2.2.2.2
  · rw [split,if_pos ok,restoreSplits]
    simp [Ledger.splits,againSave.2.1,proposal]
    exact ok
  · rw [split,if_pos ok,restoreTrail]; exact againSave.2.2


def withLemma := {LifecycleHoleContext.fill left with belief := some (99/100)}
def withLast := {LifecycleHoleContext.fill rightPart with belief := some (18/19)}
def proofB := EntryOn.fill (V := Bool) lem.statement
  {evidence .passingWitness with holeId := "B",artifactRevision := "fill"} (11/12) (99/100) []
def proofA := EntryOn.fill (V := Bool) last.statement
  {evidence .passingWitness with holeId := "A",artifactRevision := "finish"} (2/3) (18/19) []

theorem firstFill : proved = writeFill installed withLemma proofB := by
  have written : proved = restoreCompleted (writeFill installed withLemma proofB) := by
    simp [proved,fillLemma,apply,prior,installedCurrent,LifecycleSplit.Example.pass,proofLemma,table.1,table.2.2.2.2.1,table.2.2.2.2.2,
      secondLog,firstLog,panel,mark,continued,typedTrail,reportedEntry,child,lem,last,a,b,withLemma,left,rightPart,
      LifecycleHoleContext.fill,canFill,Available,proposal,hole,parent,LifecycleStart.row,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,Part.posterior,reading,update,provisional,LifecycleTurn.Examples.instrument,
      repeatedRevision,proofB]
    norm_num
  have openPart : ¬ LifecycleSplit.complete (writeFill installed withLemma proofB) proposal := by
    simp [LifecycleSplit.complete,writeFill,table.1,table.2.1,table.2.2.1,table.2.2.2.1,child,lem,last,a,b,withLemma,left,rightPart,
      LifecycleHoleContext.fill,proposal,hole,parent,LifecycleStart.row,settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
  rw [written,restoreCompleted,show (writeFill installed withLemma proofB).splits = _ from table.2.2.2.2.1]
  simp only [List.foldr_cons,List.foldr_nil,activeNew,if_true,restoreRows,if_neg (not_and_of_not_left _ openPart)]

theorem withProof : proved.mission.rows = [withLemma,rightPart] ∧
    proved.mission.wantOf = installed.mission.wantOf ∧ proved.mission.stated.holds = ∅ ∧
    proved.splits = installed.splits ∧ proved.trail = secondLog ++ [proofB] := by
  rw [firstFill,writeFill]
  simp [table.1,table.2.2.2.1,table.2.2.2.2.2,left,rightPart,withLemma,child,lem,last,a,b,LifecycleHoleContext.fill]

theorem useProof : assumed proved rightPart = [] ∧ canFill proved rightPart "A" := by
  have credit : LifecyclePlanBoundary.credited proved.mission withLemma := by
    apply LifecyclePlanBoundary.creditRule
    · simp [withLemma,left,child,lem,b,LifecycleHoleContext.fill,LifecycleHoleContext.Filled]
    · simp [LifecyclePlanBoundary.supports,withLemma,left,child,lem,b,proposal,hole,parent,LifecycleStart.row,LifecycleHoleContext.fill]
  have metB : met proved "B" := ⟨withLemma,by rw [withProof.1]; simp,rfl,.inl credit⟩
  have free : assumed proved rightPart = [] := by
    simp [assumed,rightPart,child,proposal,hole,parent,LifecycleStart.row,last,a,metB]
  refine ⟨free,⟨by rw [withProof.1]; simp,rfl⟩,by simp [rightPart,child,last,a],rfl,⟨_,rfl⟩,?_⟩
  rw [waitingNeed,free]
  simp [rightPart,child,proposal,hole,parent,LifecycleStart.row,last,a,metB]

def bothFilled := writeFill proved withLast proofA
theorem lastFill : finished = restoreCompleted bothFilled := by
  have fresh : ¬ repeatedRevision proved "A" {evidence .passingWitness with holeId := "A",artifactRevision := "finish"} := by
    simp [repeatedRevision,withProof.2.2.2.1,table.2.2.2.2.1,proposal,lem,last,a,b,reading,evidence,LifecycleTurn.Examples.obs]
  have rowA : proved.mission.rows.find? (fun r => r.hole.id == "A") = some rightPart := by rw [withProof.1]; rfl
  simp only [finished,apply,fillLast,proofLast,ordinaryVerdict,ordinaryAudit,and_true]
  rw [if_neg (fun h => fresh (h.2.resolve_right (by simp [withProof.2.2.2.2,secondLog,firstLog,panel,mark,continued,
    reportedEntry,typedTrail,proofB,lem,b,evidence,LifecycleTurn.Examples.obs]))),rowA]
  dsimp only
  rw [if_pos (by simp [useProof.1,useProof.2,JudgeIndependent,evidence,LifecycleTurn.Examples.obs]; exact ⟨rfl,rfl⟩)]
  rw [priorWithoutReading proved _ (by simp [provedCurrent]),storedPrior,rowA]
  simp [bothFilled,proofA,withLast,rightPart,child,proposal,last,a,LifecycleHoleContext.fill,Part.posterior,
    reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num


theorem deliveredStep :
    delivered finished = true ∧ finish finished = Finset.univ ∧
    finished.mission.rows.map (·.hole.id) = ["initial","B","A"] ∧ prior finished attempt = 891/950 := by
  have rows : bothFilled.mission.rows = [withLemma,withLast] := by
    rw [bothFilled,writeFill,withProof.1]; rfl
  have lemmaDone : settled bothFilled withLemma := by
    apply filledDone
    · simp [LifecycleHoleContext.Filled,withLemma,LifecycleHoleContext.fill,left,child,lem,b]
    · simp [withLemma,LifecycleHoleContext.fill,left,child,proposal,hole,parent,LifecycleStart.row,lem,b]
  have stepDone : settled bothFilled withLast := by
    apply filledDone
    · simp [LifecycleHoleContext.Filled,withLast,LifecycleHoleContext.fill,rightPart,child,last,a]
    · intro i hi
      have eq : i = "B" := by simpa [withLast,LifecycleHoleContext.fill,rightPart,child,proposal,hole,parent,LifecycleStart.row,last,a] using hi
      exact ⟨withLemma,by rw [rows]; simp,eq.symm,lemmaDone⟩
  have done : delivered bothFilled = true := by
    rw [delivered,rows]
    simp [lemmaDone,stepDone]
  have completeNow : LifecycleSplit.complete bothFilled proposal := by
    intro part hp
    simp [proposal] at hp
    rcases hp with rfl|rfl
    · exact ⟨withLemma,by rw [rows]; simp,rfl,rfl,lemmaDone⟩
    · exact ⟨withLast,by rw [rows]; simp,rfl,rfl,stepDone⟩
  have gone : absent bothFilled proposal := by
    simp [absent,rows,withLemma,withLast,LifecycleHoleContext.fill,left,rightPart,child,proposal,hole,parent,LifecycleStart.row,last,lem,a,b]
  have goalsSame : bothFilled.mission.wantOf = installed.mission.wantOf := withProof.2.1
  have same : ∀ a ∈ proposal.parts, bothFilled.mission.wantOf a.id = a.goal := by
    intro part hp
    rw [goalsSame]
    simp [proposal] at hp
    rcases hp with rfl|rfl
    · exact table.2.1
    · exact table.2.2.1
  have result : finished = restoreRows bothFilled proposal := by
    rw [lastFill,restoreCompleted,show bothFilled.splits = _ from withProof.2.2.2.1.trans table.2.2.2.2.1]
    rfl
  rw [result]
  have linked : bothFilled.mission.wantOf proposal.parent.hole.id = again.mission.wantOf proposal.parent.hole.id := by
    rw [goalsSame]
    rw [installedSave, splitOpen _ _ againReview.1 (by
      simp [LifecycleSplit.complete,install,replace,proposal,lem,last,a,b,child,settled,goals,againSave.1,reportedSave.1,
        reportedSave.2.2.2.2,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,Finset.subset_iff]) (by simp [Ledger.splits,againSave.2.1])]
    rfl
  refine ⟨restoredDelivered _ _ (restoredParent againReview.1.1 _ same linked) done,?_,?_,?_⟩
  · have all : finish bothFilled = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      cases x
      · exact LifecycleFirstFit.factsHeld.mpr (sources _ withLemma (by rw [rows]; simp) lemmaDone (show false ∈ bothFilled.mission.wantOf withLemma.hole.id from by
          rw [goalsSame]; change false ∈ installed.mission.wantOf "B"; simp [table.2.1]))
      · exact LifecycleFirstFit.factsHeld.mpr (sources _ withLast (by rw [rows]; simp) stepDone (show true ∈ bothFilled.mission.wantOf withLast.hole.id from by
          rw [goalsSame]; change true ∈ installed.mission.wantOf "A"; simp [table.2.2.1]))
    exact Finset.eq_univ_of_forall fun v => keptFacts _ _ (by rw [all]; simp)
  · rw [restoreRows,if_pos ⟨completeNow,gone⟩,rows]
    simp [parentId,joinedFields,proposal,hole,parent,LifecycleStart.row,withLemma,withLast,LifecycleHoleContext.fill,left,rightPart,child,last,lem,a,b]
  · rw [restoreRows,if_pos ⟨completeNow,gone⟩]
    rw [parentNow,if_pos completeNow]
    norm_num [prior,attempt,belief,show bothFilled.current = none from provedCurrent,rows,List.find?_cons,show ("B" == "A") = false from rfl,show ("A" == "A") = true from rfl,proposal,lem,last,a,b,
      withLemma,withLast,left,rightPart,child,LifecycleHoleContext.fill,hole,parent,LifecycleStart.row]

theorem typedChoice : plan checked view [full] = .act typeAction [] [] := by
  have named : heldFit view checked "initial" full sentence := by
    rw [fitted]
    refine ⟨⟨rfl,rfl,by simp [view,key]⟩,⟨full.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex view.text checked.mission (judgments checked.trail)
      (LifecycleClick.single full) (only full) parent := by
    rw [fitted]
    exact oneEligible input true
  have eq : fitsInHand view checked parent = [key full] :=
    lastFit view named ok [] (congrArg SavedOn.trail fitted) (by simp)
  have no : ¬settled checked parent := by
    rw [fitted]
    simp [settled,initial,fresh,LifecycleStart.start,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  have covers : missing checked "initial" full = ∅ := by
    rw [fitted]
    simp [missing,initial,fresh,LifecycleStart.start,LifecycleStart.row,full,patternOn]
  have hand : fullInHand view checked parent := fullFit _ named ok covers
  have rows : checked.mission.rows = [parent] := by rw [fitted]; rfl
  apply typePlan _ _ _ full (by rw [delivered,rows]; simp [no,show parent.scope = .inScope from rfl]) _
    (by simp) ⟨rfl,⟨_,named,covers⟩,_,ok⟩
  swap
  · rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg no,offer,oneKey _ _ _ _ eq hand,if_pos hand]
    simp [LifecycleHoleWork.CanWork,canFill,Available,parent,LifecycleStart.row,full,patternOn]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    rw [rows]
    intro r hr
    rw [List.mem_singleton.mp hr]
    rw [fitted]
    simp [canAsk,listedAsk,singleMiss,parentStatement,preamble,workerReady,canFill,parent,LifecycleStart.row,initial,fresh]

theorem ordinary (s : SavedOn Bool) (r : Row)
    (rows : s.mission.rows = [r]) (typedRow : r.hole = row.hole) (scope : r.scope = .inScope)
    (needs : r.needs = some []) (goal : s.mission.wantOf "initial" = {true}) (facts : s.mission.stated.holds = ∅) :
    delivered s = false ∧ actions view s = {attempt,.stop} ∧ finish s = ∅ ∧ SituatedMissionTrial.wanted s = {true} := by
  simp [delivered,actions,LifecycleClick.menu,settled,rows,typedRow,scope,needs,goal,facts,row,hole,parent,LifecycleStart.row,
    LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,finish,SituatedMissionTrial.wanted,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,attempt,LifecycleHoleContext.contextOf]
  exact Finset.pair_comm _ _

theorem tryChoice : plan typed view [full] = .act attempt [] [] := by
  have info := ordinary typed row (by rw [typedSave]) rfl rfl rfl (by rw [typedSave]; simp) (by rw [typedSave]; rfl)
  apply fillPlan _ _ _ "initial" info.1 info.2.1 (by rw [typedSave]; rfl) (by rw [typedSave]; rfl)
  apply SituatedNextMove.noExtra
  rw [typedSave]
  simp [canAsk,listedAsk,workerReady,reported,workerHistory,row,hole,parent,LifecycleStart.row,
    typedTrail,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
theorem singleSplit (s : SavedOn Bool) (base : s.current = none) (x : SituatedSplitRow.Candidate Bool) (m : actions view s = {.attemptFill "initial",.stop})
      (openRow : delivered s = false) (belief : prior s (.attemptFill "initial") = 1/10)
      (entries : SituatedNextMove.extra view s = [x]) (ready : SituatedSplitRow.readyEntry s x) :
      WholeClick.plan s view [full] = .act (SituatedNextMove.splitAction x) [] [] := by
    apply onlySplit _ _ _ _ _ openRow _ entries _ ready
    · have e : SituatedMove.names view s = [] := by
        cases h : SituatedMove.names view s with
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
      exact fun win => SituatedHandOver.retryOut view s base _ belief
        ((SituatedHandOver.offered _ _ _).mpr ⟨by simp [m],win⟩)
    · ext i; simp [SituatedFitRow.offered,m]

theorem lowChoice : plan low view [full] = .act question [] [] := by
  have info := ordinary low hole reportedSave.1 rfl rfl rfl reportedSave.2.2.1 reportedSave.2.2.2.2
  have lowPrior : prior low attempt = 1/10 := by rw [attempt,priorWithoutReading low _ (by simp [lowCurrent]),storedPrior,reportedSave.1]; rfl
  apply singleSplit _ lowCurrent (.inl "initial") info.2.1 info.1 lowPrior _ trivial
  rw [SituatedNextMove.extra,reportedSave.1]
  simp [firstReport]
  rfl

theorem retryChoice : plan restoredSave view [full] = .act attempt [] [] := by
  have goal : restoredSave.mission.wantOf "initial" = {true} := by
    rw [restoredSave,saved,askedSave]
    simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
      reportedSave.1,reportedSave.2.2.1]
  have facts : restoredSave.mission.stated.holds = ∅ := by
    rw [restoredSave,saved,askedSave]
    simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
      reportedSave.1,reportedSave.2.2.2.2]
  have info := ordinary restoredSave row reopened.1 rfl rfl rfl goal facts
  have live : SituatedHandOver.attempts view restoredSave = {"initial"} := by
    ext i
    rw [SituatedHandOver.offered]
    simp [info.2.1,attempt]
    intro h
    subst i
    exact (SituatedHandOver.offered _ _ _).mp
      (SituatedHandOver.halfIn view restoredSave "initial" (by simp [info.2.1,attempt]) reopened.2.2.1 (by rw [restoredCurrent]; rfl)) |>.2
  have extras : SituatedNextMove.extra view restoredSave = [.inl "initial"] := by
    have yes : askNow view restoredSave row := by
      unfold askNow
      rw [show row.hole.id = "initial" from rfl,reopened.2.2.2]
      simp [canAsk,listedAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,settled,
        finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
        LifecycleHoleContext.Filled,Finset.subset_iff,reopened.1,reopened.2.1,goal,facts,
        row,hole,parent,LifecycleStart.row,needsWrite,typedTrail,reportedEntry,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,oneView,firstLog,panel,mark,continued]
    rw [SituatedNextMove.extra,reopened.1]
    simp [yes]
    rfl
  apply (reportedPlan _ _ _ "initial" "initial" info.1 (.inl info.2.1) live extras (by simp [SituatedHandOver.free,reopened.1,row,hole,parent,LifecycleStart.row])).2
  exact halfChoice _ _ _ info.2.2.1 (info.2.2.2.trans goal.symm) rfl (by rw [goal];simp) reopened.2.2.1

theorem splitChoice : plan again view [full] = .act propose [] [] := by
  have info := ordinary again hole (by rw [againSave.1]; exact reportedSave.1) rfl rfl rfl
    (by rw [againSave.1]; exact reportedSave.2.2.1) (by rw [againSave.1]; exact reportedSave.2.2.2.2)
  have lowPrior : prior again attempt = 1/10 := by rw [attempt,priorWithoutReading again _ (by simp [againCurrent]),storedPrior,againSave.1,reportedSave.1]; rfl
  apply singleSplit _ (by rw [again,applyCurrent,restoredCurrent]) (.inr draft) info.2.1 info.1 lowPrior _ (by change sharesMatch again draft; simpa [sharesMatch,prior,againSave.1] using (batchFirst.2.2.2.2 draft (by simp)).2.2.2.2.2.shares)
  have notNow : ¬askNow view again hole := fun x => List.cons_ne_nil _ _ (againReview.2.1.symm.trans x.2.1)
  have free : needsWrite hole.hole.id view.textHash again.trail.reverse = false := by
    simp [againSave.2.2,secondLog,firstLog,panel,mark,continued,typedTrail,reportedEntry,needsWrite]
  rw [SituatedNextMove.extra,againSave.1,reportedSave.1]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_neg notNow,if_pos (And.intro againReview.2.2 free)]
  exact congrArg (List.map Sum.inr) againReview.2.1
theorem attemptOrder : (direct (11/12)).expectedFreeEnergy LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 <
    (direct (2/3)).expectedFreeEnergy LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 := by
  rw [attemptScore,attemptScore,EReal.coe_lt_coe_iff]
  let a := attemptChance (2/3)
  let b := attemptChance (11/12)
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

theorem partChoices : plan installed view [full] = .act fillLemma [] [] ∧
    plan proved view [full] = .act fillLast [] [] := by
  have before : actions view installed = {fillLemma,fillLast,.stop} := by
    have can : canFill installed rightPart "A" := by
      have win : beats installed "B" := by
        rw [beats,installedCurrent,priorWithoutReading installed _ (by simp [installedCurrent]),storedPrior,table.1]
        change wins lem.posterior
        rw [reviewedBeliefs.2.2.1]
        exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 11/12) winsHalf
      have unseen : ¬met installed "B" := by
        rintro ⟨r,hr,id,ready⟩
        rw [table.1] at hr
        simp at hr
        rcases hr with rfl|rfl
        · simp [settled,table.1,table.2.1,table.2.2.2.1,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,
            LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
            LifecycleHoleContext.Filled,Finset.subset_iff] at ready
        · contradiction
      have need : assumed installed rightPart = ["B"] := by
        simp [assumed,table.1,child,proposal,hole,parent,LifecycleStart.row,left,rightPart,lem,last,a,b,win,unseen]
      refine ⟨⟨by rw [table.1]; simp,rfl⟩,by simp [rightPart,child,last,a],rfl,⟨_,rfl⟩,?_⟩
      rw [waitingNeed,need]
      simp [rightPart,child,proposal,hole,parent,LifecycleStart.row,last,a]
    have a1 : ¬ settled installed left ∧ ¬ settled installed rightPart := by
      simp [settled,table.1,table.2.1,table.2.2.1,table.2.2.2.1,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
      exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
    have b1 : canFill installed left "B" := by
      simp [canFill,Available,waitingNeed,table.1,left,child,proposal,hole,parent,LifecycleStart.row,lem,b]
    rw [actions,LifecycleClick.menu,table.1]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg a1.1,if_neg a1.2]
    simp [LifecycleHoleWork.CanWork,fillLemma,fillLast,left,rightPart,child,lem,last,a,b]
    ext x; simp; tauto
  have after : actions view proved = {fillLast,.stop} := by
    have done : settled proved withLemma := by
      exact filledDone _ _ (by simp [LifecycleHoleContext.Filled,withLemma,left,child,lem,b,LifecycleHoleContext.fill])
        (by simp [withLemma,left,child,lem,b,LifecycleHoleContext.fill,proposal,hole,parent,LifecycleStart.row])
    have notYet : ¬settled proved rightPart := by
      simp [settled,withProof.1,withProof.2.1,withProof.2.2.1,table.2.1,table.2.2.1,withLemma,
        LifecycleHoleContext.fill,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
    rw [actions,LifecycleClick.menu,withProof.1]
    simp only [List.flatMap_cons,List.flatMap_nil,if_pos done,if_neg notYet]
    have valid : canFill proved rightPart rightPart.hole.id := useProof.2
    simp only [if_pos valid]
    simp [fillLast,rightPart,child,last,a,LifecycleHoleWork.CanWork]
    exact Finset.pair_comm _ _
  have x : prior installed fillLemma = 11/12 := by rw [fillLemma,priorWithoutReading installed _ (by simp [installedCurrent]),storedPrior,table.1]; exact reviewedBeliefs.2.2.1
  have y : prior installed fillLast = 2/3 := by rw [fillLast,priorWithoutReading installed _ (by simp [installedCurrent]),storedPrior,table.1]; exact reviewedBeliefs.2.2.2
  have z : prior proved fillLast = 2/3 := by rw [fillLast,priorWithoutReading proved _ (by simp [provedCurrent]),storedPrior,withProof.1]; exact reviewedBeliefs.2.2.2
  constructor
  · refine noEntries _ _ _ ?_ ?_ ?_ fillLemma (by simp [before]) ⟨_,rfl⟩ installedCurrent ?_
    · simp [delivered,settled,table.1,table.2.1,table.2.2.1,table.2.2.2.1,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
    · intro k h; simp [before] at h; rcases h with rfl|rfl|rfl <;> simp [fillLemma,fillLast]
    · intro r hr
      refine SituatedNextMove.oneFactNoSplit _ _ _ ?_ ?_ ?_
      rotate_left 2
      · rw [table.1] at hr; simp at hr; rcases hr with rfl|rfl <;> left <;> simp [left,rightPart,child,lem,last,a,b]
      · rw [table.1] at hr
        simp at hr
        rcases hr with rfl|rfl
        · rw [show left.hole.id = "B" from rfl,table.2.1]; simp
        · rw [show rightPart.hole.id = "A" from rfl,table.2.2.1]; simp
      · rw [table.1] at hr
        simp at hr
        rcases hr with rfl|rfl <;> simp [reported,workerHistory,answerFor,table.2.2.2.2.2,secondLog,firstLog,panel,mark,continued,
          typedTrail,reportedEntry,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
          left,rightPart,child,lem,last,a,b,parent,LifecycleStart.row]
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,x]
      simp [before] at h
      rcases h with h|rfl|rfl
      · exact (ne h).elim
      · rw [y]
        exact attemptOrder
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 11/12) winsHalf
  · refine noEntries _ _ _ ?_ ?_ ?_ fillLast (by simp [after]) ⟨_,rfl⟩ (by rw [proved,applyCurrent,installedCurrent]) ?_
    · simp [delivered,settled,withProof.1,withProof.2.1,withProof.2.2.1,table.2.1,table.2.2.1,withLemma,
        LifecycleHoleContext.fill,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
    · intro k h; simp [after] at h; rcases h with rfl|rfl <;> simp [fillLast]
    · intro r hr
      refine SituatedNextMove.oneFactNoSplit _ _ _ ?_ ?_ ?_
      rotate_left 2
      · rw [withProof.1] at hr; simp at hr; rcases hr with rfl|rfl <;> left <;> simp [withLemma,left,rightPart,child,lem,last,a,b,LifecycleHoleContext.fill]
      · rw [withProof.1] at hr
        simp at hr
        rcases hr with rfl|rfl
        · rw [withProof.2.1,show withLemma.hole.id = "B" from rfl,table.2.1]; simp
        · rw [withProof.2.1,show rightPart.hole.id = "A" from rfl,table.2.2.1]; simp
      · rw [withProof.1] at hr
        simp at hr
        rcases hr with rfl|rfl <;> simp [reported,workerHistory,answerFor,withProof.2.2.2.2,secondLog,firstLog,panel,mark,continued,
          typedTrail,reportedEntry,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
          proofB,evidence,LifecycleTurn.Examples.obs,withLemma,LifecycleHoleContext.fill,left,rightPart,child,lem,last,a,b,parent,LifecycleStart.row]
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,z]
      simp [after] at h
      rcases h with h|rfl
      · exact (ne h).elim
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 2/3) winsHalf
def trace := drive reply 4 initial view []
def laterCase : ClickInputOn Bool :=
  {startCase with saved := store' startCase reply, patterns := fun _ => [full]}
theorem firstPlan : plan initial view [] = .act (.fitRow "initial") [] [] :=
  freshPlan _ _ _ _
theorem firstWork : trace.moves.map MoveOn.action =
    [.fitRow "initial",.typeHole "initial" (key full),.attemptFill "initial",question] ∧
    trace.last = asked ∧ trace.ending = .lengthReached 4 ∧ trace.saved = saved := by
  have openRow : delivered asked = false := by
    rw [askedSave]
    change delivered low = false
    rw [delivered,reportedSave.1]
    simp [settled,reportedSave.1,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,reportedSave.2.2.1,reportedSave.2.2.2.2]
  have supply : extend [] initial view (.fitRow "initial") fit = [full] := by
    simp [extend,fit]
  have typedOK : (step checked view (.typeHole "initial" (key full)) typing).typed = true := by
    unfold MoveOn.typed
    rw [show (step checked view (.typeHole "initial" (key full)) typing).after = typed from rfl,typedSave]
    rfl
  have reportOK : (step typed view (.attemptFill "initial") (blocked "first")).heldResult = true := by
    unfold MoveOn.heldResult
    rw [show (step typed view (.attemptFill "initial") (blocked "first")).after = low from rfl,reportedSave.2.1]
    rfl
  have first : reply typed view (.attemptFill "initial") = blocked "first" := by rw [typedSave]; rfl
  simp only [trace,TraceOn.saved,driveStepDefault,driveZero,performed,firstPlan,show reply initial view (.fitRow "initial") = fit from rfl,
    show (step initial view (.fitRow "initial") fit).after = checked from rfl,
    show (SituatedMove.step view initial (.fitRow "initial") fit).2 = view from rfl,supply,show plan checked view [full] = .act (.typeHole "initial" (key full)) [] [] from typedChoice,
    show reply checked view (.typeHole "initial" (key full)) = typing from rfl,
    show (step checked view (.typeHole "initial" (key full)) typing).after = typed from rfl,
    show (SituatedMove.step view checked (.typeHole "initial" (key full)) typing).2 = view from rfl,
    show extend [full] checked view (.typeHole "initial" (key full)) typing = [full] from rfl,show plan typed view [full] = .act (.attemptFill "initial") [] [] from tryChoice,
    first,
    show (step typed view (.attemptFill "initial") (blocked "first")).after = low from rfl,
    show (SituatedMove.step view typed (.attemptFill "initial") (blocked "first")).2 = view from rfl,
    show extend [full] typed view (.attemptFill "initial") (blocked "first") = [full] from rfl,lowChoice,
    show reply low view question = .proposals [draft] from rfl,
    show (step low view question (.proposals [draft])).after = asked from rfl,
    show (SituatedMove.step view low question (.proposals [draft])).2 = view from rfl,
    openRow,Bool.false_eq_true,if_false,Ending.advance]
  have created : (step initial view (.fitRow "initial") fit).created =
      [.fitted (note full sentence) .fits (some ∅)] := by
    change checked.trail.drop initial.trail.length = _
    rw [fitted]
    rfl
  have submitted : (step low view question (.proposals [draft])).created =
      [.proposals "initial" view.textHash [draft]] := by
    change asked.trail.drop low.trail.length = _
    rw [askedSave,reportedSave.2.1]
    exact List.drop_left
  have waiting : pending view asked "initial" = [draft] := by
    rw [askedSave]
    have h := pendingAfter batchFirst
    rw [reportedSave.2.1] at h
    exact h
  have gone : remaining asked view (.fitted (note full sentence) .fits (some ∅)) = [] := by
    have none : Action.typeHole "initial" (key full) ∉ actions view asked := by
      rw [actions,LifecycleClick.menu,askedSave,reportedSave.1]
      simp [LifecycleHoleWork.CanWork,hole,parent,LifecycleStart.row]
    rw [remaining]
    split <;> try rfl
    rw [if_neg]
    exact fun h => none h.2.2.2
  have still : remaining asked view (.proposals "initial" view.textHash [draft]) =
      [.draft "initial" view.textHash draft.name] := by
    simp [remaining,waiting]
  simp only [TraceOn.lengthEntry,TraceOn.left,List.any_cons,typedOK,reportOK,List.flatMap_cons,List.flatMap_nil,created,submitted,
    show (step checked view (.typeHole "initial" (key full)) typing).created = [] from rfl,
    show (step typed view (.attemptFill "initial") (blocked "first")).created = [] from rfl,
    List.cons_append,List.nil_append,List.append_nil,gone,still]
  have bare : previousBare asked.trail.reverse = false := by
    rw [askedSave]
    simp [firstLog,panel,typedTrail,reportedEntry,previousBare]
  rw [bare]
  exact ⟨rfl,trivial,trivial,rfl⟩

theorem startDecision :
    WholeClick.decide startCase =
      .work (run freshRaw) 1 mission input initial view (.act (.fitRow "initial") [] []) [] := by
  have fed : startCase.fed = freshRaw := rfl
  have lookup : WholeClick.lookup startCase 1 = some mission := by
    simp [WholeClick.lookup,fed,disposed]
    rfl
  have decision : WholeClick.decide startCase =
      .work (run freshRaw) 1 mission input initial view (.act (.fitRow "initial") [] []) [] := by
    unfold WholeClick.decide
    dsimp only
    simp only [fed,pickedFirst,lookup]
    rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
    rw [if_neg (show ¬ ((startCase.text mission.id).source ≠ input.text.source ∨
      (startCase.text mission.id).contentHash ≠ input.text.source.sha256) by simp [startCase,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
    simp only [working,show startCase.costs.seen = ∅ from rfl,
      show startCase.preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
    rw [WholeClick.clearChancesClean _ (by rfl)]
    rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (startCase.text mission.id) _)
      (startCase.fact mission.id) (startCase.saved mission.id) (startCase.conditions mission.id)).mission.entry.id ≠
      mission.id from not_not.mpr rfl)]

    change DecisionOn.work (run freshRaw) 1 mission input initial view (WholeClick.plan initial view []) [] = _
    rw [firstPlan]
  exact decision

theorem firstClickWork : WholeClick.click startCase reply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {trace with listIssue := some .noList} := by
  have decision := startDecision
  rw [WholeClick.click, decision]
  rfl

theorem savedFirstWork : store' startCase reply = Function.update startCase.saved "a" (some saved) := by
  rw [store',firstClickWork]
  have four : trace.moves.length = 4 := by simpa using congrArg List.length firstWork.1
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({trace with listIssue := some .noList} : TraceOn Bool).saved = saved := firstWork.2.2.2
  dsimp only at e ⊢
  rw [firstWork.2.2.1] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startCase.saved "a" trace.moves =
      if trace.moves.isEmpty then startCase.saved else Function.update startCase.saved "a" (some (persisted trace.last)) :=
    savedLast reply 4 initial view startCase.saved "a" []
  rw [w]
  split <;> simp [persistedEq saved savedCurrent]

theorem inputFor (caseOn : ClickInputOn Bool) (t : SavedOn Bool)
    (raw : caseOn.raw = freshRaw) (pref : caseOn.preferences = LifecyclePreferenceTable.initial)
    (st : caseOn.saved = Function.update startCase.saved "a" (some t))
    (openRow : delivered t = false) (no : WholeClickDelivered.pending t = true)
    (p : String → SelectionLumped.Chance) (value : SelectionFeasibility.fromSave (some t) = p "a")
    (other : ∀ i, i ≠ "a" → SelectionFeasibility.fromSave (V := Bool) none = p i) :
    caseOn.fed = {freshRaw with pending := (· == "a"), feasible := p} := by
  unfold ClickInputOn.fed WholeClickDelivered.feedOn
  rw [st,raw,pref]
  · simp [startCase,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
    apply And.intro
    · funext i
      by_cases h : i = "a"
      · subst i; simp [no]
      · simp [h,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    · funext i
      by_cases h : i = "a"
      · subst i; exact value
      · rw [Function.update_of_ne h]; exact other i h
theorem stopped : WholeClick.click laterCase reply = .noMission (run laterCase.fed) ∧
    store' laterCase reply = laterCase.saved ∧ (SelectionFeasibility.fromSave (some saved)).val = 2/11 := by
  have st : laterCase.saved = Function.update startCase.saved "a" (some saved) := savedFirstWork
  have empty : SelectionFeasibility.fromSave (some saved) = WholeClick.Example.Changed.failedChance "a" := by
    apply Subtype.ext
    change SelectionFeasibility.chance (SelectionFeasibility.read saved) = 2/11
    rw [SelectionFeasibility.read,saved,mark,SelectionFeasibility.lengthReading _ _ _ _ _ _,askedSave]
    simp only [Bool.true_or,if_true,List.append_nil]
    rw [SelectionFeasibility.readings]
    exact SelectionFeasibility.mismatch
  have openRow : delivered saved = false := by
    rw [saved,askedSave]
    change delivered low = false
    exact (ordinary low hole reportedSave.1 rfl rfl rfl reportedSave.2.2.1 reportedSave.2.2.2.2).1
  have no : WholeClickDelivered.pending saved = true := by
    simp [WholeClickDelivered.pending,saved,appendPassive,askedSave,firstLog,panel,typedTrail,judgments,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have fed := inputFor laterCase saved rfl rfl st openRow no _ empty (by
    intro i h
    simp [WholeClick.Example.Changed.failedChance,h]
    apply Subtype.ext
    rfl)
  have pick : selected (run laterCase.fed) = none := by rw [fed]; exact pickedAfterReport
  exact ⟨(noMission _ _ pick).1,(noMission _ _ pick).2,congrArg Subtype.val empty⟩

def nextCase : ClickInputOn Bool := {laterCase with saved := answerStore' laterCase.saved}
def nextTrace := drive reply 4 restoredSave view [full]

set_option maxHeartbeats 1000000 in
theorem nextReady : nextCase.saved = Function.update startCase.saved "a" (some restoredSave) ∧
    (SelectionFeasibility.fromSave (some restoredSave)).val = 2/3 ∧ selected (run nextCase.fed) = some 1 := by
  have st : nextCase.saved = Function.update startCase.saved "a" (some restoredSave) := by
    simp [nextCase,answerStore',answerStore,laterCase,savedFirstWork,restoredSave,
      clearChancesClean saved (by simp [savedCurrent])]
  have changed : restoredSave ≠ saved := by
    intro h
    have eq := congrArg SavedOn.trail h
    rw [reopened.2.1,saved,appendPassive,askedSave] at eq
    simp [firstLog,panel,typedTrail] at eq
  have read : (SelectionFeasibility.fromSave (some restoredSave)).val = 2/3 := by
    change SelectionFeasibility.chance (SelectionFeasibility.read restoredSave) = _
    rw [SelectionFeasibility.read,restoredSave,SelectionFeasibility.answeredReadings _ _ _ _ changed]
    rw [saved,mark,SelectionFeasibility.lengthReading _ _ _ _ _ _,askedSave]
    simp only [Bool.true_or,if_true,List.append_nil]
    rw [SelectionFeasibility.readings]
    exact SelectionFeasibility.initial
  refine ⟨st,read,?_⟩
  have no : WholeClickDelivered.pending restoredSave = true := by
    simp [WholeClickDelivered.pending,reopened.2.1,firstLog,panel,typedTrail,judgments,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have openRow : delivered restoredSave = false := by
    have goal : restoredSave.mission.wantOf "initial" = {true} := by
      rw [restoredSave,saved,askedSave]
      simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
        reportedSave.1,reportedSave.2.2.1]
    have facts : restoredSave.mission.stated.holds = ∅ := by
      rw [restoredSave,saved,askedSave]
      simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
        reportedSave.1,reportedSave.2.2.2.2]
    exact (ordinary restoredSave row reopened.1 rfl rfl rfl goal facts).1
  let p := SelectionFeasibility.fromSave (V := Bool) none
  have fed := inputFor nextCase restoredSave rfl rfl st openRow no (fun _ => p)
    (Subtype.ext (read.trans SelectionFeasibility.noSave.symm)) (fun _ _ => rfl)
  rw [fed]
  apply (pickedFor (· == "a") (fun _ => p) (SelectionFeasibility.focusScore (5/7)) (by
    intro i
    change SelectionCascadeTrial.score (SelectionSurvivors.expand
      (SelectionRunRecord.menu {WholeClick.Example.pendingRaw with feasible := fun _ => p} WholeClick.Example.account)) i = _
    rw [WholeClick.Example.pendingScore,show p.val = 2/3 from SelectionFeasibility.noSave]
    exact SelectionFeasibility.focusValue _ (by norm_num) (by norm_num))).trans
  exact if_pos (SelectionFeasibility.focusWins _ (by norm_num) le_rfl)
theorem nextWork : nextTrace.moves.map MoveOn.action = [attempt,propose,fillLemma,fillLast] ∧
    nextTrace.last = finished ∧ nextTrace.ending = .delivered := by
  have retried : reply restoredSave view attempt = blocked "second" := by simp [reply,attempt,reopened.2.1,firstLog,panel,typedTrail]
  simp only [nextTrace,driveStepDefault,driveZero,performed,retryChoice,retried,
    show (step restoredSave view attempt (blocked "second")).after = again from rfl,
    show (SituatedMove.step view restoredSave attempt (blocked "second")).2 = view from rfl,
    show extend [full] restoredSave view attempt (blocked "second") = [full] from rfl,splitChoice,
    show reply again view propose = .review proposal from rfl,
    show (step again view propose (.review proposal)).after = installed from rfl,
    show (SituatedMove.step view again propose (.review proposal)).2 = view from rfl,
    show extend [full] again view propose (.review proposal) = [full] from rfl,partChoices.1,
    show reply installed view fillLemma = proofLemma from rfl,
    show (step installed view fillLemma proofLemma).after = proved from rfl,
    show (SituatedMove.step view installed fillLemma proofLemma).2 = view from rfl,
    show extend [full] installed view fillLemma proofLemma = [full] from rfl,partChoices.2,
    show reply proved view fillLast = proofLast from rfl,
    show (step proved view fillLast proofLast).after = finished from rfl,
    show (SituatedMove.step view proved fillLast proofLast).2 = view from rfl,
    deliveredStep.1,if_true,Ending.advance]
  exact ⟨rfl,trivial,trivial⟩

set_option maxHeartbeats 1000000 in
theorem nextDecision : WholeClick.decide nextCase =
    .work (run nextCase.fed) 1 mission input restoredSave view (.act attempt [] []) [full] := by
  have disposedNext : dispose nextCase.fed = .ok account := by
    have openRow : delivered restoredSave = false := by
      have goal : restoredSave.mission.wantOf "initial" = {true} := by
        rw [restoredSave,saved,askedSave]
        simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
          reportedSave.1,reportedSave.2.2.1]
      have facts : restoredSave.mission.stated.holds = ∅ := by
        rw [restoredSave,saved,askedSave]
        simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
          reportedSave.1,reportedSave.2.2.2.2]
      exact (ordinary restoredSave row reopened.1 rfl rfl rfl goal facts).1
    unfold ClickInputOn.fed WholeClickDelivered.feedOn
    rw [nextReady.1]
    simp [nextCase,laterCase,startCase,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
    exact disposed
  have found : WholeClick.lookup nextCase 1 = some mission := by simp [WholeClick.lookup,disposedNext]; rfl
  have resumed : resumeOn input true (nextCase.saved "a") none = restoredSave := by
    rw [nextReady.1,Function.update_self]
    change refresh input restoredSave = restoredSave
    have rows : restoredSave.mission.rows.map (reanchor input) = restoredSave.mission.rows := by
      rw [reopened.1]; rfl
    unfold refresh
    rw [rows]
    cases restoredSave
    rfl
  unfold WholeClick.decide
  dsimp only
  simp only [nextReady.2.2,found]
  rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
  rw [if_neg (show ¬ ((nextCase.text mission.id).source ≠ input.text.source ∨
    (nextCase.text mission.id).contentHash ≠ input.text.source.sha256) by simp [nextCase,laterCase,startCase,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
  have current : resumeOn (LifecycleStart.fromRow mission (nextCase.text mission.id) (by decide))
      (nextCase.fact mission.id) (nextCase.saved mission.id) (nextCase.conditions mission.id) = restoredSave := by
    exact resumed
  have id : restoredSave.mission.entry.id = "a" := by
    rw [restoredSave,saved,askedSave]
    simp [LifecycleClick.answer,answerTarget,firstLog,panel,mark,typedTrail,reportedEntry,restore,appendPassive,
      reportedSave.1]
    rw [low,typedSave]
    simp [apply,attempt,blocked,writeFill,canFill,Available,waitingNeed,assumed,settled,seenReport,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
      LifecycleHoleContext.Filled,Finset.subset_iff,initial,fresh,LifecycleStart.start,LifecycleStart.row,
      row,hole,parent,typedTrail,input,LifecycleStart.Example.single]
  simp only [working,show nextCase.costs.seen = ∅ from rfl,
      show nextCase.preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
  rw [current,WholeClick.clearChancesClean _ (by simp [restoredCurrent]),if_neg (not_not.mpr (show restoredSave.mission.entry.id = mission.id from id))]
  change DecisionOn.work (run nextCase.fed) 1 mission input restoredSave view (plan restoredSave view [full]) [full] = _
  rw [retryChoice]

theorem nextClick : WholeClick.click nextCase reply =
    .work (run nextCase.fed) "a" (.act attempt [] []) nextTrace ∧
    store' nextCase reply "a" = some finished := by
  have done : WholeClick.click nextCase reply = .work (run nextCase.fed) "a" (.act attempt [] []) nextTrace := by
    rw [WholeClick.click,nextDecision]
    apply congrArg (ClickRecordOn.work _ _ _)
    change {nextTrace with listIssue := some .noList} = nextTrace
    have e : nextTrace.listIssue = some .noList := driveIssue _ _ _ _ _
    rw [← e]
  refine ⟨done,?_⟩
  rw [store',done]
  have four : nextTrace.moves.length = 4 := by simpa using congrArg List.length nextWork.1
  have w : saveMoves nextCase.saved "a" nextTrace.moves =
      if nextTrace.moves.isEmpty then nextCase.saved else Function.update nextCase.saved "a" (some (persisted nextTrace.last)) :=
    savedLast reply 4 restoredSave view nextCase.saved "a" [full]
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le,
    nextWork.2.2,w,nextWork.2.1]
  split
  · rename_i h
    rw [List.isEmpty_iff] at h
    rw [h] at four; contradiction
  · have h : nextTrace.last.current = none :=
      SelectionFeasibility.Clicks.WithoutResult.currentDrive reply 4 restoredSave view [full] restoredCurrent
    rw [nextWork.2.1] at h
    rw [persistedEq _ h,Function.update_self]
namespace Excess

def mainPattern := patternOn input (0 : Fin 3)
def patternFor := LifecycleSplit.Example.pattern parent (0 : Fin 3) {0}
def supply := [mainPattern]
def catalogue : ViewOn (Fin 3) := {oneView input (0 : Fin 3) with entries := samples [key mainPattern,key patternFor]}
def base := fresh input (0 : Fin 3)
def fittedOn := apply catalogue base (.fitRow "initial") (.fit [(mainPattern,sentence,.fits)])
def typedOn := apply catalogue fittedOn (.typeHole "initial" (key mainPattern))
  (.typing mainPattern sentence "type" .adequate)
def failure := apply catalogue typedOn attempt (.notDone "initial" sentence "worker" "Need the lemma" "first")
def piece (i : String) (q : String) (x : Fin 3) (index : Nat) (needs : List String := []) : LifecycleSplit.Part (Fin 3) :=
  ⟨i,q,.agent "agent",{x},(shares (1/10) 3)[index]?.getD 0,none,none,none,needs⟩
def oversized : Proposal (Fin 3) :=
  ⟨hole,"author","Use the two lemmas",none,
   [piece "X" "First lemma" 1 0,piece "Y" "Second lemma" 2 1,piece "Z" sentence 0 2 ["X","Y"]],
   catalogue.text,some (patternFor,.fits),fun _ => .reason 2,"two lemmas",[],""⟩
def rejected := apply catalogue failure question (.proposals [oversized])

theorem startShape : failure.mission.rows = [hole] ∧ failure.mission.wantOf "initial" = {0} ∧
    failure.mission.stated.holds = ∅ ∧ failure.splits = [] ∧
    failure.trail = [.fitted (note mainPattern sentence) .fits (some ∅),
      .typing (LifecycleFirstFit.breadcrumb parent mainPattern (fun _ => sentence) "type" .adequate),
      .notDone "initial" sentence "worker" "Need the lemma" "first" (1/2) (1/10) [] catalogue.textHash] := by
  have fitOK : fittedOn = {base with trail := [.fitted (note mainPattern sentence) .fits (some ∅)]} := by
    have named : askable catalogue base "initial" mainPattern := by
      simp [askable,listedPattern,catalogue,oneView,keys,mainPattern,patternOn,base,fresh,answered,refused,key]
    simp only [fittedOn,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit catalogue _ _ _ _ named ⟨rfl,rfl⟩]
    simp [missing,finish,base,fresh,LifecycleStart.start,LifecycleStart.row,mainPattern,patternOn]
  have named : heldFit catalogue fittedOn "initial" mainPattern sentence := by
    rw [fitOK]
    refine ⟨⟨rfl,rfl,by simp [catalogue,key]⟩,⟨mainPattern.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex catalogue.text fittedOn.mission (judgments fittedOn.trail)
      (LifecycleClick.single mainPattern) (only mainPattern) parent := by
    rw [fitOK]
    exact oneEligible input 0
  have covers : missing fittedOn "initial" mainPattern = ∅ := by
    rw [fitOK]
    simp [missing,base,fresh,LifecycleStart.start,LifecycleStart.row,mainPattern,patternOn]
  have typedOK : typedOn =
      ⟨{base.mission with rows := [row], wantOf := Function.update base.mission.wantOf "initial" {0}},
        [.fitted (note mainPattern sentence) .fits (some ∅),
        .typing (LifecycleFirstFit.breadcrumb parent mainPattern (fun _ => sentence) "type" .adequate)],[],none⟩ := by
    change apply catalogue fittedOn (.typeHole parent.hole.id (key mainPattern))
      (.typing mainPattern sentence "type" .adequate) = _
    rw [applyTyping catalogue _ _ _ named ok covers]
    simp only [LifecycleFirstFit.write]
    rw [fitOK]
    simp [LifecycleFirstFit.replaceRow,base,fresh,LifecycleStart.start,parent,LifecycleStart.row,hole,row,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      only,LifecycleClick.single,mainPattern,patternOn]
  rw [failure,typedOK]
  simp [attempt,apply,prior,writeFill,canFill,Available,waitingNeed,assumed,settled,seenReport,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
    LifecycleHoleContext.Filled,Finset.subset_iff,base,fresh,LifecycleStart.start,LifecycleStart.row,row,hole,parent,
    update,provisional,LifecycleTurn.Examples.instrument]
  norm_num
  rfl

theorem refusedDraft : newNames failure oversized = {1,2} ∧
    rejected = {failure with trail := failure.trail ++ [.rejected question .tooManyNames (.proposals [oversized])]} := by
  have names : newNames failure oversized = {1,2} := by
    simp [newNames,partFactsOf,rowFacts,startShape.1,startShape.2.1,startShape.2.2.1,
      startShape.2.2.2.1,oversized,piece,hole,parent,LifecycleStart.row]
    decide
  refine ⟨names,?_⟩
  rw [rejected,question,apply,overBudget _ _ _ _ (by simp [draftIds,oversized,piece]) ⟨oversized,by simp,?_⟩]
  simp [reservedNames,startShape.2.2.2.1,names,spareNames]

theorem next : plan rejected catalogue supply = .act question [] [] := by
  have rows : rejected.mission.rows = [hole] := by rw [refusedDraft.2]; exact startShape.1
  have goal : rejected.mission.wantOf "initial" = {0} := by rw [refusedDraft.2]; exact startShape.2.1
  have facts : rejected.mission.stated.holds = ∅ := by rw [refusedDraft.2]; exact startShape.2.2.1
  have active : askNow catalogue rejected hole := by
    have history : rejected.trail = failure.trail ++ [.rejected question .tooManyNames (.proposals [oversized])] := by rw [refusedDraft.2]
    simp [askNow,canAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,settled,
      finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,
      LifecycleHoleContext.Filled,Finset.subset_iff,rows,goal,facts,hole,parent,LifecycleStart.row,
      needsWrite,pending,history,startShape.2.2.2.2,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,catalogue,oneView]
  have menu : actions catalogue rejected = {.attemptFill "initial",.stop} := by
    simp [actions,LifecycleClick.menu,settled,rows,goal,facts,hole,parent,LifecycleStart.row,
      LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    exact Finset.pair_comm _ _
  have openRow : delivered rejected = false := by
    simp [delivered,settled,rows,goal,facts,hole,parent,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  apply onlySplit _ _ _ (.inl "initial") _ openRow _ _ _ trivial
  · have no : SituatedMove.names catalogue rejected = [] := by
      cases h : SituatedMove.names catalogue rejected with
      | nil => rfl
      | cons k ks =>
        have mem := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at mem
    rw [SituatedMove.catalogue,no]; rfl
  · ext i
    rw [SituatedHandOver.offered]
    simp [menu]
    intro h
    subst i
    have plain : rejected.current = none := by
      rw [rejected,applyCurrent,failure,applyCurrent,typedOn,applyCurrent,fittedOn,applyCurrent]
      rfl
    exact fun win => SituatedHandOver.retryOut catalogue rejected plain _
      (by rw [priorWithoutReading rejected _ (by simp [plain]),storedPrior,rows]; rfl)
      ((SituatedHandOver.offered _ _ _).mpr ⟨by simp [menu],win⟩)
  · rw [SituatedNextMove.extra,rows]
    simp [active]
    rfl
  · ext i
    simp [SituatedFitRow.offered,menu]

end Excess
def stepMiss := apply view proved fillLast
  (.notDone "A" last.statement "worker" "The lemma does not suffice" "third")

theorem lastReport : prior stepMiss fillLast = 2/11 ∧
    askNow view stepMiss {rightPart with belief := some (2/11)} ∧
    stepMiss.splits = installed.splits := by
  have found : proved.mission.rows.find? (fun r => r.hole.id == rightPart.hole.id) = some rightPart := by
    rw [withProof.1]; rfl
  have openRow : ¬settled proved rightPart := by
    simp [settled,withProof.1,withProof.2.1,withProof.2.2.1,table.2.1,table.2.2.1,withLemma,
      LifecycleHoleContext.fill,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
  have clean : seenReport proved rightPart.hole.id "worker" "third" = false := by
    simp [seenReport,withProof.2.2.2.2,secondLog,firstLog,panel,mark,continued,typedTrail,reportedEntry,proofB,
      rightPart,child,last,a]
  have changeRow : stepMiss = writeFill proved {rightPart with belief := some (2/11)}
      (.notDone "A" last.statement "worker" "The lemma does not suffice" "third" (2/3) (2/11) [] view.textHash) := by
    have read := wroteNotDone view proved rightPart last.statement "worker" "The lemma does not suffice" "third"
      found useProof.2 rfl openRow clean
    rw [useProof.1] at read
    rw [stepMiss,fillLast]
    refine read.trans ?_
    rw [priorWithoutReading proved _ (by simp [provedCurrent]),storedPrior,found]
    simp [rightPart,child,proposal,hole,parent,LifecycleStart.row,last,a,Part.posterior,reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument,view,oneView]
    norm_num
  rw [changeRow]
  refine ⟨?_,?_,withProof.2.2.2.1⟩
  · rw [fillLast]
    simp only [prior,chanceReading,writeFill,provedCurrent,Option.bind_none,Option.elim_none,storedPrior,withProof.1]
    rfl
  · simp [askNow,canAsk,listedAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,assumed,met,
      finish,settled,writeFill,withProof.1,withProof.2.1,withProof.2.2.1,table.2.1,table.2.2.1,withLemma,
      LifecycleHoleContext.fill,left,rightPart,child,lem,last,a,b,proposal,hole,parent,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,withProof.2.2.2.2,secondLog,firstLog,panel,mark,continued,
      typedTrail,reportedEntry,proofB,needsWrite,pending,view,oneView,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
    refine ⟨?_,true,?_⟩
    · exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [LifecycleHoleContext.Filled] at f
    · rw [Finset.mem_sdiff,LifecycleHoleContext.held]
      simp [withProof.2.2.1,table.2.1,table.2.2.1,LifecycleHoleContext.Filled]

/-- If the step itself fails, the same result is already in its ancestry.
The no-repeat rule still rules out another lemma split of that shape. -/
theorem cannotRepeat (q : Proposal Bool) (same : q.parent.hole.id = "A")
    (ok : accepts ⟨stepMiss⟩ q) (part : LifecycleSplit.Part Bool) (hp : part ∈ q.parts) :
    part.goal ≠ {true} := by
  have ancestor : {true} ∈ ancestralGoals ⟨stepMiss⟩ "A" := by
    rw [ancestorMem]
    let e : LifecycleSplit.Entry Bool := ⟨{again with current := none},proposal,true,[lem.posterior,last.posterior],false⟩
    refine ⟨e,by rw [Ledger.splits,lastReport.2.2,table.2.2.2.2.1]; simp [e],?_,?_⟩
    · exact Relation.TransGen.single ⟨e,by rw [Ledger.splits,lastReport.2.2,table.2.2.2.2.1]; simp [e],
        rfl,rfl,by simp [e,proposal,lem,last,a,b]⟩
    · change again.mission.wantOf "initial" = {true}
      rw [againSave.1]; exact reportedSave.2.2.1
  intro eq
  exact noAncestorRepeat ok.1 part hp (by rw [eq,same]; exact ancestor)

theorem productAfterFill : belief proved proposal = 33/50 := by
  norm_num [belief,prior,withProof.1,List.find?_cons,show ("B" == "A") = false from rfl,show ("A" == "A") = true from rfl,
    proposal,lem,last,a,b,withLemma,left,rightPart,child,LifecycleHoleContext.fill,
    Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem runCount : trace.moves.length + nextTrace.moves.length = 8 ∧
    (store' nextCase reply "a").any delivered = true := by
  rw [nextClick.2,Option.any_some,deliveredStep.1]
  have first : trace.moves.length = 4 := by simpa using congrArg List.length firstWork.1
  have second : nextTrace.moves.length = 4 := by simpa using congrArg List.length nextWork.1
  rw [first,second]
  exact ⟨rfl,rfl⟩

end
end DarkTower.WarMachine.WholeClick.SplitExample.LemmaRun
