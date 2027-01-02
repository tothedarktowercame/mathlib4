import DarkTower.WarMachine.WholeClick

/-! Complete LifecycleSplit.namesOK, accepts and split for an inherited
lemma. The worked division uses two spare names, only at the ledger
boundary. It is not a click. At one spare the actual plan still asks,
and the entire over-budget reply stays in the trail. -/
namespace DarkTower.WarMachine.LifecycleSplit.LemmaNames
open scoped Classical
open LifecycleClick LifecycleHole LifecycleHoleRows LifecycleHoleContext LifecycleTurn
open LifecycleFirstStep.Defaults
open Example (ballot reading reviewed)
noncomputable section

abbrev F := Fin 3
def input := LifecycleStart.Example.single
def view : ViewOn F := ⟨"Both",input.text.contentHash,[]⟩
def root : Row := {Example.whole with hole := {Example.whole.hole with typing := .typed "T"}}
@[local simp] theorem rootNeeds : root.needs = some [] := rfl
@[local simp] theorem baseNeeds : Example.whole.needs = some [] := rfl
@[local simp] theorem rootGoal : (fresh input (0 : F)).mission.wantOf "initial" = {0} := rfl
def initial : Ledger F :=
  let s := fresh input (0 : F)
  ⟨{s with mission := {s.mission with rows := [root]}}⟩
def part (id words : String) (v : F) (b : ℚ) (needs : List String := []) : Part F :=
  ⟨id,words,.agent "agent",{v},b,some (ballot id words),reading id,none,needs⟩
def lemmaRow := part "L" "L" 1 (1/10)
def result := part "T" "T using L" 0 (1/10) ["L"]
def first := part "L1" "L1" 2 (11/20)
def inference := part "stepL" "L using L1" 1 (2/11) ["L1"]
def proposal (r : Row) (v : F) (ps : List (Part F)) (text : String) : Proposal F :=
  ⟨r,"author",text,some (reviewed r v {v} text),ps,"Both",
    some (Example.pattern r v {v},.fits),fun _ => .mission,text,[],""⟩
def outer := proposal root 0 [lemmaRow,result] "T using L"
def outerSave := (split initial outer).saved
def missing := apply view outerSave (.attemptFill "L") (.notDone "L" "L" "worker" "Need L1" "first")
def low := {child outer lemmaRow with belief := some (1/10)}
def inner := proposal low 1 [first,inference] "L using L1"
def draft := inner.draft
def two := (split ⟨missing⟩ inner 2).saved

@[local simp] private theorem outerCurrent : outerSave.current = none := by
  rw [outerSave,splitReadout]
  rfl

@[local simp] private theorem missingCurrent : missing.current = none := by
  rw [missing,WholeClick.applyCurrent,outerCurrent]

@[local simp] private theorem twoCurrent : two.current = none := by
  unfold two split
  dsimp only
  split
  · rw [restoreReadout]
    exact missingCurrent
  · exact missingCurrent

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission F (SelectionMissionReading.Key String))
    (r : Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem outerOK : accepts initial outer := by
  refine ⟨⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact typedParent _ _ ⟨by simp [initial,outer,proposal],rfl⟩ (by simp [namesPresent,initial,root,Example.whole,LifecycleStart.row])
  · norm_num [root,Example.whole,before,outer,proposal,lemmaRow,result,part]
  · simp [initial]
  · simp [outer,proposal,lemmaRow,result,part,used,initial,root,Example.whole,LifecycleStart.row,input,
      LifecycleStart.Example.single,fresh]
    norm_num
    decide
  · intro v hv
    exact ⟨result,by simp [outer,proposal],by simpa [initial,fresh,root,Example.whole,LifecycleStart.row,outer,proposal,result,part,input] using hv⟩
  · rw [show before outer = (1/10:ℚ)^2 by norm_num [before,outer,proposal,lemmaRow,result,part],
      show outer.parts.length = 2 from rfl,shares_equal (1/10) (by norm_num) 2 (by decide)]
    rfl
  · refine Example.exampleFit _ _ 0 {0} rfl rfl rfl rfl (by simp [outer,proposal,root,Example.whole,Filled]) ?_ ?_ rfl
    · simp [initial,outer,proposal,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,root,Example.whole,Filled,fresh,input,LifecycleStart.row]
    · exact fun v h => ⟨result,by simp [outer,proposal],h⟩
  · simp [outer,proposal,lemmaRow,result,part,BuiltOK]
  · simp [outer,proposal,root,Example.whole,LifecycleStart.row]
  · simp [outer,proposal,lemmaRow,result,part]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,outer,proposal,lemmaRow,result,part,initial,root,Example.whole,
      LifecycleStart.row,input,fresh,LifecycleStart.start,spareNames]
  · simp [approved,reviewed,patternName,Example.pattern,LifecycleFirstFit.proposal,outer,proposal,root,Example.whole,LifecycleStart.row,
      LifecycleStart.Example.single,lemmaRow,result,part,ballot,reading,voteOK,observedBy,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer,proposal,lemmaRow,result,part,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

theorem outerTable : outerSave.mission.rows = [child outer lemmaRow,child outer result] ∧
    outerSave.mission.wantOf "L" = {1} ∧ outerSave.mission.wantOf "T" = {0} ∧
    outerSave.mission.stated.holds = ∅ ∧ outerSave.trail = [] ∧
    outerSave.splits = [⟨initial.saved,outer,true,[lemmaRow.posterior,result.posterior],false⟩] := by
  have openParts : ¬complete (install initial.saved outer) outer := by
    intro h
    obtain ⟨r,hr,_,_,ready⟩ := h lemmaRow (by simp [outer,proposal])
    simp [install,replace,initial,outer,proposal,root,Example.whole,LifecycleStart.row] at hr
    rcases hr with rfl|rfl
    · have h : ¬Filled (child outer lemmaRow) := by simp [Filled,child,lemmaRow,part]
      have f : (LifecycleFirstFit.facts (install initial.saved outer).mission).holds = ∅ := by
        simp [install,replace,initial,fresh,outer,proposal,root,Example.whole,LifecycleStart.row,child,lemmaRow,result,part,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,contextOf]
      rcases ready with yes|yes
      · exact h (LifecyclePlanBoundary.creditFilled _ _ yes)
      · rw [f] at yes
        exact yes.1.ne_empty (Finset.subset_empty.mp yes.2)
    · contradiction
  have m := splitOpen _ _ outerOK openParts (by simp [Ledger.splits,initial,fresh])
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [outerSave,m]; simp [install,replace,initial,outer,proposal,root,Example.whole,LifecycleStart.row]
  · rw [outerSave,m]; rfl
  · rw [outerSave,m]; rfl
  · rw [outerSave,m]; rfl
  · rw [outerSave,split,if_pos outerOK,restoreTrail]; rfl
  · rw [outerSave,show (split initial outer).saved.splits = _ from splitEntries initial outer,decide_eq_true outerOK]; rfl

def report := EntryOn.notDone (V := F) "L" "L" "worker" "Need L1" "first" (1/2) (1/10) [] view.textHash
theorem missed : missing = writeFill outerSave low report := by
  simp [missing,apply,prior,writeFill,outerTable.1,outerTable.2.1,outerTable.2.2.1,outerTable.2.2.2.1,outerTable.2.2.2.2.1,
    low,report,child,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,result,part,canFill,Available,waitingNeed,
    assumed,met,settled,seenReport,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument,view,input]
  norm_num

theorem afterMiss : missing.mission.rows = [low,child outer result] ∧ missing.mission.wantOf = outerSave.mission.wantOf ∧
    missing.mission.stated.holds = ∅ ∧ missing.trail = [report] ∧ missing.splits = outerSave.splits := by
  rw [missed,writeFill,outerTable.1,outerTable.2.2.2.2.1]
  exact ⟨rfl,rfl,outerTable.2.2.2.1,rfl,rfl⟩

theorem question : askNow view missing low := by
  simp [contextOf,askNow,canAsk,listedAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,assumed,met,
    finish,settled,afterMiss.1,afterMiss.2.1,afterMiss.2.2.1,afterMiss.2.2.2.1,outerTable.2.1,outerTable.2.2.1,report,low,
    child,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,result,part,needsWrite,pending,view,input,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,Finset.subset_iff]

theorem names : reservedNames missing = {1} ∧ newNames missing inner = {2} ∧ inheritedNames missing inner := by
  simp [reservedNames,newNames,partFactsOf,rowFacts,inheritedNames,afterMiss.1,afterMiss.2.1,afterMiss.2.2.1,
    afterMiss.2.2.2.2,outerTable.2.1,outerTable.2.2.1,outerTable.2.2.2.2.2,inner,low,outer,proposal,
    initial,fresh,input,root,Example.whole,LifecycleStart.row,child,lemmaRow,result,part,first,inference]
  decide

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

theorem innerOK : accepts ⟨missing⟩ inner 2 := by
  refine ⟨⟨?_,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact typedParent _ _ ⟨by rw [afterMiss.1]; exact List.mem_cons_self,rfl⟩
      (by simp [namesPresent,afterMiss.1,low,child,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,result,part])
  · norm_num [inner,proposal,before,low,first,inference,part]
  · rw [afterMiss.1]; decide
  · simp [inner,proposal,first,inference,part,used,afterMiss.1,afterMiss.2.1,afterMiss.2.2.2.1,
      afterMiss.2.2.2.2,outerTable.2.1,outerTable.2.2.1,outerTable.2.2.2.2.2,Ledger.splits,
      report,mentioned,low,child,outer,lemmaRow,result,root,Example.whole,LifecycleStart.row,initial,fresh,input]
    norm_num
  · intro v hv
    exact ⟨inference,by simp [inner,proposal],by simpa [inner,proposal,low,child,lemmaRow,inference,part,afterMiss.2.1,outerTable.2.1] using hv⟩
  · rw [show before inner = 1/10 by norm_num [before,inner,proposal,first,inference,part],
      show inner.parts.length = 2 from rfl,shareValues]
    rfl
  · refine Example.exampleFit _ _ 1 {1} rfl rfl rfl rfl (by simp [inner,proposal,low,child,lemmaRow,part,Filled]) ?_ ?_ ?_ rfl ?_
    · simp [inner,proposal,low,child,lemmaRow,result,part,afterMiss.1,afterMiss.2.1,afterMiss.2.2.1,outerTable.2.1,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff,Filled]
    · exact fun v h => ⟨inference,by simp [inner,proposal],h⟩
    · rw [afterMiss.2.1]; exact outerTable.2.1
    · simp [afterMiss.2.2.2.1,report]
  · simp [inner,proposal,first,inference,part,BuiltOK]
  · simp [inner,proposal,low,child,outer,root,lemmaRow,part]
  · simp [inner,proposal,first,inference,part]
  · refine ⟨by rw [names.1,names.2.1]; decide,names.2.2,?_⟩
    simp [inner,proposal,first,inference,part]
  · simp [approved,reviewed,patternName,Example.pattern,LifecycleFirstFit.proposal,inner,proposal,low,child,outer,
      root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,lemmaRow,first,inference,part,ballot,reading,
      voteOK,observedBy,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,inner,proposal,first,inference,part,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

def refused := apply view missing (.askSplit "L") (.proposals [draft])
def rejection := EntryOn.rejected (V := F) (.askSplit "L") .tooManyNames (.proposals [draft])
theorem budgetRefusal : inheritedNames missing draft ∧
    refused = {missing with trail := missing.trail ++ [rejection]} ∧
    overLimitCount refused = 1 ∧ limitWords missing rejection =
      ["The mission has used its spare fact names. This draft needs more."] := by
  have fresh : newNames missing draft = {2} := by
    simpa [newNames,partFactsOf,draft,Proposal.draft,inner,proposal,first,inference,part] using names.2.1
  have own : inheritedNames missing draft := by
    simpa [inheritedNames,partFactsOf,draft,Proposal.draft,inner,proposal,first,inference,part] using names.2.2
  have excess : spareNames < (reservedNames missing ∪ newNames missing draft).card := by
    rw [fresh,names.1]; decide
  have h : refused = {missing with trail := missing.trail ++ [rejection]} := by
    rw [refused,apply,overBudget _ _ _ _ (by simp [draftIds,draft,Proposal.draft,inner,proposal,first,inference,part])
      ⟨draft,by simp,excess⟩]
    rfl
  refine ⟨own,h,?_,?_⟩
  · simp [h,overLimitCount,afterMiss.2.2.2.1,report,rejection]
  · have ancestors : ancestralGoals ⟨missing⟩ "L" = {{0}} := by
      ext g
      rw [ancestorMem]
      have path : ancestor ⟨missing⟩ "initial" "L" :=
        .single ⟨_,by rw [Ledger.splits,afterMiss.2.2.2.2,outerTable.2.2.2.2.2]; exact List.mem_singleton_self _,rfl,rfl,by simp [outer,proposal,lemmaRow,result,part]⟩
      constructor
      · rintro ⟨e,he,_,rfl⟩
        rw [Ledger.splits,afterMiss.2.2.2.2,outerTable.2.2.2.2.2] at he
        cases List.mem_singleton.mp he
        exact Finset.mem_singleton_self _
      · intro h
        rw [Finset.mem_singleton.mp h]
        exact ⟨_,by rw [Ledger.splits,afterMiss.2.2.2.2,outerTable.2.2.2.2.2]; exact List.mem_singleton_self _,path,rfl⟩
    simp only [limitWords,rejection,List.mem_singleton,exists_eq_left,if_pos excess]
    simp [draft,Proposal.draft,inner,proposal,first,inference,part,low,child,lemmaRow,ancestors]

theorem liveMenu : SituatedMove.catalogue view refused [] = .inr [] ∧ delivered refused = false ∧
    SituatedHandOver.attempts view refused = ∅ ∧ SituatedNextMove.extra view refused = [Sum.inl "L"] ∧
    SituatedFitRow.requests view refused = ∅ := by
  have rows : refused.mission.rows = [low,child outer result] := by rw [budgetRefusal.2.1]; exact afterMiss.1
  have goal : refused.mission.wantOf = outerSave.mission.wantOf := by rw [budgetRefusal.2.1]; exact afterMiss.2.1
  have facts : refused.mission.stated.holds = ∅ := by rw [budgetRefusal.2.1]; exact afterMiss.2.2.1
  have log : refused.trail = [report,rejection] := by rw [budgetRefusal.2.1,afterMiss.2.2.2.1]; rfl
  have current : refused.current = none := by
    unfold refused missing
    rw [WholeClick.applyCurrent,WholeClick.applyCurrent,outerCurrent]
  have win : ¬beats refused "L" := by
    rw [beats,priorWithoutReading refused "L" (by simp [current]),storedPrior,rows,current]
    exact losesRetry
  have menu : actions view refused = {.attemptFill "L",.stop} := by
    simp [contextOf,actions,LifecycleClick.menu,settled,rows,goal,facts,outerTable.2.1,outerTable.2.2.1,low,child,outer,proposal,
      root,Example.whole,LifecycleStart.row,lemmaRow,result,part,canFill,Available,waitingNeed,assumed,met,win,
      LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,Finset.subset_iff]
    exact Finset.pair_comm _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · have no : SituatedMove.names view refused = [] := by
      cases h : SituatedMove.names view refused with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at m
    rw [SituatedMove.catalogue,no]; rfl
  · simp [contextOf,delivered,settled,rows,goal,facts,outerTable.2.1,outerTable.2.2.1,low,child,outer,proposal,root,Example.whole,
      LifecycleStart.row,lemmaRow,result,part,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,Finset.subset_iff]
  · ext i
    rw [SituatedHandOver.offered]
    simp [menu]
    rintro rfl
    exact win
  · have same : askNow view refused low := by
      simp [contextOf,askNow,canAsk,listedAsk,workerReady,reported,workerHistory,canFill,Available,waitingNeed,
        assumed,met,finish,settled,rows,goal,facts,log,outerTable.2.1,outerTable.2.2.1,report,rejection,low,
        child,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,result,part,needsWrite,pending,view,input,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,Finset.subset_iff]
    have stop : ¬ canAsk view refused (child outer result) := by
      rintro (yes|yes)
      · exact (by simp [child,result,part] : (child outer result).hole.typing ≠ .untyped) yes.1.2.2.1
      · simp [workerReady,reported,workerHistory,log,report,rejection,child,result,part,answerFor] at yes
    rw [SituatedNextMove.extra,rows]
    have skip : ¬ askNow view refused (child outer result) := fun h => stop h.1
    simp [same,skip,stop,show (child outer result).hole.id = "T" from rfl,show low.hole.id = "L" from rfl]
  · ext i; simp [SituatedFitRow.offered,menu]

theorem asksAgain : WholeClick.plan refused view [] = .act (.askSplit "L") [] [] :=
  WholeClick.onlySplit _ _ _ (.inl "L") liveMenu.1 liveMenu.2.1 liveMenu.2.2.1
    liveMenu.2.2.2.1 liveMenu.2.2.2.2 trivial

theorem table : two.mission.rows = [child inner first,child inner inference,route inner (child outer result)] ∧
    two.mission.wantOf "L1" = {2} ∧ two.mission.wantOf "stepL" = {1} ∧
    two.mission.wantOf "L" = {1} ∧ two.mission.wantOf "T" = {0} ∧
    two.mission.stated.holds = ∅ ∧ two.trail = [report] ∧
    two.splits = [⟨initial.saved,outer,true,[lemmaRow.posterior,result.posterior],false⟩,
      ⟨{missing with current := none},inner,true,[first.posterior,inference.posterior],false⟩] := by
  have m := splitOpen _ _ innerOK (by
    intro h
    obtain ⟨r,hr,_,_,ready⟩ := h first (by simp [inner,proposal])
    simp [install,replace,afterMiss.1,inner,proposal,low,child,outer,lemmaRow,result,part,first,inference] at hr
    rcases hr with rfl|rfl|rfl
    · have h : ¬Filled (child inner first) := by simp [Filled,child,first,part]
      have f : (LifecycleFirstFit.facts (install missing inner).mission).holds = ∅ := by
        simp [install,replace,afterMiss.1,afterMiss.2.2.1,inner,proposal,low,child,outer,lemmaRow,result,part,first,inference,route,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,contextOf]
      rcases ready with yes|yes
      · exact h (LifecyclePlanBoundary.creditFilled _ _ yes)
      · rw [f] at yes
        exact yes.1.ne_empty (Finset.subset_empty.mp yes.2)
    · contradiction
    · contradiction) (by
    intro e he _
    rw [Ledger.splits,afterMiss.2.2.2.2,outerTable.2.2.2.2.2] at he
    cases List.mem_singleton.mp he
    intro h
    obtain ⟨r,hr,eq,_,_⟩ := h lemmaRow (by simp [outer,proposal])
    simp [install,replace,afterMiss.1,inner,proposal,low,child,outer,lemmaRow,result,part,first,inference] at hr
    rcases hr with rfl|rfl|rfl <;> contradiction)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [two,m]; simp [install,replace,afterMiss.1,inner,proposal,low,child,outer,lemmaRow,result,part]
  · rw [two,m]; rfl
  · rw [two,m]; rfl
  · rw [two,m]; exact (congrFun afterMiss.2.1 "L").trans outerTable.2.1
  · rw [two,m]; exact (congrFun afterMiss.2.1 "T").trans outerTable.2.2.1
  · rw [two,m,install]; exact afterMiss.2.2.1
  · rw [two,split,if_pos innerOK,restoreTrail]; exact afterMiss.2.2.2.1
  · rw [two,show (split ⟨missing⟩ inner 2).saved.splits = _ from splitEntries ⟨missing⟩ inner 2,
      decide_eq_true innerOK,Ledger.splits,afterMiss.2.2.2.2,outerTable.2.2.2.2.2]; rfl

def proofFor (a : Part F) := {evidence .passingWitness with holeId := a.id,artifactRevision := "work"}
def passed (s : SavedOn F) (a : Part F) :=
  apply view s (.attemptFill a.id) (.fill a.statement (proofFor a))
def doneRow (r : Row) := {fill r with belief := some (update (r.belief.getD provisional.adequacy) .passingWitness)}
def entry (a : Part F) := EntryOn.fill (V := F) a.statement (proofFor a) a.posterior (update a.posterior .passingWitness) []

theorem worked (s : SavedOn F) (a : Part F) (r : Row)
    (found : s.mission.rows.find? (fun t => t.hole.id == a.id) = some r)
    (work : canFill s r a.id) (statement : r.hole.typing = .typed a.statement)
    (b : r.belief = some a.posterior) (free : assumed s r = [])
    (fresh : ¬ repeatedRevision s a.id (proofFor a)) (firstTime : seenFill s a.id a.statement "work" = false)
    (plain : chanceReading s = none) :
    passed s a = restoreCompleted (writeFill s (doneRow r) (entry a)) := by
  simp only [passed,apply,found,work,statement,free,firstTime,proofFor,entry,doneRow,ordinaryVerdict,
    ordinaryAudit,priorWithoutReading s a.id plain,storedPrior,b,Option.getD_some,show (evidence .passingWitness).value = .passingWitness from rfl]
  simp [JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,fill,statement,proofFor] at fresh ⊢
  rw [if_neg fresh,b]
  rfl

def a := child inner first
def b := child inner inference
def c := route inner (child outer result)
def one := passed two first
def middle := passed one inference
def finished := passed middle result

@[local simp] private theorem oneCurrent : one.current = none := by
  rw [one,passed,WholeClick.applyCurrent,twoCurrent]

@[local simp] private theorem middleCurrent : middle.current = none := by
  rw [middle,passed,WholeClick.applyCurrent,oneCurrent]

theorem firstWork : one = writeFill two (doneRow a) (entry first) := by
  have h : ¬ complete (writeFill two (doneRow a) (entry first)) inner := by
    intro q
    obtain ⟨r,hr,eq,_,ready⟩ := q inference (by simp [inner,proposal])
    have rows : (writeFill two (doneRow a) (entry first)).mission.rows = [doneRow a,b,c] := by
      rw [writeFill,table.1]; rfl
    rw [rows] at hr
    simp at hr
    rcases hr with rfl|rfl|rfl
    · contradiction
    · rcases ready with yes|yes
      · have clean := LifecyclePlanBoundary.creditFilled _ _ yes
        simp [Filled,b,child,inference,part] at clean
      · have fact : 1 ∈ (LifecycleFirstFit.facts (writeFill two (doneRow a) (entry first)).mission).holds :=
          yes.2 (by change 1 ∈ two.mission.wantOf "stepL"; rw [table.2.2.1]; simp)
        rw [LifecycleFirstFit.facts,held] at fact
        simp only [LifecyclePlanBoundary.creditedRows,List.mem_filter,rows] at fact
        have empty : (writeFill two (doneRow a) (entry first)).mission.stated.holds = ∅ := table.2.2.2.2.2.1
        have want : (writeFill two (doneRow a) (entry first)).mission.wantOf = two.mission.wantOf := rfl
        rw [want,empty] at fact
        rcases fact with old|⟨t,⟨on,_⟩,done,use⟩
        · simp at old
        · simp at on
          rcases on with rfl|rfl|rfl
          · change 1 ∈ two.mission.wantOf "L1" at use
            simp [table.2.1] at use
          · simp [Filled,b,child,inference,part] at done
          · simp [Filled,c,route,child,result,part] at done
    · contradiction
  have k : ¬ complete (writeFill two (doneRow a) (entry first)) outer := by
    intro q
    obtain ⟨r,hr,eq,_,_⟩ := q lemmaRow (by simp [outer,proposal])
    simp [writeFill,table.1,doneRow,a,child,inner,low,outer,proposal,lemmaRow,result,part,first,inference,route,fill] at hr
    rcases hr with rfl|rfl|rfl <;> contradiction
  rw [one,worked _ _ a (by rw [table.1]; rfl) _ rfl rfl rfl _ _ (by simp),restoreCompleted,
    show (writeFill two (doneRow a) (entry first)).splits = _ from table.2.2.2.2.2.2.2]
  · simp only [List.foldr_cons,List.foldr_nil,activeNew,if_true,restoreRows,if_neg (not_and_of_not_left _ h),if_neg (not_and_of_not_left _ k)]
  · simp [canFill,Available,waitingNeed,table.1,a,child,inner,low,outer,proposal,lemmaRow,result,part,first,inference]
  · simp [repeatedRevision,table.2.2.2.2.2.2.2,proofFor,inner,outer,proposal,first,inference,lemmaRow,result,part,reading,evidence,LifecycleTurn.Examples.obs]
  · simp [seenFill,table.2.2.2.2.2.2.1,report]

theorem oneRows : one.mission.rows = [doneRow a,b,c] ∧ one.mission.wantOf = two.mission.wantOf ∧
    one.mission.stated.holds = ∅ ∧ one.splits = two.splits ∧ one.trail = [report,entry first] := by
  rw [firstWork,writeFill,table.1,table.2.2.2.2.2.2.1]
  exact ⟨rfl,rfl,table.2.2.2.2.2.1,rfl,rfl⟩

theorem metFirst : settled one (doneRow a) :=
  filledDone _ _ (by simp [Filled,doneRow,fill,a,child,first,part])
    (by simp [doneRow,fill,a,child,inner,low,outer,proposal,lemmaRow,first,part])
theorem needsFirst : canFill one b "stepL" ∧ assumed one b = [] := by
  have h : met one "L1" := ⟨doneRow a,by rw [oneRows.1]; simp,rfl,metFirst⟩
  simp [canFill,Available,waitingNeed,assumed,oneRows.1,b,child,inner,low,outer,proposal,lemmaRow,inference,part,h]

def beforeRestore := writeFill one (doneRow b) (entry inference)
theorem innerDone : complete beforeRestore inner ∧ absent beforeRestore inner := by
  have rows : beforeRestore.mission.rows = [doneRow a,doneRow b,c] := by rw [beforeRestore,writeFill,oneRows.1]; rfl
  have firstDone : settled beforeRestore (doneRow a) :=
    filledDone _ _ (by simp [Filled,doneRow,fill,a,child,first,part])
      (by simp [doneRow,fill,a,child,inner,low,outer,proposal,lemmaRow,first,part])
  have secondDone : settled beforeRestore (doneRow b) := by
    apply filledDone
    · simp [Filled,doneRow,fill,b,child,inference,part]
    · intro i hi
      have e : i = "L1" := by simpa [doneRow,fill,b,child,inner,low,outer,proposal,lemmaRow,inference,part] using hi
      exact ⟨doneRow a,by rw [rows]; simp,e.symm,firstDone⟩
  constructor
  · intro p hp
    simp [inner,proposal] at hp
    rcases hp with rfl|rfl
    · exact ⟨doneRow a,by rw [rows]; simp,rfl,rfl,firstDone⟩
    · exact ⟨doneRow b,by rw [rows]; simp,rfl,rfl,secondDone⟩
  · simp [absent,rows,doneRow,fill,a,b,c,route,child,inner,low,outer,proposal,lemmaRow,result,part,first,inference]

theorem restoredL : middle = restoreRows beforeRestore inner := by
  have no : ¬ complete (restoreRows beforeRestore inner) outer := by
    have facts : 0 ∉ (LifecycleFirstFit.facts (restoreRows beforeRestore inner).mission).holds := by
      have rows : beforeRestore.mission.rows = [doneRow a,doneRow b,c] := by rw [beforeRestore,writeFill,oneRows.1]; rfl
      have goal : (restoreRows beforeRestore inner).mission.wantOf = two.mission.wantOf :=
        (restoredFields _ _).1.trans oneRows.2.1
      have empty : (restoreRows beforeRestore inner).mission.stated.holds = ∅ := by
        rw [restoreRows,if_pos innerDone]
        exact oneRows.2.2.1
      rw [LifecycleFirstFit.facts,LifecycleHoleContext.held]
      simp only [LifecyclePlanBoundary.creditedRows,List.mem_filter,decide_eq_true_eq,empty,goal,Finset.notMem_empty,
        false_or,not_exists]
      intro r h
      rw [restoreRows,if_pos innerDone,rows] at h
      rcases List.mem_cons.mp h.1.1 with rfl|hs
      · rw [parentId] at h
        exact (by decide : 0 ∉ ({1} : Finset F)) (by rw [← table.2.2.2.1]; exact h.2.2)
      · obtain ⟨r,old,rfl⟩ := List.mem_map.mp hs
        rw [(joinedFields _ _ _).1] at h
        simp at old
        rcases old with rfl|rfl|rfl
        · exact (by decide : 0 ∉ ({2} : Finset F)) (by rw [← table.2.1]; exact h.2.2)
        · exact (by decide : 0 ∉ ({1} : Finset F)) (by rw [← table.2.2.1]; exact h.2.2)
        · exact (by simp [Filled,(joinedFields _ _ _).1,c,route,child,result,part] : ¬Filled (joined beforeRestore inner c)) h.2.1
    intro h
    obtain ⟨r,hr,eq,_,done⟩ := h result (by simp [outer,proposal])
    have f : Filled r := by
      rcases done with yes|yes
      · exact LifecyclePlanBoundary.creditFilled _ _ yes
      · rw [eq] at yes
        have goal : (restoreRows beforeRestore inner).mission.wantOf result.id = {0} := by
          rw [(restoredFields _ _).1]
          exact (congrFun oneRows.2.1 "T").trans table.2.2.2.2.1
        rw [goal] at yes
        exact (facts (yes.2 (Finset.mem_singleton_self _))).elim
    rw [restoreRows,if_pos innerDone] at hr
    rcases List.mem_cons.mp hr with rfl|hs
    · rw [parentId] at eq
      contradiction
    · obtain ⟨t,old,rfl⟩ := List.mem_map.mp hs
      rw [(joinedFields _ _ _).1] at eq
      rw [beforeRestore,writeFill,oneRows.1] at old
      simp [doneRow,fill,a,b,c,child,inner,low,outer,proposal,lemmaRow,result,part,first,inference,route] at old
      rcases old with rfl|rfl|rfl <;> first | contradiction | simp [Filled,(joinedFields _ _ _).1] at f
  rw [middle,worked _ _ b (by rw [oneRows.1]; rfl) needsFirst.1 rfl rfl needsFirst.2 _ _ (by simp),
    restoreCompleted,show (writeFill one (doneRow b) (entry inference)).splits = _ from oneRows.2.2.2.1.trans table.2.2.2.2.2.2.2]
  · simp only [List.foldr_cons,List.foldr_nil,activeNew,if_true,show writeFill one (doneRow b) (entry inference) = beforeRestore from rfl]
    rw [restoreRows,if_neg (not_and_of_not_left _ no)]
  · simp [repeatedRevision,oneRows.2.2.2.1,table.2.2.2.2.2.2.2,proofFor,inner,outer,proposal,first,inference,lemmaRow,result,part,reading,evidence,LifecycleTurn.Examples.obs]
  · simp [seenFill,oneRows.2.2.2.2,report,entry,first,inference,part]

theorem middleRows : middle.mission.rows =
    [parentNow beforeRestore inner,doneRow a,doneRow b,child outer result] ∧
    middle.mission.wantOf = two.mission.wantOf ∧ middle.mission.stated.holds = ∅ ∧
    middle.splits = two.splits ∧ middle.trail = [report,entry first,entry inference] := by
  have rejoin : canRejoin beforeRestore inner := by
    have want : beforeRestore.mission.wantOf = two.mission.wantOf := oneRows.2.1
    rw [canRejoin,want]
    simp [inner,proposal,low,child,lemmaRow,part,first,inference,table.2.2.2.1,table.2.2.1]
  rw [restoredL,restoreRows,if_pos innerDone]
  have rows : beforeRestore.mission.rows = [doneRow a,doneRow b,c] := by rw [beforeRestore,writeFill,oneRows.1]; rfl
  rw [rows]
  refine ⟨?_,oneRows.2.1,oneRows.2.2.1,oneRows.2.2.2.1,?_⟩
  · have j : joined beforeRestore inner c = child outer result := by
      rw [joined,if_pos ⟨by simp [c,route,child,inner,proposal,first,inference,result,part],
        by simp [c,route,child,inner,proposal,low,outer,lemmaRow,result,part,first,inference],rejoin⟩]
      rfl
    simp only [List.map_cons,List.map_nil,j]
    simp [joined,inner,proposal,low,child,outer,lemmaRow,part,first,inference,a,b,doneRow,fill]
  · change one.trail ++ [entry inference] = _
    rw [oneRows.2.2.2.2]; rfl

theorem useLemma : canFill middle (child outer result) "T" ∧ assumed middle (child outer result) = [] := by
  have h : met middle "L" := by
    refine ⟨parentNow beforeRestore inner,by rw [middleRows.1]; simp,by rw [parentNow,if_pos innerDone.1]; rfl,?_⟩
    rw [restoredL]
    exact restoredParent innerOK.1 _ (by
      intro p hp
      rw [show beforeRestore.mission.wantOf = _ from oneRows.2.1]
      simp [inner,proposal] at hp
      rcases hp with rfl|rfl
      · exact table.2.1
      · exact table.2.2.1) (by exact (congrFun oneRows.2.1 "L").trans ((table.2.2.2.1).trans ((congrFun afterMiss.2.1 "L").trans outerTable.2.1).symm)) innerDone.1
  simp [canFill,Available,waitingNeed,assumed,middleRows.1,child,outer,proposal,root,Example.whole,LifecycleStart.row,result,part,h]

theorem lastWork : finished = restoreCompleted (writeFill middle (doneRow (child outer result)) (entry result)) := by
  apply worked _ _ _ (by rw [middleRows.1,parentNow,if_pos innerDone.1]; rfl) useLemma.1 rfl rfl useLemma.2
  · simp [repeatedRevision,middleRows.2.2.2.1,table.2.2.2.2.2.2.2,proofFor,inner,outer,proposal,first,inference,lemmaRow,result,part,reading,evidence,LifecycleTurn.Examples.obs]
  · simp [seenFill,middleRows.2.2.2.2,report,entry,first,inference,result,part]
  · simp

set_option maxHeartbeats 800000 in
theorem deliveredAll : delivered finished = true ∧ finish finished = Finset.univ ∧
    finished.mission.rows.map (·.hole.id) = ["initial","L","L1","stepL","T"] ∧
    prior finished (.attemptFill "L") = 891/950 ∧ prior finished (.attemptFill "initial") = 8019/9500 := by
  let s := writeFill middle (doneRow (child outer result)) (entry result)
  have rows : s.mission.rows = [parentNow beforeRestore inner,doneRow a,doneRow b,doneRow (child outer result)] := by
    dsimp [s,writeFill]
    rw [middleRows.1,parentNow,if_pos innerDone.1]; rfl
  have pid : (parentNow beforeRestore inner).hole.id = "L" := by rw [parentNow,if_pos innerDone.1]; rfl
  have still : ¬ absent s inner := fun h => h _ (by rw [rows]; exact List.mem_cons_self) pid
  have l : settled s (parentNow beforeRestore inner) := by
    rw [parentNow,if_pos innerDone.1]
    apply filledDone
    · simp [Filled,inner,proposal,low,child,lemmaRow,part,fill]
    · simp [inner,low,child,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,part,fill]
  have t : settled s (doneRow (child outer result)) := by
    apply filledDone
    · simp [Filled,doneRow,fill,child,result,part]
    · intro i hi
      have e : i = "L" := by simpa [doneRow,fill,child,outer,proposal,root,Example.whole,LifecycleStart.row,result,part] using hi
      exact ⟨_,by rw [rows]; simp,pid.trans e.symm,l⟩
  have completeNow : complete s outer := by
    intro p hp
    simp [outer,proposal] at hp
    rcases hp with rfl|rfl
    · exact ⟨_,by rw [rows]; simp,pid,by rw [parentNow,if_pos innerDone.1]; rfl,l⟩
    · exact ⟨_,by rw [rows]; simp,rfl,rfl,t⟩
  have absentNow : absent s outer := by
    simp [absent,rows,pid,outer,proposal,root,Example.whole,LifecycleStart.row,lemmaRow,result,part,first,inference,a,b,doneRow,child,fill]
  have endSave : finished = restoreRows s outer := by
    rw [lastWork,restoreCompleted,show s.splits = _ from middleRows.2.2.2.1.trans table.2.2.2.2.2.2.2]
    simp only [List.foldr_cons,List.foldr_nil,activeNew,if_true,show writeFill middle (doneRow (child outer result)) (entry result) = s from rfl]
    have no : restoreRows s inner = s := by rw [restoreRows,if_neg (not_and_of_not_right _ still)]
    rw [no]
  have goal : s.mission.wantOf = two.mission.wantOf := middleRows.2.1
  rw [endSave]
  have noReading : chanceReading (restoreRows s outer) = none := by
    rw [restoreRows,if_pos ⟨completeNow,absentNow⟩]
    change chanceReading middle = none
    simp
  have all : delivered s = true := by
    rw [delivered,rows]
    have x : settled s (doneRow a) := filledDone _ _ (by simp [Filled,doneRow,fill,a,child,first,part])
      (by simp [doneRow,fill,a,child,inner,low,outer,proposal,lemmaRow,first,part])
    have y : settled s (doneRow b) := by
      apply filledDone
      · simp [Filled,doneRow,fill,b,child,inference,part]
      · intro i hi
        have e : i = "L1" := by simpa [doneRow,fill,b,child,inner,low,outer,proposal,lemmaRow,inference,part] using hi
        exact ⟨_,by rw [rows]; simp,e.symm,x⟩
    simp [x,y,t,l]
  have parent : settled (restoreRows s outer) (parentNow s outer) := by
    apply restoredParent outerOK.1 _ _ _ completeNow
    · intro p hp
      rw [goal]
      simp [outer,proposal] at hp
      rcases hp with rfl|rfl
      · exact table.2.2.2.1
      · exact table.2.2.2.2.1
    · rw [goal,two,split,if_pos innerOK,restoreGoals]
      change missing.mission.wantOf "initial" = _
      rw [afterMiss.2.1,outerSave,split,if_pos outerOK,restoreGoals]; rfl
  refine ⟨restoredDelivered _ _ (fun _ => parent) all,?_,?_,?_,?_⟩
  · have firstDone : settled s (doneRow a) := filledDone _ _ (by simp [Filled,doneRow,fill,a,child,first,part])
      (by simp [doneRow,fill,a,child,inner,low,outer,proposal,lemmaRow,first,part])
    have u : finish s = Finset.univ := by
      ext x
      simp only [Finset.mem_univ,iff_true]
      fin_cases x
      · exact LifecycleFirstFit.factsHeld.mpr (sources _ _ (by rw [rows]; simp) t
          (by rw [goal]; change 0 ∈ two.mission.wantOf "T"; simp [table.2.2.2.2.1]))
      · exact LifecycleFirstFit.factsHeld.mpr (sources _ _ (by rw [rows]; simp) l
          (by rw [goal,pid,table.2.2.2.1]; simp))
      · exact LifecycleFirstFit.factsHeld.mpr (sources _ _ (by rw [rows]; simp) firstDone
          (by rw [goal]; change 2 ∈ two.mission.wantOf "L1"; simp [table.2.1]))
    exact Finset.eq_univ_of_forall fun v => keptFacts _ _ (by rw [u]; simp)
  · rw [restoreRows,if_pos ⟨completeNow,absentNow⟩,rows]
    simp [parentId,joinedFields,inner,low,outer,proposal,root,Example.whole,LifecycleStart.row,a,b,doneRow,child,first,inference,result,part,fill,lemmaRow]
  · have ix : (restoreRows s outer).mission.rows.find? (fun r => r.hole.id == "L") =
        some (joined s outer (parentNow beforeRestore inner)) := by
      rw [restoreRows,if_pos ⟨completeNow,absentNow⟩,rows,parentNow,if_pos completeNow]
      simp only [List.map_cons,List.find?_cons,
        (joinedFields s outer (parentNow beforeRestore inner)).1,pid]
      rfl
    rw [priorWithoutReading _ _ noReading,storedPrior,ix]
    simp only [Option.bind_some,(joinedFields _ _ _).2.2,parentNow,if_pos innerDone.1]
    change belief beforeRestore inner = _
    have rs : beforeRestore.mission.rows = [doneRow a,doneRow b,c] := by rw [beforeRestore,writeFill,oneRows.1]; rfl
    unfold belief
    change storedPrior beforeRestore "L1" * (storedPrior beforeRestore "stepL" * 1) = _
    rw [storedPrior,storedPrior,rs]
    rw [show [doneRow a,doneRow b,c].find? (fun r => r.hole.id == "L1") = some (doneRow a) from rfl,
      show [doneRow a,doneRow b,c].find? (fun r => r.hole.id == "stepL") = some (doneRow b) from rfl]
    norm_num [doneRow,a,b,child,first,inference,part,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · have ix : (restoreRows s outer).mission.rows.find? (fun r => r.hole.id == "initial") = some (parentNow s outer) := by
      rw [restoreRows,if_pos ⟨completeNow,absentNow⟩,rows]
      simp [parentId,outer,proposal,root,Example.whole,LifecycleStart.row]
    rw [priorWithoutReading _ _ noReading,storedPrior,ix,parentNow,if_pos completeNow]
    change belief s outer = _
    unfold belief
    change storedPrior s "L" * (storedPrior s "T" * 1) = _
    rw [storedPrior,storedPrior,rows,parentNow,if_pos innerDone.1]
    have rs : beforeRestore.mission.rows = [doneRow a,doneRow b,c] := by rw [beforeRestore,writeFill,oneRows.1]; rfl
    change belief beforeRestore inner * ((update result.posterior .passingWitness) * 1) = _
    unfold belief
    change (storedPrior beforeRestore "L1" * (storedPrior beforeRestore "stepL" * 1)) * _ = _
    rw [storedPrior,storedPrior,rs,show [doneRow a,doneRow b,c].find? (fun r => r.hole.id == "L1") = some (doneRow a) from rfl,
      show [doneRow a,doneRow b,c].find? (fun r => r.hole.id == "stepL") = some (doneRow b) from rfl]
    norm_num [doneRow,a,b,child,first,inference,result,part,Part.posterior,reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]

end
end DarkTower.WarMachine.LifecycleSplit.LemmaNames
