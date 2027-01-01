import DarkTower.WarMachine.SituatedSplitOrder
namespace DarkTower.WarMachine.LifecycleSplit.Example.Refusal
open LifecycleClick hiding answer
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults
open scoped Classical
noncomputable section

def denied := apply view refusedOnList (.askSplit "initial") (.noneFits "no fit" "author" view.textHash)
def sent := SituatedMove.step view denied (.writePattern "initial") (.supply [.newPattern q])
def drafted := apply sent.2 sent.1 (.askSplit "initial") (.proposals [offeredDraft])
def answer := {offeredDraft with review := plan.review,parts := [{a with share := 3/4},{b with share := 2/3}]}
def accepted := apply sent.2 drafted (.splitBy "initial" offeredDraft.name) (.review answer)

theorem noFit : denied = {refusedOnList with trail := refusedOnList.trail ++
    [.noneFits "initial" view.textHash "author" "no fit"]} := by
  simp [denied,apply,show ∃ r, r.hole.id = "initial" ∧ askNow view refusedOnList r from
    ⟨parent,rfl,askOnList, by simp [pending,refusalOnList.1],by simp [needsWrite,refusalOnList.1]⟩]

theorem wrote : sent.2 = writtenView ∧ sent.1 = {denied with trail := denied.trail ++
    [.written "initial" view.textHash [key q]]} := by
  have ok : usable view denied "initial" q := by
    simp [noFit,usable,q,pattern,parent,LifecycleStart.row,refusalOnList.1,refusalOnList.2.1,
      LifecycleStart.start,answered,refused,narrowPattern,patternOn,note,citation,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,oneView]
  simp [sent,SituatedMove.step,proposed,additions,apply,ok,keys,writtenView]
  rfl

theorem requestAgain : askNow sent.2 sent.1 parent := by
  rw [wrote.1,wrote.2,noFit]
  refine ⟨?_,?_,?_⟩
  · have h := draftFits.1.1
    simp [canAsk,maySplit,parentStatement,narrow,refusalOnList.1, writtenView] at h ⊢
    exact h
  · simp [pending,refusalOnList.1]
  · simp [needsWrite,writtenView,parent,LifecycleStart.row]

theorem batch : draftBatch sent.2 sent.1 parent [offeredDraft] := by
  obtain ⟨_,ne,nd,ids,ok⟩ := draftFits
  refine ⟨requestAgain,ne,nd,ids,?_⟩
  intro p mem
  obtain ⟨name,id,un,unused,listed,valid⟩ := ok p mem
  rw [wrote.1,wrote.2,noFit]
  refine ⟨name,id,un,?_,listed,?_⟩
  · simpa [reviewedName] using unused
  refine {valid with available := ?_, parts := ?_, fitted := ?_}
  · simpa [availableParent,parentOn,parentStatement,refusalOnList.1,namesPresent] using valid.available
  · intro part hp
    have old := valid.parts part hp
    rw [List.mem_singleton.mp mem] at *
    have empty : refusedOnList.splits = [] := by
      rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
      simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
    rcases (show part = _ ∨ part = _ from by simpa [offeredDraft] using hp) with rfl|rfl <;>
      simpa [empty,used,mentioned,a,b,Ledger.splits,refusalOnList.1,note,citation,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row,narrowPattern,patternOn] using old
  · simpa [Fitted,splitFit,citedAt,sourceText,refusalText,refusalOnList.1,show p = offeredDraft from List.mem_singleton.mp mem,offeredDraft] using valid.fitted

theorem pendingDraft : pending sent.2 drafted "initial" = [offeredDraft] := by
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
  exact pendingAfter batch

theorem refusedDraft : let s := apply sent.2 drafted (.splitBy "initial" offeredDraft.name) (.review {answer with assembly := "different"})
    s.mission = drafted.mission ∧ s.trail = drafted.trail ++ [.rejected (.splitBy "initial" offeredDraft.name)
      .wrongDraft (.review {answer with assembly := "different"})] := by
  have ok := requestAgain.1
  have ready : canAsk sent.2 drafted parent := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
    rw [wrote.1,wrote.2,noFit] at ok ⊢
    simp [canAsk,maySplit,parentStatement,narrow,refusalOnList.1] at ok ⊢
    exact ok
  simp [apply,reviewReply,pendingDraft,show ∃ r, r.hole.id = "initial" ∧ canAsk sent.2 drafted r from
    ⟨parent,rfl,ready⟩,Proposal.draft,answer,offeredDraft,proposal,plan]

theorem ready : canAsk sent.2 drafted parent := by
  have ok := requestAgain.1
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩]
  rw [wrote.1,wrote.2,noFit] at ok ⊢
  simp [canAsk,maySplit,parentStatement,narrow,refusalOnList.1] at ok ⊢
  exact ok

theorem validAnswer : accepts ⟨drafted⟩ answer := by
  have valid := (batch.2.2.2.2 offeredDraft (by simp)).2.2.2.2.2
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,wrote.2,noFit] at *
  refine ⟨?_,?_,?_⟩
  · refine {valid with available := ?_, parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_}
    · simpa [availableParent,parentOn,parentStatement,refusalOnList.1,namesPresent,answer] using valid.available
    · have h := valid.parts
      have empty : refusedOnList.splits = [] := by
        rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
        simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
      simp [answer,offeredDraft,a,b,used,empty,mentioned,Ledger.splits,refusalOnList.1,note,citation,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row,
        narrowPattern,patternOn] at h ⊢
      exact h
    · intro v hv; cases v <;> simp [answer,a,b]
    · simpa [Fitted,splitFit,citedAt,sourceText,refusalText,refusalOnList.1,answer,offeredDraft,a,b] using valid.fitted
    · simp [answer,a,b,BuiltOK]
    · simp [answer,a,b]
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
  simp [askReply,draftBatch,draftIds,offeredDraft,a,b]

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
  offeredDraft writtenView q proposal refusalOnList askOnList draftFits answer denied sent drafted accepted noFit wrote requestAgain batch pendingDraft ready validAnswer installed)
open SelectionRunRecord (run selected dispose)
noncomputable section

def ask := Action.askSplit "initial"
def review := Action.splitBy "initial" offeredDraft.name
def fit := VerdictOn.fit [(narrowPattern,"One fact",.fits)]
def typeIn := Action.typeHole "initial" (key narrowPattern)
def decline := VerdictOn.typing narrowPattern "One fact" "receipt" .inadequate {false} words
def findNone : VerdictOn Bool := .noneFits "no fit" "author" view.textHash
def writeOne := VerdictOn.supply [.newPattern q]
def reply : ReplyOn Bool := fun s _ a => match a with
  | .fitRow _ => fit
  | .typeHole .. => decline
  | .askSplit _ => if s.trail.length = 3 then findNone else .proposals [offeredDraft]
  | .writePattern _ => writeOne
  | .splitBy .. => .review answer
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
    (ready : needsWrite "initial" c.textHash t.trail.reverse = false) :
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
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg no,offer,clear]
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
      offer,fitsInHand,needsWrite,settled,canFill,Available,LifecycleHoleWork.CanWork,LifecycleStart.row,
      LifecycleStart.start,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,maySplit,narrow]

theorem reasoned : WholeClick.plan onList view [narrowPattern] = .act typeIn [] [] := by
  have ok : conditions.issue input.text.contentHash = none := by
    simp [conditions,JudgedList.issue,JudgedList.goals]
  have base : listedStart = {freshFor input conditions.goals with trail := [.conditions conditions]} := by
    simp [listedStart,resumeOn,ok]
  have named : askable view listedStart "initial" narrowPattern := by
    simp [askable,listedPattern,view,oneView,keys,narrowPattern,patternOn,listedStart,resumeOn,ok,
      answered,refused]
  have first : onList = {listedStart with trail := [.conditions conditions,.fitted (note narrowPattern "One fact") .fits]} := by
    rw [onList]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit view _ _ _ _ named rfl]
    simp [listedStart,resumeOn,ok]
  have held : heldFit view onList "initial" narrowPattern "One fact" := by
    rw [first]
    exact ⟨named.1,⟨narrowPattern.judge,.fits,by simp,rfl,rfl⟩,by simp [refused]⟩
  have eligible : LifecycleFirstFit.EligibleIndex view.text onList.mission (judgments onList.trail)
      (LifecycleClick.single narrowPattern) (only narrowPattern) parent := by
    rw [first]
    have e := oneEligible input true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,parent,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [base,conditions,JudgedList.goals,LifecycleStart.start,LifecycleStart.row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.single,only,
        narrowPattern,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have rows : onList.mission.rows = [parent] := by rw [first]; exact rowList.2.1
  have row : ¬settled onList parent := by
    rw [first]
    have h := askOnList.1.2.2.2.1
    unfold settled at h
    rw [refusalOnList.2.1] at h
    rw [base]
    exact h
  have eq : fitsInHand view onList parent = [key narrowPattern] := by
    rw [lastFit view held eligible [.conditions conditions] (congrArg SavedOn.trail first) (by simp)]
  apply WholeClick.typePlan _ _ _ narrowPattern (by rw [delivered,rows]; simp [row,show parent.scope = .inScope from rfl]) _
    (by simp) ⟨rfl,⟨_,held⟩,_,eligible⟩ (by
      apply SituatedNextMove.noExtra
      rw [first,base]
      simp [maySplit,narrow])
  · rw [actions,LifecycleClick.menu,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,if_neg row,offer,eq]
    simp [LifecycleHoleWork.CanWork,canFill,
      Available,parent,LifecycleStart.row,narrowPattern,patternOn]
    exact Finset.pair_comm _ _

theorem questionPlan (s : SavedOn Bool) (v : ViewOn Bool) (ps : Supply Bool)
    (extra : SituatedNextMove.extra v s = [Sum.inl "initial"])
    (eq : s.mission = refusedOnList.mission)
    (clear : fitsInHand v s parent = [])
    (ready : needsWrite "initial" v.textHash s.trail.reverse = false)
    (low : typingBelief s "initial" = 1/10) :
    WholeClick.plan s v ps = .act ask [] [] := by
  obtain ⟨m,openRow,fixed,wants,none,ordinary⟩ := noOffer s v eq clear ready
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
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost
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
  apply questionPlan _ _ _ _ rfl clearFit (by simp [refusalOnList.1,needsWrite]) low
  have here : askNow view refusedOnList parent :=
    ⟨askOnList,by simp [pending,refusalOnList.1],by simp [needsWrite,refusalOnList.1,parent,LifecycleStart.row]⟩
  rw [SituatedNextMove.extra,show refusedOnList.mission.rows = [parent] by rw [rowList.1,rowList.2.1]]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos here]
  rfl

theorem continued (t : SavedOn Bool) (v : ViewOn Bool)
    (same : t.mission = refusedOnList.mission) (pin : v.textHash = view.textHash)
    (trail : t.trail = refusedOnList.trail ++
      [.noneFits "initial" view.textHash "author" "no fit",.written "initial" view.textHash [key q]] ∨
      t.trail = refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
        .written "initial" view.textHash [key q],.proposals "initial" view.textHash [offeredDraft]]) :
    fitsInHand v t parent = [] ∧ needsWrite "initial" v.textHash t.trail.reverse = false ∧
    typingBelief t "initial" = 1/10 := by
  have denied : narrowPattern.patternHash ∈ refused "initial" v.textHash t := by
    rcases trail with h|h <;> simp [h,pin,refusalOnList.1,refused,narrowPattern,patternOn,view,oneView,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,parent,LifecycleStart.row]
  refine ⟨?_,?_,?_⟩
  · unfold fitsInHand
    rcases trail with h|h <;> rw [h,refusalOnList.1] <;> simp only [List.cons_append,List.nil_append,List.filterMap_cons,List.filterMap_nil] <;> rw [if_neg]
    all_goals rintro ⟨p,h,_,good,_⟩
    all_goals have hash : p.patternHash = narrowPattern.patternHash := congrArg (fun z => z.cited.hash) h
    all_goals exact good (hash.symm ▸ denied)
  · rcases trail with h|h <;> simp [h,pin,needsWrite]
  · have eq : typingBelief t "initial" = typingBelief refusedOnList "initial" := by
      rcases trail with h|h <;> simp [typingBelief,h,same]
    exact eq.trans low

theorem hasWritten : sent.1.mission = refusedOnList.mission ∧
    sent.1.trail = refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
      .written "initial" view.textHash [key q]] := by
  rw [wrote.2,noFit]; simp

theorem questionAgain : WholeClick.plan sent.1 sent.2 [narrowPattern,q] = .act ask [] [] := by
  obtain ⟨clear,write,q⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
  apply questionPlan _ _ _ _ hasWritten.1 clear write q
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
    exact askOnList.1.2.2.2.1
  have rows : denied.mission.rows = [parent] := by rw [LifecycleSplit.Example.Refusal.noFit]; exact congrArg (·.rows) rowList.1 |>.trans rowList.2.1
  apply WholeClick.writePlan _ _ _ _ (by rw [delivered,rows]; simp [openRow,show parent.scope = .inScope from rfl])
  rw [actions,LifecycleClick.menu,rows]
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg openRow,offer,clear]
  simp [LifecycleHoleWork.CanWork,canFill,Available,parent,LifecycleStart.row,LifecycleSplit.Example.Refusal.noFit,needsWrite]
  exact Finset.pair_comm _ _

theorem afterDraft : drafted.mission = refusedOnList.mission ∧ drafted.trail =
    refusedOnList.trail ++ [.noneFits "initial" view.textHash "author" "no fit",
      .written "initial" view.textHash [key q],.proposals "initial" view.textHash [offeredDraft]] := by
  rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,wrote.1]
  simp [hasWritten.1,hasWritten.2,writtenView]

theorem reviewPlan : WholeClick.plan drafted sent.2 [narrowPattern,q] = .act review [] [] := by
  obtain ⟨clear,write,q'⟩ := continued drafted sent.2 afterDraft.1 (by rw [wrote.1]; rfl) (.inr afterDraft.2)
  obtain ⟨m,openRow,fixed,wants,none,ordinary⟩ := noOffer drafted sent.2 afterDraft.1 clear write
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
    rw [SituatedSplitRow.sharesMatch,LifecycleSplit.sharesMatch,prior,show drafted.mission.rows = [parent] by rw [afterDraft.1,rowList.1,rowList.2.1]]
    norm_num [offeredDraft,a,b,SituatedSplitRow.parent,before,parent,fromList,LifecycleStart.row]
    simp
  apply picked sent.2 drafted (.inr offeredDraft) _ cat openRow none extra ordinary rfl ok fixed wants facts low
  apply splitCost
  intro z
  have forecast := SituatedSplitRow.Example.masses _ SituatedSplitRow.Example.noParent.1 z
  simp only [SituatedSplitRow.chanceFor,SituatedSplitRow.forecast,SituatedSplitRow.refused,
    SituatedSplitRow.fallback,none,SituatedSplitRow.Example.noParent.1,Finset.notMem_empty,if_false] at forecast ⊢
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

theorem noEntries (s : SavedOn Bool) (v : ViewOn Bool) (ps : Supply Bool) (openRow : delivered s = false)
    (menu : ∀ a ∈ actions v s, (∀ i, a ≠ .fitRow i) ∧ (∀ i k, a ≠ .typeHole i k) ∧ (∀ i, a ≠ .writePattern i))
    (which : Action) (mem : which ∈ actions v s) (active : ∃ i, which = .attemptFill i)
    (least : ∀ a ∈ actions v s, a ≠ which →
      ∀ p : Work v s, ∀ b : Work v s, p.val = which → b.val = a → G v s p < G v s b) :
    WholeClick.plan s v ps = .act which [] [] := by
  let ht : 2 ≤ 4 := by decide
  have plain := SituatedNextMove.noWorkEntries v s (fun a h => ⟨(menu a h).1,(menu a h).2.1⟩)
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
    rw [SituatedNextMove.sameScore,SituatedNextMove.sameScore] at win
    by_contra ne
    exact not_lt_of_ge win (least _ m ne _ _ rfl rfl)
  obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty v s
  have hit : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.holeTies v s) = some which := by
    cases e : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.holeTies v s) with
    | none => exact (SituatedNextMove.firstMiss e (SituatedNextMove.covers v s mem idle)
        (only a ha ▸ ha)).elim
    | some a => exact congrArg some (only _ (SituatedNextMove.member e))
  rw [WholeClick.plan,SituatedMove.resolved _ _ _ _ openRow table]
  change SituatedMove.move v s ht hand = _
  simp only [SituatedMove.move,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,miss,
    SituatedNextMove.handOver,hit,Option.getD_some,if_neg idle,SituatedNextMove.handChosen _ _ _ _ hand miss]
  rw [WholeClick.noTies _ _ (by simp),WholeClick.noTies _ _ (fun a ha b hb => (only a ha).trans (only b hb).symm)]
  simp [idle]

theorem readyParts : accepted.mission.rows = [child answer partA,child answer partB] ∧
    accepted.mission.wantOf "A" = {true} ∧ accepted.mission.wantOf "B" = {false} ∧ accepted.mission.stated.holds = ∅ := by
  have original : drafted.mission.rows = [parent] := by rw [afterDraft.1,rowList.1,rowList.2.1]
  have noRecord : drafted.splits = [] := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,wrote.2, LifecycleSplit.Example.Refusal.noFit]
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

theorem entriesNow : accepted.splits = [⟨drafted,answer,true,[partA.posterior,partB.posterior]⟩] := by
  rw [installed,show (LifecycleSplit.split ⟨drafted⟩ answer).saved.splits = _ from splitEntries ⟨drafted⟩ answer]
  have noRecord : drafted.splits = [] := by
    rw [drafted,apply,askReply,if_pos ⟨parent,rfl,batch⟩,wrote.2,LifecycleSplit.Example.Refusal.noFit]
    rw [refusedOnList,applySplits _ _ _ _ (by simp [reviewMove]),onList,applySplits _ _ _ _ (by simp [reviewMove])]
    simp [listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals]
  rw [show (Ledger.mk drafted).splits = [] from noRecord,decide_eq_true validAnswer]
  rfl

def passedA := {LifecycleHoleContext.fill (child answer partA) with belief := some (243/244)}

theorem writtenA : filledA = restoreCompleted (writeFill accepted passedA
    (.fill partA.statement {evidence .passingWitness with holeId := "A",artifactRevision := "fill"}
      (27/28) (243/244) [])) := by
  simp [filledA,tryA,apply,writeFill,LifecycleSplit.Example.pass,readyParts.1,entriesNow,
    child,partA,partB,a,b,passedA,LifecycleHoleContext.fill,canFill,Available,answer,offeredDraft,
    fromList,parent,LifecycleStart.row,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,
    reading,update,provisional,LifecycleTurn.Examples.instrument,repeatedRevision]
  norm_num

theorem firstFill : filledA.mission.rows = [passedA,child answer partB] ∧
    filledA.mission.wantOf = accepted.mission.wantOf ∧ filledA.mission.stated.holds = ∅ ∧
    filledA.splits = accepted.splits := by
  refine ⟨?_,?_,?_,applySplits _ _ tryA _ (by simp [reviewMove,tryA])⟩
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
    simp only [List.foldr_cons,List.foldr_nil,if_true,restored,if_neg (not_and_of_not_left _ openPart)]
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
        · unfold restored; split <;> exact ih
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
  constructor
  · refine noEntries _ _ _ ?_ ?_ tryA (by simp [one]) ⟨_,rfl⟩ ?_
    · simp [delivered,readyParts.1,child,partA,partB,a,b,settled,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleFirstFit.facts,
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
  · refine noEntries _ _ _ ?_ ?_ tryB (by simp [two]) ⟨_,rfl⟩ ?_
    · simp [delivered,firstFill.1,child,partA,partB,a,b,settled,passedA,answer,offeredDraft,fromList,parent,LifecycleStart.row,LifecycleHoleContext.fill,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,firstFill.2.1,readyParts.2.1,readyParts.2.2.1,firstFill.2.2.1]
    · intro k h; simp [two] at h; rcases h with rfl|rfl <;> simp [tryB]
    · intro k h ne p t hp ht
      rw [directG,directG,hp,ht,z]
      simp [two] at h
      rcases h with h|rfl
      · exact (ne h).elim
      · exact monotoneWin (by norm_num : (1:ℚ)/2 ≤ 18/19) winsHalf


end
end DarkTower.WarMachine.WholeClick.SplitExample
