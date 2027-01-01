import DarkTower.WarMachine.WholeClickSplitMoves
import DarkTower.WarMachine.WholeClickSplitLayer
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
  ⟨freshRaw,fun _ => input.text,fun _ => none,fun _ => view,fun _ => true,fun _ => some conditions,fun _ => []⟩
def laterInput : ClickInputOn Bool :=
  {startInput with saved := store' startInput reply, patterns := fun _ => [narrowPattern,narrowPattern,narrowPattern,narrowPattern]}

def firstTrace := drive reply 4 listedStart view []
def nextTrace := drive reply 4 rejoined sent.2 [narrowPattern,q]

set_option maxHeartbeats 600000 in
theorem firstFour : firstTrace.moves.map MoveOn.action = List.replicate 4 (.fitRow "initial") ∧
    firstTrace.last = repeated 3 ∧ firstTrace.view = view ∧ firstTrace.patterns = List.replicate 4 narrowPattern ∧
    firstTrace.ending = .lengthReached 4 ∧ firstTrace.moves.any MoveOn.typed = false ∧
    firstTrace.moves.any MoveOn.heldResult = false ∧ firstTrace.planTies = 3 := by
  have move (n : ℕ) : (SituatedMove.step view (repeated n) (.fitRow "initial") fit).1 = repeated (n+1) :=
    fitAgain n
  have openRow : delivered (repeated 3) = false := by
    change delivered onList = false
    have h := (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
    unfold delivered settled at h ⊢
    rw [refusalOnList.2.1] at h
    exact h
  simp only [firstTrace,drive,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = repeated 0 from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,
    reasoned 0 _ (.inl rfl),reasoned 1 _ (.inr (.inl rfl)),reasoned 2 _ (.inr (.inr rfl)),
    Nat.reduceAdd,List.cons_append,List.nil_append,
    show ∀ s, reply s view (.fitRow "initial") = fit from fun _ => rfl,
    show ∀ s a b, (step s view (.fitRow "initial") fit a b).after =
      (SituatedMove.step view s (.fitRow "initial") fit).1 from fun _ _ _ => rfl,
    show ∀ s, (SituatedMove.step view s (.fitRow "initial") fit).2 = view from fun _ => rfl,
    show ∀ ps s, extend ps s view (.fitRow "initial") fit = ps ++ [narrowPattern] from fun _ _ => rfl,
    move,openRow,Bool.false_eq_true,if_false,Ending.advance]
  repeat' constructor

theorem lastFill : delivered filledB = true ∧
    (filledB.mission.rows.map (·.hole.id)) = ["initial","A","B"] ∧
    finish filledB = Finset.univ := by
  simp [filledB,tryB,apply,writeFill,LifecycleSplit.Example.pass,firstFill.1,firstFill.2.1,firstFill.2.2.1,
    firstFill.2.2.2,entriesNow,readyParts.2.1,readyParts.2.2.1,child,partA,partB,a,b,passedA,
    LifecycleHoleContext.fill,canFill,Available,restoreCompleted,restored,LifecycleSplit.complete,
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
  have v : reply rejoined sent.2 ask = .proposals [offeredDraft] := by
    simp [reply,ask,rejoined,rejoined,appendPassive,hasWritten.2,refusalOnList.1]
  simp only [nextTrace,drive,nextQuestionAfterWrite,v,show (step rejoined sent.2 ask (.proposals [offeredDraft])).after = drafted from rfl,
    show (SituatedMove.step sent.2 rejoined ask (.proposals [offeredDraft])).2 = sent.2 from rfl,
    show extend [narrowPattern,q] rejoined sent.2 ask (.proposals [offeredDraft]) = [narrowPattern,q] from rfl,
    reviewPlan,show reply drafted sent.2 review = .review answer from rfl,
    show (step drafted sent.2 review (.review answer)).after = accepted from rfl,
    show (SituatedMove.step sent.2 drafted review (.review answer)).2 = sent.2 from rfl,
    show extend [narrowPattern,q] drafted sent.2 review (.review answer) = [narrowPattern,q] from rfl,
    choices.1,show reply accepted sent.2 tryA = LifecycleSplit.Example.pass a from rfl,
    show (step accepted sent.2 tryA (LifecycleSplit.Example.pass a)).after = filledA from rfl,
    show (SituatedMove.step sent.2 accepted tryA (LifecycleSplit.Example.pass a)).2 = sent.2 from rfl,
    show extend [narrowPattern,q] accepted sent.2 tryA (LifecycleSplit.Example.pass a) = [narrowPattern,q] from rfl,
    choices.2,show reply filledA sent.2 tryB = LifecycleSplit.Example.pass b from rfl,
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
  rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (startInput.text mission.id) _)
    (startInput.fact mission.id) (startInput.saved mission.id) (startInput.conditions mission.id)).mission.entry.id ≠
    mission.id from not_not.mpr rfl)]
  change DecisionOn.work (run freshRaw) 1 mission input listedStart view (WholeClick.plan listedStart view []) [] = _
  rw [initialMove]

theorem firstClick : WholeClick.click startInput reply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {firstTrace with listIssue := none} := by
  rw [WholeClick.click,starts]
  rfl

def endedSave := appendPassive (repeated 3) firstLength

theorem firstWorkLeft : firstTrace.left = [.fitted "initial" view.textHash (key narrowPattern)] := by
  have move (n : ℕ) : (SituatedMove.step view (repeated n) (.fitRow "initial") fit).1 = repeated (n+1) :=
    fitAgain n
  have made : (step listedStart view (.fitRow "initial") fit).created =
      [.fitted (note narrowPattern "One fact") .fits] := by
    change onList.trail.drop listedStart.trail.length = _
    have on : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits] := by
      simp [onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
        answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples]
    rw [on]; rfl
  have dup (n : ℕ) (p : List (Option Action)) (b : List Action) :
      (step (repeated n) view (.fitRow "initial") fit p b).created = [duplicateFit] := by
    change (apply view (repeated n) (.fitRow "initial") fit).trail.drop (repeated n).trail.length = _
    rw [fitAgain]
    rw [repeated,repeated,List.replicate_succ',← List.append_assoc,List.drop_left]
  have yes : Action.typeHole "initial" (key narrowPattern) ∈ actions view (repeated 3) := by
    exact (reasonedTail _ [narrowPattern] ⟨[],rfl⟩ (fun _ h => .inl (List.eq_of_mem_replicate h))).2
  have left : remaining (repeated 3) view (.fitted (note narrowPattern "One fact") .fits) =
      [.fitted "initial" view.textHash (key narrowPattern)] := by
    rw [remaining,if_neg (show (note narrowPattern "One fact").cited.hash ∉
        refused (note narrowPattern "One fact").cited.row view.textHash (repeated 3) by
      simp [refused,repeated,duplicateFit,onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
        answered,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples])]
    rw [if_pos ⟨⟨rfl,rfl⟩,rfl,by simp [view,oneView,samples,repeated,duplicateFit,onList,listedStart,resumeOn,
      conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,answered,refused,listedPattern,narrowPattern,patternOn,keys,note],yes⟩]
    rfl
  rw [TraceOn.left,firstFour.2.1,firstFour.2.2.1]
  simp only [firstTrace,drive,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = repeated 0 from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,
    reasoned 0 _ (.inl rfl),reasoned 1 _ (.inr (.inl rfl)),reasoned 2 _ (.inr (.inr rfl)),
    Nat.reduceAdd,List.cons_append,List.nil_append,
    show ∀ s, reply s view (.fitRow "initial") = fit from fun _ => rfl,
    show ∀ s a b, (step s view (.fitRow "initial") fit a b).after =
      (SituatedMove.step view s (.fitRow "initial") fit).1 from fun _ _ _ => rfl,
    show ∀ s, (SituatedMove.step view s (.fitRow "initial") fit).2 = view from fun _ => rfl,
    show ∀ ps s, extend ps s view (.fitRow "initial") fit = ps ++ [narrowPattern] from fun _ _ => rfl,
    move,List.flatMap_cons,List.flatMap_nil,made,dup,List.append_nil,left]
  rfl


theorem savedFirst : store' startInput reply = Function.update startInput.saved "a" (some endedSave) := by
  rw [store',firstClick]
  have four : firstTrace.moves.length = 4 := by simpa using congrArg List.length firstFour.1
  have ending : firstTrace.saved = endedSave := by
    simp only [TraceOn.saved,firstFour.2.2.2.2.1,TraceOn.lengthEntry,firstFour.2.1,firstFour.2.2.2.2.2.1,firstFour.2.2.2.2.2.2.1,firstWorkLeft]
    simp [repeated,duplicateFit,onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
      answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples,endedSave,firstLength,previousBare]
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({firstTrace with listIssue := none} : TraceOn Bool).saved = endedSave := by
    rw [← ending,TraceOn.saved,TraceOn.saved]
    rfl
  dsimp only at e
  rw [firstFour.2.2.2.2.1] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startInput.saved "a" firstTrace.moves =
      if firstTrace.moves.isEmpty then startInput.saved else Function.update startInput.saved "a" (some firstTrace.last) :=
    savedLast reply 4 listedStart view startInput.saved "a" []
  rw [w]
  split <;> simp

theorem continues : laterInput.fed = freshRaw := by
  have st : laterInput.saved = Function.update startInput.saved "a" (some endedSave) := savedFirst
  have trail : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits] := by
    simp [onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
      answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples]
  have empty : SelectionFeasibility.fromSave (some endedSave) = freshRaw.feasible "a" := by
    apply Subtype.ext
    have h := SelectionFeasibility.empty (repeated 3) (by simp [repeated,trail,duplicateFit,SelectionFeasibility.observation])
    rw [show freshRaw.feasible "a" = SelectionFeasibility.fromSave (V := Unit) none from rfl, SelectionFeasibility.noSave]
    change SelectionFeasibility.chance (SelectionFeasibility.read endedSave) = 2/3
    rw [SelectionFeasibility.read,endedSave,firstLength,SelectionFeasibility.lengthReading _ _ _ _ _ _,h.1]
    exact SelectionFeasibility.initial
  have openRow : delivered (repeated 3) = false := by
    change delivered onList = false
    have h := (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
    unfold delivered settled at h ⊢
    rw [refusalOnList.2.1] at h
    exact h
  have no : WholeClickDelivered.pending endedSave = false := by
    simp [WholeClickDelivered.pending,endedSave,appendPassive,repeated,trail,duplicateFit,judgments,firstLength]
  unfold ClickInputOn.fed WholeClickDelivered.feedOn
  rw [st]
  congr 1
  · simp [laterInput,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,show delivered endedSave = false from openRow]
  · funext i
    by_cases h : i = "a"
    · subst i; simp [no,laterInput,startInput,freshRaw,WholeClick.Example.raw]
    · simp [h,startInput,laterInput,freshRaw,WholeClick.Example.raw]
  · funext i
    by_cases h : i = "a"
    · subst i; exact empty
    · simp [h,startInput,freshRaw,WholeClick.Example.raw]
      apply Subtype.ext
      rfl

def more (k : ℕ) := {endedSave with trail := endedSave.trail ++ List.replicate k duplicateFit}

theorem nextPlan (k : ℕ) (ps : Supply Bool) (has : ∃ rest, ps = narrowPattern :: rest) :
    plan (more k) view ps = .act (.fitRow "initial") [some (.fitRow "initial"),some ask] [] := by
  have t : more k = {onList with trail := onList.trail ++
      (List.replicate 3 duplicateFit ++ [firstLength] ++ List.replicate k duplicateFit)} := by
    simp [more,endedSave,appendPassive,repeated,List.append_assoc]
  rw [t]
  refine (reasonedTail _ _ has ?_).1
  intro e h
  simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at h
  rcases h with (⟨_,x⟩|x)|⟨_,x⟩
  · exact .inl x
  · exact .inr x
  · exact .inl x

theorem nextQuestion : WholeClick.plan endedSave view [narrowPattern,narrowPattern,narrowPattern] =
    .act (.fitRow "initial") [some (.fitRow "initial"),some ask] [] :=
  nextPlan 0 _ ⟨_,rfl⟩

theorem again (k : ℕ) : apply view (more k) (.fitRow "initial") fit = more (k+1) := by
  have old : narrowPattern.patternHash ∈ answered "initial" view.textHash (more k) := by
    have first : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits] := by
      simp [onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
        answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples]
    rw [answered,List.mem_append]
    right
    apply List.mem_filterMap.mpr
    refine ⟨.fitted (note narrowPattern "One fact") .fits,by simp [more,endedSave,appendPassive,repeated,first],?_⟩
    rfl
  simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [refusedFitAgain _ _ _ _ old]
  simp [more,List.replicate_succ',duplicateFit]

def follow := drive reply 4 endedSave view [narrowPattern,narrowPattern,narrowPattern,narrowPattern]
def secondSave := appendPassive (more 4) (.lengthReached 4 false false [] true)

theorem repeats (k n : ℕ) (ps : Supply Bool) (has : ∃ rest, ps = narrowPattern :: rest) :
    let t := drive reply n (more k) view ps
    t.moves.map MoveOn.action = List.replicate n (.fitRow "initial") ∧
    t.last = more (k+n) ∧ t.ending = .lengthReached n ∧
    t.moves.any MoveOn.typed = false ∧ t.moves.any MoveOn.heldResult = false ∧
    t.moves.flatMap MoveOn.created = List.replicate n duplicateFit := by
  have openRow (j : ℕ) : delivered (more j) = false := by
    change delivered onList = false
    have h := (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
    unfold delivered settled at h ⊢
    rw [refusalOnList.2.1] at h
    exact h
  induction n generalizing k ps with
  | zero =>
    simp only [drive,openRow,Bool.false_eq_true,if_false]
    repeat' constructor
  | succ n ih =>
    have made (p : List (Option Action)) (b : List Action) :
        (step (more k) view (.fitRow "initial") fit p b).created = [duplicateFit] := by
      change (apply view (more k) (.fitRow "initial") fit).trail.drop (more k).trail.length = _
      rw [again,more,more,List.replicate_succ',← List.append_assoc,List.drop_left]
    have nxt : ∃ rest, ps ++ [narrowPattern] = narrowPattern :: rest := by
      obtain ⟨_,rfl⟩ := has
      exact ⟨_,rfl⟩
    have go : (SituatedMove.step view (more k) (.fitRow "initial") fit).1 = more (k+1) := again k
    obtain ⟨m,s,e,a,b,c⟩ := ih (k+1) (ps ++ [narrowPattern]) nxt
    simp only [drive,nextPlan k ps has,show reply (more k) view (.fitRow "initial") = fit from rfl,
      show (SituatedMove.step view (more k) (.fitRow "initial") fit).2 = view from rfl,
      show extend ps (more k) view (.fitRow "initial") fit = ps ++ [narrowPattern] from rfl,
      show ∀ p b, (step (more k) view (.fitRow "initial") fit p b).after =
        (SituatedMove.step view (more k) (.fitRow "initial") fit).1 from fun _ _ => rfl,
      go,List.map_cons,m,s,e,List.any_cons,a,b,List.flatMap_cons,made,c,Ending.advance,
      show k+1+n = k+(n+1) by omega,List.replicate_succ]
    repeat' constructor

theorem nextDecision : WholeClick.decide laterInput =
    .work (run freshRaw) 1 mission input endedSave view
      (.act (.fitRow "initial") [some (.fitRow "initial"),some ask] [])
      [narrowPattern,narrowPattern,narrowPattern,narrowPattern] := by
  have lookup : WholeClick.lookup laterInput 1 = some mission := by
    simp [WholeClick.lookup,continues,disposed]
    rfl
  have resume : resumeOn input true (laterInput.saved "a") (some conditions) = endedSave := by
    rw [show laterInput.saved "a" = some endedSave by simp [laterInput,savedFirst]]
    change refresh input endedSave = endedSave
    have rows : endedSave.mission.rows = [parent] := rowList.1 ▸ rowList.2.1
    exact refreshSame _ _ (by rw [rows]; simp [parent,LifecycleStart.row])
  unfold WholeClick.decide
  dsimp only
  simp only [continues,pickedFirst,lookup]
  rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
  rw [if_neg (show ¬ ((laterInput.text mission.id).source ≠ input.text.source ∨
    (laterInput.text mission.id).contentHash ≠ input.text.source.sha256) by
      simp [laterInput,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
  change (if (resumeOn input true (laterInput.saved "a") (some conditions)).mission.entry.id ≠ "a" then _
    else DecisionOn.work (run freshRaw) 1 mission input (resumeOn input true (laterInput.saved "a") (some conditions))
      view (plan (resumeOn input true (laterInput.saved "a") (some conditions)) view
        [narrowPattern,narrowPattern,narrowPattern,narrowPattern]) _) = _
  rw [resume,if_neg (not_not.mpr (show endedSave.mission.entry.id = "a" from rfl)),
    show plan endedSave view [narrowPattern,narrowPattern,narrowPattern,narrowPattern] = _ from nextPlan 0 _ ⟨_,rfl⟩]
  rfl

theorem nextClick : WholeClick.click laterInput reply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [some (.fitRow "initial"),some ask] [])
      {follow with listIssue := some .alreadySaved} := by
  have issue : startIssue laterInput "a" = some .alreadySaved := by
    rw [startIssue,show laterInput.conditions "a" = some conditions from rfl,
      show laterInput.saved "a" = some endedSave by simp [laterInput,savedFirst]]
    rfl
  rw [WholeClick.click,nextDecision,WholeClick.complete,show mission.id = "a" from rfl,issue]
  rfl

theorem secondFour : follow.moves.map MoveOn.action = List.replicate 4 (.fitRow "initial") ∧
    follow.ending = .lengthReached 4 ∧ follow.saved = secondSave ∧
    SelectionFeasibility.chance (SelectionFeasibility.read follow.saved) = 2/11 := by
  have h := repeats 0 4 [narrowPattern,narrowPattern,narrowPattern,narrowPattern] ⟨_,rfl⟩
  change follow.moves.map MoveOn.action = _ ∧ follow.last = _ ∧ follow.ending = _ ∧
    follow.moves.any MoveOn.typed = _ ∧ follow.moves.any MoveOn.heldResult = _ ∧
    follow.moves.flatMap MoveOn.created = _ at h
  have done : follow.saved = secondSave := by
    simp only [TraceOn.saved,h.2.2.1,TraceOn.lengthEntry,h.2.1,h.2.2.2.1,h.2.2.2.2.1,TraceOn.left,h.2.2.2.2.2]
    rfl
  refine ⟨h.1,h.2.2.1,done,?_⟩
  have trail : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits] := by
    simp [onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
      answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples]
  have silent := SelectionFeasibility.empty (more 4) (by
    simp [more,endedSave,appendPassive,repeated,trail,duplicateFit,firstLength,SelectionFeasibility.observation,oneLengthGrace])
  rw [done,SelectionFeasibility.read,secondSave,SelectionFeasibility.lengthReading _ _ _ _ _ _,silent.1]
  exact SelectionFeasibility.mismatch

def thirdInput : ClickInputOn Bool := {laterInput with saved := store' laterInput reply}

theorem savedSecond : thirdInput.saved = Function.update startInput.saved "a" (some secondSave) := by
  have count : follow.moves.length = 4 := by simpa using congrArg List.length secondFour.1
  have e : ({follow with listIssue := some .alreadySaved} : TraceOn Bool).saved = secondSave := by
    rw [← secondFour.2.2.1,TraceOn.saved,TraceOn.saved]
    dsimp only
    rw [secondFour.2.1]
    rfl
  rw [thirdInput,store',nextClick]
  simp only [storeAt,closeStore,plannedLength,count,le_refl,if_true,List.take_of_length_le count.le,
    secondFour.2.1]
  dsimp only at e
  rw [secondFour.2.1] at e
  rw [e]
  have off : ∀ i, i ≠ "a" → saveMoves laterInput.saved "a" follow.moves i = startInput.saved i := by
    intro i ne
    have proof := savedLast reply 4 endedSave view laterInput.saved "a" [narrowPattern,narrowPattern,narrowPattern,narrowPattern]
    change saveMoves laterInput.saved "a" follow.moves = _ at proof
    rw [proof,show laterInput.saved = _ from savedFirst]
    split <;> simp [ne]
  funext id
  by_cases same : id = "a"
  · subst id; simp
  · rw [Function.update_of_ne same,Function.update_of_ne same]
    exact off id same

theorem third : WholeClick.click thirdInput reply = .noMission (run thirdInput.fed) ∧
    store' thirdInput reply = thirdInput.saved := by
  apply WholeClick.noMission
  have st := savedSecond
  have empty : SelectionFeasibility.fromSave (some secondSave) = WholeClick.Example.Changed.failedChance "a" := by
    apply Subtype.ext
    change SelectionFeasibility.chance (SelectionFeasibility.read secondSave) = 2/11
    rw [← secondFour.2.2.1]
    exact secondFour.2.2.2
  have trail : onList.trail = [.conditions conditions,.fitted (note narrowPattern "One fact") .fits] := by
    simp [onList,listedStart,resumeOn,conditions,JudgedList.issue,JudgedList.goals,apply,recordFit,
      answered,refused,listedPattern,narrowPattern,patternOn,view,oneView,keys,note,samples]
  have fed : thirdInput.fed = {freshRaw with feasible := WholeClick.Example.Changed.failedChance} := by
    have openRow : delivered (more 4) = false := by
      change delivered onList = false
      have h := (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
      unfold delivered settled at h ⊢
      rw [refusalOnList.2.1] at h
      exact h
    have no : WholeClickDelivered.pending secondSave = false := by
      simp [WholeClickDelivered.pending,secondSave,appendPassive,more,endedSave,repeated,trail,duplicateFit,judgments,firstLength]
    unfold ClickInputOn.fed WholeClickDelivered.feedOn
    rw [st]
    congr 1
    · simp [thirdInput,laterInput,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
        SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
        SelectionMissionField.Example.row,SelectionMissionField.Row.id,show delivered secondSave = false from openRow]
    · funext i
      by_cases h : i = "a"
      · subst i; simp [no,thirdInput,laterInput,startInput,freshRaw,WholeClick.Example.raw]
      · simp [h,startInput,thirdInput,laterInput,freshRaw,WholeClick.Example.raw]
    · funext i
      by_cases h : i = "a"
      · subst i; exact empty
      · simp [h,startInput,freshRaw,WholeClick.Example.raw,WholeClick.Example.Changed.failedChance]
        apply Subtype.ext
        rfl
  rw [fed]
  exact pickedAfterFailure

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
        simp [askReply,draftBatch,draftIds,ds,offeredDraft,a,b,reject,ask]
      change apply sent.2 (again n) (.askSplit "initial") (.proposals ds) = _
      rw [apply,h]
      simp [again,List.replicate_succ']
    rw [drive,asksAgain]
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
  simp only [report,drive,asks,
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
  have none : narrow (⟨view.text,z.text.contentHash,view.entries⟩ : ViewOn Bool)
      (resumeOn z true (some recorded)) (LifecycleStart.row z) = [] := by
    simp [narrow,resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,narrowPattern,
      LifecycleStart.row,patternOn,show input.text.contentHash ≠ z.text.contentHash from Ne.symm h]
  have noPart : inHandParts (⟨view.text,z.text.contentHash,view.entries⟩ : ViewOn Bool)
      (resumeOn z true (some recorded)) (LifecycleStart.row z) = [] := by
    simp [inHandParts,resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
      note,citation,narrowPattern,patternOn,Ne.symm h]
  refine ⟨?_,fun a => (a.1.resolve_right (by simp [workerReady,canFill,LifecycleStart.row])).1.2.2.2.2.elim
    (fun p => p none) (fun p => p noPart),?_⟩
  · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
    exact h
  · apply newText
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
      intro i f t _ e; exact (h e).elim
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
        note,citation,narrowPattern,patternOn,Ne.symm h]
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]

theorem changedClick (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ input.text.contentHash) :
    let t := resumeOn z true (some recorded)
    let v : ViewOn Bool := ⟨view.text,z.text.contentHash,view.entries⟩
    ¬ LifecycleClick.closed t "initial" v.textHash .split ∧ offer v t (LifecycleStart.row z) = [.fitRow "initial"] :=
  ⟨(onChanged z h).1,(onChanged z h).2.2⟩

end NoDivision

/-- The first narrow fit remains available. The listed-order tie selects
the request each time. This reply resubmits the same fit, so the second
ending counts. The separate nextFour starts after a write. -/
theorem twoClicks :
    firstTrace.moves.map MoveOn.action = List.replicate 4 (.fitRow "initial") ∧
    firstTrace.ending = .lengthReached 4 ∧ laterInput.saved "a" = some endedSave ∧
    WholeClick.click laterInput reply =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [some (.fitRow "initial"),some ask] [])
        {follow with listIssue := some .alreadySaved} ∧
    typingBelief endedSave "initial" = 1/2 ∧ follow.ending = .lengthReached 4 ∧
    SelectionFeasibility.chance (SelectionFeasibility.read follow.saved) = 2/11 ∧
    nextTrace.ending = .delivered ∧ finish nextTrace.last = Finset.univ ∧
    nextTrace.last.mission.rows.map (·.hole.id) = ["initial","A","B"] := by
  refine ⟨firstFour.1,firstFour.2.2.2.2.1,?_,nextClick,?_,secondFour.2.1,secondFour.2.2.2,nextFour.2.2,?_,?_⟩
  · simp [laterInput,savedFirst]
  · simp [endedSave,appendPassive,repeated,onList,apply,recordFit,listedStart,resumeOn,conditions,JudgedList.issue,
      JudgedList.goals,typingBelief,duplicateFit,narrowPattern,patternOn,answered,refused,listedPattern,view,oneView,
      keys,note,provisional,samples,firstLength]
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
  simp only [trace,TraceOn.saved,drive,firstChoice,show workerReply listedStart catalog (.fitRow "initial") = fitBoth from rfl,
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
      [.fitted (note both "Both facts") .fits] := by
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
  have gone : remaining asked catalog (.fitted (note both "Both facts") .fits) = [] := by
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

theorem firstClickWork : WholeClick.click startCase workerReply =
    .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {trace with listIssue := none} := by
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
    rw [if_neg (show ¬ (resumeOn (LifecycleStart.fromRow mission (startCase.text mission.id) _)
      (startCase.fact mission.id) (startCase.saved mission.id) (startCase.conditions mission.id)).mission.entry.id ≠
      mission.id from not_not.mpr rfl)]

    change DecisionOn.work (run freshRaw) 1 mission input listedStart catalog (WholeClick.plan listedStart catalog []) [] = _
    rw [firstChoice]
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
      if trace.moves.isEmpty then startCase.saved else Function.update startCase.saved "a" (some trace.last) :=
    savedLast workerReply 4 listedStart catalog startCase.saved "a" []
  rw [w]
  split <;> simp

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
    congr 1
    · simp [laterCase,startCase,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
        SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
        SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
    · funext i
      by_cases h : i = "a"
      · subst i; simp [no,laterCase,startCase,startInput,freshRaw,WholeClick.Example.raw]
      · simp [h,startCase,startInput,laterCase,freshRaw,WholeClick.Example.raw,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    · funext i
      by_cases h : i = "a"
      · subst i; exact empty
      · simp [h,startCase,startInput,freshRaw,WholeClick.Example.raw,WholeClick.Example.Changed.failedChance]
        apply Subtype.ext
        rfl
  apply WholeClick.noMission
  rw [fed,pickedAfterReport]

theorem resumeChoice : WholeClick.plan savedCase catalog [both] =
    .act (.splitBy "initial" "divide") [] [] :=
  (lengthPlan _ _ _ _ _ _ _ _).trans afterChoice.2
end Worker

end
end DarkTower.WarMachine.WholeClick.SplitExample
