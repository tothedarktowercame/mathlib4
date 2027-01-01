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
  offeredDraft writtenView q splitDraft proposal refusalOnList askOnList draftFits answer denied sent drafted accepted noFit wrote requestAgain batch pendingDraft ready validAnswer installed)
open SelectionRunRecord (run selected dispose)
noncomputable section



def startInput : ClickInputOn Bool :=
  ⟨freshRaw,fun _ => input.text,fun _ => none,fun _ => view,fun _ => true,fun _ => some conditions,fun _ => []⟩
def laterInput : ClickInputOn Bool :=
  {startInput with saved := store' startInput reply, view := fun _ => sent.2, patterns := fun _ => [narrowPattern,q]}

def firstTrace := drive reply 4 listedStart view []
def nextTrace := drive reply 4 sent.1 sent.2 [narrowPattern,q]

theorem firstFour : firstTrace.moves.map MoveOn.action = [.fitRow "initial",typeIn,ask,.writePattern "initial"] ∧
    firstTrace.last = sent.1 ∧ firstTrace.view = sent.2 ∧ firstTrace.patterns = [narrowPattern,q] ∧
    firstTrace.ending = .lengthReached 4 := by
  have no : delivered sent.1 = false := by
    obtain ⟨x,y,_⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
    exact (noOffer _ _ hasWritten.1 x y (by simp [wrote.2,noFit,refusalOnList.1])).2.1
  have v : reply refusedOnList view ask = findNone := by simp [reply,ask,refusalOnList.1,findNone]
  have supply : extend [narrowPattern] denied view (.writePattern "initial") writeOne = [narrowPattern,q] := by
    have ok : usable view denied "initial" splitDraft := by
      simp [LifecycleSplit.Example.Refusal.noFit,usable,copied,splitDraft,samples,sampleParts,keys,q,LifecycleSplit.Example.pattern,parent,LifecycleStart.row,refusalOnList.1,
        refusalOnList.2.1,LifecycleStart.start,answered,refused,narrowPattern,patternOn,note,citation,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,oneView]
    simp [extend,writeOne,proposed,drafts,additions,ok]
    rfl
  simp only [firstTrace,drive,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,reasoned,
    show reply onList view typeIn = decline from rfl,show (step onList view typeIn decline).after = refusedOnList from rfl,
    show (SituatedMove.step view onList typeIn decline).2 = view from rfl,
    show extend [narrowPattern] onList view typeIn decline = [narrowPattern] from rfl,asks,v,
    show (step refusedOnList view ask findNone).after = denied from rfl,
    show (SituatedMove.step view refusedOnList ask findNone).2 = view from rfl,
    show extend [narrowPattern] refusedOnList view ask findNone = [narrowPattern] from rfl,writePlan,
    show reply denied view (.writePattern "initial") = writeOne from rfl,
    show (step denied view (.writePattern "initial") writeOne).after = sent.1 from rfl,
    show (SituatedMove.step view denied (.writePattern "initial") writeOne).2 = sent.2 from rfl,
    supply,no,Bool.false_eq_true,if_false,Ending.advance]
  exact ⟨rfl,trivial,trivial,trivial,trivial⟩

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

theorem nextFour : nextTrace.moves.map MoveOn.action = [ask,review,tryA,tryB] ∧ nextTrace.last = filledB ∧
    nextTrace.ending = .delivered := by
  have v : reply sent.1 sent.2 ask = .proposals [offeredDraft] := by
    simp [reply,ask,hasWritten.2,refusalOnList.1]
  simp only [nextTrace,drive,questionAgain,v,show (step sent.1 sent.2 ask (.proposals [offeredDraft])).after = drafted from rfl,
    show (SituatedMove.step sent.2 sent.1 ask (.proposals [offeredDraft])).2 = sent.2 from rfl,
    show extend [narrowPattern,q] sent.1 sent.2 ask (.proposals [offeredDraft]) = [narrowPattern,q] from rfl,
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

def endedSave := appendPassive sent.1 (.lengthReached 4 false false)

theorem savedFirst : store' startInput reply = Function.update startInput.saved "a" (some endedSave) := by
  rw [store',firstClick]
  have four : firstTrace.moves.length = 4 := by simpa using congrArg List.length firstFour.1
  have ending : firstTrace.saved = endedSave := by
    rw [TraceOn.saved,firstFour.2.2.2.2,firstFour.2.1]
    have h : (step onList view typeIn decline).typed = false := by
      unfold MoveOn.typed
      rw [show (step onList view typeIn decline).after = refusedOnList from rfl,refusalOnList.1]
      rfl
    simp only [firstTrace,drive,initialMove,show reply listedStart view (.fitRow "initial") = fit from rfl,
      show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
      show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
      show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,reasoned,
      show reply onList view typeIn = decline from rfl,show (step onList view typeIn decline).after = refusedOnList from rfl,
      show (SituatedMove.step view onList typeIn decline).2 = view from rfl,
      show extend [narrowPattern] onList view typeIn decline = [narrowPattern] from rfl,asks,
      show reply refusedOnList view ask = findNone by simp [reply,ask,refusalOnList.1,findNone],
      show (step refusedOnList view ask findNone).after = denied from rfl,
      show (SituatedMove.step view refusedOnList ask findNone).2 = view from rfl,
      show extend [narrowPattern] refusedOnList view ask findNone = [narrowPattern] from rfl,writePlan,
      show reply denied view (.writePattern "initial") = writeOne from rfl]
    simp only [List.any_cons,h]
    rfl
  simp only [storeAt,closeStore,plannedLength,four,le_refl,if_true,List.take_of_length_le four.le]
  have e : ({firstTrace with listIssue := none} : TraceOn Bool).saved = endedSave := by
    rw [← ending,TraceOn.saved,TraceOn.saved]
  dsimp only at e
  rw [firstFour.2.2.2.2] at e ⊢
  dsimp only
  rw [e]
  have w : saveMoves startInput.saved "a" firstTrace.moves =
      if firstTrace.moves.isEmpty then startInput.saved else Function.update startInput.saved "a" (some firstTrace.last) :=
    savedLast reply 4 listedStart view startInput.saved "a" []
  rw [w]
  split <;> simp

theorem continues : laterInput.fed = {freshRaw with feasible := WholeClick.Example.Changed.failedChance} := by
  have st : laterInput.saved = Function.update startInput.saved "a" (some endedSave) := savedFirst
  have empty : SelectionFeasibility.fromSave (some endedSave) = WholeClick.Example.Changed.failedChance "a" := by
    apply Subtype.ext
    have h := SelectionFeasibility.empty sent.1 (by
      simp [hasWritten.2,refusalOnList.1,SelectionFeasibility.observation])
    change SelectionFeasibility.chance (SelectionFeasibility.read endedSave) = 2/11
    rw [SelectionFeasibility.read,endedSave,SelectionFeasibility.lengthReading,h.1]
    exact SelectionFeasibility.mismatch
  have openRow : delivered sent.1 = false := by
    obtain ⟨x,y,_⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
    exact (noOffer _ _ hasWritten.1 x y (by simp [wrote.2,noFit,refusalOnList.1])).2.1
  have no : WholeClickDelivered.pending endedSave = false := by
    simp [WholeClickDelivered.pending,endedSave,appendPassive,hasWritten.2,refusalOnList.1,judgments,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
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
    · simp [h,startInput,freshRaw,WholeClick.Example.raw,WholeClick.Example.Changed.failedChance]
      apply Subtype.ext
      rfl

/-- The refusal leaves the row open. The new length reading affects selection
before the split question can be asked again. -/
theorem nextClick : WholeClick.click laterInput reply = .noMission (run laterInput.fed) ∧
    store' laterInput reply = laterInput.saved := by
  apply WholeClick.noMission
  rw [continues,pickedAfterFailure]

theorem nextQuestion : WholeClick.plan endedSave sent.2 [narrowPattern,q] = .act ask [] [] :=
  (lengthPlan _ _ _ _ _ _).trans questionAgain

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
def report := drive seek plannedLength listedStart view []
def recorded := appendPassive askedAgain (.lengthReached 4 false false)
def next := {startInput with saved := store' startInput seek}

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
    report.moves.map MoveOn.action = [.fitRow "initial",typeIn,ask,.fitRow "initial"] ∧
    report.ending = .lengthReached 4 ∧ report.last = askedAgain ∧ report.saved = recorded := by
  have h : (step onList view typeIn decline).typed = false := by
    unfold MoveOn.typed
    rw [show (step onList view typeIn decline).after = refusedOnList from rfl,refusalOnList.1]
    rfl
  have openEnd : delivered askedAgain = false := by
    change delivered refusedOnList = false
    exact (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
  simp only [report,plannedLength,drive,initialMove,show seek listedStart view (.fitRow "initial") = fit from rfl,
    show (step listedStart view (.fitRow "initial") fit).after = onList from rfl,
    show (SituatedMove.step view listedStart (.fitRow "initial") fit).2 = view from rfl,
    show extend [] listedStart view (.fitRow "initial") fit = [narrowPattern] from rfl,reasoned,
    show seek onList view typeIn = decline from rfl,show (step onList view typeIn decline).after = refusedOnList from rfl,
    show (SituatedMove.step view onList typeIn decline).2 = view from rfl,
    show extend [narrowPattern] onList view typeIn decline = [narrowPattern] from rfl,asks,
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
    openEnd,Bool.false_eq_true,if_false,Ending.advance,TraceOn.saved,List.any_cons,h]
  repeat' constructor

theorem onClick :
    WholeClick.click startInput seek =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {report with listIssue := none} ∧
    next.saved "a" = some recorded ∧
    WholeClick.click next seek = .noMission (run next.fed) ∧ store' next seek = next.saved ∧
    ¬ askNow view recorded parent ∧ selected (run next.fed) = none := by
  have first : WholeClick.click startInput seek =
      .work (run freshRaw) "a" (.act (.fitRow "initial") [] []) {report with listIssue := none} := by
    rw [WholeClick.click,starts]
    rfl
  have st : next.saved = Function.update startInput.saved "a" (some recorded) := by
    change store' startInput seek = _
    rw [store',first]
    have n : report.moves.length = 4 := by simpa using congrArg List.length four.1
    simp only [storeAt,closeStore,plannedLength,n,le_refl,if_true,List.take_of_length_le n.le]
    have h : ({report with listIssue := none} : TraceOn Bool).saved = recorded := four.2.2.2
    rw [h,show ({report with listIssue := none} : TraceOn Bool).ending = .lengthReached 4 from four.2.1]
    dsimp only
    rw [show saveMoves startInput.saved "a" report.moves =
      if report.moves.isEmpty then startInput.saved else Function.update startInput.saved "a" (some report.last)
        from savedLast seek 4 listedStart view startInput.saved "a" []]
    split <;> simp
  have no : delivered recorded = false := by
    change delivered refusedOnList = false
    exact (noOffer refusedOnList view rfl clearFit (by simp [needsWrite,refusalOnList.1]) (by simp [refusalOnList.1])).2.1
  have quiet : WholeClickDelivered.pending recorded = false := by
    simp [WholeClickDelivered.pending,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
      judgments,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have fed : next.fed = {freshRaw with feasible := WholeClick.Example.Changed.failedChance} := by
    have low : SelectionFeasibility.fromSave (some recorded) = WholeClick.Example.Changed.failedChance "a" := by
      apply Subtype.ext
      have h := SelectionFeasibility.empty askedAgain (by
        simp [askedAgain,done,whyNot,ask,apply,refusalOnList.1,SelectionFeasibility.observation])
      change SelectionFeasibility.chance (SelectionFeasibility.read recorded) = 2/11
      rw [SelectionFeasibility.read,recorded,SelectionFeasibility.lengthReading,h.1]
      exact SelectionFeasibility.mismatch
    unfold ClickInputOn.fed WholeClickDelivered.feedOn
    rw [st]
    congr 1
    · simp [next,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
        SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
        SelectionMissionField.Example.row,SelectionMissionField.Row.id,no]
    · funext i
      by_cases h : i = "a"
      · subst i; simp [quiet,next,startInput,freshRaw,WholeClick.Example.raw]
      · simp [h,startInput,next,freshRaw,WholeClick.Example.raw]
    · funext i
      by_cases h : i = "a"
      · subst i; exact low
      · simp [h,startInput,freshRaw,WholeClick.Example.raw,WholeClick.Example.Changed.failedChance]
        apply Subtype.ext
        rfl
  have skip := WholeClick.noMission next seek (by rw [fed,pickedAfterFailure])
  refine ⟨first,by rw [st,Function.update_self],skip.1,skip.2,?_,by rw [fed,pickedAfterFailure]⟩
  intro h
  exact h.2.2.2 ⟨"drafter","no division follows",by simp [recorded,appendPassive,askedAgain,done,ask,whyNot,apply,parent,LifecycleStart.row]⟩

theorem onChanged (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ input.text.contentHash) :
    let t := resumeOn z true (some recorded)
    let v : ViewOn Bool := ⟨view.text,z.text.contentHash,view.entries⟩
    ¬ closed t "initial" v.textHash .split ∧
    ¬ askNow v t (LifecycleStart.row z) ∧ offer v t (LifecycleStart.row z) = [.fitRow "initial"] := by
  dsimp only
  have none : narrow (⟨view.text,z.text.contentHash,view.entries⟩ : ViewOn Bool)
      (resumeOn z true (some recorded)) (LifecycleStart.row z) = [] := by
    simp [narrow,resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,narrowPattern,
      LifecycleStart.row,patternOn,show input.text.contentHash ≠ z.text.contentHash from Ne.symm h]
  refine ⟨?_,fun a => (a.1.resolve_right (by simp [workerReady,canFill,LifecycleStart.row])).1.2.2.2.2 none,?_⟩
  · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
    exact h
  · apply newText
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]
      intro i f t _ e; exact (h e).elim
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1,
        note,citation,narrowPattern,patternOn,Ne.symm h]
    · simp [resumeOn,refresh,recorded,appendPassive,askedAgain,done,ask,whyNot,apply,refusalOnList.1]

theorem changedClick (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ input.text.contentHash) :
    let k := {next with text := fun _ => z.text, view := fun _ => ⟨view.text,z.text.contentHash,view.entries⟩}
    WholeClick.click k seek = .noMission (run k.fed) ∧ store' k seek = k.saved ∧
    ¬ closed (resumeOn z true (k.saved "a")) "initial" (k.view "a").textHash .split ∧
    offer (k.view "a") (resumeOn z true (k.saved "a")) (LifecycleStart.row z) = [.fitRow "initial"] := by
  dsimp only
  let k := {next with text := fun _ => z.text, view := fun _ => ⟨view.text,z.text.contentHash,view.entries⟩}
  have skip := WholeClick.noMission k seek onClick.2.2.2.2.2
  refine ⟨skip.1,skip.2,?_⟩
  rw [onClick.2.1]
  exact ⟨(onChanged z h).1,(onChanged z h).2.2⟩

end NoDivision

theorem twoClicks :
    (firstTrace.moves ++ nextTrace.moves).map MoveOn.action =
      [.fitRow "initial",typeIn,ask,.writePattern "initial",ask,review,tryA,tryB] ∧
    firstTrace.ending = .lengthReached 4 ∧ nextTrace.ending = .delivered ∧
    laterInput.saved "a" = some endedSave ∧ WholeClick.click laterInput reply = .noMission (run laterInput.fed) ∧
    finish nextTrace.last = Finset.univ ∧
    nextTrace.last.mission.rows.map (·.hole.id) = ["initial","A","B"] := by
  refine ⟨by rw [List.map_append,firstFour.1,nextFour.1]; rfl,firstFour.2.2.2.2,nextFour.2.2,?_,nextClick.1,?_,?_⟩
  · simp [laterInput,savedFirst]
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
def savedCase := appendPassive asked (.lengthReached 4 true true)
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
    openRow,Bool.false_eq_true,if_false,Ending.advance,List.any_cons,typedOK,reportOK]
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
    rw [SelectionFeasibility.read,savedCase,SelectionFeasibility.lengthReading,draftSaved]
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
  (lengthPlan _ _ _ _ _ _).trans afterChoice.2
end Worker

end
end DarkTower.WarMachine.WholeClick.SplitExample
