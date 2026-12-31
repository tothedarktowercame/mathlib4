import DarkTower.WarMachine.WholeClickSplitMoves
import DarkTower.WarMachine.WholeClickSplitLayer
namespace DarkTower.WarMachine.WholeClick.SplitExample
open scoped Classical
open DarkTower.AIF.CascadeBuild (factWeight factBase)
open LifecycleClick LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults
open LifecycleSplit
open LifecycleSplit.Example (a b pattern reading)
open LifecycleSplit.Example.Refusal (input view parent conditions listedStart narrowPattern words onList refusedOnList
  offeredDraft writtenView q proposal refusalOnList askOnList draftFits answer denied sent drafted accepted noFit wrote requestAgain batch pendingDraft ready validAnswer installed)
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
    exact (noOffer _ _ hasWritten.1 x y).2.1
  have v : reply refusedOnList view ask = findNone := by simp [reply,ask,refusalOnList.1,findNone]
  have supply : extend [narrowPattern] denied view (.writePattern "initial") writeOne = [narrowPattern,q] := by
    have ok : usable view denied "initial" q := by
      simp [LifecycleSplit.Example.Refusal.noFit,usable,q,LifecycleSplit.Example.pattern,parent,LifecycleStart.row,refusalOnList.1,
        refusalOnList.2.1,LifecycleStart.start,answered,refused,narrowPattern,patternOn,note,citation,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,oneView]
    simp [extend,writeOne,proposed,additions,ok]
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

theorem savedFirst : store' startInput reply = Function.update startInput.saved "a" (some sent.1) := by
  rw [store',firstClick]
  have four : firstTrace.moves.length = 4 := by simpa using congrArg List.length firstFour.1
  have save : saveMoves startInput.saved "a" firstTrace.moves =
      Function.update startInput.saved "a" (some sent.1) := by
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
      show reply denied view (.writePattern "initial") = writeOne from rfl,saveMoves,List.foldl_cons,
      List.foldl_nil,Function.update_idem]
    rfl
  simp [storeAt,closeStore,plannedLength,four,firstFour.2.2.2.2]
  rw [List.take_of_length_le four.le,save]

theorem continues : laterInput.fed = freshRaw := by
  have st : laterInput.saved = Function.update startInput.saved "a" (some sent.1) := savedFirst
  have empty : SelectionFeasibility.fromSave (some sent.1) = SelectionFeasibility.fromSave (V := Unit) none := by
    apply Subtype.ext
    have h := SelectionFeasibility.empty sent.1 (by
      simp [hasWritten.2,refusalOnList.1,SelectionFeasibility.observation])
    exact h.2.trans SelectionFeasibility.noSave.symm
  have openRow : delivered sent.1 = false := by
    obtain ⟨x,y,_⟩ := continued sent.1 sent.2 hasWritten.1 (by rw [wrote.1]; rfl) (.inl hasWritten.2)
    exact (noOffer _ _ hasWritten.1 x y).2.1
  have no : WholeClickDelivered.pending sent.1 = false := by
    simp [WholeClickDelivered.pending,hasWritten.2,refusalOnList.1,judgments,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  unfold ClickInputOn.fed WholeClickDelivered.feedOn
  rw [st]
  congr 1
  · simp [laterInput,startInput,freshRaw,WholeClick.Example.raw,WholeClickDelivered.markOn,mission,
      SelectionMissionField.Example.a,SelectionMissionField.Example.b,SelectionMissionField.Example.e,
      SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
  · funext i
    by_cases h : i = "a"
    · subst i; simp [no,laterInput,startInput,freshRaw,WholeClick.Example.raw]
    · simp [h,startInput,laterInput,freshRaw,WholeClick.Example.raw]
  · funext i
    by_cases h : i = "a"
    · subst i; simp [empty,WholeClick.Example.raw]
    · simp [h,startInput,freshRaw,WholeClick.Example.raw]
      apply Subtype.ext
      rfl

theorem nextClick : WholeClick.click laterInput reply =
    .work (run freshRaw) "a" (.act ask [] []) {nextTrace with listIssue := some .alreadySaved} := by
  have lookup : WholeClick.lookup laterInput 1 = some mission := by
    simp [WholeClick.lookup,continues,disposed]
    rfl
  have same : laterInput.saved "a" = some sent.1 := by simp [laterInput,savedFirst]
  have resumed : resumeOn input true (laterInput.saved "a") (some conditions) = sent.1 := by
    rw [same]
    have pin : ∀ r ∈ sent.1.mission.rows, r.hole.place.reading.contentHash = input.text.contentHash ∧
        r.hole.place.reading.source.path = input.text.source.path := by
      rw [hasWritten.1,rowList.1,rowList.2.1]
      simp [parent,LifecycleStart.row]
    exact refreshSame _ _ pin
  have decision : WholeClick.decide laterInput =
      .work (run freshRaw) 1 mission input sent.1 sent.2 (.act ask [] []) [narrowPattern,q] := by
    unfold WholeClick.decide
    dsimp only
    simp only [continues,pickedFirst,lookup]
    have id : sent.1.mission.entry.id = "a" := by rw [hasWritten.1,rowList.1]; rfl
    rw [dif_neg (show SelectionMissionField.Example.a.kind ≠ .set [] by decide)]
    rw [if_neg (show ¬ ((laterInput.text mission.id).source ≠ input.text.source ∨
      (laterInput.text mission.id).contentHash ≠ input.text.source.sha256) by
        simp [laterInput,startInput,input,LifecycleStart.Example.single,LifecycleStart.Example.text])]
    change (if (resumeOn input true (laterInput.saved "a") (some conditions)).mission.entry.id ≠ "a" then
        DecisionOn.error (run freshRaw) (.wrongSavedId "a")
      else DecisionOn.work (run freshRaw) 1 mission input (resumeOn input true (laterInput.saved "a") (some conditions))
        sent.2 (WholeClick.plan (resumeOn input true (laterInput.saved "a") (some conditions)) sent.2 [narrowPattern,q])
        [narrowPattern,q]) = _
    rw [resumed,id,questionAgain]
    simp
  rw [WholeClick.click,decision]
  have issue : startIssue laterInput "a" = some .alreadySaved := by simp [startIssue,show laterInput.conditions "a" = some conditions from rfl,same]
  simp only [WholeClick.complete,show mission.id = "a" from rfl,issue]
  rfl

theorem twoClicks :
    (firstTrace.moves ++ nextTrace.moves).map MoveOn.action =
      [.fitRow "initial",typeIn,ask,.writePattern "initial",ask,review,tryA,tryB] ∧
    firstTrace.ending = .lengthReached 4 ∧ nextTrace.ending = .delivered ∧
    laterInput.saved "a" = some firstTrace.last ∧ finish nextTrace.last = Finset.univ ∧
    nextTrace.last.mission.rows.map (·.hole.id) = ["initial","A","B"] := by
  refine ⟨by rw [List.map_append,firstFour.1,nextFour.1]; rfl,firstFour.2.2.2.2,nextFour.2.2,?_,?_,?_⟩
  · simp [laterInput,savedFirst,firstFour.2.1]
  · rw [nextFour.2.1]; exact lastFill.2.2
  · rw [nextFour.2.1]; exact lastFill.2.1

end
end DarkTower.WarMachine.WholeClick.SplitExample
