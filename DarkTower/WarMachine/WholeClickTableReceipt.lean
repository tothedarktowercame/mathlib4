import DarkTower.WarMachine.WholeClickSplit
import DarkTower.WarMachine.WholeClickLearningProofs
import DarkTower.WarMachine.WholeClickLiveReadings

/-! A constructed request lesson produced by the click itself. -/
namespace DarkTower.WarMachine.WholeClickTables.ClickExample

open WholeClick
open WholeClick.SplitExample (startInput firstClick firstTrace initialMove firstNote fit rowList reply)
open LifecycleSplit.Example.Refusal (listedStart view onList conditions narrowPattern)
open LifecycleRequestTable (Outcome)
open scoped Classical
noncomputable section

private def opening : MoveOn Bool := step listedStart view (.fitRow "initial") fit

private theorem oldHead :
    (click startInput reply).moves.take 1 = [opening] := by
  rw [firstClick]
  change firstTrace.moves.take 1 = [opening]
  rw [firstTrace,driveStepDefault,initialMove]
  rfl

theorem learnedHead :
    (click startInput reply true).moves.take 1 = [opening] := by
  let old := (click startInput reply).moves
  have took : old.take 1 = [opening] := oldHead
  have positive : 1 ≤ beforeFirstLesson old := by
    cases e : old with
    | nil => simp [e] at took
    | cons h t =>
      simp only [beforeFirstLesson]
      split <;> omega
  have sameMoves := clickFirstLesson startInput reply rfl
  change (click startInput reply true).moves.take (beforeFirstLesson old) =
    old.take (beforeFirstLesson old) at sameMoves
  have first := congrArg (List.take 1) sameMoves
  simpa only [List.take_take,Nat.min_eq_left positive,took] using first

private theorem fitReceipt : requestReceipt opening = some ⟨("a",1),some .part⟩ := by
  have after : opening.after = onList := rfl
  have listed : listedStart.trail = [.conditions conditions] := by
    simp [listedStart,LifecycleClick.resumeOn,conditions,LifecycleClick.JudgedList.issue,
      LifecycleClick.JudgedList.goals]
  have before : opening.before.trail = [.conditions conditions] := listed
  have owns : opening.before.mission.entry.id = "a" := rfl
  have found : LifecycleRequestTable.reply opening.before opening.after opening.action = some .part := by
    rw [after,firstNote]
    have start : opening.before = listedStart := rfl
    rw [start]
    unfold LifecycleRequestTable.reply
    change LifecycleRequestTable.batch
      (([.conditions conditions,.fitted (LifecycleClick.note narrowPattern "One fact") .fits (some {false})] :
        List (LifecycleClick.EntryOn Bool)).drop listedStart.trail.length |>.map
        (LifecycleRequestTable.reading "initial" (listedStart.mission.wantOf "initial" \ LifecycleClick.finish listedStart))) = _
    have empty : LifecycleClick.finish listedStart = ∅ := by
      ext z
      simp [LifecycleClick.finish,LifecycleFirstFit.factsHeld,listedStart,LifecycleClick.resumeOn,
        conditions,LifecycleClick.JudgedList.issue,LifecycleClick.JudgedList.goals,
        LifecycleStart.start,LifecycleStart.row,LifecycleHoleContext.Filled]
    rw [rowList.2.2,empty,listed]
    change LifecycleRequestTable.batch
      [LifecycleRequestTable.reading "initial" ({true,false} \ ∅)
        (.fitted (LifecycleClick.note narrowPattern "One fact") .fits (some {false}))] = _
    decide +kernel
  have grew : opening.before.trail.length < opening.after.trail.length := by
    rw [before,after,firstNote]
    decide
  unfold requestReceipt
  change (if opening.before.trail.length < opening.after.trail.length then
    some (LifecycleRequestTable.fromMove (opening.before.mission.entry.id,opening.before.trail.length)
      opening.before opening.after opening.action) else none) = _
  rw [if_pos grew,LifecycleRequestTable.fromMove,owns,before,found]
  all_goals rfl

/-- The first real partial reply teaches the request table, and neither
the start counts nor the reviewer table moves at that checkpoint. -/
theorem firstPartial :
    let tables := liveTablesAt startInput (click startInput reply true) 1 true
    tables.requests = LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2
      initial.requests ⟨("a",1),some .part⟩ ∧
    tables.starts = initial.starts ∧ tables.trust = initial.trust := by
  simp only [liveTablesAt,if_true,learnedHead,replayLive,List.filterMap_cons,List.filterMap_nil,
    fitReceipt,LifecycleRequestChoice.carry,List.foldl_cons,List.foldl_nil]
  exact ⟨rfl,rfl,rfl⟩

theorem learnedCover :
    let tables := liveTablesAt startInput (click startInput reply true) 1 true
    LifecycleRequestChoice.law tables.requests.counts .full = 10/11 := by
  dsimp only
  rw [firstPartial.1]
  have unused : ("a",1) ∉ LifecycleRequestChoice.initial.seen := by
    simp [LifecycleRequestChoice.initial]
  change LifecycleRequestChoice.law
    (LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2
      LifecycleRequestChoice.initial ⟨("a",1),some .part⟩).counts .full = _
  rw [LifecycleRequestChoice.update]
  dsimp only
  rw [if_neg unused]
  change LifecycleRequestChoice.law
    (LifecycleRequestChoice.add LifecycleRequestTable.settings.2.2
      LifecycleRequestChoice.startCounts .part) .full = _
  have total : LifecycleRequestChoice.total LifecycleRequestChoice.startCounts = 10 := by
    rw [LifecycleRequestChoice.total,LifecycleRequestTable.sumThree]
    norm_num [LifecycleRequestChoice.startCounts,LifecycleRequestTable.settings]; decide +kernel
  unfold LifecycleRequestChoice.law
  rw [LifecycleRequestChoice.totalAfter,total]
  norm_num [LifecycleRequestChoice.add,LifecycleRequestChoice.startCounts,
    LifecycleRequestTable.settings,show Outcome.full ≠ Outcome.part by decide]

/-- Unknown measurement ends the constructed click after its first
reply. The request outcome is still present in the mission trail. -/
def oneQuestion : ClickInputOn Bool :=
  {startInput with frame := some fun _ _ _ => ("request",.unknown ["reader"])}

private def measuredOpening : MoveOn Bool :=
  {opening with receipt := some ⟨"request",.fitRow,.unknown ["reader"]⟩}

theorem oneReply : (click oneQuestion reply true).moves = [measuredOpening] := by
  have today : decide oneQuestion true = decide startInput :=
    (decideAtSeed oneQuestion).trans rfl
  rw [click,admittedDecisionClean _ rfl,today,WholeClick.SplitExample.starts,complete]
  change (drive reply 4 listedStart view [] oneQuestion.frame
    oneQuestion.costs oneQuestion.preferences oneQuestion.fuel (some initial)).moves = _
  rw [drive]
  simp only [readingInitial,fromCarrier,attachNone,Option.bind_none,Option.map_none,oneQuestion,
    show startInput.fuel = none from rfl,reviewerNamedInitial,reviewedUnmarked,initialMove]
  rfl

/-- The caller of the following click receives the learned request
even though there was no second move in the first click. -/
theorem carriedPartial :
    (carryTo oneQuestion reply none none true).tables.requests =
      LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2
        initial.requests ⟨("a",1),some .part⟩ := by
  rw [carryLearning]
  have receipt : requestReceipt measuredOpening = some ⟨("a",1),some .part⟩ := fitReceipt
  simp only [liveTablesAt,if_true,oneReply,show plannedLength = 4 from rfl,replayLive,
    List.take_succ_cons,List.take_nil,List.filterMap_cons,List.filterMap_nil,
    receipt,LifecycleRequestChoice.carry,List.foldl_cons,List.foldl_nil]
  all_goals rfl

end
end DarkTower.WarMachine.WholeClickTables.ClickExample
