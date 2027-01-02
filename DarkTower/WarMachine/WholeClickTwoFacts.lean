import DarkTower.WarMachine.WholeClickEarlyExamples

namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading ObservationValue)
open LifecycleClick (Saved Action Verdict SavedOn ViewOn VerdictOn EntryOn LengthWork oneLengthGrace
  needsWrite settled answered actions appendPassive)
open R20Step (Target)
open SituatedMove (Result decideMove names ties)
open SituatedNextMove (ordered winners holeTies additions)
open SituatedFitRow (requests InHand)
open SituatedHandOver (attempts)
open LifecyclePatternInput (FittedPattern)
open LifecycleCostLearning (Table Receipt Measurement carry initial column)
open LifecyclePreferenceTable (Book)
open CTauClassPreference (EndingClass)
open scoped Classical
noncomputable section

attribute [local simp] LifecycleClick.prior
variable {V : Type} [Fintype V] [DecidableEq V]

namespace Example
open SelectionMissionField.Example (a b e pin pub)
open SelectionSurvivors SelectionGOverCascades
open SelectionBenefitRequired.Example (G)
open SelectionFeasibility (stop)
open SelectionExpandedExplanation.Example (temp)

namespace TwoFacts
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def view : ViewOn Bool := ⟨LifecycleClick.passage,x.text.contentHash,[]⟩
def first := {row x with hole := {(row x).hole with typing := .typed q}, needs := some ["other"]}
def other := {row x with hole := {(row x).hole with id := "other", typing := .typed "Show the other fact"}}
def initial : SavedOn Bool :=
  ⟨{(LifecycleClick.fresh x true).mission with rows := [first,other], wantOf := fun i => if i = "initial" then {true} else {false}},[],[],none⟩
def input : ClickInputOn Bool :=
  ⟨raw,i₁.text,fun id => if id = "a" then some initial else none,fun _ => view,fun id => id == "a",fun _ => none,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none,WholeClickTables.initial⟩
def reply : ReplyOn Bool := fun _ _ act => match act with
  | .attemptFill "other" => .fill "Show the other fact"
      {LifecycleClick.evidence .passingWitness with holeId := "other"}
  | _ => .fill q (LifecycleClick.evidence .passingWitness)

def m₁ := step initial view (.attemptFill "other") (reply initial view (.attemptFill "other"))
def m₂ := step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial"))

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission Bool (SelectionMissionReading.Key String))
    (r : LifecycleHoleRows.Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem firstMove : delivered initial = false ∧
    plan initial view [] = .act (.attemptFill "other") [] [] := by
  have openRow : delivered initial = false := by
    simp [delivered,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff]
  refine ⟨openRow,fillPlan _ _ _ _ openRow ?_ rfl rfl ?_⟩
  swap
  · apply SituatedNextMove.noExtra; simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleSplit.singleMiss,LifecycleClick.workerReady,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleClick.narrow,LifecycleClick.inHandParts,LifecycleClick.reported,LifecycleClick.workerHistory]
  simp [actions,LifecycleClick.menu,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,
    assumed,List.idxOf_cons]
  exact Finset.pair_comm _ _

theorem secondMove : delivered m₁.after = false ∧
    plan m₁.after view [] = .act (.attemptFill "initial") [] [] := by
  have openRow : delivered m₁.after = false := by
    simp [delivered,settled,m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs]
  refine ⟨openRow,fillPlan _ _ _ _ openRow ?_ ?_ (by rw [m₁,stepCurrent]; rfl) ?_⟩
  simp [actions,LifecycleClick.menu,settled,m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
    first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,waitingNeed,met]
  · exact Finset.pair_comm _ _
  · simp [m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs]
  · apply SituatedNextMove.noExtra
    simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleSplit.singleMiss,LifecycleClick.workerReady,m₁,step,reply,SituatedMove.step,
      LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleClick.narrow,LifecycleClick.inHandParts,LifecycleClick.reported,LifecycleClick.workerHistory,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs]

theorem both : delivered m₂.after = true ∧ LifecycleClick.finish m₂.after = {true,false} := by
  let s := m₂.after
  let a := {LifecycleHoleContext.fill first with belief := some (9/10)}
  let b := {LifecycleHoleContext.fill other with belief := some (9/10)}
  have one : m₁.after.mission = {initial.mission with rows := [first,b]} := by
    simp [m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,
      b,LifecycleHoleContext.fill,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
      LifecycleTurn.Examples.instrument]
    norm_num
  have two : s.mission = {initial.mission with rows := [a,b]} := by
    change (LifecycleClick.apply view m₁.after (.attemptFill "initial") (.fill q (LifecycleClick.evidence .passingWitness))).mission = _
    have trail : m₁.after.trail = [.fill "Show the other fact"
        {LifecycleClick.evidence .passingWitness with holeId := "other"} (1/2) (9/10)] := by
      simp [m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,
        canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
        LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
        LifecycleTurn.Examples.instrument]
      norm_num
    have plain : m₁.after.current = none := by rw [m₁,stepCurrent]; rfl
    simp [LifecycleClick.apply,one,trail,plain,show m₁.after.splits = [] from LifecycleClick.applySplits _ _ _ _ (by simp [LifecycleClick.reviewMove,reply]),first,b,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      waitingNeed,met,settled,assumed,LifecycleHoleContext.fill,Filled,LifecycleClick.writeFill,a,
      LifecycleClick.update,LifecycleTurn.Examples.instrument]
    norm_num
  have rs : s.mission.rows = [a,b] := by rw [two]
  have cb : LifecyclePlanBoundary.credited s.mission b := by
    simp [b,other,row,LifecycleHoleContext.fill,Filled]
  have ca : LifecyclePlanBoundary.credited s.mission a := by
    apply LifecyclePlanBoundary.creditRule
    · simp [a,first,row,LifecycleHoleContext.fill,Filled]
    · intro i hi
      have eq : i = "other" := by simpa [a,first,row,LifecycleHoleContext.fill] using hi
      exact ⟨b,by simp [rs],eq.symm,.inl cb⟩
  have goals : s.mission.wantOf = initial.mission.wantOf := by rw [two]
  change delivered s = true ∧ LifecycleClick.finish s = _
  constructor
  · simp [delivered,settled,rs,ca,cb]
  · ext v
    have stated : s.mission.stated.holds = ∅ := by rw [two]; rfl
    cases v <;> simp [LifecycleClick.finish,LifecycleFirstFit.factsHeld,rs,stated,goals,initial,a,b,
      first,other,row,LifecycleHoleContext.fill,Filled]
    exact ca

theorem whole : click input reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
    ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none,false⟩ ∧ store' input reply "a" = some m₂.after := by
  have d : decide input = .work (run raw) 1 a x initial view (.act (.attemptFill "other") [] []) := by
    have fed : input.fed = raw := by
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,raw,
        show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,firstMove.1]
      constructor
      · funext id; by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,initial,
          SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      · funext id; by_cases eq : id = "a" <;> simp [eq] <;> rfl
    have found : lookup input 1 = some a := by rw [lookup,fed,disposed3]; rfl
    unfold decide
    dsimp only
    simp only [fed,result3.1.1,found]
    dsimp only [input]
    simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
      show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false,
      show (i₁.text "a").source = pin from rfl, show (i₁.text "a").contentHash = pin.sha256 from rfl]
    change (if initial.mission.entry.id ≠ "a" then DecisionOn.error (run raw) (.wrongSavedId "a")
      else DecisionOn.work (run raw) 1 a x initial view (plan initial view [])) = _
    simp [firstMove.2,show initial.mission.entry.id = "a" from rfl]
  have eq : click input reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
      ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none,false⟩ := by
    rw [click,d,complete]
    change ClickRecordOn.work _ _ _ {drive reply 4 initial view with listIssue := some .noList} = _
    simp only [driveStepDefault,performed,firstMove.2,secondMove.2,
      show (SituatedMove.step view initial (.attemptFill "other") (reply initial view (.attemptFill "other"))).2 = view from rfl,
      show extend [] initial view (.attemptFill "other") (reply initial view (.attemptFill "other")) = [] from rfl,
      show (SituatedMove.step view m₁.after (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial"))).2 = view from rfl,
      show extend [] m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial")) = [] from rfl,
      show step initial view (.attemptFill "other") (reply initial view (.attemptFill "other")) = m₁ from rfl,
      show step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial")) = m₂ from rfl,
      show plan m₂.after view [] = .heldAlready from SituatedMove.held _ _ _ _ both.1]
    rfl
  exact ⟨eq,by rw [store',eq]; simp [storeAt,closeStore,saveMoves,plannedLength,show m₂.after.current = none by simp [m₂,m₁,initial]]⟩

/-- The other row can still be worked when it has no need for the one
that was tried. With the original dependency it must wait instead. -/
theorem otherWork :
    let free := {initial with mission := {initial.mission with rows := [{first with needs := some []},other]}}
    let v : VerdictOn Bool := .notDone "other" "Show the other fact" "worker" "Missing input" "receipt"
    let t := (step free view (.attemptFill "other") v).after
    LifecycleClick.prior t (.attemptFill "other") = 1/10 ∧
    LifecycleClick.prior t (.attemptFill "initial") = 1/2 ∧
    plan t view [] = .act (.askSplit "other") [] [] ∧
    LifecycleClick.waitingNeed (step initial view (.attemptFill "other") v).after first := by
  dsimp only
  have loss : LifecycleClick.update (1/2) .recordedMismatch = 1/10 := by
    norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  rw [one_div,one_div] at loss
  simp [step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,
    row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,settled,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    canFill,Available,waitingNeed,met,assumed,LifecycleClick.beats,LifecycleClick.prior,
    LifecycleFirstStep.Defaults.provisional,loss,List.idxOf_cons]
  refine (reportedPlan _ _ _ "other" "initial" ?_ (.inr ⟨"other",?_⟩) ?_ ?_ (by simp [SituatedHandOver.free])).1 ?_
  · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed]
    ext a
    simp [or_comm,or_assoc]
  · ext i
    rw [SituatedHandOver.offered]
    simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,LifecycleClick.prior,
      LifecycleClick.beats]
    constructor
    · rintro ⟨e,win⟩
      rcases e with rfl|rfl
      · rfl
      · simp at win
    · rintro rfl
      exact ⟨.inl rfl,by simp⟩
  · simp [SituatedNextMove.extra,LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,
      LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,
      LifecycleClick.canFill,Available,LifecycleClick.waitingNeed,LifecycleClick.settled,LifecycleClick.finish,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleSplit.pending,LifecycleClick.needsWrite,view,x]
  · refine otherChoice _ ?_ ?_ rfl rfl ?_
    · simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,Filled]
    · simp [SituatedMissionTrial.wanted]
    · simp [LifecycleClick.prior]

end TwoFacts


end Example
end
end DarkTower.WarMachine.WholeClick
