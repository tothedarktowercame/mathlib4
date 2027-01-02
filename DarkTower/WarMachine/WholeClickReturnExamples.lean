import DarkTower.WarMachine.WholeClickFirstExamples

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
variable {V : Type} [Fintype V] [DecidableEq V]

namespace Example
open SelectionMissionField.Example (a b e pin pub)
open SelectionSurvivors SelectionGOverCascades
open SelectionBenefitRequired.Example (G)
open SelectionFeasibility (stop)
open SelectionExpandedExplanation.Example (temp)

def bad : Verdict := .fill q (LifecycleClick.evidence .recordedMismatch)
def misses : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => bad
def tried := LifecycleClick.click (LifecycleClick.seen x) (LifecycleClick.first x q) bad

@[simp] theorem triedCurrent : tried.current = none := by rw [tried,LifecycleClick.click,applyCurrent,currentFirst]

def reason : LifecycleClick.ReturnReasons := [("initial",[.notBetter])]

theorem failedPlan (ps : Supply Unit) : plan tried (LifecycleClick.seen x) ps = .returned reason := by
  have fail := SituatedMove.Example.failed x q (show 2 ≤ plannedLength by decide)
  have menu : LifecycleClick.actions (LifecycleClick.seen x) tried = {.attemptFill "initial",.stop} := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    exact SituatedMove.Example.typedMenu _ _ _ _
  have none : names (LifecycleClick.seen x) tried = [] := by
    cases h : names (LifecycleClick.seen x) tried with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
      rcases k with ⟨id,k⟩
      simp [menu] at m
  change plan tried (LifecycleClick.seen x) [LifecycleClick.pattern x] = .returned reason at fail
  unfold plan SituatedReplan.compare decideMove at fail ⊢
  simp only [SituatedMove.catalogue,none,SituatedMove.scan] at fail ⊢
  exact fail

theorem failedRun :
    click i₁ misses = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad],
       tried, LifecycleClick.seen x, .returned reason,some .noList,[LifecycleClick.pattern x],none,none,false⟩ ∧
    LifecycleClick.prior tried (.attemptFill "initial") = 1/10 ∧
    plan tried (LifecycleClick.seen x) [] = .returned reason := by
  have t := LifecycleClick.run_two x q
  have fail := LifecycleClick.run_failed_fill x q
  have again : LifecycleClick.delivered tried = false := by
    rw [tried,bad,fail.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried := by rw [tried,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  refine ⟨?_,by rw [tried,bad,fail.1]; rfl,failedPlan _⟩
  rw [firstMoves misses rfl rfl]
  simp only [driveStepDefault,performed,attemptFit,misses,finish,failedPlan,
    show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.first x q) (.attemptFill "initial") bad).2 = LifecycleClick.seen x from rfl,
    show extend [LifecycleClick.pattern x] (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad = [LifecycleClick.pattern x] from rfl]
  rfl

def atSave (s : Saved) := input3 (Function.update i₁.saved "a" (some s))

theorem stoppedAt (s : Saved) (fed : (atSave s).fed = raw) (id : s.mission.entry.id = "a") (v : Reply)
    (same : LifecycleClick.refresh x s = s)
    (ds : LifecycleClick.ReturnReasons) (h : plan (clearChances s) (fixtureView "a") [] = .returned ds) :
    click (atSave s) v = .work (run raw) "a" (.returned ds)
      ⟨[],clearChances s,fixtureView "a",.returned ds,some .noList,[],none,none,false⟩ ∧
    store' (atSave s) v "a" = some (persisted (LifecycleClick.appendReturn (clearChances s) ds false)) := by
  have eq : click (atSave s) v = .work (run raw) "a" (.returned ds)
      ⟨[],clearChances s,fixtureView "a",.returned ds,some .noList,[],none,none,false⟩ := by
    rw [click,atSave,handoff _ fed (clearChances s) (by rw [Function.update_self]; exact congrArg clearChances same) id,complete,h]
    simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,show (input3 (Function.update i₁.saved "a" (some s))).fuel = none from rfl,h]
    rfl
  exact ⟨eq,by rw [store',eq]; rfl⟩

theorem repeatedReturn :
    let s := LifecycleClick.appendReturn tried reason true
    store' i₁ misses "a" = some s ∧
    plan s (fixtureView "a") [] = .returned reason := by
  refine ⟨?_,(returnPlan tried _ _ _ _).trans (failedPlan _)⟩
  rw [store',failedRun.1]
  have result : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).heldResult = true := by
    unfold MoveOn.heldResult
    rw [show (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried by rw [tried,LifecycleClick.click,(LifecycleClick.run_two x q).2.2.2.2.1.1]; rfl]
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  simp [storeAt,closeStore,TraceOn.saved,plannedLength,result,show fitStep.heldResult = false from rfl,
    show typeStep.heldResult = false from rfl]

end Example
end
end DarkTower.WarMachine.WholeClick
