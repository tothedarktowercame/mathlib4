import DarkTower.WarMachine.WholeClickReturnExamples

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

namespace Measured
open LifecycleCostLearning (Measurement Receipt Kind Table)

def read (fill wait : Measurement) : Frame Unit := fun _ _ a =>
  match a with
  | .fitRow _ => ("fit",.whole .medium)
  | .typeHole .. => ("type",.whole .high)
  | .attemptFill _ => ("attempt",fill)
  | _ => ("return",wait)

def input (fill wait : Measurement) := {i₁ with frame := some (read fill wait)}
def fitCost := LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩
def typeCost := LifecycleCostLearning.update fitCost ⟨"type",.typeHole,.whole .high⟩
def attemptCost (fill : Measurement) := LifecycleCostLearning.update typeCost ⟨"attempt",.attemptFill,fill⟩
def secondState := afterReceipt (LifecycleClick.fitted x q) fitCost
def thirdState := afterReceipt (LifecycleClick.first x q) typeCost

def failedTrace (fill wait : Measurement) : Trace :=
  let work := step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad
  let receipt : Receipt := ⟨"attempt",.attemptFill,fill⟩
  ⟨[{fitStep with receipt := some ⟨"fit",.fitRow,.whole .medium⟩},
     {typeStep with before := secondState,after := {LifecycleClick.first x q with current := secondState.current},receipt := some ⟨"type",.typeHole,.whole .high⟩},
     {work with receipt := some receipt}],
   (if receipt.level.isNone then {tried with current := thirdState.current}
    else afterReceipt tried (attemptCost fill)), LifecycleClick.seen x,
   if receipt.level.isNone then .unmeasured fill else .returned reason,
   some .noList,[LifecycleClick.pattern x],
   if receipt.level.isNone then none else some ⟨"return",.stop,wait⟩,none,false⟩

theorem typeStepFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) :
    let start := {LifecycleClick.fitted x q with current := cost}
    (step start (LifecycleClick.seen x) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)))
      (LifecycleClick.proposal x q .adequate)).after = {LifecycleClick.first x q with current := start.current} := by
  intro start
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note (LifecycleClick.pattern x) q) .fits (some ∅)]
  let u := {LifecycleClick.state x .untyped (1/2) l with current := start.current}
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (LifecycleClick.seen x) u "initial" (LifecycleClick.pattern x) q :=
    ⟨⟨rfl,rfl,by simp [LifecycleClick.seen,LifecycleClick.keys]⟩,
      ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [u,LifecycleClick.refused,LifecycleClick.state,l]⟩
  have h : start = u := by unfold start u; rw [LifecycleClick.fittedOne]
  unfold step SituatedMove.step
  rw [h, (LifecycleClick.run_two x q).2.1,LifecycleClick.proposal]
  have wr := LifecycleClick.applyTyping (LifecycleClick.seen x) (s := u) (p := LifecycleClick.pattern x) (r := LifecycleStart.row x) q "adequacy-review" .adequate named ok (LifecycleClick.oneComparison ok)
  dsimp only at wr
  change LifecycleClick.apply (LifecycleClick.seen x) u (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) (.typing (LifecycleClick.pattern x) q "adequacy-review" .adequate) = _ at wr
  rw [wr]
  rfl

theorem measuredRun (fill wait : Measurement) :
    click (input fill wait) misses = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (failedTrace fill wait) := by
  have t := LifecycleClick.run_two x q
  have finish : (step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      {tried with current := thirdState.current} := by
    unfold thirdState afterReceipt step SituatedMove.step
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,t.2.1]
    simp [LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill]
    norm_num [LifecycleTurn.Examples.instrument,LifecyclePreferenceTable.project]
  let one := LifecyclePreferenceTable.observe LifecyclePreferenceTable.initial
    (some ⟨"fit",.fitRow,.whole .medium⟩) false false none
  let two := LifecyclePreferenceTable.observe one (some ⟨"type",.typeHole,.whole .high⟩) false false none
  have onFit : ({fitStep with after := LifecycleClick.fitted x q, receipt := some ⟨"fit",.fitRow,.whole .medium⟩} : Move).learn
      LifecyclePreferenceTable.initial = one := rfl
  have onType : ({typeStep with action := .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)), before := secondState,after := {LifecycleClick.first x q with current := secondState.current}, receipt := some ⟨"type",.typeHole,.whole .high⟩} : Move).learn one = two := rfl
  have typed : plan secondState (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act typeStep.action [] [] := typeFitAt _
  have triedPlan : plan thirdState (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act (.attemptFill "initial") [] [] := attemptFitAt _ _ rfl rfl
  have next (level : LifecycleTurn.CostBucket) :
      plan (afterReceipt tried (attemptCost (.whole level))) (LifecycleClick.seen x) [LifecycleClick.pattern x] =
        .returned reason := by
    unfold afterReceipt
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    apply SituatedMove.Example.lowPlanAt
    · rfl
    · exact LifecycleCostLearning.Example.retryBelow (attemptCost (.whole level))
        (by unfold attemptCost typeCost fitCost; simp [LifecycleCostLearning.update,LifecycleCostLearning.add,LifecycleCostLearning.forecast,LifecycleCostLearning.initial])
    · rfl
    · simp [LifecycleClick.state,LifecycleClick.workerHistory,LifecycleClick.reported,LifecycleStart.row,LifecycleStart.start,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  rw [click,show decide (input fill wait) = decide i₁ from rfl, i₁,
    handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,freshFit]
  simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,driveZero,performed,show (input fill wait).fuel = none from rfl,freshFit,misses,show (input fill wait).frame = some (read fill wait) from rfl,measure,Option.bind_some,column,Option.map_some,Option.elim_some,Option.any_some,Receipt.level,Option.isNone_some,if_false,Bool.false_eq_true,show read fill wait (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") = ("fit",.whole .medium) from rfl,
    show step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ = fitStep from rfl,
    firstSteps.1,show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.resume x none)
      (.fitRow "initial") v₀).2 = LifecycleClick.seen x from rfl,
    show extend [] (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ =
      [LifecycleClick.pattern x] from rfl,show (input fill wait).costs = LifecycleCostLearning.initial from rfl,
    show (input fill wait).preferences = LifecyclePreferenceTable.initial from rfl,onFit,show afterReceipt (LifecycleClick.fitted x q) (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) one = secondState from rfl,typed,show typeStep.action =
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) from rfl,
    show step secondState (LifecycleClick.seen x) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁ = {typeStep with before := secondState,after := {LifecycleClick.first x q with current := secondState.current}} from by
      have h := typeStepFor x secondState.current
      dsimp only at h
      exact congrArg (fun t => {typeStep with before := secondState,after := t}) h,
    show (SituatedMove.step (LifecycleClick.seen x) secondState
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁).2 =
        LifecycleClick.seen x from rfl,show read fill wait secondState (LifecycleClick.seen x)
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) = ("type",.whole .high) from rfl,
    show extend [LifecycleClick.pattern x] secondState (LifecycleClick.seen x)
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁ = [LifecycleClick.pattern x] from rfl,onType]
  rw [show afterReceipt {LifecycleClick.first x q with current := secondState.current} (LifecycleCostLearning.update (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) ⟨"type",.typeHole,.whole .high⟩) two = thirdState from rfl,show plan thirdState (LifecycleClick.seen x) [LifecycleClick.pattern x] = .act (.attemptFill "initial") [] [] from triedPlan]
  simp only [Option.map_some,Option.elim_some,Option.any_some,show read fill wait thirdState (LifecycleClick.seen x) (.attemptFill "initial") = ("attempt",fill) from rfl,finish,
    show (SituatedMove.step (LifecycleClick.seen x) thirdState (.attemptFill "initial") bad).2 =
      LifecycleClick.seen x from rfl,
    show extend [LifecycleClick.pattern x] thirdState (LifecycleClick.seen x)
      (.attemptFill "initial") bad = [LifecycleClick.pattern x] from rfl]
  cases fill <;> simp only [Option.isNone_some,Option.isNone_none,Bool.false_eq_true,if_false,if_true]
  case whole k =>
    have onAttempt : ({step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad with after := {tried with current := thirdState.current}, receipt := some ⟨"attempt",.attemptFill,.whole k⟩} : Move).learn two =
          LifecyclePreferenceTable.observe two (some ⟨"attempt",.attemptFill,.whole k⟩) true false
            (some (some .recordedMismatch,k)) := by
      unfold MoveOn.learn MoveOn.outcome
      rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,thirdState,(LifecycleClick.run_two x q).2.1]
      rfl
    rw [onAttempt]
    rw [show afterReceipt {tried with current := thirdState.current} (LifecycleCostLearning.update (LifecycleCostLearning.update (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) ⟨"type",.typeHole,.whole .high⟩) ⟨"attempt",.attemptFill,.whole k⟩)
      (LifecyclePreferenceTable.observe two (some ⟨"attempt",.attemptFill,.whole k⟩) true false
        (some (some .recordedMismatch,k))) = afterReceipt tried (attemptCost (.whole k)) from by
          simp [afterReceipt,LifecyclePreferenceTable.project,LifecyclePreferenceTable.observe,
            LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,LifecycleGuardedPreference.update,
            two,one,Receipt.level,attemptCost,typeCost,fitCost],next k]
    simp only [failedTrace,Ending.advance,show a.id = "a" from rfl,Receipt.level,Option.isNone_some,Bool.false_eq_true,if_false,firstSteps.1,finish]
    rfl
  all_goals simp [input,failedTrace,Receipt.level,Ending.advance,show a.id = "a" from rfl]
  all_goals repeat' first | exact firstSteps.1.symm | exact firstSteps.2.symm | exact finish.symm | constructor

/-- The frame's missing jobs survive in both the receipt and the reason
for the cut. In particular two lists cannot give the same cost issue. -/
theorem partialIssue (jobs : List String) :
    let t := failedTrace (.incomplete .medium jobs) (.whole .low)
    t.receipts[2]? = some ⟨"attempt",.attemptFill,.incomplete .medium jobs⟩ ∧
    t.costIssue = some (.incomplete .medium jobs) := ⟨rfl,rfl⟩

theorem interruption :
    store' (input (.unknown ["worker"]) (.whole .low)) misses "a" = some tried ∧
    (carryTo (input (.unknown ["worker"]) (.whole .low)) misses none).costs.unknown = 1 ∧
    store' (input (.incomplete .medium ["judge"]) (.whole .low)) misses "a" = some tried ∧
    (carryTo (input (.incomplete .medium ["judge"]) (.whole .low)) misses none).costs.partialCount = 1 := by
  simp only [store',carryTo,machineAt,measuredRun]
  simp [storeAt,closeStore,saveMoves,costAt,TraceOn.receiptsAt,failedTrace,Receipt.level,plannedLength,input,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,show i₁.costs = LifecycleCostLearning.initial from rfl]
  unfold thirdState afterReceipt step SituatedMove.step
  rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,(LifecycleClick.run_two x q).2.1]
  simp [persisted,LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
    LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
    LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill]
  norm_num [LifecycleTurn.Examples.instrument,LifecyclePreferenceTable.project]

theorem waiting :
    (carryTo (input (.whole .high) (.whole .low)) misses none).costs.counts.conc .low .stop =
      LifecycleCostLearning.seed.conc .low .stop + 1 ∧
    (carryTo (input (.whole .high) (.unknown ["wait"])) misses none).costs.unknown = 1 ∧
    (failedTrace (.whole .high) (.unknown ["wait"])).costIssue = some (.unknown ["wait"]) := by
  simp only [carryTo,machineAt,measuredRun]
  simp [costAt,TraceOn.receiptsAt,TraceOn.costIssue,failedTrace,plannedLength,input,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,Receipt.level,LifecycleCostLearning.add,show i₁.costs = LifecycleCostLearning.initial from rfl]

open LifecycleCostLearning (extra forecast)
open LifecycleCostLearning.Example (charged high after ten)
open LifecycleFirstStep.Defaults (provisional)

theorem prices (ids : List String) (n : ℕ)
    (h : ∀ k : LifecycleTurn.CostBucket,
      (LifecycleCostLearning.fresh ∅ (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    let s := afterReceipt (LifecycleClick.first x q) (after ids)
    let m : Finset Action := {.attemptFill "initial",.stop}
    LifecycleClick.holeScore s m ⟨.attemptFill "initial",by exact Finset.mem_insert_self _ _⟩ =
      ↑(LifecycleFirstStep.typeG + ((5/21 + n) / (10+n)) * Real.log 2) ∧
    LifecycleClick.holeScore s m ⟨.stop,by exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      ↑(LifecycleFirstStep.stopG + Real.log 2 / 42) := by
  have shift := charged ids n h
  have both := LifecycleCostLearning.Example.scores (after ids)
  rw [shift.1] at both
  rw [shift.2] at both
  have same : LifecycleClick.prior (afterReceipt (LifecycleClick.first x q) (after ids)) (.attemptFill "initial") = 1/2 := by
    rw [(LifecycleClick.run_two x q).2.1]; rfl
  dsimp only [LifecycleClick.holeScore]
  rw [same]
  exact ⟨both.1,both.2.2⟩

def priced (ids : List String) (n : ℕ) :=
  let s := afterReceipt (LifecycleClick.first x q) (after ids)
  let m : Finset Action := {.attemptFill "initial",.stop}
  LifecycleClick.holeScore s m ⟨.attemptFill "initial",Finset.mem_insert_self _ _⟩ =
    ↑(LifecycleFirstStep.typeG + ((5/21 + n) / (10+n)) * Real.log 2) ∧
  LifecycleClick.holeScore s m ⟨.stop,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
    ↑(LifecycleFirstStep.stopG + Real.log 2 / 42)

theorem starting : priced [] 0 := prices [] 0 (by intro k; cases k <;> decide)
theorem onceHigh : priced ["1"] 1 := prices ["1"] 1 (by intro k; cases k <;> decide)
theorem tenHigh : priced ten 10 := prices ten 10 (by intro k; cases k <;> decide +kernel)

end Measured

namespace WorkerReport
open LifecycleClick (workerHistory prior state seen first pattern note judge Entry)
open LifecycleStart (row)

def answer : Verdict := .notDone "initial" q "worker" "The checker could not start." "worker receipt"
def reply : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => answer

def entry : Entry := .notDone "initial" q "worker" "The checker could not start." "worker receipt" (1/2) (1/10) [] (row x).hole.place.reading.contentHash
def attempt := step (first x q) (seen x) (.attemptFill "initial") answer
@[simp] theorem attemptCurrent : attempt.after.current = none := by simp [attempt]
def question := Action.askSplit "initial"
def asked := step attempt.after (seen x) question answer
@[simp] theorem askedCurrent : asked.after.current = none := by simp [asked]
def saved := LifecycleClick.appendPassive asked.after (.lengthReached 4 true true)

theorem report :
    attempt.after = state x (.typed q) (1/10) ((first x q).trail ++ [entry]) ∧
    prior attempt.after (.attemptFill "initial") = 1/10 ∧
    workerHistory attempt.after {row x with hole := {(row x).hole with typing := .typed q}} = [entry] := by
  have eq : attempt.after = state x (.typed q) (1/10) ((first x q).trail ++ [entry]) := by
    unfold attempt
    rw [(LifecycleClick.run_two x q).2.1]
    simp [step,SituatedMove.step,LifecycleClick.apply,answer,entry,state,row,
      LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleStart.start,LifecycleClick.update,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
    norm_num
  rw [eq]
  refine ⟨rfl,rfl,?_⟩
  rw [(LifecycleClick.run_two x q).2.1]
  simp [workerHistory,state,entry,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal]

theorem pending (s : Saved) (eq : s.mission = attempt.after.mission)
    (log : s.trail = attempt.after.trail ∨ s.trail = attempt.after.trail ++
      [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt"),
        .lengthReached 4 true true]) :
    SituatedNextMove.extra (seen x) s = [.inl "initial"] := by
  rw [report.1,(LifecycleClick.run_two x q).2.1] at eq log
  unfold SituatedNextMove.extra
  rw [eq]
  rcases log with l|l <;>
    simp [LifecycleHoleRows.Available,LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,
      LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.canFill,
      LifecycleClick.waitingNeed,LifecycleClick.settled,LifecycleClick.finish,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,
      state,row,LifecycleStart.start,entry,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,LifecycleSplit.pending,LifecycleClick.needsWrite,l,question,seen,eq,LifecycleHoleContext.contextOf]

theorem nextPlan (ps : Supply Unit) : plan attempt.after (seen x) ps = .act question [] [] := by
  have menu : LifecycleClick.actions (seen x) attempt.after = {.attemptFill "initial",.stop} := by
    rw [report.1]; exact SituatedMove.Example.typedMenu _ _ _ _
  apply onlySplit _ _ _ (.inl "initial") _ _ _ (pending _ rfl (.inl rfl)) _ trivial
  · have no : names (seen x) attempt.after = [] := by
      cases h : names (seen x) attempt.after with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at m
    rw [SituatedMove.catalogue,no]; rfl
  · rw [report.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  · ext i
    rw [SituatedHandOver.offered]
    simp [menu]
    intro h
    subst i
    exact fun win => SituatedHandOver.retryOut _ _ (by simp [attempt]) _ report.2.1
      ((SituatedHandOver.offered _ _ _).mpr ⟨by rw [menu]; simp,win⟩)
  · ext i
    rw [SituatedFitRow.offered,menu]
    simp

/-- The scripted caller repeats the worker report instead of answering the new split question. -/
theorem whole :
    click i₁ reply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt,asked],asked.after,seen x,.lengthReached 4,some .noList,[pattern x],none,none,false⟩ ∧
    storeAt i₁.saved (click i₁ reply) 3 "a" = some attempt.after ∧
    store' i₁ reply "a" = some saved ∧
    (replay "a" [(fitStep.action,v₀),(typeStep.action,v₁),(.attemptFill "initial",answer)]
      i₁.saved (LifecycleClick.resume x none) (seen x)).1 "a" = some attempt.after := by
  have eq : click i₁ reply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt,asked],asked.after,seen x,.lengthReached 4,some .noList,[pattern x],none,none,false⟩ := by
    rw [firstMoves reply rfl rfl]
    simp only [driveStepDefault,driveZero,performed,attemptFit,reply,show step (first x q) (seen x) (.attemptFill "initial") answer = attempt from rfl,
      show (SituatedMove.step (seen x) (first x q) (.attemptFill "initial") answer).2 = seen x from rfl,
      show extend [pattern x] (first x q) (seen x) (.attemptFill "initial") answer = [pattern x] from rfl,
      nextPlan]
    rw [show (match question with | .fitRow _ => v₀ | .typeHole .. => v₁ | _ => answer) = answer from rfl]
    have openRow : LifecycleClick.delivered asked.after = false := by
      rw [show asked.after = {attempt.after with trail := attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")]} from rfl,report.1]
      simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
    rw [show step attempt.after (seen x) question answer = asked from rfl,openRow]
    rfl
  rw [eq,store',eq]
  have result : attempt.heldResult = true := by
    unfold MoveOn.heldResult
    rw [report.1]
    simp [state]
    rfl
  have typed : typeStep.typed = true := by
    unfold MoveOn.typed
    rw [firstSteps.2,(LifecycleClick.run_two x q).2.1]
    rfl
  refine ⟨rfl,?_,?_,?_⟩
  · simp [storeAt,closeStore,saveMoves,firstSteps.2,i₁,input3]
  · simp only [storeAt,closeStore,TraceOn.saved,TraceOn.lengthEntry,plannedLength, List.length_cons,List.length_nil,
      List.any_cons,List.any_nil,result,show fitStep.heldResult = false from rfl, show typeStep.heldResult = false from rfl,
      typed, show fitStep.typed = false from rfl, Function.update_self, Bool.or_true,
      Bool.true_or,show 0 + 1 + 1 + 1 + 1 ≤ 4 by decide,if_true]
    have after : asked.after.trail = attempt.after.trail ++ [.rejected question .wrongAction
        (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] := rfl
    have old : previousBare asked.after.trail.reverse = false := by
      rw [after,report.1,(LifecycleClick.run_two x q).2.1]
      rfl
    have firstCreated : fitStep.created = [.fitted (note (pattern x) q) .fits (some ∅)] := by
      change fitStep.after.trail.drop (LifecycleClick.resume x none).trail.length = _
      rw [firstSteps.1,LifecycleClick.fittedOne]
      rfl
    have gone : remaining asked.after (seen x) (.fitted (note (pattern x) q) .fits (some ∅)) = [] := by
      have m : actions (seen x) asked.after = {.attemptFill "initial",.stop} := by
        rw [show asked.after = {attempt.after with trail := attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")]} from rfl,report.1]
        simp [actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
          LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
          Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]
        exact Finset.pair_comm _ _
      rw [remaining]
      split <;> try rfl
      rw [if_neg]
      exact fun h => by simp [m] at h
    simp only [TraceOn.left,old,List.flatMap_cons,List.flatMap_nil,firstCreated,
      show typeStep.created = [] from rfl,show attempt.created = [] from rfl,show asked.created = [] from rfl,
      List.append_nil,gone]
    rw [persistedPassive _ _ askedCurrent]
    rfl
  simp only [replay,List.tail_nil,List.head?_nil,Option.getD_none,resultOf,Option.isSome_none,Bool.false_eq_true,if_false,show (SituatedMove.step (seen x) (LifecycleClick.resume x none) fitStep.action v₀).1 =
      LifecycleClick.fitted x q from firstSteps.1,
    show (SituatedMove.step (seen x) (LifecycleClick.resume x none) fitStep.action v₀).2 = seen x from rfl,
    show (SituatedMove.step (seen x) (LifecycleClick.fitted x q) typeStep.action v₁).1 =
      first x q from firstSteps.2,
    show (SituatedMove.step (seen x) (LifecycleClick.fitted x q) typeStep.action v₁).2 = seen x from rfl,
    Function.update_self, persistedEq _ (currentFirst x q)]
  exact congrArg some (persistedEq attempt.after attemptCurrent)

theorem resumed :
    SituatedNextMove.extra (fixtureView "a") saved = [.inl "initial"] ∧
    workerHistory saved {row x with hole := {(row x).hole with typing := .typed q}} = [entry] := by
  refine ⟨pending _ rfl (.inr ?_),?_⟩
  · unfold saved LifecycleClick.appendPassive
    rw [show asked.after.trail = attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] from rfl,List.append_assoc]; rfl
  unfold saved
  rw [LifecycleClick.appendPassive,show asked.after.trail = attempt.after.trail ++
    [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] from rfl]
  rw [report.1,(LifecycleClick.run_two x q).2.1]
  simp [workerHistory,LifecycleClick.answerFor,state,entry,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal]

theorem retryAtHalf :
    let start := state x (.typed q) (9/10) (first x q).trail
    let t := (step start (seen x) (.attemptFill "initial") answer).after
    prior t (.attemptFill "initial") = 1/2 ∧
    plan t (seen x) [] = .act (.attemptFill "initial") [] [] ∧
    workerHistory t {row x with hole := {(row x).hole with typing := .typed q}} =
      [.notDone "initial" q "worker" "The checker could not start." "worker receipt" (9/10) (1/2) [] (row x).hole.place.reading.contentHash] := by
  dsimp only
  have eq : (step (state x (.typed q) (9/10) (first x q).trail) (seen x) (.attemptFill "initial") answer).after =
      state x (.typed q) (1/2) ((first x q).trail ++
        [.notDone "initial" q "worker" "The checker could not start." "worker receipt" (9/10) (1/2) [] (row x).hole.place.reading.contentHash]) := by
    simp [step,SituatedMove.step,LifecycleClick.apply,answer,state,row,(LifecycleClick.run_two x q).2.1,
      LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleStart.start,LifecycleClick.update,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
    norm_num
  rw [eq]
  refine ⟨rfl,?_,?_⟩
  · refine (reportedPlan _ _ _ "initial" "initial" ?_ (.inl (SituatedMove.Example.typedMenu _ _ _ _)) ?_ ?_ (by simp [SituatedHandOver.free,state,row])).2 ?_
    · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start]
    · ext i
      rw [SituatedHandOver.offered]
      rw [SituatedMove.Example.typedMenu]
      simp [LifecycleClick.beats,LifecycleClick.prior,state,row]
      rintro rfl; simp
    · rw [(LifecycleClick.run_two x q).2.1]
      simp [SituatedNextMove.extra,LifecycleHoleRows.Available,LifecycleSplit.askNow,LifecycleSplit.canAsk,
        LifecycleSplit.listedAsk,LifecycleClick.workerReady,LifecycleClick.reported,
        LifecycleClick.workerHistory,LifecycleClick.canFill,LifecycleClick.waitingNeed,LifecycleClick.settled,
        LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleSplit.pending,LifecycleClick.needsWrite,SituatedMove.Example.v,seen,LifecycleHoleContext.contextOf]
    · apply halfChoice _ _ _ _ _ rfl _ rfl
      · simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.Filled,state,row,LifecycleStart.start,LifecycleHoleContext.contextOf]
      · simp [SituatedMissionTrial.wanted,state,row]
      · rfl
  · rw [(LifecycleClick.run_two x q).2.1]
    simp [workerHistory,state,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal]

end WorkerReport

end Example
end
end DarkTower.WarMachine.WholeClick
