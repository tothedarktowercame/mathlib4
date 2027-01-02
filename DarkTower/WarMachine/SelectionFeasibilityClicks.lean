import DarkTower.WarMachine.SelectionFeasibility

/-! Selection and return examples. Each next input uses the preceding
click's store. The two equal candidates use the existing draw at zero. -/
namespace DarkTower.WarMachine.SelectionFeasibility.Clicks
open SelectionRunRecord SelectionSurvivors SelectionLumped SelectionGOverCascades CascadeCoApplyG
open WholeClick WholeClick.Example
open SelectionMissionField.Example (pin)
open LifecycleClick (Saved SavedOn VerdictOn EntryOn Action)
open scoped Classical
noncomputable section

namespace WithoutResult
open LifecycleClick (delivered)
open WholeClick.Example.Changed (failedChance failedPick)

def inputFor (c : LifecycleClick.View) (st : Store) :=
  {input3 st with view := fun _ => c}

theorem first (c : LifecycleClick.View) (v : Reply) :
    let i := inputFor c i₁.saved
    let t := drive v plannedLength (LifecycleClick.resume x none) c
    click i v = .work (run raw) "a" (.act (.fitRow "initial") [] []) t := by
  dsimp only
  have pick : decide (inputFor c i₁.saved) = .work (run raw) 1 SelectionMissionField.Example.a x
      (LifecycleClick.resume x none) c (.act (.fitRow "initial") [] []) [] := by
    unfold WholeClick.decide
    dsimp only
    rw [show (inputFor c i₁.saved).fed = raw from rfl,result3.1.1]
    dsimp only
    rw [show lookup (inputFor c i₁.saved) 1 = some SelectionMissionField.Example.a from found3 _ rfl]
    dsimp only
    change DecisionOn.work (run raw) 1 SelectionMissionField.Example.a x
      (LifecycleClick.resume x none) c (plan (LifecycleClick.resume x none) c []) [] = _
    rw [show plan (LifecycleClick.resume x none) c [] = .act (.fitRow "initial") [] [] from freshPlan x () c]
  rw [click,pick,WholeClick.complete]
  rw [show startIssue (inputFor c i₁.saved) SelectionMissionField.Example.a.id = some .noList from rfl,← driveIssue v plannedLength (LifecycleClick.resume x none) c]
  rfl

theorem currentDrive {V : Type} [Fintype V] [DecidableEq V] (v : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : LifecycleClick.ViewOn V) (ps : Supply V)
    (h : s.current = none) : (drive v n s c ps).last.current = none := by
  induction n generalizing s c ps with
  | zero => exact h
  | succ n ih =>
    rw [driveStepDefault]
    split <;> try exact h
    exact ih _ _ _ ((stepCurrent _ _ _ _ _ _).trans h)

theorem once (c : LifecycleClick.View) (v : Reply)
    (t : TraceOn Unit) (trace : drive v plannedLength (LifecycleClick.resume x none) c = t)
    (ends : t.ending = .lengthReached 4)
    (quiet : readings t.last = []) (pending : WholeClickDelivered.pending t.last = false)
    (left : t.left = [])
    (noWork : ∀ a ∈ t.moves.map MoveOn.action, a = .fitRow "initial" ∨ a = .writePattern "initial") :
    let i := inputFor c i₁.saved
    let j := inputFor c (store' i v)
    j.saved "a" = some t.saved ∧ chance (read t.saved) = 2/11 ∧
    click j v = .noMission (run j.fed) ∧ store' j v = j.saved := by
  have e := (bounded v plannedLength (LifecycleClick.resume x none) c []).2.2.2
  rw [trace] at e
  have h := e.mp ends
  have nil : t.moves.any MoveOn.typed = false ∧ t.moves.any MoveOn.heldResult = false := by
    simp only [List.any_eq_false]
    constructor <;> intro m hm <;> rcases noWork m.action (List.mem_map_of_mem hm) with a|a <;>
      simp [MoveOn.heldResult,MoveOn.typed,a]
  have rs : readings t.saved = [.recordedMismatch] := by
    rw [lengthReads _ _ ends,quiet,nil.1,nil.2,left]; rfl
  have result := first c v
  dsimp only at result
  rw [trace] at result
  have saved : store' (inputFor c i₁.saved) v = Function.update i₁.saved "a" (some t.saved) := by
    funext id
    by_cases id' : id = "a"
    · subst id
      rw [store',result,Function.update_self]
      simp only [storeAt,closeStore,h.2,le_refl,if_true,ends,Function.update_self]
      have same : t.last.current = none := by
        rw [← trace]
        exact currentDrive _ _ _ _ _ rfl
      rw [TraceOn.saved,ends]
      exact congrArg some (persistedPassive _ _ same)
    · rw [Function.update_of_ne id']
      apply others_untouched
      intro a
      rw [result]
      intro he; cases he; exact id' rfl
  dsimp only
  rw [saved]
  refine ⟨by simp [inputFor,input3],by rw [read,rs,mismatch],noMission _ _ ?_⟩
  have openRow : delivered t.saved = false := by
    rw [TraceOn.saved,ends]
    exact h.1
  have p : WholeClickDelivered.pending t.saved = false := by
    simp only [TraceOn.saved,ends,TraceOn.lengthEntry,WholeClickDelivered.pending]
    rw [LifecycleClick.passiveJudgments _ _
      (.inr (.inl ⟨_,_,_,_,_,rfl⟩))]
    exact pending
  have fed : (inputFor c (Function.update i₁.saved "a" (some t.saved))).fed =
      {raw with feasible := failedChance} := by
    simp [inputFor,ClickInputOn.fed,input3,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₁,raw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,p,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    · funext id; by_cases eq : id = "a" <;> simp [eq,failedChance]
      apply Subtype.ext
      exact show chance (read t.saved) = 2/11 by rw [read,rs,mismatch]
  rw [fed,failedPick]

theorem refusals :
    let i := inputFor fourView i₁.saved
    let j := inputFor fourView (store' i declines)
    j.saved "a" = some (drive declines plannedLength (LifecycleClick.resume x none) fourView).saved ∧
    chance (read (drive declines plannedLength (LifecycleClick.resume x none) fourView).saved) = 2/11 ∧
    click j declines = .noMission (run j.fed) ∧ store' j declines = j.saved := by
  apply once _ _ _ rfl refusedRun.2.2.2.1
  · rw [refusedRun.2.2.2.2]
    simp [readings,declinedState,LifecycleClick.state,show List.range 4 = [0,1,2,3] from rfl,
      declined,scan,observation]
  · rw [refusedRun.2.2.2.2]
    simp [WholeClickDelivered.pending,declinedState,LifecycleClick.state,LifecycleClick.judgments,
      show List.range 4 = [0,1,2,3] from rfl,declined]
  · apply nothingLeft
    rw [refusedRun.2.2.2.2]
    simp [declinedState,LifecycleClick.state,show List.range 4 = [0,1,2,3] from rfl,
      declined,remaining]
  · rw [refusedRun.1]
    simp

def writer : Reply := fun _ _ a => match a with
  | .fitRow _ => LifecycleClick.noneAnswer x
  | _ => .supply []

def asked : LifecycleClick.Entry := .noneFits "initial" x.text.contentHash "author" "no matching tension"

theorem writing :
    let t := drive writer plannedLength (LifecycleClick.resume x none) emptyView
    t.moves.map MoveOn.action = [.fitRow "initial",.writePattern "initial",.writePattern "initial",
      .writePattern "initial"] ∧ t.ending = .lengthReached 4 ∧
    t.last.trail = [asked] ++ List.replicate 3 (.rejected (.writePattern "initial") .noUsablePattern (.supply [])) := by
  have eq : drive writer 3 (LifecycleClick.state x .untyped (1/2) [asked]) emptyView =
      drive emptyReply 3 (LifecycleClick.state x .untyped (1/2) [asked]) emptyView := by
    have same (n : ℕ) (l : List LifecycleClick.Entry)
        (h : LifecycleClick.needsWrite "initial" emptyView.textHash l.reverse = true)
        (openWrite : ¬ LifecycleClick.closed (LifecycleClick.state x .untyped (1/2) l) "initial" emptyView.textHash .write) :
        drive writer n (LifecycleClick.state x .untyped (1/2) l) emptyView =
          drive emptyReply n (LifecycleClick.state x .untyped (1/2) l) emptyView := by
      induction n generalizing l with
      | zero => rfl
      | succ n ih =>
        have choose : plan (LifecycleClick.state x .untyped (1/2) l) emptyView [] =
            .act (.writePattern "initial") [] [] := by
          apply writePlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
            LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
            Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]) _ (by
              intro r hr
              simp [LifecycleClick.state,LifecycleStart.start] at hr
              subst r
              exact openWrite)
          have offer : LifecycleClick.offer emptyView (LifecycleClick.state x .untyped (1/2) l)
              (LifecycleStart.row x) = [.writePattern "initial"] := by
            have empty : LifecycleClick.fitsInHand emptyView (LifecycleClick.state x .untyped (1/2) l)
                (LifecycleStart.row x) = [] := by
              apply List.filterMap_eq_nil_iff.mpr
              intro e he
              cases e <;> try rfl
              rename_i f d comparison
              cases d <;> try rfl
              simp [LifecycleClick.listedPattern,emptyView]
            rw [LifecycleClick.emptyOffer _ _ _ empty]
            simpa [LifecycleClick.state,LifecycleStart.row,h] using openWrite
          simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
            LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
            Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
            LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at offer ⊢
          exact (congrArg (fun z => insert Action.stop z.toFinset) offer).trans (Finset.pair_comm _ _)
        simp only [driveStepDefault,performed,choose,writer,emptyReply,step,SituatedMove.step,extend,LifecycleClick.apply,
          LifecycleClick.proposed,List.nil_append]
        have t := ih (l ++ [.rejected (.writePattern "initial") .noUsablePattern (.supply [])])
          (by simpa [LifecycleClick.needsWrite] using h)
          (by simpa [LifecycleClick.closed,LifecycleClick.state] using openWrite)
        let m := step (LifecycleClick.state x .untyped (1/2) l) emptyView (.writePattern "initial") (.supply [])
        exact congrArg (fun z : TraceOn Unit => {z with moves := m :: z.moves, ending := z.ending.advance}) t
    exact same _ _ rfl (by simp [LifecycleClick.state,asked])
  have h := emptySupply 3 [asked] rfl (by simp [LifecycleClick.state,asked])
  dsimp only at h ⊢
  rw [show plannedLength = 4 from rfl,driveStepDefault,show plan (LifecycleClick.resume x none) emptyView [] =
    .act (.fitRow "initial") [] [] from freshPlan x () emptyView]
  dsimp only [performed]
  rw [show (step (LifecycleClick.resume x none) emptyView (.fitRow "initial")
      (writer (LifecycleClick.resume x none) emptyView (.fitRow "initial"))).after =
      LifecycleClick.state x .untyped (1/2) [asked] from rfl,
    show (SituatedMove.step emptyView (LifecycleClick.resume x none) (.fitRow "initial")
      (writer (LifecycleClick.resume x none) emptyView (.fitRow "initial"))).2 = emptyView from rfl,
    show extend [] (LifecycleClick.resume x none) emptyView (.fitRow "initial")
      (writer (LifecycleClick.resume x none) emptyView (.fitRow "initial")) = [] from rfl,eq]
  rw [List.map_cons,h.1,h.2.1,h.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem emptyWrites :
    let i := inputFor emptyView i₁.saved
    let j := inputFor emptyView (store' i writer)
    j.saved "a" = some (drive writer plannedLength (LifecycleClick.resume x none) emptyView).saved ∧
    chance (read (drive writer plannedLength (LifecycleClick.resume x none) emptyView).saved) = 2/11 ∧
    click j writer = .noMission (run j.fed) ∧ store' j writer = j.saved := by
  apply once _ _ _ rfl writing.2.1
  · rw [readings,writing.2.2]; rfl
  · rw [WholeClickDelivered.pending,writing.2.2]; rfl
  · apply nothingLeft
    rw [writing.2.2]
    simp [asked,remaining]
  · rw [writing.1]; simp

/-- The writer's words reach the operator. A return without an attempt
is still a failed feasibility reading. A new text opens the fit question
if the mission is picked again. -/
def noPattern : Reply := fun _ _ a => match a with
  | .fitRow _ => .noneFits "no matching tension" "author" x.text.contentHash
  | _ => .noAnswer "writer" "the library already says it"

def pendingWrite := LifecycleClick.state x .untyped (1/2) [asked]
def afterWriter := LifecycleClick.apply emptyView pendingWrite (.writePattern "initial")
  (.noAnswer "writer" "the library already says it")
def writerReasons : LifecycleClick.ReturnReasons :=
  [("initial",[.noAnswer .write emptyView.textHash "writer" "the library already says it"])]
def writerTrace := drive noPattern plannedLength (LifecycleClick.resume x none) emptyView

theorem writerReturned : plan afterWriter emptyView [] = .returned writerReasons := by
  have menu : LifecycleClick.actions emptyView afterWriter = {Action.stop} := by
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
      LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,afterWriter,pendingWrite,emptyView,asked,
      LifecycleClick.apply,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row]
  have no : SituatedMove.names emptyView afterWriter = [] := by
    cases h : SituatedMove.names emptyView afterWriter with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
      rcases k with ⟨i,k⟩
      simp [menu] at m
  have table : SituatedMove.catalogue emptyView afterWriter [] = .inr [] := by rw [SituatedMove.catalogue,no]; rfl
  change SituatedMove.decideMove _ _ _ _ = _
  have openRow : delivered afterWriter = false := LifecycleClick.freshOpen x ()
  have plain : SituatedNextMove.extra emptyView afterWriter = [] := by
    apply SituatedNextMove.noExtra
    intro r hr
    apply SituatedNextMove.singleFact
    · simp [afterWriter,pendingWrite,LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row] at hr
      subst r
      simp [afterWriter,pendingWrite,LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,
        LifecycleClick.apply,asked,LifecycleStart.row]
    · right
      simp [LifecycleSplit.parentStatement,afterWriter,pendingWrite,LifecycleClick.apply,LifecycleClick.state,asked]
  rw [SituatedMove.resolved _ _ _ _ openRow table,
    SituatedMove.returning _ _ _ _ openRow (.inl menu) (by simp [menu]) plain]
  simp [SituatedMove.reasons,SituatedMove.why,SituatedMove.given,writerReasons,afterWriter,pendingWrite,
    LifecycleClick.state,LifecycleClick.apply,emptyView,asked,LifecycleStart.start,LifecycleStart.row,
    LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff,SituatedMove.lackingList,LifecycleSplit.parentStatement,LifecycleClick.maySplit,LifecycleClick.narrow,LifecycleClick.inHandParts,
    LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,LifecycleClick.waitingNeed]

theorem writerAnswer :
    writerTrace.moves.map MoveOn.action = [.fitRow "initial",.writePattern "initial"] ∧
    writerTrace.ending = .returned writerReasons ∧ writerTrace.last = afterWriter ∧
    writerTrace.saved = LifecycleClick.appendReturn afterWriter writerReasons false := by
  have next : plan pendingWrite emptyView [] = .act (.writePattern "initial") [] [] := by
    apply writePlan pendingWrite _ _ _ (LifecycleClick.freshOpen x ()) _ (by simp [pendingWrite,LifecycleClick.state,asked])
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
      LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,pendingWrite,emptyView,asked,
      LifecycleClick.needsWrite,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row]
    exact Finset.pair_comm _ _
  have reply₁ : (step (LifecycleClick.resume x none) emptyView (.fitRow "initial")
      (noPattern (LifecycleClick.resume x none) emptyView (.fitRow "initial"))).after = pendingWrite := rfl
  simp only [writerTrace,plannedLength,driveStepDefault,performed,show plan (LifecycleClick.resume x none) emptyView [] = .act (.fitRow "initial") [] [] from freshPlan x () emptyView,reply₁,
    show (SituatedMove.step emptyView (LifecycleClick.resume x none) (.fitRow "initial")
      (noPattern (LifecycleClick.resume x none) emptyView (.fitRow "initial"))).2 = emptyView from rfl,
    show extend [] (LifecycleClick.resume x none) emptyView (.fitRow "initial")
      (noPattern (LifecycleClick.resume x none) emptyView (.fitRow "initial")) = [] from rfl,next,
    show (step pendingWrite emptyView (.writePattern "initial")
      (noPattern pendingWrite emptyView (.writePattern "initial"))).after = afterWriter from rfl,
    show (SituatedMove.step emptyView pendingWrite (.writePattern "initial")
      (noPattern pendingWrite emptyView (.writePattern "initial"))).2 = emptyView from rfl,
    show extend [] pendingWrite emptyView (.writePattern "initial")
      (noPattern pendingWrite emptyView (.writePattern "initial")) = [] from rfl,writerReturned]
  repeat' constructor

theorem noWriterAgain :
    let i := inputFor emptyView i₁.saved
    let j := inputFor emptyView (store' i noPattern)
    click i noPattern = .work (run raw) "a" (.act (.fitRow "initial") [] []) writerTrace ∧
    j.saved "a" = some writerTrace.saved ∧ chance (read writerTrace.saved) = 2/11 ∧
    click j noPattern = .noMission (run j.fed) ∧ store' j noPattern = j.saved ∧
    plan (LifecycleClick.resume x (some writerTrace.saved)) emptyView [] = .returned writerReasons ∧
    selected (run j.fed) = none := by
  have result := first emptyView noPattern
  dsimp only at result ⊢
  change click _ _ = .work (run raw) "a" (.act (.fitRow "initial") [] []) writerTrace at result
  have saved : store' (inputFor emptyView i₁.saved) noPattern =
      Function.update i₁.saved "a" (some writerTrace.saved) := by
    funext id
    by_cases id' : id = "a"
    · subst id
      rw [store',result,Function.update_self]
      have len : writerTrace.moves.length = 2 := by simpa using congrArg List.length writerAnswer.1
      simp only [storeAt,closeStore,plannedLength,len,show 2 ≤ 4 by decide,if_true,writerAnswer.2.1,Function.update_self]
      rw [TraceOn.saved,writerAnswer.2.1]
      exact congrArg some (persistedReturn _ _ _ (currentDrive noPattern plannedLength (LifecycleClick.resume x none) emptyView [] rfl))
    · rw [Function.update_of_ne id']
      apply others_untouched
      intro a
      rw [result]
      intro he; cases he; exact id' rfl
  have low : chance (read writerTrace.saved) = 2/11 := by
    rw [writerAnswer.2.2.2,read,returned]
    exact mismatch
  have fed : (inputFor emptyView (Function.update i₁.saved "a" (some writerTrace.saved))).fed =
      {raw with feasible := failedChance} := by
    simp [inputFor,ClickInputOn.fed,input3,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₁,raw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,show delivered writerTrace.saved = false by rw [writerAnswer.2.2.2]; exact LifecycleClick.freshOpen x ()]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,show WholeClickDelivered.pending writerTrace.saved = false by rw [writerAnswer.2.2.2]; rfl,
        SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    · funext id; by_cases eq : id = "a" <;> simp [eq,failedChance]
      exact Subtype.ext low
  rw [saved]
  have skip := noMission _ noPattern (show selected (run (inputFor emptyView (Function.update i₁.saved "a" (some writerTrace.saved))).fed) = none by rw [fed,failedPick])
  refine ⟨result,by simp [inputFor,input3],low,skip.1,skip.2,?_,by rw [fed,failedPick]⟩
  rw [writerAnswer.2.2.2,show LifecycleClick.resume x (some (LifecycleClick.appendReturn afterWriter writerReasons false)) =
    LifecycleClick.appendReturn afterWriter writerReasons false from rfl,returnPlan,writerReturned]

theorem writerNewText (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ x.text.contentHash) :
    let t := LifecycleClick.resume z (some writerTrace.saved)
    let v : LifecycleClick.View := ⟨"",z.text.contentHash,[]⟩
    LifecycleClick.offer v t (LifecycleStart.row z) = [.fitRow "initial"] ∧
    ¬ LifecycleClick.closed t "initial" v.textHash .write := by
  dsimp only
  rw [writerAnswer.2.2.2]
  simp [LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,LifecycleClick.closed,LifecycleClick.needsWrite,
    LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.appendReturn,
    afterWriter,pendingWrite,emptyView,asked,LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,h,Ne.symm h]

/-- The layer-one return still counts after a new text. A new reading
changes the menu on resumption, without erasing that return. -/
theorem writerChangedClick (z : LifecycleStart.StartInput) (h : z.text.contentHash ≠ x.text.contentHash) :
    let i := inputFor emptyView i₁.saved
    let j := inputFor emptyView (store' i noPattern)
    let k := {j with text := fun _ => z.text, view := fun _ => ⟨"",z.text.contentHash,[]⟩}
    click k noPattern = .noMission (run k.fed) ∧ store' k noPattern = k.saved ∧
    LifecycleClick.offer (k.view "a") (LifecycleClick.resume z (k.saved "a")) (LifecycleStart.row z) =
      [.fitRow "initial"] := by
  dsimp only
  have result := noWriterAgain
  dsimp only at result
  have pick := result.2.2.2.2.2.2
  let j := inputFor emptyView (store' (inputFor emptyView i₁.saved) noPattern)
  let k := {j with text := fun _ => z.text, view := fun _ => ⟨"",z.text.contentHash,[]⟩}
  have skip := noMission k noPattern pick
  refine ⟨skip.1,skip.2,?_⟩
  rw [result.2.1]
  exact (writerNewText z h).1

end WithoutResult

namespace Pair
open SelectionRunRecord.FeasibilityExample
open SelectionCascadeTrial (Admitted)
open DarkTower.AIF (Habit)

def bothFresh := {both with feasible := fun _ => fromSave (V := Unit) none, draw := some ⟨0⟩}
def start : ClickInput := {i₁ with raw := bothFresh}
abbrev m₂ := menu bothFresh pair

theorem length : N m₂ = 2 := by
  have e := congrArg List.length bothPairs
  rw [List.length_map] at e
  exact e
def ix (j : Fin 2) : I m₂ := ⟨j.val,j.isLt.trans_eq length.symm⟩
theorem index (i : I m₂) : ((pairs m₂).get i).2 = i.val + 1 := by
  have pairEq : (pairs m₂).map (fun u => (u.1.val,u.2)) = [(0,1),(0,2)] := bothPairs
  have e := congrArg (fun l => l[i.val]?) pairEq
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
  have bound : i.val < 2 := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 by omega with h|h <;> simp [h] at e ⊢ <;> exact e.2

theorem labelAt (r : Raw) (i : I m₂)
    (hr : r = {bothFresh with pending := r.pending, feasible := r.feasible})
    (q : ℝ) (read : ((menu r pair).reading (if i.val = 0 then "a" else "b",.inl "x")).map SelectionR1.belowMass = some q) :
    SelectionCascadeTrial.score (expand (menu r pair)) i = SelectionFeasibility.score preference
      (r.feasible (if i.val = 0 then "a" else "b")).val q .notYetEvaluated true 1 := by
  let m := menu r pair
  have pol := congrFun (SelectionRunRecord.Example.polEq pair pairShape) ((pairs m).get i).1
  have p : m.policies ((pairs m).get i).1 = SelectionBenefitScore.policy := by exact pol
  have t : ((pairs m).get i).2 = i.val+1 := by exact index i
  have shape' : SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated q =
      some (q,.notYetEvaluated,true,1) := by
    have e : firing SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} = {0} := by
      ext j; fin_cases j; decide
    simp [SelectionLumped.shape,e,SelectionBenefitScore.pat,SelectionBenefitScore.policy,interpret,mkPattern]
  rw [scoredBy,label,chanceAt]
  dsimp only
  rw [p,t,show m.C = preference from by rw [show m.C = r.C from rfl,hr]; rfl]
  have z : i.val < 2 := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 by omega with h|h
  · rw [h] at read ⊢
    rw [show m.link (0+1) = some ("a",.inl "x") from by rw [show m.link = (menu r pair).link from rfl,hr]; rfl]
    dsimp only
    rw [show initialTokens (m.facts (0+1)) = {SelectionGOverCascades.SelectionToken.ready} from rfl,
      show pickEnding m.focus m.rel (some ⟨0+1,0⟩) = .notYetEvaluated from by
        rw [show m.focus = r.focus from rfl,show m.rel = numbered r pair from rfl,hr]; rfl,
      show m.feasible (0+1) = r.feasible "a" from rfl]
    change evaluate preference ((m.reading ("a",.inl "x")).bind fun v =>
      shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated
        (SelectionR1.belowMass v)) (r.feasible "a").val = _
    cases e : m.reading ("a",.inl "x") with
    | none => simp [m,e] at read
    | some v => simp [m,e] at read; rw [Option.bind_some,read,shape']; rfl
  · rw [h] at read ⊢
    rw [show m.link (1+1) = some ("b",.inl "x") from by rw [show m.link = (menu r pair).link from rfl,hr]; rfl]
    dsimp only
    rw [show initialTokens (m.facts (1+1)) = {SelectionGOverCascades.SelectionToken.ready} from rfl,
      show pickEnding m.focus m.rel (some ⟨1+1,0⟩) = .notYetEvaluated from by
        rw [show m.focus = r.focus from rfl,show m.rel = numbered r pair from rfl,hr]; rfl,
      show m.feasible (1+1) = r.feasible "b" from rfl]
    change evaluate preference ((m.reading ("b",.inl "x")).bind fun v =>
      shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated
        (SelectionR1.belowMass v)) (r.feasible "b").val = _
    cases e : m.reading ("b",.inl "x") with
    | none => simp [m,e] at read
    | some v => simp [m,e] at read; rw [Option.bind_some,read,shape']; rfl

theorem first : selected (run start.fed) = some 1 := by
  change selected (run bothFresh) = _
  let m := m₂
  letI : NeZero (N m) := ⟨by rw [length]; decide⟩
  have hw : work m (code pair) ≤ bothFresh.budget := by
    rw [work, show (pairs m).length = 2 from length]
    decide +kernel
  have hs : SelectionRunRecord.stop bothFresh pair = .ok SelectionFeasibility.stop := (stops _).1
  rw [(finishValid _ _ (show dispose bothFresh = .ok pair from pairOk) (by decide +kernel) hs).1]
  change SelectionExpandedExplanation.chosen (liveRun m (code pair) bothFresh.β bothFresh.draw bothFresh.budget) = _
  rw [sameWithin _ _ _ _ _ hw hs]
  obtain ⟨g,eq,lo⟩ := freshWins
  rw [initial] at eq
  have scores (i : I m) : SelectionCascadeTrial.score (expand m) i = some (.ok g) := by
    rw [labelAt bothFresh i rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (by split <;> rfl)]
    change SelectionFeasibility.one (fromSave (V := Unit) none).val = _
    rw [noSave]
    exact eq
  have ok : Admitted (expand m) := fun i => ⟨g,scores i⟩
  let E := Habit.uniform (DarkTower.AIF.Policy (Fin (N m)) 1)
  have win (i : I m) : SelectionDecision.eligible (expand m) SelectionFeasibility.stop i := ⟨by rw [forced]; rfl,g,scores i,lo⟩
  have top : Finset.univ.filter (SelectionDecision.best (expand m) ok E bothFresh.β SelectionFeasibility.stop) = Finset.univ := by
    ext i
    refine iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,win i,fun j _ => ?_⟩) (Finset.mem_univ _)
    rw [SelectionCascadeTrial.taskMass _ _ _ _ _ scores,SelectionCascadeTrial.taskMass _ _ _ _ _ scores]
    rfl
  have tie : SelectionDecision.tied (expand m) (keys m) ok E bothFresh.β SelectionFeasibility.stop =
      {SelectionDecision.Example.a,SelectionDecision.Example.b} := by
    rw [SelectionDecision.tied,top]
    have all : (Finset.univ : Finset (I m)) = {ix 0,ix 1} := by
      ext i
      have bound : i.val < 2 := i.isLt.trans_eq length
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,ix]
      change True ↔ i.val = 0 ∨ i.val = 1
      exact iff_of_true trivial (by omega)
    rw [all,Finset.image_insert,Finset.image_singleton]
    have key (j : Fin 2) : SelectionDecision.key (expand m) (keys m) (ix j) =
        if j = 0 then SelectionDecision.Example.a else SelectionDecision.Example.b := by
      unfold SelectionDecision.key
      rw [forced,show ((pairs m).get (ix j)).2 = j.val + 1 from index (ix j)]
      have pol := congrFun (SelectionRunRecord.Example.polEq pair pairShape) ((pairs m).get (ix j)).1
      have patterns : ((expand m).policies (ix j)).patterns = SelectionBenefitScore.policy.patterns := congrArg (·.patterns) pol
      change toLex (some (j.val+1),SelectionDecision.code ((expand m).policies (ix j))) = _
      unfold SelectionDecision.code
      rw [patterns]
      fin_cases j <;> rfl
    rw [key,key]
    rfl
  rw [SelectionDecision.run,dif_neg (NeZero.ne (N m)),dif_pos ok,SelectionDecision.decide,
    if_neg (show (expand m).field ≠ [] from List.cons_ne_nil _ _),if_neg (not_not.mpr ⟨ix 0,win _⟩),tie,
    show bothFresh.draw = some ⟨0⟩ from rfl,SelectionDecision.Example.draws.1]
  rfl

def next (s : Saved) := {start with saved := Function.update start.saved "a" (some s)}
def nextRaw (s : Saved) := {bothFresh with
  pending := fun id => id == "a" && WholeClickDelivered.pending s
  feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Unit) none}

theorem second (s : Saved) (h : (next s).fed = nextRaw s) (obs : readings s = [.recordedMismatch])
    (q : ℝ) (read : ((menu (nextRaw s) pair).reading ("a",.inl "x")).map SelectionR1.belowMass = some q)
    (hq : 0 ≤ q ∧ q ≤ 1) : selected (run (next s).fed) = some 2 := by
  rw [h]
  obtain ⟨g,good,lo⟩ := freshWins
  obtain ⟨b,bad,hi⟩ := failedAny q hq .notYetEvaluated (by decide)
  rw [initial] at good
  rw [mismatch] at bad
  let r := nextRaw s
  let m := menu r pair
  have ok (i : I m) : SelectionCascadeTrial.score (expand m) i = some (.ok (if i.val = 0 then b else g)) := by
    by_cases z : i.val = 0
    · rw [if_pos z,labelAt r i rfl q (by rw [if_pos z]; exact read),if_pos z]
      have p : (r.feasible "a").val = 2/11 := by
        change chance (belief (readings s)) = _
        rw [obs,mismatch]
      rw [p]
      exact bad
    · rw [if_neg z,labelAt r i rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (by rw [if_neg z]; rfl),if_neg z]
      change SelectionFeasibility.one (fromSave (V := Unit) none).val = _
      rw [noSave]
      exact good
  have hw : work m (code pair) ≤ r.budget := by
    change work m₂ (code pair) ≤ bothFresh.budget
    rw [work, show (pairs m₂).length = 2 from length]
    decide +kernel
  have result := SelectionRunRecord.FeasibilityExample.outcome r pair pairOk (show SelectionRunRecord.failure both pair = none by decide +kernel) rfl hw (List.cons_ne_nil _ _)
    (by rw [show N m = 2 from length]; decide) _ ok
  rcases result with ⟨lo',_⟩ | ⟨j,lt,_,_,eq⟩ | ⟨j,k,ne,eq⟩
  · have hh := lo' (ix 1)
    exact (lo.not_ge hh).elim
  · have z : j.val ≠ 0 := by intro e; rw [if_pos e] at lt; exact hi.not_gt lt
    have bound := j.isLt.trans_eq length
    rw [eq,atPair,show ((pairs (menu r pair)).get j).2 = j.val + 1 from index j,show j.val = 1 by omega]
  · have hj := j.isLt.trans_eq length
    have hk := k.isLt.trans_eq length
    have diff : j.val ≠ k.val := fun e => ne (Fin.ext e)
    split at eq <;> split at eq
    · omega
    · exact ((lo.trans hi).ne eq.symm).elim
    · exact ((lo.trans hi).ne eq).elim
    · omega

theorem startAt (s : Saved) (h : LifecycleClick.resume x (start.saved "a") = s)
    (id : s.mission.entry.id = "a") :
    decide start = .work (run start.fed) 1 (row "a" true) x s (fixtureView "a")
      (plan s (fixtureView "a") []) := by
  have found : lookup start 1 = some (row "a" true) := by
    rw [lookup,show dispose start.fed = .ok pair from pairOk]
    rfl
  unfold WholeClick.decide
  dsimp only
  rw [first]
  dsimp only
  rw [found]
  dsimp only
  change (if (LifecycleClick.resume x (start.saved "a")).mission.entry.id ≠ "a" then Decision.error (run start.fed) (.wrongSavedId "a")
    else Decision.work (run start.fed) 1 (row "a" true) x (LifecycleClick.resume x (start.saved "a"))
      (fixtureView "a") (plan (LifecycleClick.resume x (start.saved "a")) (fixtureView "a") [])) = _
  rw [h,id]
  simp

theorem failedFirst :
    store' start misses "a" = some (LifecycleClick.appendReturn tried reason true) := by
  have d := startAt (LifecycleClick.resume x none) rfl rfl
  have e := handoff (fun _ => none) rfl (LifecycleClick.resume x none) rfl rfl
  have t := repeatedReturn.1
  rw [store',click,i₁,e] at t
  rw [store',click,d]
  change storeAt i₁.saved (WholeClick.complete (Decision.work (run start.fed) 1 (row "a" true) x
    (LifecycleClick.resume x none) (fixtureView "a") (plan (LifecycleClick.resume x none) (fixtureView "a") []))
    misses (startIssue i₁)) plannedLength "a" = _
  rw [WholeClick.complete] at t
  exact t

theorem afterFailure :
    let s := LifecycleClick.appendReturn tried reason true
    store' start misses "a" = some s ∧ selected (run (next s).fed) = some 2 := by
  refine ⟨failedFirst,second _ ?_ SelectionFeasibility.Example.failedOnce.2.1 (5/7) ?_ (by norm_num)⟩
  · have openRow : LifecycleClick.delivered (LifecycleClick.appendReturn tried reason true) = false := by
      rw [tried,WholeClick.Example.bad,(LifecycleClick.run_failed_fill x q).1]
      simp [LifecycleClick.appendReturn,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
    simp [next,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      start,i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
      row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,nextRaw,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq]
    · funext id; by_cases eq : id = "a" <;> simp [eq]
  · let r := nextRaw (LifecycleClick.appendReturn tried reason true)
    change ((SelectionMissionEvidence.readFor r.store (obs r) r.A
      r.promised "a" (.single "x")).toOption.bind SelectionMissionReading.Read.belief).map SelectionR1.belowMass = _
    have pending : WholeClickDelivered.pending (LifecycleClick.appendReturn tried reason true) = true := by
      rw [tried,WholeClick.Example.bad,(LifecycleClick.run_failed_fill x q).1]
      rfl
    have os : obs r "a" = [true] := by
      simp [r,nextRaw,obs,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,reports,own,pending,SelectionRunRecord.names]
    rw [show r.A = R1ThreeAxesWitness.pendingReading from rfl,
      SelectionMissionEvidence.singlePending _ _ _ _ _ os rfl rfl]
    simp [SelectionMissionReading.pendingQ]

def operator := SituatedMove.Example.operator x
def causes : LifecycleClick.ReturnReasons := [("initial",[.operator])]
def blocked := {start with saved := Function.update start.saved "a" (some operator)}
def closed := LifecycleClick.appendReturn operator causes false

theorem afterOperator :
    store' blocked replies "a" = some closed ∧ selected (run (next closed).fed) = some 2 := by
  have d : decide blocked = .work (run bothFresh) 1 (row "a" true) x operator (fixtureView "a")
      (.returned causes) := by
    have fed : blocked.fed = start.fed := by
      have openRow : LifecycleClick.delivered operator = false := by
        simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
          LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,
          LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,blocked,start,
        i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq] <;> rfl
    have found : lookup blocked 1 = some (row "a" true) := by
      rw [lookup,fed,show dispose start.fed = .ok pair from pairOk]; rfl
    have h : LifecycleClick.refresh x operator = operator := by
      apply LifecycleClick.refreshSame
      simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start]
    unfold WholeClick.decide
    dsimp only
    rw [fed,first]
    dsimp only
    rw [found]
    dsimp only
    change (if (LifecycleClick.refresh x operator).mission.entry.id ≠ "a" then Decision.error (run bothFresh) (.wrongSavedId "a")
      else Decision.work (run bothFresh) 1 (row "a" true) x (LifecycleClick.refresh x operator)
        (fixtureView "a") (plan (LifecycleClick.refresh x operator) (fixtureView "a") [])) = _
    rw [h,show plan operator (fixtureView "a") [] = .returned causes from
      SituatedMove.Example.onlyOperator x (by decide)]
    rfl
  refine ⟨by rw [store',click,d,WholeClick.complete]; simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,show blocked.fuel = none from rfl,show plan operator (fixtureView "a") [] = .returned causes from SituatedMove.Example.onlyOperator x (by decide)]; rfl,?_⟩
  apply second closed ?_ rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) rfl (by rw [SelectionMissionReading.priorQ]; norm_num)
  have openRow : LifecycleClick.delivered operator = false := by
    simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
      LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,
      LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  simp [next,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    start,i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
    row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,nextRaw,show LifecycleClick.delivered closed = false from openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq]
  · funext id; by_cases eq : id = "a" <;> simp [eq]

end Pair

namespace OpenRow
open WholeClick.Example.TwoFacts (view other)
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def op := {row x with hole := {(row x).hole with resolver := .operator}}
def start : SavedOn Bool := {WholeClick.Example.TwoFacts.initial with mission := {WholeClick.Example.TwoFacts.initial.mission with rows := [op,other]}}
def action := Action.attemptFill "other"
def pass := WholeClick.Example.TwoFacts.reply start view action
def rejection : EntryOn Bool := .rejected action .wrongAction .nothing
def before (n : ℕ) := {start with trail := List.replicate n rejection}
def reply : ReplyOn Bool := fun s _ _ => if s.trail.length < 3 then .nothing else pass
def finish := (step (before 3) view action pass).after
def ds : LifecycleClick.ReturnReasons := [("initial",[.operator])]
def immediate := LifecycleClick.appendReturn finish ds false
def worked := LifecycleClick.appendReturn finish ds true
def input (s : SavedOn Bool) : ClickInputOn Bool :=
  {WholeClick.Example.TwoFacts.input with saved := fun id => if id = "a" then some s else none}

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission Bool (SelectionMissionReading.Key String))
    (r : LifecycleHoleRows.Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem choose (n : ℕ) : plan (before n) view [] = .act action [] [] := by
  refine fillPlan _ _ _ _ ?_ ?_ rfl rfl ?_
  · simp [delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · simp [actions,LifecycleClick.menu,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    intro r hr
    simp [before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,LifecycleClick.freshFor] at hr
    rcases hr with rfl|rfl
    · rintro (h|h)
      · exact h.2.1.2.1 rfl
      · exact h.1.2.1 rfl
    · rintro (h|h)
      · have rowEq := h.1.2.2.1
        contradiction
      · simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,before,start,other,row,rejection] at h

theorem done : delivered finish = false ∧ plan finish view [] = .returned ds := by
  let b := {LifecycleHoleContext.fill other with belief := some (9/10)}
  have eq : finish.mission = {start.mission with rows := [op,b]} := by
    simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,
      LifecycleClick.writeFill,before,rejection,start,op,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,canFill,Available,
      LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    norm_num
  have openRow : delivered finish = false := by
    simp [delivered,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  have menu : actions view finish = {.stop} := by
    simp [actions,LifecycleClick.menu,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleHoleWork.CanWork,canFill,Available]
  have no : SituatedMove.names view finish = [] := by
    cases e : SituatedMove.names view finish with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [e]; simp)
      rcases k with ⟨i,k⟩
      simp [menu] at m
  have table : SituatedMove.catalogue view finish [] = .inr [] := by rw [SituatedMove.catalogue,no]; rfl
  refine ⟨openRow,?_⟩
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow table,SituatedMove.returning _ _ _ _ openRow (.inl menu) (by simp [menu]) (by
    apply SituatedNextMove.noExtra
    intro r hr
    rw [eq] at hr
    simp at hr
    rcases hr with rfl|rfl
    · simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,canFill,op,row,
        LifecycleHoleWork.CanWork]
    · simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,
        canFill,b,other,row,LifecycleHoleContext.fill])]
  have lack : ¬ SituatedMove.lackingList finish op := by
    rintro ⟨_,c,h⟩
    apply h.2.2.2.2.elim <;> intro ex <;> apply ex
    all_goals simp [LifecycleClick.narrow,LifecycleClick.inHandParts,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,
      LifecycleClick.apply,LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision,rejection]
  simp [SituatedMove.reasons,SituatedMove.why,ds,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,waitingNeed,canFill]
  have noWords : SituatedMove.given finish op = [] := by
    simp [SituatedMove.given,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,
      LifecycleClick.apply,LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision,rejection,LifecycleSplit.restoreCompleted]
  simp [op,row,div_eq_mul_inv] at lack noWords
  simp [lack,noWords]

theorem pick (s : SavedOn Bool) (chosen : selected (run (input s).fed) = some 1)
    (accountOk : dispose (input s).fed = .ok account) (same : LifecycleClick.refresh x s = s)
    (id : s.mission.entry.id = "a") :
    decide (input s) = .work (run (input s).fed) 1 SelectionMissionField.Example.a x (clearChances s) view (plan (clearChances s) view []) := by
  have found : lookup (input s) 1 = some SelectionMissionField.Example.a := by rw [lookup,accountOk]; rfl
  unfold WholeClick.decide
  dsimp only
  rw [chosen]
  dsimp only
  rw [found]
  dsimp only
  change (if (clearChances (LifecycleClick.refresh x s)).mission.entry.id ≠ "a" then _
    else DecisionOn.work (run (input s).fed) 1 SelectionMissionField.Example.a x (clearChances (LifecycleClick.refresh x s))
      view (plan (clearChances (LifecycleClick.refresh x s)) view [])) = _
  rw [same,if_neg (not_not.mpr (show (clearChances s).mission.entry.id = "a" from id))]

theorem starts (n : ℕ) :
    decide (input (before n)) = .work (run (input (before n)).fed) 1 SelectionMissionField.Example.a x
      (before n) view (.act action [] []) := by
  have fed : (input (before n)).fed = raw := by
    have quiet : WholeClickDelivered.pending (before n) = false := by
      simp [WholeClickDelivered.pending,before,LifecycleClick.judgments,rejection]
    have openRow : delivered (before n) = false := by
      simp [delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,WholeClick.Example.TwoFacts.input,
      raw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,quiet]
    · funext id; by_cases eq : id = "a" <;> simp [eq]
      all_goals apply Subtype.ext
      · rw [noSave]; exact (empty (before n) (by simp [before,rejection,observation])).2
      · rfl
  rw [pick _ (by rw [fed]; exact result3.1.1) (by rw [fed]; exact disposed3)
    (LifecycleClick.refreshSame _ _ (by simp [before,start,op,WholeClick.Example.TwoFacts.initial,other,row])) rfl,clearChancesClean _ (by rfl),choose]

theorem rejected (n : ℕ) (h : n < 3) (k : ℕ) :
    let t := drive reply k (before (n+1)) view
    drive reply (k+1) (before n) view =
      {t with moves := step (before n) view action .nothing :: t.moves, ending := t.ending.advance} := by
  have a : reply (before n) view action = .nothing := by simp [reply,before,h]
  have next : (step (before n) view action .nothing).after = before (n+1) := by
    simp [step,SituatedMove.step,LifecycleClick.unanswered,action,before,rejection,List.replicate_succ']
  rw [driveStepDefault,choose]
  simp only [performed,a,next,show (SituatedMove.step view (before n) action .nothing).2 = view from rfl,
    show extend [] (before n) view action .nothing = [] from rfl]

theorem passStep (k : ℕ) :
    let t := drive reply k finish view
    drive reply (k+1) (before 3) view =
      {t with moves := step (before 3) view action pass :: t.moves, ending := t.ending.advance} := by
  rw [driveStepDefault,choose]
  simp only [performed,show reply (before 3) view action = pass from rfl,show (step (before 3) view action pass).after = finish from rfl,
    show (SituatedMove.step view (before 3) action pass).2 = view from rfl,
    show extend [] (before 3) view action pass = [] from rfl]

theorem outcome :
    let t := drive reply 4 (before 0) view
    t.ending = .lengthReached 4 ∧ t.last = finish ∧
    store' (input (before 0)) reply "a" = some (LifecycleClick.appendPassive finish (.lengthReached 4 false true)) ∧
    store' (input (before 3)) reply "a" = some worked := by
  rw [store',click,starts,store',click,starts]
  have holds : (step (before 3) view action pass).heldResult = true := by
    unfold MoveOn.heldResult
    simp [step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,
      LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision,rejection,List.replicate_succ]
  simp only [WholeClick.complete,activeTablesOff,show plannedLength = 4 from rfl,show (input (before 0)).fuel = none from rfl,show (input (before 0)).frame = none from rfl,show (input (before 3)).fuel = none from rfl,show (input (before 3)).frame = none from rfl,show (input (before 0)).costs = LifecycleCostLearning.initial from rfl,show (input (before 3)).costs = LifecycleCostLearning.initial from rfl,
    show (input (before 0)).preferences = LifecyclePreferenceTable.initial from rfl,
    show (input (before 3)).preferences = LifecyclePreferenceTable.initial from rfl]
  rw [rejected 0 (by decide) 3,rejected 1 (by decide) 2,rejected 2 (by decide) 1,passStep 0,passStep 3]
  simp only [driveStepDefault,driveZero,done.1,done.2]
  refine ⟨rfl,trivial,?_,?_⟩ <;>
    simp [storeAt,closeStore,TraceOn.saved,TraceOn.lengthEntry,TraceOn.left,MoveOn.created,MoveOn.typed,step,
      action,Ending.advance,worked,show SelectionMissionField.Example.a.id = "a" from rfl]
  · have prior : previousBare finish.trail.reverse = false := by
      simp [finish,previousBare,before,rejection,step,action,pass,WholeClick.Example.TwoFacts.reply,
        SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,start,op,WholeClick.Example.TwoFacts.initial,
        other,row,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
        LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision]
    rw [prior,persistedPassive _ _ (show finish.current = none by rw [finish,stepCurrent]; rfl)]
    exact congrArg (fun b => LifecycleClick.appendPassive finish (.lengthReached 4 false b)) holds
  · rw [persistedReturn _ _ _ (show finish.current = none by rw [finish,stepCurrent]; rfl)]
    exact congrArg (LifecycleClick.appendReturn finish ds) holds

theorem values :
    readings finish = [.passingWitness] ∧ readings worked = [.passingWitness] ∧
    readings immediate = [.passingWitness,.recordedMismatch] ∧
    chance (read worked) = 18/19 ∧ chance (read immediate) = 2/3 ∧ worked ≠ immediate := by
  have h : readings finish = [.passingWitness] := by
    simp [readings,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,scan,observation,rejection,List.replicate_succ,keep]
  have a : readings worked = [.passingWitness] := by rw [worked,returned,h]; rfl
  have b : readings immediate = [.passingWitness,.recordedMismatch] := by rw [immediate,returned,h]; rfl
  refine ⟨h,a,b,?_,?_,fun e => by rw [e,b] at a; cases a⟩
  · rw [read,a,change,SelectionFeasibility.initial]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  · rw [read,b,change,mismatch]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]

def scorePass :=
  SelectionFeasibility.stop + ((18/19)*(3/5)*Real.log ((18/19)*(3/5)*(3/11)) +
    (18/19)*(2/5)*Real.log ((18/19)*(2/5)*3) +
    (1/19)*Real.log (10/19) - 1/4)

theorem passScore : SelectionFeasibility.score preference (18/19) (3/5) .focused true 1 =
    some (.ok scorePass) ∧ scorePass < SelectionFeasibility.stop := by
  constructor
  · rw [admissible,endings]
    simp (disch := decide) [forecast,mix,predictMass,CascadeEFE.klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
      CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,CTauClassPreference.terminalPreference]
    norm_num
    unfold scorePass SelectionFeasibility.stop
    have t : 0 < (22 + nowhere)/3 := by norm_num [nowhere]
    rw [show (6021:ℝ)/5225 = (18/19)*(3/5)*(3/11)*((22 + nowhere)/3) by norm_num [nowhere],
      show (4014:ℝ)/475 = (18/19)*(2/5)*3*((22 + nowhere)/3) by norm_num [nowhere],
      show (223:ℝ)/57 = (10/19)*((22 + nowhere)/3) by norm_num [nowhere],
      Real.log_mul (by norm_num) t.ne',Real.log_mul (by norm_num) t.ne',Real.log_mul (by norm_num) t.ne']
    ring
  · unfold scorePass
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (18/19)*(3/5)*(3/11)),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (18/19)*(2/5)*3),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/19)]

def withChance (s : SavedOn Bool) := {raw with feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Bool) none}

theorem fed (s : SavedOn Bool) (quiet : WholeClickDelivered.pending s = false)
    (openRow : delivered s = false) : (input s).fed = withChance s := by
  simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,WholeClick.Example.TwoFacts.input,
    raw,withChance,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
    show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq,quiet]
  · funext id; by_cases eq : id = "a" <;> simp [eq]

theorem selectedAt (s : SavedOn Bool) (quiet : WholeClickDelivered.pending s = false)
    (openRow : delivered s = false) (g : ℝ)
    (e : SelectionFeasibility.score preference (chance (read s)) (3/5) .focused true 1 = some (.ok g)) :
    selected (run (input s).fed) = if g < SelectionFeasibility.stop then some 1 else none := by
  rw [fed s quiet openRow]
  apply solePick (withChance s) (show dispose (withChance s) = .ok account from disposed3) (show SelectionRunRecord.failure raw account = none by decide +kernel) rfl cost3.le pairs3
  intro i
  rw [scoredBy,label,chanceAt]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × R20Step.Target => (z.1.val,z.2)) (List.get_mem (pairs m) i)
  rw [pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get i).1
  dsimp only
  let u := menu (withChance s) account
  rw [show u.policies ((pairs u).get i).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get i).2 = 1 from (Prod.mk.inj h).2]
  change SelectionFeasibility.score preference (chance (read s)) (SelectionR1.belowMass R1ThreeAxesWitness.uniform)
    .focused true 1 = _
  rw [SelectionMissionReading.priorQ]
  exact e

/- The original endpoint save already includes a pass on the other
row and a report of failure on the open row. The open row still scores
at one, but the same receipt is refused at each of the four attempts.
The length ending now counts, and the next click selects nothing. -/
namespace Endpoint
open WholeClick.Example.TwoFacts (first)
open LifecycleClick (workerHistory needsWrite)

def rowOne := {first with belief := some (1:ℚ)}
def rowDone := {LifecycleHoleContext.fill other with belief := some (9/10)}
def stateAt (l : List (EntryOn Bool)) : SavedOn Bool :=
  ⟨{WholeClick.Example.TwoFacts.initial.mission with rows := [rowOne,rowDone]},l,[],none⟩
def a := Action.attemptFill "initial"
def v : VerdictOn Bool := .notDone "initial" q "worker" "blocked" "same"
def tell : ReplyOn Bool := fun _ _ _ => v
def fail : EntryOn Bool := .notDone "initial" q "worker" "blocked" "same" 1 1 [] x.text.contentHash
def passEntry : EntryOn Bool := .fill "Show the other fact"
  {LifecycleClick.evidence .passingWitness with holeId := "other"} (1/2) (9/10)
def refused : EntryOn Bool := .rejected a .reusedReceipt (.notDone "initial" q "worker" "blocked" "same")

theorem openRow (l : List (EntryOn Bool)) : delivered (stateAt l) = false := by
  simp [delivered,settled,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
    WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,row]

theorem chosen (l : List (EntryOn Bool)) (extra : SituatedNextMove.extra view (stateAt l) = [.inl "initial"]) :
    plan (stateAt l) view [] = .act a [] [] := by
  have one : actions view (stateAt l) = {a,.stop} := by
    simp [actions,LifecycleClick.menu,settled,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
      WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,row,
      LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons,a]
    exact Finset.pair_comm _ _
  have mem : "initial" ∈ SituatedHandOver.attempts view (stateAt l) :=
    (SituatedHandOver.offered _ _ _).mpr ⟨by simp [one,a],
      LifecycleClick.monotoneWin (by norm_num : (1:ℚ)/2 ≤ 1) LifecycleClick.winsHalf⟩
  have work : SituatedHandOver.attempts view (stateAt l) = {"initial"} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun h => by have m := ((SituatedHandOver.offered _ _ _).mp h).1; simpa [one,a] using m,
      fun h => h ▸ mem⟩
  apply (reportedPlan _ _ _ _ _ (openRow l) (.inl one) work extra (by
    simp [SituatedHandOver.free,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,row,Filled])).2
  apply endpointChoice _ _ _ rfl rfl
  · simp [LifecycleClick.finish,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
      WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,Filled,row]
    ext; simp
  · simp [SituatedMissionTrial.wanted,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
      WholeClick.Example.TwoFacts.initial,row]

theorem asks (l : List (EntryOn Bool)) (h : ∀ e ∈ l, e = refused) :
    SituatedNextMove.extra view (stateAt (passEntry :: fail :: l)) = [.inl "initial"] := by
  have shape : l = List.replicate l.length refused := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.length_cons,List.replicate_succ,h _ List.mem_cons_self,← ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]
  have noWrite (n : ℕ) : needsWrite "initial" view.textHash (List.replicate n refused ++ [fail,passEntry]) = false := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append]; exact ih
  have noDraft (n : ℕ) :
      LifecycleSplit.pending view (stateAt (passEntry :: fail :: List.replicate n refused)) "initial" = [] := by
    unfold LifecycleSplit.pending
    simp [stateAt,List.flatMap_replicate,passEntry,fail,refused]
  have history (n : ℕ) :
      fail ∈ workerHistory (stateAt (passEntry :: fail :: List.replicate n refused)) rowOne := by
    have h (f : EntryOn Bool → Bool) (a : f refused = true) (b : f fail = true) (c : f passEntry = true) :
        fail ∈ (List.replicate n refused ++ [fail,passEntry]).takeWhile f := by
      induction n with
      | zero => simp [b,c]
      | succ n ih =>
        rw [List.replicate_succ,List.cons_append,List.takeWhile_cons,a,if_pos rfl]
        exact List.mem_cons_of_mem _ ih
    unfold workerHistory
    rw [show rowOne.hole.typing = .typed q from rfl]
    simp only [stateAt,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append]
    apply List.mem_filter.mpr
    refine ⟨List.mem_reverse.mpr ?_,rfl⟩
    apply h <;> rfl
  rw [shape]
  have ready : LifecycleSplit.askNow view (stateAt (passEntry :: fail :: List.replicate l.length refused)) rowOne := by
      refine ⟨.inr ⟨?_,?_,rfl,?_,.inl ⟨"initial",q,"worker","blocked","same",1,1,[],history _⟩⟩,noDraft _,?_,?_⟩
      · simp [canFill,Available,waitingNeed,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,met,assumed,
          WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
          Filled,row]
        exact .inl (LifecyclePlanBoundary.creditRule _ _ ⟨rfl,_,rfl⟩ (by simp [LifecyclePlanBoundary.supports]))
      · simp [settled,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
          WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,Filled,Finset.subset_iff,row]
      · simp [LifecycleClick.finish,stateAt,rowOne,first,rowDone,other,LifecycleHoleContext.fill,
          WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,Filled,row]
        exact ⟨true,by simp⟩
      · simp only [stateAt,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append]
        exact noWrite _
      · simp [LifecycleClick.closed,stateAt,passEntry,fail,refused]
  have done : ¬LifecycleSplit.canAsk view (stateAt (passEntry :: fail :: List.replicate l.length refused)) rowDone := by
    rintro (a|a)
    · cases a.1.2.2.1
    · obtain ⟨_,e⟩ := a.1.2.2.2.1
      contradiction
  unfold SituatedNextMove.extra
  rw [show (stateAt (passEntry :: fail :: List.replicate l.length refused)).mission.rows = [rowOne,rowDone] from rfl]
  have no : ¬ LifecycleSplit.askNow view (stateAt (passEntry :: fail :: List.replicate l.length refused)) rowDone := fun e => done e.1
  rw [List.flatMap_cons,if_pos ready,List.flatMap_cons,if_neg no,if_neg (fun h => done h.1)]
  rfl

theorem onceMore (l : List (EntryOn Bool)) :
    (step (stateAt (passEntry :: fail :: l)) view a v).after = stateAt (passEntry :: fail :: (l ++ [refused])) := by
  change LifecycleClick.apply view (stateAt (passEntry :: fail :: l)) a v = _
  rw [a,v,LifecycleClick.repeatReport _ _ _ _ _ _ _ _ rfl]
  rfl

theorem repeated (l : List (EntryOn Bool)) (n : ℕ) (h : ∀ e ∈ l, e = refused) :
    let t := drive tell n (stateAt (passEntry :: fail :: l)) view
    t.moves.map MoveOn.action = List.replicate n a ∧
    t.last = stateAt (passEntry :: fail :: (l ++ List.replicate n refused)) ∧ t.ending = .lengthReached n ∧
    t.moves.any MoveOn.typed = false ∧ t.moves.any MoveOn.heldResult = false ∧
    t.moves.flatMap MoveOn.created = [] := by
  induction n generalizing l with
  | zero => simp [drive,openRow]
  | succ n ih =>
    have held : (step (stateAt (passEntry :: fail :: l)) view a v).heldResult = false := by
      rw [MoveOn.heldResult,onceMore]
      dsimp only [step,stateAt]
      rw [← List.cons_append,← List.cons_append,List.getLast?_concat]; rfl
    rw [driveStepDefault,chosen _ (asks _ h)]
    dsimp only [performed]
    simp only [show tell (stateAt (passEntry :: fail :: l)) view a = v from rfl,onceMore,
      show (SituatedMove.step view (stateAt (passEntry :: fail :: l)) a v).2 = view from rfl,
      show extend [] (stateAt (passEntry :: fail :: l)) view a v = [] from rfl]
    obtain ⟨moves,save,ending,typed,result,created⟩ := ih (l ++ [refused]) (by simp; exact fun e m => m.elim (h e) id)
    simp only [List.map_cons,moves,List.replicate_succ,save,ending,List.any_cons,typed,result,
      List.flatMap_cons,created,held,Ending.advance,List.append_assoc,List.singleton_append]
    repeat' constructor

def seed := stateAt [passEntry,fail]
def finish := stateAt ([passEntry,fail] ++ List.replicate 4 refused)
def ended := LifecycleClick.appendPassive finish (.lengthReached 4 false false)
def next := {input seed with saved := store' (input seed) tell}

theorem dropped :
    let t := drive tell 4 seed view
    click (input seed) tell = .work (run (input seed).fed) "a" (.act a [] []) t ∧
    t.ending = .lengthReached 4 ∧ t.saved = ended ∧
    store' (input seed) tell "a" = some ended ∧
    chance (read seed) = 2/3 ∧ chance (read ended) = 2/11 ∧
    click next tell = .noMission (run next.fed) ∧ store' next tell = next.saved := by
  have no : WholeClickDelivered.pending seed = false := by
    simp [seed,stateAt,WholeClickDelivered.pending,LifecycleClick.judgments,passEntry,fail]
  have prior : chance (read seed) = 2/3 := by
    rw [read,show readings seed = [.passingWitness,.recordedMismatch] from rfl]
    rw [← values.2.2.1]
    exact values.2.2.2.2.1
  have chosenNow : selected (run (input seed).fed) = some 1 := by
    apply (selectedAt _ no (openRow _) (focusScore (3/5)) (by
      rw [prior]; exact focusValue _ (by norm_num) (by norm_num))).trans
    exact if_pos (focusWins _ le_rfl (by norm_num))
  have p := pick seed chosenNow (by rw [fed _ no (openRow _)]; exact disposed3)
    (LifecycleClick.refreshSame _ _ (by simp [seed,stateAt,rowOne,first,rowDone,other,row,
      LifecycleHoleContext.fill])) rfl
  have d := repeated [] 4 (by simp)
  dsimp only at d
  let t := drive tell 4 seed view
  have len : t.moves.length = 4 := by simpa [t,seed] using congrArg List.length d.1
  have ending : t.saved = ended := by
    unfold t seed
    simp only [TraceOn.saved,d.2.2.1,TraceOn.lengthEntry,TraceOn.left]
    rw [d.2.2.2.2.2,d.2.1,d.2.2.2.1,d.2.2.2.2.1]
    rfl
  have work : click (input seed) tell = .work (run (input seed).fed) "a" (.act a [] []) t := by
    rw [click,p,clearChancesClean _ (by rfl),show plan seed view [] = .act a [] [] from chosen _ (asks [] (by simp)),
      WholeClick.complete,show startIssue (input seed) SelectionMissionField.Example.a.id = some .noList from rfl,
      ← driveIssue tell plannedLength seed view]
    rfl
  have saved : store' (input seed) tell "a" = some ended := by
    rw [store',work]
    simp only [storeAt,closeStore,show plannedLength = 4 from rfl,len,le_refl,
      if_true,List.take_of_length_le len.le,show t.ending = .lengthReached 4 from d.2.2.1,
      Function.update_self]
    rw [ending]
    rfl
  have after : chance (read ended) = 2/11 := by
    have order' : List.Perm [LifecycleTurn.ObservationValue.passingWitness,.recordedMismatch,.recordedMismatch]
        [.recordedMismatch,.passingWitness,.recordedMismatch] := List.Perm.swap _ _ _
    rw [read,show readings ended = [.passingWitness,.recordedMismatch,.recordedMismatch] from rfl,
      order order',change,show chance (belief [.passingWitness,.recordedMismatch]) = 2/3 from prior]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,
      LifecycleTurn.instrumentLikelihood,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  refine ⟨work,d.2.2.1,ending,saved,prior,after,?_⟩
  have eq : next.saved = (input ended).saved := by
    funext id
    by_cases h : id = "a"
    · subst id; exact saved
    · rw [show (input ended).saved id = (input seed).saved id from by simp [input,WholeClick.Example.TwoFacts.input,h]]
      apply others_untouched
      intro a
      rw [work]
      intro he; cases he; exact h rfl
  unfold next
  rw [show store' (input seed) tell = (input ended).saved from eq]
  change click (input ended) _ = _ ∧ store' (input ended) _ = _
  apply noMission
  obtain ⟨g,score,hi⟩ := failedAny (3/5) (by norm_num) .focused (by decide)
  rw [mismatch,← after] at score
  refine (selectedAt _ ?_ ?_ g score).trans (if_neg hi.not_gt)
  · simp [ended,finish,LifecycleClick.appendPassive,WholeClickDelivered.pending,stateAt,
      LifecycleClick.judgments,passEntry,fail,refused]
  · exact openRow _

theorem onceOnly :
    let s := stateAt [passEntry]
    let t := (step s view a v).after
    t = seed ∧ (step t view a v).after = stateAt [passEntry,fail,refused] ∧
    (step t view a v).heldResult = false := by
  have first : (step (stateAt [passEntry]) view a v).after = seed := by
    simp [step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,a,v,fail,stateAt,seed,
      passEntry,rowOne,first,rowDone,other,LifecycleHoleContext.fill,WholeClick.Example.TwoFacts.initial,
      LifecycleClick.fresh,LifecycleClick.freshFor,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons,
      settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,row,
      LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
    norm_num
  dsimp only
  rw [first]
  exact ⟨rfl,onceMore [],rfl⟩

end Endpoint

namespace Reject
def unanswered : ReplyOn Bool := fun _ _ _ => .nothing
def last := LifecycleClick.appendPassive (before 4) (.lengthReached 4 false false)

theorem loop (n k : ℕ) :
    let t := drive unanswered k (before n) view
    t.moves.map MoveOn.action = List.replicate k action ∧
    t.last = before (n+k) ∧ t.ending = .lengthReached k ∧
    t.moves.any MoveOn.typed = false ∧ t.moves.any MoveOn.heldResult = false := by
  induction k generalizing n with
  | zero =>
    have openRow : delivered (before n) = false := by
      simp [delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,
        LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    simp [drive,openRow]
  | succ k ih =>
    have next : (step (before n) view action .nothing).after = before (n+1) := by
      simp [step,SituatedMove.step,LifecycleClick.unanswered,action,before,rejection,List.replicate_succ']
    rw [driveStepDefault,choose]
    simp only [performed,unanswered,next,show (SituatedMove.step view (before n) action .nothing).2 = view from rfl,
      show extend [] (before n) view action .nothing = [] from rfl]
    obtain ⟨moves,save,ending,typed,result⟩ := ih (n+1)
    simp only [List.map_cons,moves,List.replicate_succ,save,ending,List.any_cons,typed,result]
    rw [show n+1+k = n+(k+1) by omega]
    exact ⟨rfl,rfl,rfl,rfl,by simp [MoveOn.heldResult,step,SituatedMove.step,
      LifecycleClick.unanswered,action]⟩

theorem once : store' (input (before 0)) unanswered "a" = some last ∧
    readings last = [.recordedMismatch] ∧ chance (read last) = 2/11 := by
  have h := loop 0 4
  dsimp only at h
  have count := congrArg List.length h.1
  rw [List.length_map,List.length_replicate] at count
  have saved : (drive unanswered 4 (before 0) view).saved = last := by
    simp only [TraceOn.saved,h.2.2.1,TraceOn.lengthEntry]
    rw [h.2.1,h.2.2.2.1,h.2.2.2.2]
    have left (n k : ℕ) : (drive unanswered k (before n) view).moves.flatMap MoveOn.created = [] := by
      induction k generalizing n with
      | zero => rfl
      | succ k ih =>
        rw [driveStepDefault,choose]
        have next : (step (before n) view action .nothing).after = before (n+1) := by
          simp [step,SituatedMove.step,LifecycleClick.unanswered,action,before,rejection,List.replicate_succ']
        simp only [performed,unanswered,next,show (SituatedMove.step view (before n) action .nothing).2 = view from rfl,
          show extend [] (before n) view action .nothing = [] from rfl,List.flatMap_cons,ih]
        rfl
    rw [TraceOn.left,left]; rfl
  have reads : readings last = [.recordedMismatch] := by
    rw [last,lengthReading,(empty (before 4) (by simp [before,rejection,observation])).1]
    rfl
  refine ⟨?_,reads,by rw [read,reads,mismatch]⟩
  rw [store',click,starts,WholeClick.complete]
  simp only [activeTablesOff,show (input (before 0)).fuel = none from rfl,show (input (before 0)).frame = none from rfl,show (input (before 0)).costs = LifecycleCostLearning.initial from rfl,
    show (input (before 0)).preferences = LifecyclePreferenceTable.initial from rfl,show plannedLength = 4 from rfl,storeAt,closeStore,List.take_of_length_le count.le,
    count,le_refl,if_true,show SelectionMissionField.Example.a.id = "a" from rfl]
  rw [h.2.2.1]
  dsimp only
  rw [Function.update_self]
  rw [← saved,TraceOn.saved,TraceOn.saved,h.2.2.1]
  exact congrArg some (persistedPassive _ _ (WithoutResult.currentDrive unanswered 4 (before 0) view [] rfl))

theorem twiceClick :
    let i := {input (before 0) with saved := store' (input (before 0)) unanswered}
    click i unanswered = .noMission (run i.fed) ∧ store' i unanswered = i.saved := by
  dsimp only
  have eq : store' (input (before 0)) unanswered = (input last).saved := by
    funext id
    by_cases h : id = "a"
    · subst id; exact once.1
    · rw [show (input last).saved id = (input (before 0)).saved id from by simp [input,WholeClick.Example.TwoFacts.input,h]]
      apply others_untouched
      intro a
      rw [click,starts]
      intro he; cases he; exact h rfl
  rw [eq]
  change click (input last) _ = _ ∧ store' (input last) _ = _
  apply noMission
  obtain ⟨g,score,hi⟩ := failedAny (3/5) (by norm_num) .focused (by decide)
  rw [mismatch,← once.2.2] at score
  refine (selectedAt _ ?_ ?_ g score).trans (if_neg hi.not_gt)
  · simp [last,LifecycleClick.appendPassive,WholeClickDelivered.pending,before,LifecycleClick.judgments,rejection]
  · simp [last,LifecycleClick.appendPassive,delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,
      other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
end Reject

theorem quiet : WholeClickDelivered.pending finish = false := by
  simp [WholeClickDelivered.pending,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,
    LifecycleClick.apply,LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
    LifecycleSplit.repeatedRevision,LifecycleClick.judgments,rejection,List.replicate_succ]

theorem returnClick (s : SavedOn Bool) (fixed : s.current = none) (openRow : delivered s = false) (pending : WholeClickDelivered.pending s = false)
    (choice : selected (run (input s).fed) = some 1) (same : LifecycleClick.refresh x s = s)
    (id : s.mission.entry.id = "a") (planEq : plan s view [] = .returned ds) :
    store' (input s) reply "a" = some (LifecycleClick.appendReturn s ds false) := by
  rw [store',click,pick _ choice (by rw [fed s pending openRow]; exact disposed3) same id,
    clearChancesClean _ (by simp [fixed]),planEq,WholeClick.complete]
  simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,show (input s).fuel = none from rfl,planEq]
  exact congrArg some (persistedReturn _ _ _ fixed)

theorem histories :
    store' (input finish) reply "a" = some immediate ∧
    store' (input (before 3)) reply "a" = some worked ∧
    chance (read immediate) = 2/3 ∧ chance (read worked) = 18/19 := by
  have pick : selected (run (input finish).fed) = some 1 := by
    apply Eq.trans (selectedAt _ quiet done.1 scorePass ?_) (if_pos passScore.2)
    rw [show chance (read finish) = 18/19 by rw [← afterAttempt finish ds]; exact values.2.2.2.1]
    exact passScore.1
  refine ⟨returnClick _ (by rw [finish,stepCurrent]; rfl) done.1 quiet pick ?_ ?_ done.2,outcome.2.2.2,values.2.2.2.2.1,values.2.2.2.1⟩
  · apply LifecycleClick.refreshSame
    simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,rejection,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
  · simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,rejection,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    rfl

def next := LifecycleClick.appendReturn immediate ds false

theorem again :
    store' (input immediate) reply "a" = some next ∧ chance (read next) = 2/11 ∧
    click (input next) reply = .noMission (run (input next).fed) := by
  have q : WholeClickDelivered.pending immediate = false := by
    unfold immediate; rw [WholeClickDelivered.pending,LifecycleClick.returnJudgments]; exact quiet
  have p : selected (run (input immediate).fed) = some 1 := by
    apply Eq.trans (selectedAt _ q done.1 _ ?_) (if_pos (focusWins (3/5) le_rfl (by norm_num)))
    rw [values.2.2.2.2.1]
    exact focusValue _ (by norm_num) (by norm_num)
  have last : chance (read next) = 2/11 := by
    rw [read,next,returned,values.2.2.1]
    change chance (belief [.passingWitness,.recordedMismatch,.recordedMismatch]) = _
    rw [change,twice]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  have same : LifecycleClick.refresh x immediate = immediate := by
    apply LifecycleClick.refreshSame
    simp [LifecycleClick.appendReturn,immediate,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,rejection,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
  refine ⟨returnClick _ (by change finish.current = none; rw [finish,stepCurrent]; rfl) done.1 q p same ?_ ((returnPlan finish _ _ _ _).trans done.2),last,?_⟩
  · simp [LifecycleClick.appendReturn,immediate,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,rejection,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    rfl
  · apply (noMission _ _ ?_).1
    obtain ⟨g,h,hi⟩ := failedAny (3/5) (by norm_num) .focused (by decide)
    have quietNext : WholeClickDelivered.pending next = false := by unfold next; rw [WholeClickDelivered.pending,LifecycleClick.returnJudgments]; exact q
    rw [selectedAt _ quietNext done.1 g (by rw [last,← mismatch]; exact h),if_neg hi.not_gt]

end OpenRow
end
namespace Answer
noncomputable section
open LifecycleClick (answer appendPassive state seen workerHistory)
open LifecycleStart (row)

def words := "The checker can now be run."
def receipt := "operator receipt"
def afterFailure := LifecycleClick.appendReturn tried reason true
def again := answer afterFailure 3 words receipt true
def mark : LifecycleClick.Entry := .operatorAnswer 3 words receipt true ["initial"]

theorem answerOnce :
    let st := store' i₁ misses
    let new := answerStore st "a" 3 words receipt true
    new "a" = some again ∧
    again.trail = afterFailure.trail ++ [mark] ∧
    LifecycleClick.prior again (.attemptFill "initial") = 1/2 ∧ chance (read again) = 2/3 ∧
    workerHistory again {row x with hole := {(row x).hole with typing := .typed q}} =
      [.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10),mark] := by
  have eq : store' i₁ misses "a" = some afterFailure := SelectionFeasibility.Example.failedOnce.1
  dsimp only
  rw [answerStore,Function.update_self,eq]
  have plain : LifecycleClick.chanceReading afterFailure = none := by
    change tried.current.bind (·.chances) = none
    rw [triedCurrent]
    rfl
  simp only [Option.map_some,clearChancesClean _ plain]
  have change : tried = state x (.typed q) (1/10) [.fitted (LifecycleClick.note (LifecycleClick.pattern x) q) .fits (some ∅),
      .typing (LifecycleClick.judge x q .adequate),.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)] :=
    (LifecycleClick.run_failed_fill x q).1
  have h : again = state x (.typed q) (1/2) (afterFailure.trail ++ [mark]) := by
    unfold again afterFailure
    rw [change]
    simp [answer,LifecycleClick.appendReturn,state,LifecycleClick.restore,LifecycleClick.resetRow,LifecycleClick.answerTarget,LifecycleClick.restoredIds,
      LifecycleClick.beats,LifecycleClick.prior,LifecycleHoleContext.Filled,row,reason,LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,LifecycleClick.putsBack,LifecycleClick.evidence,mark]
    rfl
  refine ⟨rfl,by rw [h]; rfl,by rw [h]; rfl,?_,?_⟩
  · have changed : again ≠ afterFailure := by
      intro eq
      have n := congrArg (fun s : Saved => s.trail.length) eq
      rw [h] at n
      simp [state] at n
    rw [read,again,answeredReadings _ _ _ _ changed,show readings afterFailure = [.recordedMismatch]
      from SelectionFeasibility.Example.failedOnce.2.1]
    exact initial
  · rw [h]
    unfold afterFailure
    rw [change]
    simp [workerHistory,state,row,mark,LifecycleClick.answerFor,LifecycleClick.appendReturn,reason,
      LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.evidence]

private def staleHalf : LifecyclePreferenceTable.ChanceReadout :=
  ⟨1/2, ⟨1,by norm_num⟩, ⟨9/10,by norm_num⟩, (fun _ => 1/2),
    (fun _ => ⟨0,by norm_num⟩), (fun _ => ⟨0,by norm_num⟩),none,false⟩

/-- The actual failed-fill save, with a stale half-belief reading attached.
The ordinary answer ignores the reading and saves the restored row. -/
theorem answerClearsStaleHalf :
    let dirty := WholeClickTables.attach afterFailure (some staleHalf)
    let st := Function.update (store' i₁ misses) "a" (some dirty)
    let clean := Function.update st "a" (some (clearChances dirty))
    let raw := answer dirty 3 words receipt true
    let restored := { again with current := some LifecyclePreferenceTable.startReadout }
    LifecycleClick.prior dirty (.attemptFill "initial") = 1/2 ∧
    LifecycleClick.storedPrior raw "initial" = 1/10 ∧
    raw.trail = afterFailure.trail ++ [.operatorAnswer 3 words receipt true []] ∧
    answerStore st "a" 3 words receipt true "a" = some restored ∧
    answerStore clean "a" 3 words receipt true "a" = some restored ∧
    LifecycleClick.storedPrior restored "initial" = 1/2 ∧
    restored.trail = afterFailure.trail ++ [mark] := by
  let dirty := WholeClickTables.attach afterFailure (some staleHalf)
  let st := Function.update (store' i₁ misses) "a" (some dirty)
  let clean := Function.update st "a" (some (clearChances dirty))
  let raw := answer dirty 3 words receipt true
  let restored := { again with current := some LifecyclePreferenceTable.startReadout }
  change LifecycleClick.prior dirty (.attemptFill "initial") = 1/2 ∧
    LifecycleClick.storedPrior raw "initial" = 1/10 ∧
    raw.trail = afterFailure.trail ++ [.operatorAnswer 3 words receipt true []] ∧
    answerStore st "a" 3 words receipt true "a" = some restored ∧
    answerStore clean "a" 3 words receipt true "a" = some restored ∧
    LifecycleClick.storedPrior restored "initial" = 1/2 ∧
    restored.trail = afterFailure.trail ++ [mark]
  have triedState : tried = state x (.typed q) (1/10) [
      .fitted (LifecycleClick.note (LifecycleClick.pattern x) q) .fits (some ∅),
      .typing (LifecycleClick.judge x q .adequate),
      .fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)] :=
    (LifecycleClick.run_failed_fill x q).1
  have win (j : String) : LifecycleClick.beats dirty j := by
    unfold LifecycleClick.beats
    rw [show LifecycleClick.prior dirty (.attemptFill j) = 1/2 from
      WholeClickTables.attachedPrior afterFailure staleHalf j]
    apply LifecycleClick.liveHalf
    have curr : afterFailure.current = none := triedCurrent
    simp [dirty,WholeClickTables.attach,curr,LifecyclePreferenceTable.startReadout]
  have old : raw.mission = dirty.mission ∧
      raw.trail = afterFailure.trail ++ [.operatorAnswer 3 words receipt true []] := by
    have target : LifecycleClick.answerTarget dirty 3 = some reason := by
      apply LifecycleClick.returnedTarget _ _ _ true
      simp [dirty,WholeClickTables.attach,afterFailure,LifecycleClick.appendReturn,triedState,state]
    have suffix : (dirty.trail.drop 4).all (LifecycleClick.mayAnswer words receipt true) = true := by
      simp [dirty,WholeClickTables.attach,afterFailure,LifecycleClick.appendReturn,triedState,state]
    have ids : LifecycleClick.restoredIds dirty reason = [] := by
      simp [LifecycleClick.restoredIds,win]
    have reset (r : LifecycleHoleRows.Row) : LifecycleClick.resetRow dirty reason r = r :=
      LifecycleClick.keptRow _ _ _ (by simp [reason]) (.inl (win _))
    have mapped : dirty.mission.rows.map (LifecycleClick.resetRow dirty reason) = dirty.mission.rows := by
      rw [show LifecycleClick.resetRow dirty reason = id from funext reset,List.map_id]
    change (answer dirty 3 words receipt true).mission = _ ∧
      (answer dirty 3 words receipt true).trail = _
    rw [answer,if_pos suffix,target]
    simp [appendPassive,LifecycleClick.restore,mapped,ids,
      show dirty.trail = afterFailure.trail from rfl]
    all_goals rfl
  have cleanDirty : clearChances dirty = {afterFailure with current := some LifecyclePreferenceTable.startReadout} := by
    have curr : afterFailure.current = none := triedCurrent
    simp [dirty,WholeClickTables.attach,clearChances,curr,LifecyclePreferenceTable.startReadout]
  have accepted : answerStore st "a" 3 words receipt true "a" = some restored := by
    rw [answerStore,Function.update_self,show st "a" = some dirty from Function.update_self _ _ _,Option.map_some,cleanDirty]
    unfold restored again afterFailure
    rw [triedState]
    simp [answer,LifecycleClick.appendReturn,state,LifecycleClick.restore,LifecycleClick.resetRow,
      LifecycleClick.answerTarget,LifecycleClick.restoredIds,LifecycleClick.beats,LifecycleClick.prior,
      LifecycleClick.startWin,show LifecyclePreferenceTable.startReadout.chances = none from rfl,
      LifecycleHoleContext.Filled,row,
      reason,LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,
      LifecycleClick.putsBack,LifecycleClick.evidence]
    rfl
  refine ⟨WholeClickTables.attachedPrior afterFailure staleHalf "initial",?_,old.2,accepted,?_,?_,answerOnce.2.1⟩
  · unfold LifecycleClick.storedPrior
    rw [old.1]
    simp [dirty,WholeClickTables.attach,afterFailure,LifecycleClick.appendReturn,triedState,state,row]
  · have here : st "a" = some dirty := Function.update_self _ _ _
    have mapped : clean = Function.update st "a" ((st "a").map clearChances) := by
      simp only [clean,here,Option.map_some]
    rw [mapped,answerStoreClearChances,accepted]
  · have plain : LifecycleClick.chanceReading again = none :=
      (answerChanceReading _ _ _ _ _).trans (by
        change LifecycleClick.chanceReading afterFailure = none
        simp [afterFailure,LifecycleClick.appendReturn,triedCurrent])
    exact (LifecycleClick.priorWithoutReading _ _ plain).symm.trans answerOnce.2.2.1


def ready (s : Saved) :=
  LifecycleClick.delivered s = false ∧ WholeClickDelivered.pending s = true ∧
  s.mission.entry.id = "a" ∧ LifecycleClick.refresh x s = s

theorem nextWork (s : Saved) (openRow : ready s) (h : chance (read s) = 2/3) (v : Reply) :
    click (atSave s) v = .work (run pendingRaw) "a" (plan (clearChances s) (seen x) [])
      (drive v plannedLength (clearChances s) (seen x)) := by
  have fed : (atSave s).fed = pendingRaw := by
    simp [atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,
      raw,pendingRaw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,openRow.1]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,openRow.2.1,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    · funext id; by_cases eq : id = "a" <;> simp [eq]
      apply Subtype.ext
      rw [noSave]; exact h
  have d : decide (atSave s) = .work (run pendingRaw) 1 SelectionMissionField.Example.a x (clearChances s) (seen x)
      (plan (clearChances s) (seen x) []) [] := by
    have lookup' : lookup (atSave s) 1 = some SelectionMissionField.Example.a := by
      rw [lookup,fed,show dispose pendingRaw = .ok account from disposed3]; rfl
    unfold WholeClick.decide
    dsimp only
    rw [fed,typedSelected]
    dsimp only
    rw [lookup']
    dsimp only
    change (if (clearChances (LifecycleClick.refresh x s)).mission.entry.id ≠ "a" then _
      else DecisionOn.work (run pendingRaw) 1 SelectionMissionField.Example.a x
        (clearChances (LifecycleClick.refresh x s)) (seen x) (plan (clearChances (LifecycleClick.refresh x s)) (seen x) []) []) = _
    rw [openRow.2.2.2,if_neg (not_not.mpr
      (show (clearChances s).mission.entry.id = "a" from openRow.2.2.1))]
  rw [click,d,WholeClick.complete]
  rw [show startIssue (atSave s) SelectionMissionField.Example.a.id = some .noList from rfl,
    ← driveIssue v plannedLength (clearChances s) (seen x)]
  rfl

theorem retryPlan (l : List LifecycleClick.Entry)
    (quiet : ∀ r ∈ (state x (.typed q) (1/2) l).mission.rows,
      ¬ LifecycleClick.reported (seen x) (state x (.typed q) (1/2) l) r) :
    plan (state x (.typed q) (1/2) l) (seen x) [] = .act (.attemptFill "initial") [] [] := by
  apply fillPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start])
  · exact SituatedMove.Example.typedMenu _ _ _ _
  · rfl
  · rfl
  · exact WholeClick.oneFactPlan _ _ _ (SituatedMove.Example.typedMenu _ _ _ _) quiet (by intro r hr; simp [state] at hr; subst r; exact .inl (by simp))

theorem againState :
    again = state x (.typed q) (1/2) (afterFailure.trail ++ [mark]) := by
  unfold again afterFailure tried bad
  rw [(LifecycleClick.run_failed_fill x q).1]
  simp [answer,LifecycleClick.appendReturn,state,LifecycleClick.restore,LifecycleClick.resetRow,LifecycleClick.answerTarget,LifecycleClick.restoredIds,
    LifecycleClick.beats,LifecycleClick.prior,LifecycleHoleContext.Filled,row,reason,LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,LifecycleClick.putsBack,LifecycleClick.evidence,mark]
  rfl

theorem againReady : ready again := by
  rw [againState]
  unfold afterFailure tried bad
  rw [(LifecycleClick.run_failed_fill x q).1]
  simp [ready,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,WholeClickDelivered.pending,LifecycleClick.judgments,
    LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    LifecycleClick.appendReturn,LifecycleClick.refresh,LifecycleClick.reanchor]
  rfl

def evidence₂ (v : LifecycleTurn.ObservationValue) :=
  {LifecycleClick.evidence v with artifactRevision := "second revision"}
def result (v : LifecycleTurn.ObservationValue) : Reply := fun _ _ _ => .fill q (evidence₂ v)
def step₂ (v : LifecycleTurn.ObservationValue) :=
  step again (seen x) (.attemptFill "initial") (result v again (seen x) (.attemptFill "initial"))

theorem retryTrial (v : LifecycleTurn.ObservationValue) :
    click (atSave again) (result v) = .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] [])
      (drive (result v) plannedLength again (seen x)) := by
  rw [nextWork _ againReady answerOnce.2.2.2.1,clearChancesClean _ (by rw [againState]; rfl),
    show plan again (seen x) [] = .act (.attemptFill "initial") [] []
    from by rw [againState]; apply retryPlan; unfold afterFailure tried bad; rw [(LifecycleClick.run_failed_fill x q).1]; simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,mark,LifecycleClick.answerFor,LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence]]

/-- A second copy of this worker's receipt cannot give the 1/82
posterior of two distinct failures, even on a direct submission. -/
theorem oneReceipt :
    let s := WorkerReport.attempt.after
    let m := step s (seen x) (.attemptFill "initial") WorkerReport.answer
    m.after.mission = s.mission ∧ m.after.splits = s.splits ∧
    m.after.trail = s.trail ++ [.rejected (.attemptFill "initial") .reusedReceipt
      (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] ∧
    m.heldResult = false ∧ LifecycleClick.prior m.after (.attemptFill "initial") = 1/10 ∧
    readings m.after = [.recordedMismatch] := by
  dsimp only
  rw [WorkerReport.report.1,(LifecycleClick.run_two x q).2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem afterReset :
    let a := Action.attemptFill "initial"
    let o := LifecycleClick.evidence .passingWitness
    let m := step again (seen x) a (.fill q o)
    m.after.mission = again.mission ∧ m.after.splits = again.splits ∧
    m.after.trail = again.trail ++ [.rejected a .reusedRevision (.fill q o)] ∧
    m.heldResult = false ∧ readings m.after = readings again ∧
    LifecycleClick.prior m.after a = 1/2 ∧ LifecycleClick.delivered m.after = false := by
  have old : LifecycleClick.seenFill again "initial" q (LifecycleClick.evidence .passingWitness).artifactRevision = true := by
    rw [againState]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    rfl
  have eq : (step again (seen x) (.attemptFill "initial") (.fill q (LifecycleClick.evidence .passingWitness))).after =
      {again with trail := again.trail ++ [.rejected (.attemptFill "initial") .reusedRevision
        (.fill q (LifecycleClick.evidence .passingWitness))]} := by
    exact LifecycleClick.repeatFill (seen x) _ _ _ _ _ rfl old
  dsimp only
  unfold MoveOn.heldResult
  rw [eq]
  refine ⟨rfl,rfl,rfl,?_,?_,answerOnce.2.2.1,?_⟩
  · simp [step]
  · rw [againState]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    rfl
  · exact againReady.1

/-- A new statement on the same row and work revision is a different
question at the hole and in the mission reading. -/
theorem statementKey :
    let s := state x (.typed q) (1/2)
      [.fill "Earlier statement" (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)]
    let t := LifecycleClick.apply (seen x) s (.attemptFill "initial")
      (.fill q (LifecycleClick.evidence .passingWitness))
    LifecycleClick.delivered t = true ∧ readings t = [.recordedMismatch,.passingWitness] := by
  dsimp only
  simp [LifecycleClick.apply,state,row,LifecycleClick.canFill, LifecycleHoleRows.Available,
    LifecycleClick.writeFill,LifecycleClick.evidence,LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,
    LifecycleFirstStep.Defaults.provisional,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,
    LifecycleStart.start,readings,scan,observation,keep,reset,q]

theorem success :
    let i := input3 (answerStore (store' i₁ misses) "a" 3 words receipt true)
    let t := drive (result .passingWitness) plannedLength again (seen x)
    click i (result .passingWitness) =
      .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] []) t ∧
    t.moves.map MoveOn.action = [.attemptFill "initial"] ∧ t.ending = .delivered ∧
    (store' i (result .passingWitness) "a").any LifecycleClick.delivered = true := by
  have saved : answerStore (store' i₁ misses) "a" 3 words receipt true = (atSave again).saved := by
    funext id
    by_cases h : id = "a"
    · subst id; exact answerOnce.1
    rw [otherAnswer _ _ _ _ _ _ _ h]
    rw [show (atSave again).saved id = i₁.saved id from by simp [atSave,input3,h]]
    apply others_untouched
    intro a; rw [failedRun.1]; intro he; cases he; exact h rfl
  have ok : LifecycleClick.delivered (step₂ .passingWitness).after = true := by
    unfold step₂
    rw [againState]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [mark,LifecycleClick.appendReturn,result,step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,evidence₂,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
  have endStep : plan (step₂ .passingWitness).after (seen x) [] = .heldAlready := by
    simp [plan,SituatedReplan.compare,SituatedMove.decideMove,ok]
  dsimp only
  rw [saved,show input3 (atSave again).saved = atSave again from rfl,retryTrial,store',retryTrial]
  refine ⟨rfl,?_,?_,?_⟩ <;>
    simp only [show plannedLength = 4 from rfl,driveStepDefault,performed,show plan again (seen x) [] =
      .act (.attemptFill "initial") [] [] from by rw [againState]; apply retryPlan; unfold afterFailure tried bad; rw [(LifecycleClick.run_failed_fill x q).1]; simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,mark,LifecycleClick.answerFor,LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence],
      show (SituatedMove.step (seen x) again (.attemptFill "initial")
        (result .passingWitness again (seen x) (.attemptFill "initial"))).2 = seen x from rfl,
      show extend [] again (seen x) (.attemptFill "initial")
        (result .passingWitness again (seen x) (.attemptFill "initial")) = [] from rfl,
      show step again (seen x) (.attemptFill "initial")
        (result .passingWitness again (seen x) (.attemptFill "initial")) = step₂ .passingWitness from rfl,
      endStep] <;> first | rfl | exact ok

def failed := (step₂ .recordedMismatch).after
def secondFailure := LifecycleClick.appendReturn failed reason true
def secondEntry : LifecycleClick.Entry := .fill q (evidence₂ .recordedMismatch) (1/2) (1/10)

theorem failedState : failed = state x (.typed q) (1/10) (again.trail ++ [secondEntry]) := by
  unfold failed step₂
  rw [againState]
  unfold afterFailure tried bad
  rw [(LifecycleClick.run_failed_fill x q).1]
  simp [mark,LifecycleClick.appendReturn,result,step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,LifecycleClick.canFill,
    LifecycleHoleRows.Available,state,row,LifecycleStart.start,evidence₂,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
    LifecycleSplit.repeatedRevision,LifecycleClick.update,LifecycleTurn.Examples.instrument,secondEntry]
  norm_num

theorem failedTwice :
    store' (atSave again) (result .recordedMismatch) "a" = some secondFailure ∧
    readings secondFailure = [.recordedMismatch] ∧ chance (read secondFailure) = 2/11 ∧
    click (atSave secondFailure) (result .recordedMismatch) = .noMission (run (atSave secondFailure).fed) := by
  have next : plan failed (seen x) [] = .returned reason := by
    rw [failedState]
    apply SituatedMove.Example.lowPlan x q (show 2 ≤ plannedLength by decide) _ _
    · rw [againState]
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      rfl
    · rw [againState]
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,mark,LifecycleClick.answerFor,
        LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,LifecycleClick.evidence,secondEntry]
  have re : readings secondFailure = [.recordedMismatch] := by
    rw [secondFailure,returned,failedState,againState]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    rfl
  refine ⟨?_,re,by rw [read,re,mismatch],?_⟩
  · rw [store',retryTrial]
    have held : (step₂ .recordedMismatch).heldResult = true := by
      unfold MoveOn.heldResult
      rw [show (step₂ .recordedMismatch).after = failed from rfl,failedState]
      simp [step₂,step,result,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,
        LifecycleClick.canFill,LifecycleHoleRows.Available,againState,state,row,LifecycleStart.start,evidence₂,
        LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleSplit.repeatedRevision,secondEntry]
    simp only [show plannedLength = 4 from rfl,driveStepDefault,performed,show plan again (seen x) [] =
      .act (.attemptFill "initial") [] [] from by rw [againState]; apply retryPlan; unfold afterFailure tried bad; rw [(LifecycleClick.run_failed_fill x q).1]; simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,mark,LifecycleClick.answerFor,LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence],
      show (SituatedMove.step (seen x) again (.attemptFill "initial")
        (result .recordedMismatch again (seen x) (.attemptFill "initial"))).2 = seen x from rfl,
      show extend [] again (seen x) (.attemptFill "initial")
        (result .recordedMismatch again (seen x) (.attemptFill "initial")) = [] from rfl,
      show step again (seen x) (.attemptFill "initial")
        (result .recordedMismatch again (seen x) (.attemptFill "initial")) = step₂ .recordedMismatch from rfl,
      show (step₂ .recordedMismatch).after = failed from rfl,next]
    simp [storeAt,closeStore,TraceOn.saved,held,secondFailure,Ending.advance,persistedReturn _ _ _ (show failed.current = none by rw [failedState]; rfl)]
  · refine (SelectionFeasibility.Example.failedNext _ re ?_ _).1
    have openRow : LifecycleClick.delivered secondFailure = false := by
      rw [secondFailure,failedState]
      simp [LifecycleClick.appendReturn,LifecycleClick.delivered,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
    simp [atSave,ClickInputOn.fed,input3,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,i₁,
      raw,pendingRaw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      rw [secondFailure,failedState,againState]
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      rfl
    · funext id; by_cases eq : id = "a" <;> simp [eq]

def twoFailures := LifecycleClick.appendReturn
  (state x (.typed q) (LifecycleClick.update (1/10) .recordedMismatch)
    (tried.trail ++ [.fill q (evidence₂ .recordedMismatch) (1/10) (LifecycleClick.update (1/10) .recordedMismatch)]))
  reason true

def twiceAnswered := answer twoFailures 4 words receipt true

theorem twoOnRecord :
    chance (read twoFailures) = 2/83 ∧ LifecycleClick.prior twoFailures (.attemptFill "initial") = 1/82 ∧
    chance (read twiceAnswered) = 2/3 ∧ LifecycleClick.prior twiceAnswered (.attemptFill "initial") = 1/2 ∧
    click (atSave twiceAnswered) (result .passingWitness) =
      .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] [])
        (drive (result .passingWitness) plannedLength twiceAnswered (seen x)) := by
  have two : readings twoFailures = [.recordedMismatch,.recordedMismatch] := by
    unfold twoFailures tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    rfl
  have adjusted : twiceAnswered = state x (.typed q) (1/2)
      (twoFailures.trail ++ [.operatorAnswer 4 words receipt true ["initial"]]) := by
    unfold twiceAnswered twoFailures tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [answer,LifecycleClick.appendReturn,state,LifecycleClick.restore,LifecycleClick.resetRow,LifecycleClick.answerTarget,LifecycleClick.restoredIds,
      LifecycleClick.beats,LifecycleClick.prior,LifecycleHoleContext.Filled,row,reason,LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,LifecycleClick.putsBack,LifecycleClick.evidence,evidence₂]
    have low : ¬ LifecycleClick.wins (LifecycleClick.update 10⁻¹ .recordedMismatch) := by
      intro h
      exact LifecycleClick.losesRetryInv (LifecycleClick.monotoneWin
        (by norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
          LifecycleTurn.Examples.instrument,LifecycleTurn.instrumentLikelihood,
          show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]) h)
    simp [low]
    rfl
  have p : chance (read twiceAnswered) = 2/3 := by
    have ne : twiceAnswered ≠ twoFailures := by
      intro eq
      have n := congrArg (fun s : Saved => s.trail.length) eq
      rw [adjusted] at n
      simp [state] at n
    rw [read,twiceAnswered,answeredReadings _ _ _ _ ne,two]
    exact initial
  refine ⟨by rw [read,two,twice],?_,p,by rw [adjusted]; rfl,?_⟩
  · change LifecycleClick.update (1/10) .recordedMismatch = 1/82
    norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  · have good : ready twiceAnswered := by
      rw [adjusted]
      unfold twoFailures tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      simp [ready,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start,WholeClickDelivered.pending,LifecycleClick.judgments,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        LifecycleClick.appendReturn,LifecycleClick.refresh,LifecycleClick.reanchor]
      rfl
    rw [nextWork _ good p,clearChancesClean _ (by rw [adjusted]; rfl),
      show plan twiceAnswered (seen x) [] = .act (.attemptFill "initial") [] []
      from by rw [adjusted]; apply retryPlan; unfold twoFailures tried bad; rw [(LifecycleClick.run_failed_fill x q).1]; simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,LifecycleClick.answerFor,LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence]]

def heldByOperator := SituatedMove.Example.operator x
def returnedRow := LifecycleClick.appendReturn heldByOperator [("initial",[.operator])] false
def returnedStore := store' (atSave heldByOperator) replies
def positive := answerStore returnedStore "a" 0 words receipt true
def negative := answerStore returnedStore "a" 0 "Still blocked" receipt false

theorem operatorAnswer :
    let i := input3 positive
    let j := input3 negative
    positive "a" = some (state x .untyped (1/2) [ .returned [("initial",[.operator])] false,
      .operatorAnswer 0 words receipt true []]) ∧
    negative "a" = some (appendPassive returnedRow (.operatorAnswer 0 "Still blocked" receipt false [])) ∧
    (positive "a").map (fun s => chance (read s)) = some (2/3) ∧
    (negative "a").map (fun s => chance (read s)) = some (2/11) ∧
    (decide i) = .work (run raw) 1 SelectionMissionField.Example.a x
      (state x .untyped (1/2) [.returned [("initial",[.operator])] false,.operatorAnswer 0 words receipt true []])
      (seen x) (.act (.fitRow "initial") [] []) [] ∧
    click j replies = .noMission (run j.fed) := by
  have yes : positive "a" = some (state x .untyped (1/2) [.returned [("initial",[.operator])] false,
      .operatorAnswer 0 words receipt true []]) := by
    rw [positive,answerStore,Function.update_self,returnedStore,show store' (atSave heldByOperator) replies "a" = some returnedRow from operatorReturn.2]
    simp [answer,returnedRow,heldByOperator,SituatedMove.Example.operator,SituatedMove.Example.initial,
      LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleClick.appendReturn,state,LifecycleClick.restore,LifecycleClick.resetRow,LifecycleClick.answerTarget,LifecycleClick.restoredIds,
      LifecycleHoleContext.Filled,row,LifecycleClick.appendPassive]
    exact ⟨rfl,rfl⟩
  have no : negative "a" = some (appendPassive returnedRow (.operatorAnswer 0 "Still blocked" receipt false [])) := by
    rw [negative,answerStore,Function.update_self,returnedStore,show store' (atSave heldByOperator) replies "a" = some returnedRow from operatorReturn.2]
    rfl
  have storeEq (s : Saved) (st : Store) (a : st "a" = some s)
      (elsewhere : ∀ id, id ≠ "a" → st id = none) : st = Function.update i₁.saved "a" (some s) := by
    funext id
    by_cases h : id = "a"
    · subst id; rw [Function.update_self]; exact a
    · rw [Function.update_of_ne h,elsewhere id h]; rfl
  have other (id : String) (h : id ≠ "a") : returnedStore id = none := by
    unfold returnedStore
    show store' (atSave heldByOperator) replies id = none
    rw [others_untouched]
    · simp [atSave,input3,h,i₁]
    · intro a
      rw [show click (atSave heldByOperator) replies = _ from operatorReturn.1]
      intro he; cases he; exact h rfl
  have pos := storeEq _ _ yes (fun id h => (otherAnswer _ _ _ _ _ _ _ h).trans (other id h))
  have neg := storeEq _ _ no (fun id h => (otherAnswer _ _ _ _ _ _ _ h).trans (other id h))
  dsimp only
  refine ⟨yes,no,by rw [yes]; exact congrArg some initial,by rw [no]; exact congrArg some mismatch,?_,?_⟩
  · have fed : (input3 positive).fed = raw := by
      rw [pos]
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,raw,
        show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
        show SelectionMissionField.Example.e.id = "e" from rfl,i₁,LifecycleClick.delivered,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
      constructor <;> funext id <;> by_cases eq : id = "a" <;>
        simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
          WholeClickDelivered.pending,LifecycleClick.judgments]
      apply Subtype.ext
      rw [noSave]
      exact initial
    rw [handoff _ fed _ (by rw [yes]) rfl]
    have pick := askPlan (state x .untyped (1/2) [.returned [("initial",[.operator])] false,
      .operatorAnswer 0 words receipt true []]) (seen x) [] "initial"
    change DecisionOn.work (run raw) 1 SelectionMissionField.Example.a x
      (state x .untyped (1/2) [.returned [("initial",[.operator])] false,.operatorAnswer 0 words receipt true []])
      (seen x) (plan (state x .untyped (1/2) [.returned [("initial",[.operator])] false,
        .operatorAnswer 0 words receipt true []]) (seen x) []) [] = _
    rw [pick]
    · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start]
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
        LifecycleClick.needsWrite,LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,
        LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,row,state,Finset.subset_iff]
      exact Finset.pair_comm _ _
    · apply SituatedNextMove.noTextList
      simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state]
  · refine (noMission _ _ ?_).1
    have fed : (input3 negative).fed = {raw with feasible := WholeClick.Example.Changed.failedChance} := by
      rw [neg]
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,raw,
        show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
        show SelectionMissionField.Example.e.id = "e" from rfl,i₁,returnedRow,heldByOperator,LifecycleClick.appendPassive,
        LifecycleClick.appendReturn,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,
        LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      constructor <;> funext id <;> by_cases eq : id = "a" <;>
        simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
          WholeClickDelivered.pending,LifecycleClick.judgments,WholeClick.Example.Changed.failedChance]
      apply Subtype.ext
      exact mismatch
    rw [fed,WholeClick.Example.Changed.failedPick]

theorem atLength :
    let s := WholeClick.Example.Changed.oldSave
    let t := answer s 4 words receipt true
    t.mission = s.mission ∧ t.splits = s.splits ∧
    chance (read s) = 2/11 ∧ chance (read t) = 2/3 := by
  dsimp only
  refine ⟨?_,rfl,?_,?_⟩
  · simp [answer,LifecycleClick.answerTarget,LifecycleClick.retryReasons,LifecycleClick.restore,
      LifecycleClick.resetRow,LifecycleClick.putsBack,WholeClick.Example.Changed.oldSave,
      WholeClick.Example.Changed.oldLast,WholeClick.Example.Changed.declined,appendPassive,state,row,LifecycleClick.canFill]
  · rw [read,show readings WholeClick.Example.Changed.oldSave = [.recordedMismatch] from rfl,mismatch]
  · have ne : answer WholeClick.Example.Changed.oldSave 4 words receipt true ≠
        WholeClick.Example.Changed.oldSave := by
      intro h
      have n := congrArg (fun s : Saved => s.trail.length) h
      exact (by decide : 6 ≠ 5) n
    rw [read,answeredReadings _ _ _ _ ne,show readings WholeClick.Example.Changed.oldSave =
      [.recordedMismatch] from rfl]
    exact initial

namespace LastMove
open LifecycleClick (alternative enlarged altReply altNote retry key)
open WholeClick.Example.Changed (oldNote oldFit)

def view := enlarged x
def first := WithoutResult.inputFor view i₁.saved
def tryFour : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then oldFit else altReply x q
  | .typeHole .. => retry x q
  | _ => bad

def l : List LifecycleClick.Entry := [oldNote]
def notes := l ++ [altNote x q]
def judged := notes ++ [.typing (LifecycleFirstFit.breadcrumb (row x) (alternative x)
  (fun _ => q) "adequacy-review" .adequate)]
def triedNotes := judged ++ [.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)]
def afterFit := state x .untyped (1/2) l
def inHand := state x .untyped (1/2) notes
def typed := state x (.typed q) (1/2) judged
def low := state x (.typed q) (1/10) triedNotes
def ended := appendPassive low (.lengthReached 4 true true)

theorem fits :
    plan afterFit view [LifecycleClick.pattern x] = .act (.fitRow "initial") [] [] ∧
    (step afterFit view (.fitRow "initial") (altReply x q)).after = inHand := by
  constructor
  · apply askPlan _ _ _ _ (by simp [afterFit,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
        LifecycleHoleRows.Available,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.needsWrite,LifecycleClick.fitsInHand,
        afterFit,l,oldNote]
      exact Finset.pair_comm _ _
    · apply SituatedNextMove.noTextList
      simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,afterFit,l,oldNote]
  · simp only [step,SituatedMove.step,altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,
      if_false,List.foldl_cons,List.foldl_nil]
    rw [LifecycleClick.acceptedFit _ _ _ _ _ (by
      simp [LifecycleClick.askable,LifecycleClick.listedPattern,
      view,enlarged,seen,LifecycleClick.keys,afterFit,state,LifecycleClick.answered,LifecycleClick.refused,
      l,oldNote,LifecycleClick.note,LifecycleClick.citation,alternative,LifecycleClick.pattern,LifecycleClick.patternOn]
      rfl) ⟨rfl,rfl⟩]
    rw [show LifecycleClick.missing afterFit "initial" (alternative x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl

theorem typedStep :
    plan inHand view [LifecycleClick.pattern x,alternative x] =
      .act (.typeHole "initial" (key (alternative x))) [] [] ∧
    (step inHand view (.typeHole "initial" (key (alternative x))) (retry x q)).after = typed := by
  have named : LifecycleClick.heldFit view inHand "initial" (alternative x) q := by
    simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,view,enlarged,seen,LifecycleClick.keys,
      inHand,state,LifecycleClick.refused,notes,l,oldNote,altNote,alternative,LifecycleClick.pattern,
      LifecycleClick.patternOn,LifecycleClick.note,LifecycleClick.citation,key,LifecycleClick.samples,LifecycleClick.draft,LifecycleClick.Draft.listing]
  have ok : LifecycleFirstFit.openQuestion (alternative x) (LifecycleClick.judgments notes) := by
    simp [LifecycleClick.judgments,notes,l,oldNote,altNote,LifecycleFirstFit.openQuestion]
  have eligible := LifecycleClick.alternate x notes ok
  have one : LifecycleClick.fitsInHand view inHand (row x) = [key (alternative x)] :=
    LifecycleClick.lastFit _ named eligible l rfl (by simp [l,oldNote])
  constructor
  · apply typePlan _ _ _ (alternative x) ?_ _ (by simp)
      ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,row x,eligible⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,inHand,state,notes,l,oldNote])
    · exact LifecycleClick.freshOpen x ()
    have full := LifecycleClick.fullFit _ (r := row x) named eligible
      (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
    have keys := LifecycleClick.oneKey _ _ _ _ one full
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,inHand,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
      LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer] at keys ⊢
    simp [inHand,state,row,LifecycleStart.start] at full
    rw [keys,if_pos full]
    exact Finset.pair_comm _ _
  · change LifecycleClick.apply view inHand (.typeHole (row x).hole.id (key (alternative x))) (retry x q) = _
    rw [retry,LifecycleClick.applyTyping _ _ _ _ named eligible (LifecycleClick.oneComparison eligible)]
    rfl

theorem fourth :
    plan typed view [LifecycleClick.pattern x,alternative x] = .act (.attemptFill "initial") [] [] ∧
    (step typed view (.attemptFill "initial") bad).after = low ∧
    LifecycleClick.delivered low = false := by
  have openRow : LifecycleClick.delivered low = false := by
    simp [low,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]
  refine ⟨?_,?_,openRow⟩
  · apply fillPlan _ _ _ _ (by simp [typed,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,typed,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
        LifecycleClick.canFill,LifecycleHoleRows.Available]
      exact Finset.pair_comm _ _
    · rfl
    · rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [typed,state,row] at hr
        subst r
        contradiction
      · simp [typed,state,row] at hr
        subst r
        simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,typed,state,row,judged,notes,l,oldNote,altNote,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at h
  · simp [step,SituatedMove.step,typed,bad,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,LifecycleClick.canFill,
      LifecycleHoleRows.Available,state,row,LifecycleStart.start,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleSplit.repeatedRevision,
      LifecycleClick.update,LifecycleTurn.Examples.instrument,low,triedNotes,judged,notes,l,oldNote,altNote]
    norm_num

def t := drive tryFour plannedLength (LifecycleClick.resume x none) view
def st₁ := store' first tryFour
def st₂ := answerStore st₁ "a" 4 words receipt true
def askedAgain := answer ended 4 words receipt true
theorem firstRun :
    click first tryFour = .work (run raw) "a" (.act (.fitRow "initial") [] []) t ∧
    t.moves.map MoveOn.action = [.fitRow "initial",.fitRow "initial",
      .typeHole "initial" (key (alternative x)),.attemptFill "initial"] ∧
    t.ending = .lengthReached 4 ∧ t.saved = ended ∧ st₁ = (atSave ended).saved := by
  have work : click first tryFour = .work (run raw) "a" (.act (.fitRow "initial") [] []) t :=
    WithoutResult.first view tryFour
  have a : (step (LifecycleClick.resume x none) view (.fitRow "initial") oldFit).after = afterFit := by
    have named : LifecycleClick.askable view (LifecycleClick.resume x none) "initial" (LifecycleClick.pattern x) := by
      exact ⟨⟨rfl,rfl,by simp [view,enlarged,seen,LifecycleClick.keys]⟩,by simp [LifecycleClick.answered,
        LifecycleClick.refused,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh]⟩
    simp only [step,SituatedMove.step,oldFit,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,
      if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit,if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show LifecycleClick.missing (LifecycleClick.resume x none) "initial" (LifecycleClick.pattern x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl
  have eq : t =
      ⟨[step (LifecycleClick.resume x none) view (.fitRow "initial") oldFit,
        step afterFit view (.fitRow "initial") (altReply x q),
        step inHand view (.typeHole "initial" (key (alternative x))) (retry x q),
        step typed view (.attemptFill "initial") bad],
        low,view,.lengthReached 4,some .noList,[LifecycleClick.pattern x,alternative x],none,none,false⟩ := by
    rw [t,show plannedLength = 4 from rfl,driveStepDefault,show plan (LifecycleClick.resume x none) view [] =
      .act (.fitRow "initial") [] [] from freshPlan x () view]
    dsimp only [performed]
    rw [show tryFour (LifecycleClick.resume x none) view (.fitRow "initial") = oldFit from rfl,a,
      show (SituatedMove.step view (LifecycleClick.resume x none) (.fitRow "initial") oldFit).2 = view from rfl,
      show extend [] (LifecycleClick.resume x none) view (.fitRow "initial") oldFit = [LifecycleClick.pattern x] from rfl,
      driveStepDefault,fits.1]
    dsimp only [performed]
    rw [show tryFour afterFit view (.fitRow "initial") = altReply x q from rfl,fits.2,
      show (SituatedMove.step view afterFit (.fitRow "initial") (altReply x q)).2 = view from rfl,
      show extend [LifecycleClick.pattern x] afterFit view (.fitRow "initial") (altReply x q) =
        [LifecycleClick.pattern x,alternative x] from rfl,driveStepDefault,typedStep.1]
    dsimp only [performed]
    rw [show tryFour inHand view (.typeHole "initial" (key (alternative x))) = retry x q from rfl,
      typedStep.2,show (SituatedMove.step view inHand (.typeHole "initial" (key (alternative x)))
        (retry x q)).2 = view from rfl,
      show extend [LifecycleClick.pattern x,alternative x] inHand view (.typeHole "initial" (key (alternative x)))
        (retry x q) = [LifecycleClick.pattern x,alternative x] from rfl,driveStepDefault,fourth.1]
    dsimp only [performed]
    rw [show tryFour typed view (.attemptFill "initial") = bad from rfl,fourth.2.1,
      show (SituatedMove.step view typed (.attemptFill "initial") bad).2 = view from rfl,
      show extend [LifecycleClick.pattern x,alternative x] typed view (.attemptFill "initial") bad =
        [LifecycleClick.pattern x,alternative x] from rfl,driveZero,fourth.2.2]
    rfl
  have last : t.saved = ended := by
    rw [eq]
    simp only [TraceOn.saved,TraceOn.lengthEntry]
    have yes : (step inHand view (.typeHole "initial" (key (alternative x))) (retry x q)).typed = true := by
      unfold MoveOn.typed
      rw [typedStep.2]
      rfl
    have held : (step typed view (.attemptFill "initial") bad).heldResult = true := by
      unfold MoveOn.heldResult
      rw [fourth.2.1]
      rfl
    simp only [List.any_cons,yes,held]
    have new : (step afterFit view (.fitRow "initial") (altReply x q)).created = [altNote x q] := by
      change (step afterFit view (.fitRow "initial") (altReply x q)).after.trail.drop afterFit.trail.length = _
      rw [fits.2]
      rfl
    have old : (step (LifecycleClick.resume x none) view (.fitRow "initial") oldFit).created = [oldNote] := by
      change (step (LifecycleClick.resume x none) view (.fitRow "initial") oldFit).after.trail.drop _ = _
      rw [a]
      rfl
    have gone : remaining low view (altNote x q) = [] := by
      have no : Action.typeHole "initial" (LifecycleClick.key (alternative x)) ∉ LifecycleClick.actions view low := by
        simp [LifecycleClick.actions,LifecycleClick.menu,low,state,row,LifecycleHoleWork.CanWork]
      rw [altNote,remaining]
      split <;> try rfl
      rw [if_neg]
      exact fun h => no h.2.2.2
    simp only [TraceOn.left,List.flatMap_cons,List.flatMap_nil,old,new,
      show (step inHand view (.typeHole "initial" (key (alternative x))) (retry x q)).created = [] from rfl,
      show (step typed view (.attemptFill "initial") bad).created = [] from rfl,List.append_nil,
      List.cons_append,List.nil_append,gone]
    have oldGone : remaining low view oldNote = [] := rfl
    rw [oldGone]
    rfl
  refine ⟨work,by rw [eq]; rfl,by rw [eq],last,?_⟩
  funext id
  by_cases h : id = "a"
  · subst id
    rw [st₁,store',work]
    have len : t.moves.length = 4 := by rw [eq]; rfl
    simp only [storeAt,closeStore,len,show plannedLength = 4 from rfl,le_refl,if_true,
      show t.ending = .lengthReached 4 from by rw [eq]]
    rw [Function.update_self,last]
    rfl
  · rw [st₁,others_untouched _ _ _ (by intro a; rw [work]; intro he; cases he; exact h rfl)]
    simp [first,WithoutResult.inputFor,atSave,input3,h]

def lengthMark : LifecycleClick.Entry := .operatorAnswer 4 words receipt true ["initial"]
def restored := state x (.typed q) (1/2) (ended.trail ++ [lengthMark])

theorem restoredState : askedAgain = restored := by
  simp [askedAgain,answer,restored,lengthMark,ended,appendPassive,low,state,
    LifecycleClick.answerTarget,LifecycleClick.restore,LifecycleClick.resetRow,
    LifecycleClick.restoredIds,LifecycleClick.retryReasons,LifecycleClick.putsBack,
    LifecycleClick.canFill,LifecycleClick.beats,LifecycleClick.prior,LifecycleClick.waitingNeed,
    LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,
    LifecycleHoleRows.Available,row,LifecycleStart.start,
    LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,
    triedNotes,judged,notes,l,oldNote,altNote,LifecycleClick.evidence]

theorem afterLength :
    chance (read ended) = 2/11 ∧ LifecycleClick.prior ended (.attemptFill "initial") = 1/10 ∧
    st₂ = (atSave askedAgain).saved ∧ chance (read askedAgain) = 2/3 ∧
    LifecycleClick.prior askedAgain (.attemptFill "initial") = 1/2 := by
  have one : readings ended = [.recordedMismatch] := by rfl
  have different : askedAgain ≠ ended := by
    intro h
    have e := congrArg (fun s : Saved => s.trail.length) h
    rw [restoredState] at e
    exact (by decide : 6 ≠ 5) e
  refine ⟨by rw [read,one,mismatch],rfl,?_,?_,by rw [restoredState]; rfl⟩
  · rw [st₂,firstRun.2.2.2.2]
    funext id
    by_cases h : id = "a"
    · subst id
      have clean : clearChances ended = ended := clearChancesClean _ rfl
      simp [answerStore,atSave,input3,askedAgain,clean]
    · simp [answerStore,atSave,input3,h]
  rw [read,askedAgain,answeredReadings _ _ _ _ different,one]
  exact initial

theorem attemptAgain :
    workerHistory askedAgain {row x with hole := {(row x).hole with typing := .typed q}} =
      [.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10),lengthMark] ∧
    click (input3 st₂) (result .passingWitness) =
      .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] [])
        (drive (result .passingWitness) plannedLength askedAgain (seen x)) := by
  rw [restoredState,afterLength.2.2.1,restoredState]
  constructor
  · simp [workerHistory,state,row,restored,lengthMark,ended,appendPassive,low,triedNotes,judged,
      notes,l,oldNote,altNote,LifecycleClick.answerFor,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence]
  · have ready' : ready restored := by
      simp [ready,restored,lengthMark,ended,appendPassive,low,state,triedNotes,judged,notes,l,oldNote,altNote,
        LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,row,LifecycleStart.start,
        WholeClickDelivered.pending,LifecycleClick.judgments,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.refresh,LifecycleClick.reanchor]
      rfl
    rw [show input3 (atSave restored).saved = atSave restored from rfl,
      nextWork _ ready' (by rw [← restoredState]; exact afterLength.2.2.2.1),clearChancesClean _ (by rfl),
      show plan restored (seen x) [] = .act (.attemptFill "initial") [] [] from retryPlan _ (by simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,lengthMark,ended,appendPassive,low,triedNotes,judged,notes,l,oldNote,altNote,LifecycleClick.answerFor,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleClick.evidence])]

theorem otherQuestion :
    let f : LifecycleClick.Entry := .fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)
    let reply : LifecycleClick.Entry := .operatorAnswer 1 words receipt true []
    LifecycleClick.beforeFailures "initial" [f,.returned [("other",[.notBetter])] true,reply] = some (1/2) ∧
    LifecycleClick.beforeFailures "initial" [f,.returned [("initial",[.waiting "other"])] true,reply] =
      some (1/2) ∧
    LifecycleClick.beforeFailures "initial" [f,.returned [("initial",[.operator,.notBetter])] true,reply] =
      some (1/2) ∧
    LifecycleClick.beforeFailures "initial" [f,.returned [("initial",[.notBetter])] true,
      .operatorAnswer 1 words receipt true ["initial"]] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

end LastMove

namespace Checkpoint
attribute [local simp] OpenRow.uncredited
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open SituatedNextMove (ordered winners holeTies additions)
open SituatedMove (names ties)
open SituatedHandOver (attempts)
open WholeClick.Example.TwoFacts (view)

def a := {row x with hole := {(row x).hole with typing := .typed q}}
def b := {row x with hole := {(row x).hole with id := "other"}}
def request : EntryOn Bool := .noneFits "other" x.text.contentHash "author" "No match"
def start : SavedOn Bool :=
  ⟨{WholeClick.Example.TwoFacts.initial.mission with rows := [a,b]},[request],[],none⟩
def input := OpenRow.input start
def good := {LifecycleClick.patternOn x false with rowId := "other"}
def weak := {good with tension := fun _ _ _ => False}
def draft : LifecycleClick.Draft Bool := ⟨weak,LifecycleClick.sampleParts,"writer"⟩
def library : LifecycleClick.ViewOn Bool := {view with entries := [draft.listing]}
def failed : VerdictOn Bool := .fill q (LifecycleClick.evidence .recordedMismatch)
def write : VerdictOn Bool := .supply [.newPattern draft]
def fit : VerdictOn Bool := .fit [(weak,q,.fits)]
def reply : ReplyOn Bool := fun _ _ act => match act with
  | .attemptFill _ => failed
  | .writePattern _ => write
  | _ => fit

def miss : EntryOn Bool := .fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10)
def low : SavedOn Bool :=
  {start with mission := {start.mission with rows := [{a with belief := some (1/10)},b]}, trail := [request,miss]}
def written : SavedOn Bool := {low with trail := low.trail ++
  [.written "other" x.text.contentHash (LifecycleClick.authors [draft])]}
def fitted : SavedOn Bool := {written with trail := written.trail ++ [.fitted (LifecycleClick.note weak q) .fits (some ∅)]}

theorem firstActions :
    actions view start = {.attemptFill "initial",.writePattern "other",.stop} ∧
    actions view low = {.attemptFill "initial",.writePattern "other",.stop} ∧
    actions library written = {.attemptFill "initial",.fitRow "other",.stop} := by
  simp [actions,LifecycleClick.menu,settled,canFill,Available,LifecycleHoleWork.CanWork,
    LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,LifecycleClick.needsWrite,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    written,low,start,a,b,row,request,miss,LifecycleStart.start,WholeClick.Example.TwoFacts.initial,
    LifecycleClick.fresh,LifecycleClick.freshFor,library,view,LifecycleClick.evidence]
  constructor <;> ext <;> simp <;> tauto

theorem openRows :
    delivered start = false ∧ delivered low = false ∧ delivered written = false ∧ delivered fitted = false := by
  simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
    Finset.subset_iff,fitted,written,low,start,a,b,row,LifecycleStart.start,
    WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor]

theorem hand (s : SavedOn Bool) (fixed : s.current = none) (outstanding : delivered s = false)
    (goals : s.mission.wantOf = start.mission.wantOf)
    (base : LifecycleClick.prior s (.attemptFill "initial") = 1/2 ∨ LifecycleClick.prior s (.attemptFill "initial") = 1/10)
    (menu : actions view s = {.attemptFill "initial",.writePattern "other",.stop})
    (quiet : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.reported view s r)
    (noList : ∀ r ∈ s.mission.rows, LifecycleSplit.parentStatement s r = none) :
    plan s view [] = .act (if LifecycleClick.beats s "initial" then .attemptFill "initial"
      else .writePattern "other") [] [] := by
  let ht : 2 ≤ plannedLength := by decide
  have plain : SituatedNextMove.extra view s = [] := by
    apply SituatedNextMove.noExtra
    intro r hr
    apply SituatedNextMove.oneFactNoSplit
    · rw [goals]; simp [start,WholeClick.Example.TwoFacts.initial]; split <;> simp
    · exact quiet r hr
    · exact .inr (noList r hr)
  have table : SituatedMove.catalogue view s [] = .inr [] := by
    have no : names view s = [] := by
      cases h : names view s with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨id,k⟩
        simp [menu] at m
    rw [SituatedMove.catalogue,no]; rfl
  let ok := SituatedMove.inHand _ _ _ _ table
  have empty : additions view [] s ht ok = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a mem
    have win := (SituatedNextMove.addition _ _ _ _ ok a).mp mem
    have offered := SituatedNextMove.planOffered _ _ _ _ ok win
    rw [SituatedNextMove.ordinaryMenu _ _ plain] at offered
    rcases SituatedNextMove.planKind _ _ _ _ ok win plain with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp [menu] at offered
    · exact Fin.elim0 j
  have miss : SituatedNextMove.first (ordered view s) (additions view [] s ht ok) = none := by
    rw [empty]; exact List.find?_eq_none.mpr (by simp)
  have pick : SituatedNextMove.first (ordered view s) (SituatedNextMove.writes view s) =
      some (.writePattern "other") := by
    have m : Action.writePattern "other" ∈ SituatedNextMove.writes view s := by
      simp [SituatedNextMove.writes,menu]
    cases e : SituatedNextMove.first (ordered view s) (SituatedNextMove.writes view s) with
    | none => exact (SituatedNextMove.firstMiss e (SituatedNextMove.covers view s (by simp [menu]) (by simp)) m).elim
    | some a =>
      have q := SituatedNextMove.member e
      simp [SituatedNextMove.writes,menu] at q
      rcases q.1 with h|h|h <;> simp [h] at q ⊢
  have only (u : Action) (mem : u ∈ holeTies view s) :
      u = if LifecycleClick.beats s "initial" then .attemptFill "initial" else .stop := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp mem
    have low := (Finset.mem_filter.mp hz).2
    have m := Finset.mem_filter.mp z.property
    have stop := low ⟨.stop,SituatedNextMove.idle view s⟩
    have live : Action.attemptFill "initial" ∈ SituatedNextMove.holeMenu view s := by
      simp [SituatedNextMove.holeMenu,menu]
    have check := low ⟨.attemptFill "initial",live⟩
    rw [SituatedNextMove.startingOrder _ _ _ _ fixed,LifecycleClick.directG,LifecycleClick.directG] at stop check
    have poss : z.val = .attemptFill "initial" ∨ z.val = .stop := by
      have m' := m.1
      simp [menu] at m'
      rcases m' with h|h|h
      · exact .inl h
      · simp [h] at m
      · exact .inr h
    rcases poss with e|e
    · rw [e] at stop
      by_cases good : LifecycleClick.beats s "initial"
      · simp [e,good]
      · simp [e,good]
        have bad : LifecycleClick.prior s (.attemptFill "initial") = 1/10 := by
          exact base.resolve_left (by intro h; exact good (by rw [LifecycleClick.beats,fixed,h]; exact LifecycleClick.winsHalf))
        change (LifecycleClick.direct (LifecycleClick.prior s (.attemptFill "initial"))).expectedFreeEnergy
          LifecycleFirstStep.obs LifecycleTurnEFE.attemptPolicy 0 ≤ (LifecycleClick.direct (LifecycleClick.prior s .stop)).expectedFreeEnergy
          LifecycleFirstStep.obs LifecycleTurnEFE.returnPolicy 0 at stop
        rw [bad,LifecycleClick.retryScore,SituatedHandOver.stopScore,EReal.coe_le_coe_iff] at stop
        exact (not_le_of_gt LifecycleClick.retryOrder stop).elim
    · rw [e] at check
      by_cases good : LifecycleClick.beats s "initial"
      · rw [LifecycleClick.beats,fixed] at good
        exact (not_le_of_gt good check).elim
      · simp [e,good]
  have noStop : Action.stop ∉ ordered view s := by
    simp [ordered,plain,LifecycleClick.offer]
    intro r _ _ _ _ _
    split_ifs <;> simp
  have chosen : SituatedNextMove.handOver view s =
      if LifecycleClick.beats s "initial" then .attemptFill "initial" else .writePattern "other" := by
    cases e : SituatedNextMove.first (ordered view s) (holeTies view s) with
    | none =>
      obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty view s
      by_cases good : LifecycleClick.beats s "initial"
      · have hit := SituatedNextMove.firstMiss e
          (SituatedNextMove.covers view s (by simp [menu] : Action.attemptFill "initial" ∈ actions view s) (by simp))
        exact (hit (by simpa [only _ ha,good] using ha)).elim
      · simp [SituatedNextMove.handOver,e,pick,good]
    | some a =>
      have eq := only _ (SituatedNextMove.member e)
      by_cases good : LifecycleClick.beats s "initial"
      · simp [SituatedNextMove.handOver,e,eq,good]
      · exact (noStop (by simpa [eq,good] using List.mem_of_find?_eq_some e)).elim
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ outstanding table]
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,outstanding,Bool.false_eq_true,if_false,miss,
    Option.getD_none,chosen,SituatedNextMove.handChosen _ _ _ _ ok miss]
  rw [noTies _ _ (by simp),noTies _ _ (fun u hu v hv => (only u hu).trans (only v hv).symm)]
  split <;> rfl

theorem ask :
    plan written library [weak] = .act (.fitRow "other") [] [] := by
  let ht : 2 ≤ plannedLength := by decide
  have menu := firstActions.2.2
  have extra : SituatedNextMove.extra library written = [] := by
    apply SituatedNextMove.noTextList
    simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,
      LifecycleSplit.parentStatement,written,low,start,a,b,row,request,miss]
  have no : names library written = [] := by
    cases h : names library written with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
      rcases k with ⟨id,k⟩
      simp [menu] at m
  have table : SituatedMove.catalogue library written [weak] = .inr [] := by
    rw [SituatedMove.catalogue,no]; rfl
  let ok := SituatedMove.inHand _ _ _ _ table
  have idle : attempts library written = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i h
    have m := ((SituatedHandOver.offered _ _ _).mp h).1
    simp [menu] at m
    subst i
    exact SituatedHandOver.retryOut _ _ rfl _ rfl h
  have noHand := SituatedNoReturn.noHand ht library [] written ok idle
    (.inr ⟨"other",(SituatedFitRow.offered _ _ _).mpr (by simp [menu])⟩)
  have one (u : Option Action) (mem : u ∈ winners library [] written ht ok) :
      u = some (.fitRow "other") := by
    cases u with
    | none => exact (noHand mem).elim
    | some a =>
      have offered := SituatedNextMove.planOffered _ _ _ _ ok mem
      rw [SituatedNextMove.ordinaryMenu _ _ extra] at offered
      rcases SituatedNextMove.planKind _ _ _ _ ok mem extra with ⟨i,rfl⟩|⟨i,rfl⟩
      · simp [menu] at offered
        simp [offered]
      · exact Fin.elim0 i
  have win : .fitRow "other" ∈ additions library [] written ht ok := by
    obtain ⟨u,h⟩ := SituatedNextMove.planNonempty _ _ _ _ ok
    exact (SituatedNextMove.addition _ _ _ _ ok _).mpr (one u h ▸ h)
  have choose : SituatedNextMove.first (ordered library written) (additions library [] written ht ok) =
      some (.fitRow "other") := by
    cases h : SituatedNextMove.first (ordered library written) (additions library [] written ht ok) with
    | none => exact (SituatedNextMove.firstMiss h
        (SituatedNextMove.covers _ _ (by simp [menu] : Action.fitRow "other" ∈ actions library written)
          (by simp)) win).elim
    | some a => exact one _ ((SituatedNextMove.addition _ _ _ _ ok _).mp (SituatedNextMove.member h))
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRows.2.2.1 table]
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRows.2.2.1,Bool.false_eq_true,if_false,choose,
    Option.getD_some,noTies _ _ (fun u hu v hv => (one u hu).trans (one v hv).symm)]
  rfl

theorem eligible :
    LifecycleFirstFit.EligibleIndex library.text fitted.mission (LifecycleClick.judgments fitted.trail)
      (LifecycleClick.single good) (LifecycleClick.only good) b := by
  have cited : LifecycleFirstFit.Cited library.text b good := by
    refine ⟨rfl,rfl,?_,by simp [good,LifecycleClick.patternOn],by simp [good,LifecycleClick.patternOn],
      by simp [good,LifecycleClick.patternOn]⟩
    intro _ _
    change 0 < 14 ∧ 14 ≤ LifecycleClick.passage.utf8ByteSize
    decide +kernel
  have out : ¬ good.square.thenYields ⊆ (LifecycleFirstFit.facts fitted.mission).holds := by
    simp [good,LifecycleClick.patternOn,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,fitted,written,low,start,a,b,row,WholeClick.Example.TwoFacts.initial,
      LifecycleClick.fresh,LifecycleClick.freshFor]
  refine ⟨by simp [fitted,written,low,start],?_,rfl,⟨rfl,by simp [Filled,b,row],cited,rfl, ?_,
    ⟨⟨false,by simp [LifecycleClick.single,LifecycleClick.only,good,LifecycleClick.patternOn]⟩,trivial,trivial,trivial⟩⟩,?_,out,?_,?_⟩
  · simp [fitted,written,low,start,a,b,row]
  · exact out
  · simp [LifecycleHoleWork.CanWork,Available,fitted,written,low,start,b,row]
  · simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,fitted,written,low,start,request,miss]
  · simp [LifecycleClick.single,LifecycleClick.only,good,LifecycleClick.patternOn,fitted,written,low,start,a,b,row,WholeClick.Example.TwoFacts.initial]

theorem missing :
    plan fitted library [weak,weak] = .missingPattern "other" (LifecycleClick.key weak) := by
  have offered : LifecycleClick.fitsInHand library fitted b = [LifecycleClick.key weak] := by
    have matchOne : ∃ p, LifecycleClick.note p (LifecycleClick.note weak q).statement
        (LifecycleClick.note weak q).judge (LifecycleClick.note weak q).judgment = LifecycleClick.note weak q ∧
        LifecycleClick.listedPattern library b.hole.id p ∧
        p.patternHash ∉ LifecycleClick.refused b.hole.id library.textHash fitted ∧
        LifecycleFirstFit.EligibleIndex library.text fitted.mission (LifecycleClick.judgments fitted.trail)
          (LifecycleClick.single p) (LifecycleClick.only p) b :=
      ⟨good,rfl,⟨rfl,rfl,by simp [library,draft,weak,good,LifecycleClick.key]⟩,by
        simp [LifecycleClick.refused,fitted,written,low,start,request,miss,LifecycleClick.note,
          LifecycleClick.FitReply.fits,LifecycleClick.FitReply.read],eligible⟩
    unfold LifecycleClick.fitsInHand
    rw [show fitted.trail = [request,miss,.written "other" x.text.contentHash (LifecycleClick.authors [draft]),
      .fitted (LifecycleClick.note weak q) .fits (some ∅)] from rfl] at matchOne ⊢
    simp only [List.filterMap_cons,List.filterMap_nil,request,miss]
    simp only [request,miss] at matchOne
    rw [if_pos matchOne]
    simp [library,draft,fitted,written,low,start,request,miss,LifecycleClick.authors,LifecycleClick.Draft.listing,
      LifecycleClick.note,weak,good,LifecycleClick.patternOn,LifecycleClick.FitReply.fits,
      LifecycleClick.FitReply.read,LifecycleClick.citation,LifecycleClick.key]
  have menu : actions library fitted = {.attemptFill "initial",.typeHole "other" (LifecycleClick.key weak),.stop} := by
    have eq : LifecycleClick.offer library fitted b = [.typeHole "other" (LifecycleClick.key weak)] := by
      have full : LifecycleClick.fullInHand library fitted b :=
        ⟨_,_,List.mem_append_right _ (List.mem_singleton_self (EntryOn.fitted (LifecycleClick.note weak q) .fits (some ∅))),
          by rw [offered]; exact List.mem_singleton_self _,rfl,rfl,⟨rfl,rfl⟩,by
          apply Finset.sdiff_subset.trans
          change fitted.mission.wantOf b.hole.id ⊆ {false}
          exact Finset.Subset.rfl⟩
      rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ offered full,if_pos full]; rfl
    simp only [actions,LifecycleClick.menu,show fitted.mission.rows = [{a with belief := some (1/10)},b] from rfl,
      List.flatMap_cons,List.flatMap_nil,eq]
    simp [settled,canFill,Available,LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,fitted,written,low,start,a,b,row,LifecycleStart.start,
      WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor]
    ext; simp; tauto
  let k := ("other",LifecycleClick.key weak)
  have name : k ∈ names library fitted := (SituatedMove.needed _ _ _).mpr (by simp [menu,k])
  have only (u : SituatedMove.Name) (h : u ∈ names library fitted) : u = k := by
    have m := (SituatedMove.needed _ _ _).mp h
    rcases u with ⟨id,z⟩
    simp [menu,k] at m ⊢
    exact m
  have no : ¬ SituatedMove.matchesFit library fitted k weak := by
    rintro ⟨_,_,u,h⟩
    exact h.fit.2.2.2.2.2.2.1
  have table : SituatedMove.catalogue library fitted [weak,weak] = .inl k := by
    unfold SituatedMove.catalogue
    cases h : names library fitted with
    | nil => simp [h] at name
    | cons hd tl =>
      have eq := only hd (by simp [h])
      simp [SituatedMove.scan,eq,SituatedMove.test,no]
  rw [plan,SituatedReplan.compare,SituatedMove.decideMove,if_neg (by simp [openRows.2.2.2])]
  exact SituatedMove.finishEq _ _ _ table _ (fun _ e => by cases e)

theorem firstStep :
    plan start view [] = .act (.attemptFill "initial") [] [] ∧
    (step start view (.attemptFill "initial") failed).after = low := by
  refine ⟨?_,?_⟩
  · rw [hand _ rfl openRows.1 rfl (.inl rfl) firstActions.1 (by simp [LifecycleClick.reported,LifecycleClick.workerHistory,start,request,a,b,row]) (by simp [LifecycleSplit.parentStatement,start,request]),if_pos (show LifecycleClick.beats start "initial"
      from LifecycleClick.winsHalf)]
  · simp [step,SituatedMove.step,failed,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,canFill,Available,
      start,a,b,row,request,LifecycleClick.evidence,LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleSplit.repeatedRevision,LifecycleClick.update,
      LifecycleTurn.Examples.instrument,low,miss]
    norm_num

theorem secondStep :
    plan low view [] = .act (.writePattern "other") [] [] ∧
    (step low view (.writePattern "other") write).after = written ∧
    (SituatedMove.step view low (.writePattern "other") write).2 = library ∧
    extend [] low view (.writePattern "other") write = [weak] := by
  have ok : LifecycleClick.usable view low "other" draft := by
    simp [LifecycleClick.usable,LifecycleClick.copied,draft,weak,good,LifecycleClick.patternOn,view,low,start,b,row,a,
      LifecycleClick.answered,LifecycleClick.refused,request,miss]
  have no : ¬ LifecycleClick.copied view draft := ok.2.2.2.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [hand _ rfl openRows.2.1 rfl (.inr rfl) firstActions.2.1 (by simp [LifecycleClick.reported,LifecycleClick.workerHistory,low,start,request,miss,a,b,row]) (by simp [LifecycleSplit.parentStatement,low,start,request,miss]),if_neg
      (show ¬ LifecycleClick.beats low "initial" from LifecycleClick.losesRetry)]
  · simp [step,SituatedMove.step,write,LifecycleClick.apply,LifecycleClick.additions,
      LifecycleClick.supplyTrail,LifecycleClick.copies,ok,no,written]
    rfl
  · simp [SituatedMove.step,write,LifecycleClick.publish,LifecycleClick.drafts,LifecycleClick.additions,
      ok,library]
    rfl
  · simp [extend,write,LifecycleClick.proposed,LifecycleClick.drafts,LifecycleClick.additions,ok]
    rfl

theorem thirdStep :
    (step written library (.fitRow "other") fit).after = fitted := by
  have ok : LifecycleClick.askable library written "other" weak := by
    simp [LifecycleClick.askable,LifecycleClick.listedPattern,library,draft,LifecycleClick.key,weak,good,
      LifecycleClick.patternOn,view,written,low,start,request,miss,LifecycleClick.answered,LifecycleClick.refused]
  simp only [step,SituatedMove.step,fit,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,
    if_false,List.foldl_cons,List.foldl_nil]
  rw [LifecycleClick.acceptedFit _ _ _ _ _ ok (by simp [library,draft,written,low,start,request,miss,LifecycleClick.authors,LifecycleClick.Draft.listing,
      LifecycleClick.note,weak,good,LifecycleClick.patternOn,LifecycleClick.citation])]
  rw [show LifecycleClick.missing written "other" weak = ∅ from
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (by
      change ({false} : Finset Bool) ⊆ {false}; exact Finset.Subset.rfl))]
  rfl

def trace := drive reply plannedLength start view
theorem runClick :
    click input reply = .work (run input.fed) "a" (.act (.attemptFill "initial") [] []) trace ∧
    trace.moves.map MoveOn.action = [.attemptFill "initial",.writePattern "other",.fitRow "other"] ∧
    trace.last = fitted ∧ trace.ending = .missingPattern "other" (LifecycleClick.key weak) := by
  have quiet : WholeClickDelivered.pending start = false := by
    simp [WholeClickDelivered.pending,start,request,LifecycleClick.judgments]
  have fed : input.fed = raw := by
    rw [input,OpenRow.fed start quiet openRows.1]
    unfold OpenRow.withChance
    have ok : (fun id => if id = "a" then fromSave (some start) else fromSave (V := Bool) none) = raw.feasible := by
      funext id
      by_cases h : id = "a" <;> simp [h]
      all_goals apply Subtype.ext
      · change chance (read start) = (fromSave (V := Unit) none).val
        rw [noSave]; exact (empty start (by simp [start,request,observation])).2
      · rfl
    rw [ok]
  have d := OpenRow.pick start (by rw [show (OpenRow.input start).fed = raw from fed]; exact result3.1.1)
    (by rw [show (OpenRow.input start).fed = raw from fed]; exact disposed3)
    (LifecycleClick.refreshSame _ _ (by simp [start,a,b,row,WholeClick.Example.TwoFacts.initial])) rfl
  refine ⟨?_,?_⟩
  · rw [click,input,d,clearChancesClean _ (by rfl),firstStep.1]
    simp only [WholeClick.complete,show (OpenRow.input start).fuel = none from rfl,show SelectionMissionField.Example.a.id = "a" from rfl,
      show startIssue (OpenRow.input start) "a" = some .noList from rfl,trace]
    exact congrArg (ClickRecordOn.work _ _ _) (by rw [← driveIssue reply plannedLength start view []]; rfl)
  · simp only [trace,show plannedLength = 4 from rfl,driveStepDefault,performed,firstStep.1,
      show reply start view (.attemptFill "initial") = failed from rfl,firstStep.2,
      show (SituatedMove.step view start (.attemptFill "initial") failed).2 = view from rfl,
      show extend [] start view (.attemptFill "initial") failed = [] from rfl,secondStep.1,
      show reply low view (.writePattern "other") = write from rfl,secondStep.2.1,
      secondStep.2.2.1,secondStep.2.2.2,ask,show reply written library (.fitRow "other") = fit from rfl,
      thirdStep,show (SituatedMove.step library written (.fitRow "other") fit).2 = library from rfl,
      show extend [weak] written library (.fitRow "other") fit = [weak,weak] from rfl,missing]
    exact ⟨rfl,trivial,rfl⟩

def cut := storeAt input.saved (click input reply) 1
def ended := store' input reply
theorem saved :
    cut "a" = some low ∧ ended "a" = some fitted := by
  rw [cut,ended,store',runClick.1]
  have three : trace.moves.length = 3 := by simpa using congrArg List.length runClick.2.1
  have checkpoint : trace.moves.take 1 = [step start view (.attemptFill "initial") failed] := by
    simp only [trace,show plannedLength = 4 from rfl,driveStepDefault,driveZero,performed,firstStep.1,
      show reply start view (.attemptFill "initial") = failed from rfl,List.take_succ_cons,List.take_zero]
  have last : saveMoves input.saved "a" trace.moves = Function.update input.saved "a" (some fitted) := by
    have e : saveMoves input.saved "a" trace.moves =
        if trace.moves.isEmpty then input.saved else Function.update input.saved "a" (some (persisted trace.last)) :=
      savedLast reply plannedLength start view input.saved "a" []
    rw [e,runClick.2.2.1,show trace.moves.isEmpty = false from by
      apply List.isEmpty_eq_false_iff.mpr; intro h; rw [h] at three; contradiction]
    rfl
  simp only [storeAt,closeStore,three,show plannedLength = 4 from rfl,show ¬ 3 ≤ 1 by decide,
    show 3 ≤ 4 by decide,if_true,if_false,runClick.2.2.2,checkpoint,
    List.take_of_length_le (show trace.moves.length ≤ 4 from by rw [three]; decide),last]
  simp [saveMoves,firstStep.2,persistedEq low rfl]

theorem answerBoth (st : StoreOn Bool) (s : SavedOn Bool) (i : ℕ) (fixed : s.current = none)
    (saved : st "a" = some s) (endAt : i+1 = s.trail.length)
    (target : LifecycleClick.answerTarget s i = some (LifecycleClick.retryReasons s))
    (mission : s.mission = low.mission)
    (failed : LifecycleClick.beforeFailures "initial" s.trail = some (1/2))
    (one : readings s = [.recordedMismatch]) :
    let t := answer s i words receipt true
    (answerStore st "a" i words receipt true) "a" = some t ∧
    chance (read s) = 2/11 ∧ LifecycleClick.prior s (.attemptFill "initial") = 1/10 ∧
    chance (read t) = 2/3 ∧ LifecycleClick.prior t (.attemptFill "initial") = 1/2 ∧
    t.trail = s.trail ++ [.operatorAnswer i words receipt true ["initial"]] := by
  have ok : (s.trail.drop (i+1)).all (LifecycleClick.mayAnswer words receipt true) = true := by
    simp [endAt]
  have changed : answer s i words receipt true ≠ s := by
    intro eq
    have n := congrArg (fun z : SavedOn Bool => z.trail.length) eq
    simp [answer,ok,target,appendPassive,LifecycleClick.restore] at n
  have rows : s.mission.rows = [{a with belief := some (1/10)},b] := by rw [mission]; rfl
  have prior : LifecycleClick.prior s (.attemptFill "initial") = 1/10 := by
    simp [LifecycleClick.prior,rows,a,row,fixed]
  have ids : LifecycleClick.restoredIds s (LifecycleClick.retryReasons s) = ["initial"] := by
    simp [LifecycleClick.restoredIds,LifecycleClick.retryReasons,LifecycleClick.putsBack,
      mission,low,start,a,b,row,LifecycleClick.beats,fixed,LifecycleClick.liveWins,prior,failed,WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,canFill,Available,waitingNeed,
      LifecycleHoleContext.Filled,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Finset.subset_iff]
  dsimp only
  refine ⟨by simp [answerStore,saved,clearChancesClean s (by simp [fixed])],by rw [read,one,mismatch],prior,
    by rw [read,answeredReadings _ _ _ _ changed,one]; exact initial,?_,?_⟩
  · simp [answer,ok,target,appendPassive,LifecycleClick.restore,LifecycleClick.resetRow,
      LifecycleClick.prior,mission,low,start,a,b,row,WholeClick.Example.TwoFacts.initial,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleClick.retryReasons,LifecycleClick.putsBack,
      LifecycleClick.beats,fixed,LifecycleClick.liveWins,failed,canFill,Available,waitingNeed,
      LifecycleHoleContext.Filled,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Finset.subset_iff]
  · simp [answer,ok,target,appendPassive,LifecycleClick.restore,ids]

theorem cutOff :
    let t := answer low 1 words receipt true
    (answerStore cut "a" 1 words receipt true) "a" = some t ∧
    chance (read low) = 2/11 ∧ LifecycleClick.prior low (.attemptFill "initial") = 1/10 ∧
    chance (read t) = 2/3 ∧ LifecycleClick.prior t (.attemptFill "initial") = 1/2 ∧
    t.trail = low.trail ++ [.operatorAnswer 1 words receipt true ["initial"]] :=
  answerBoth cut low 1 rfl saved.1 rfl (LifecycleClick.lastFailure low 1 q
    (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10) [] rfl rfl) rfl rfl rfl

theorem missingPattern :
    let t := answer fitted 3 words receipt true
    (answerStore ended "a" 3 words receipt true) "a" = some t ∧
    chance (read fitted) = 2/11 ∧ LifecycleClick.prior fitted (.attemptFill "initial") = 1/10 ∧
    chance (read t) = 2/3 ∧ LifecycleClick.prior t (.attemptFill "initial") = 1/2 ∧
    t.trail = fitted.trail ++ [.operatorAnswer 3 words receipt true ["initial"]] :=
  answerBoth ended fitted 3 rfl saved.2 rfl (by simp [LifecycleClick.answerTarget,fitted,written,low,start]) rfl rfl rfl

/-- A negative answer to the bare checkpoint preserves the target.
Both answers refer to the failure itself, at index one. -/
theorem noThenYes :
    let no := answerStore cut "a" 1 "Still blocked" receipt false
    let yes := answerStore no "a" 1 words receipt true
    let t := answer low 1 "Still blocked" receipt false
    let u := answer t 1 words receipt true
    no "a" = some t ∧ yes "a" = some u ∧ chance (read t) = 2/11 ∧
    chance (read u) = 2/3 ∧ LifecycleClick.prior u (.attemptFill "initial") = 1/2 ∧
    answer u 1 words receipt true = u := by
  let t := answer low 1 "Still blocked" receipt false
  let u := answer t 1 words receipt true
  have target := LifecycleClick.lastFailure low 1 q
    (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10) [] rfl rfl
  have next := LifecycleClick.afterNo low 1 "Still blocked" receipt words receipt target rfl
  have first : answerStore cut "a" 1 "Still blocked" receipt false "a" = some t := by
    rw [answerStore,Function.update_self,saved.1]; rfl
  have old : readings t = [.recordedMismatch] :=
    (unchangedReadings low 1 "Still blocked" receipt).trans rfl
  have restored : u = appendPassive (LifecycleClick.restore t (LifecycleClick.retryReasons t))
      (.operatorAnswer 1 words receipt true (LifecycleClick.restoredIds t (LifecycleClick.retryReasons t))) :=
    next.2
  have changed : u ≠ t := by
    intro eq
    have length := congrArg (fun z : SavedOn Bool => z.trail.length) eq
    simp [restored,appendPassive,LifecycleClick.restore] at length
  refine ⟨first,by rw [answerStore,Function.update_self,first]; rfl,by rw [read,old,mismatch],
    by change chance (read (answer t 1 words receipt true)) = _
       rw [read,answeredReadings _ _ _ _ changed,old]; exact initial,?_,
    LifecycleClick.answerTwice t 1 words receipt true⟩
  change LifecycleClick.prior u _ = _
  rw [restored]
  have no : t = appendPassive low (.operatorAnswer 1 "Still blocked" receipt false []) := by
    change answer low 1 "Still blocked" receipt false = _
    unfold answer
    rw [if_pos (show (low.trail.drop (1+1)).all (LifecycleClick.mayAnswer "Still blocked" receipt false) = true from rfl),target]
    rfl
  rw [no]
  simp [appendPassive,LifecycleClick.restore,LifecycleClick.resetRow,LifecycleClick.prior,
    LifecycleClick.retryReasons,LifecycleClick.putsBack,low,start,a,b,row,WholeClick.Example.TwoFacts.initial,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleClick.beats,canFill,Available,waitingNeed,
    LifecycleHoleContext.Filled,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Finset.subset_iff,LifecycleClick.beforeFailures,LifecycleClick.closesFailures,LifecycleClick.failurePrior,
    miss,request,LifecycleClick.evidence,LifecycleTurn.Examples.obs]

end Checkpoint

end
end Answer

namespace DiagnosisExamples
noncomputable section
open LifecycleClick (FillReview Fault evidence seen first pattern typingBelief workerHistory)
open LifecycleStart (row)

def fail : LifecycleTurn.HoleObservation := LifecycleClick.evidence .recordedMismatch
def pass : LifecycleTurn.HoleObservation := {fail with value := .passingWitness}
def claim (fault : Fault) : FillReview :=
  {diagnosis := some ⟨fault, "judge", "second receipt", "The wrong thing was checked."⟩}
def argument (o : LifecycleTurn.HoleObservation) : FillReview :=
  {rebuttal := some ("Please check the replay.", some o)}
def answer (review : FillReview) : LifecycleClick.Verdict := .fill q fail [] (some review)
def reply (review : FillReview) : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => answer review

def attempt (check : FillReview) := step (first x q) (seen x) (.attemptFill "initial") (answer check)
def result (check : FillReview) := (attempt check).after
def low (check : FillReview) := LifecycleClick.appendReturn (result check) reason true
def typedRow := {row x with hole := {(row x).hole with typing := .typed q}}

def entry (check : FillReview) : EntryOn Unit :=
  .fill q fail (1/2) (1/10) [] (some ⟨fail,LifecycleClick.effectiveReview fail check,
    x.text.contentHash,none,LifecycleClick.omittedFault fail check⟩)

theorem failedState (check : FillReview) (ok : LifecycleClick.validReview fail (some check))
    (final : LifecycleClick.finalVerdict fail (some check) = fail) (no : (LifecycleClick.effectiveReview fail check).diagnosis = none ∨
      ∃ d, (LifecycleClick.effectiveReview fail check).diagnosis = some d ∧ d.fault = .work) :
    result check = LifecycleClick.state x (.typed q) (1/10) ((first x q).trail ++ [entry check]) := by
  rw [result,attempt,(LifecycleClick.run_two x q).2.1]
  have clear : LifecycleClick.validReview (LifecycleClick.evidence .recordedMismatch) (some check) := ok
  have same : LifecycleClick.finalVerdict (LifecycleClick.evidence .recordedMismatch) (some check) =
      LifecycleClick.evidence .recordedMismatch := final
  simp only [step,SituatedMove.step,LifecycleClick.apply,answer,fail,clear,same,and_true]
  simp [entry,fail,LifecycleClick.prior,
    LifecycleClick.auditOf,LifecycleClick.writeFill,LifecycleClick.state,LifecycleClick.canFill,
    LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
    LifecycleSplit.repeatedRevision,LifecycleClick.update,LifecycleTurn.Examples.instrument]
  norm_num
  intro a ha
  change (LifecycleClick.effectiveReview fail check).diagnosis = some a at ha
  rcases no with h|⟨d,h,work⟩
  · rw [h] at ha; contradiction
  · rw [h] at ha
    cases ha
    simp [work]

theorem failed (check : FillReview)
    (same : result check = LifecycleClick.state x (.typed q) (1/10) ((first x q).trail ++ [entry check]))
    (no : (LifecycleClick.effectiveReview fail check).diagnosis = none ∨ ∃ d, (LifecycleClick.effectiveReview fail check).diagnosis = some d ∧ d.fault = .work) :
    WholeClick.click i₁ (reply check) = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt check],result check,seen x,.returned reason,some .noList,[pattern x],none,none,false⟩ ∧
    store' i₁ (reply check) "a" = some (low check) ∧
    LifecycleClick.prior (result check) (.attemptFill "initial") = 1/10 ∧ chance (read (low check)) = 2/11 := by
  have held : (attempt check).heldResult = true := by
    rw [MoveOn.heldResult,show (attempt check).after = result check from rfl,same,(LifecycleClick.run_two x q).2.1]
    rfl
  have one : readings (low check) = [.recordedMismatch] := by
    rw [low,same,(LifecycleClick.run_two x q).2.1]; rfl
  have next : plan (result check) (seen x) [pattern x] = .returned reason := by
    rw [same]
    apply SituatedMove.Example.lowPlan x q (show 2 ≤ plannedLength by decide) _ _
    · rw [(LifecycleClick.run_two x q).2.1]; rfl
    · rw [(LifecycleClick.run_two x q).2.1]
      intro r hr
      simp [LifecycleClick.state] at hr
      subst r
      simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,row,entry,fail,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
        LifecycleClick.evidence]
      simp [fail,LifecycleClick.evidence] at no
      rcases no with h|⟨d,h,work⟩
      · simp [h]
      · simp [h,work]
  have eq : WholeClick.click i₁ (reply check) = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt check],result check,seen x,.returned reason,some .noList,[pattern x],none,none,false⟩ := by
    rw [firstMoves _ rfl rfl]
    simp only [driveStepDefault,performed,attemptFit,reply,show step (first x q) (seen x) (.attemptFill "initial") (answer check) =
      attempt check from rfl,show (SituatedMove.step (seen x) (first x q) (.attemptFill "initial") (answer check)).2 =
      seen x from rfl,show extend [pattern x] (first x q) (seen x) (.attemptFill "initial") (answer check) =
      [pattern x] from rfl,show (attempt check).after = result check from rfl,next]
    rfl
  refine ⟨eq,?_,by rw [same]; rfl,by rw [read,one,mismatch]⟩
  rw [store',eq]
  simp [storeAt,closeStore,plannedLength,TraceOn.saved,low,held,
    persistedReturn _ _ _ (show (result check).current = none by rw [same]; rfl),
    show fitStep.heldResult = false from rfl,show typeStep.heldResult = false from rfl]

def damaged : LifecycleClick.Diagnosis := ⟨.statement,"judge","","The statement is wrong."⟩
def unusable : FillReview := {diagnosis := some damaged}

/-- The bad note remains available for checking. It supplies neither a
second update nor a source for a split. The work has been seen. -/
theorem unusableNote :
    store' i₁ (reply unusable) "a" = some (low unusable) ∧
    (low unusable).trail[2]? = some (.fill q fail (1/2) (1/10) []
      (some ⟨fail,{},x.text.contentHash,none,some (damaged,"missing receipt")⟩)) ∧
    LifecycleClick.prior (result unusable) (.attemptFill "initial") = 1/10 ∧
    typingBelief (result unusable) "initial" = 9/10 ∧
    readings (low unusable) = [.recordedMismatch] ∧ chance (read (low unusable)) = 2/11 ∧
    LifecycleClick.seenFill (low unusable) "initial" q fail.artifactRevision = true := by
  have same := failedState unusable
    (by simp [unusable,damaged,fail,LifecycleClick.validReview,LifecycleClick.finalVerdict,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional]) rfl
    (.inl rfl)
  have h := failed unusable same (.inl rfl)
  refine ⟨h.2.1,?_,h.2.2.1,?_,?_,h.2.2.2,?_⟩
  all_goals simp only [low,same,(LifecycleClick.run_two x q).2.1]
  all_goals rfl

theorem workFault :
    let check := claim .work
    store' i₁ (reply check) "a" = some (low check) ∧
    LifecycleClick.prior (result check) (.attemptFill "initial") = 1/10 ∧
    typingBelief (result check) "initial" = 9/10 ∧ chance (read (low check)) = 2/11 := by
  have same := failedState (claim .work)
    (by simp [claim,fail,LifecycleClick.validReview,LifecycleClick.finalVerdict,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional]) rfl
    (.inr ⟨_,rfl,rfl⟩)
  have h := failed (claim .work) same (.inr ⟨_,rfl,rfl⟩)
  exact ⟨h.2.1,h.2.2.1,by rw [same,(LifecycleClick.run_two x q).2.1]; rfl,h.2.2.2⟩

theorem failedAgain :
    let check := argument fail
    store' i₁ (reply check) "a" = some (low check) ∧
    LifecycleClick.prior (result check) (.attemptFill "initial") = 1/10 ∧
    chance (read (low check)) = 2/11 ∧
    workerHistory (low check) typedRow =
      [.fill q fail (1/2) (1/10) [] (some ⟨fail,check,x.text.contentHash,none,none⟩)] := by
  have same := failedState (argument fail)
    (by simp [argument,fail,LifecycleClick.validReview,LifecycleClick.finalVerdict,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional]) rfl
    (.inl rfl)
  have h := failed (argument fail) same (.inl rfl)
  exact ⟨h.2.1,h.2.2.1,h.2.2.2,by rw [low,same,(LifecycleClick.run_two x q).2.1]; rfl⟩

theorem passInstead :
    let check := argument pass
    let s := result check
    store' i₁ (reply check) "a" = some s ∧ LifecycleClick.delivered s = true ∧
    LifecycleClick.prior s (.attemptFill "initial") = 9/10 ∧ readings s = [.passingWitness] ∧ chance (read s) = 18/19 := by
  let check := argument pass
  have passed : result check = LifecycleClick.state x (.filled q) (9/10)
      ((first x q).trail ++ [.fill q pass (1/2) (9/10) [] (some ⟨fail,check,x.text.contentHash,none,none⟩)]) := by
    rw [result,attempt,(LifecycleClick.run_two x q).2.1]
    simp [step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,answer,check,argument,pass,fail,
      LifecycleClick.validReview,LifecycleClick.finalVerdict,LifecycleClick.writeFill,LifecycleClick.state,
      LifecycleClick.canFill,LifecycleHoleRows.Available,row,LifecycleStart.start,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted,LifecycleClick.auditOf,LifecycleClick.effectiveReview,LifecycleClick.omittedFault,
      LifecycleClick.update,LifecycleTurn.Examples.instrument]
    norm_num
  have done : LifecycleClick.delivered (result check) = true := by
    rw [passed]
    simp [LifecycleClick.state,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,row,LifecycleStart.start]
  have eq : WholeClick.click i₁ (reply check) = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt check],result check,seen x,.delivered,some .noList,[pattern x],none,none,false⟩ := by
    rw [firstMoves _ rfl rfl]
    simp only [driveStepDefault,performed,attemptFit,reply,show step (first x q) (seen x) (.attemptFill "initial") (answer check) =
      attempt check from rfl,show (SituatedMove.step (seen x) (first x q) (.attemptFill "initial") (answer check)).2 =
      seen x from rfl,show extend [pattern x] (first x q) (seen x) (.attemptFill "initial") (answer check) =
      [pattern x] from rfl,show (attempt check).after = result check from rfl,
      show plan (result check) (seen x) [pattern x] = .heldAlready from SituatedMove.held _ _ _ _ done]
    rfl
  dsimp only
  refine ⟨?_,done,?_,?_,?_⟩
  · rw [store',eq]
    simp [storeAt,closeStore,saveMoves,plannedLength,attempt,result,check]
  · rw [passed,(LifecycleClick.run_two x q).2.1]; rfl
  · rw [passed,(LifecycleClick.run_two x q).2.1]; rfl
  · rw [read,show readings (result check) = [.passingWitness] from by
      rw [passed,(LifecycleClick.run_two x q).2.1]; rfl,change,initial]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,
      LifecycleTurn.instrumentLikelihood,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
end
end DiagnosisExamples
end DarkTower.WarMachine.SelectionFeasibility.Clicks

namespace DarkTower.WarMachine.SelectionFeasibility.Clicks.Answer
open LifecycleClick (SkimReply SkimNote EntryOn)
open WholeClick WholeClick.Example
open SelectionFeasibility
open SelectionRunRecord (run dispose)
open SelectionMissionField.Example (pin)
open LifecycleClick (state seen appendReturn appendPassive workerHistory)
open LifecycleStart (row)
open scoped Classical
noncomputable section

def reading : SkimReply := {WholeClick.SkimExample.reply with
  row := some "initial", words := "The checker can now be run on this passage."}

def recoveredNote := skimNote (atSave afterFailure) account 1 SelectionMissionField.Example.a pin
  (by decide) reading
def recovered := saveReading afterFailure recoveredNote

theorem afterClick : input3 (store' i₁ misses) = atSave afterFailure := by
  have before : store' i₁ misses "a" = some afterFailure := SelectionFeasibility.Example.failedOnce.1
  have same : store' i₁ misses = (atSave afterFailure).saved := by
    funext id
    by_cases h : id = "a"
    · subst id; exact before
    rw [show (atSave afterFailure).saved id = i₁.saved id from by simp [atSave,input3,h]]
    apply others_untouched
    intro a; rw [failedRun.1]; intro he; cases he; exact h rfl
  rw [same]
  rfl

theorem failedFeed : (atSave afterFailure).fed = {pendingRaw with feasible := fun id => if id = "a" then fromSave (some afterFailure) else fromSave (V := Unit) none} := by
  have openRow : LifecycleClick.delivered afterFailure = false := by
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [LifecycleClick.appendReturn,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  simp [openRow,atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,
    raw,pendingRaw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
    show SelectionMissionField.Example.e.id = "e" from rfl]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    rw [show WholeClickDelivered.pending afterFailure = true from by
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      rfl]
  · funext id; by_cases eq : id = "a" <;> simp [eq]

theorem noteData : recoveredNote.refusal = none ∧ recoveredNote.raised = some (2,1/10,1/2) ∧
    recoveredNote.reply = reading := by
  have base : readBase (atSave afterFailure) SelectionMissionField.Example.a (by decide) = afterFailure := rfl
  have pre : skimRefusal afterFailure (SelectionSkim.key SelectionMissionField.Example.a pin)
      ((atSave afterFailure).view SelectionMissionField.Example.a.id).text reading = none := by
    have can : canRead afterFailure (SelectionSkim.key SelectionMissionField.Example.a pin) := by
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      simp [canRead,consumed,state,appendReturn]
    simp [skimRefusal,reading,WholeClick.SkimExample.reply,SelectionSkim.key,atSave,input3,fixtureView,
      seen,LifecycleClick.passage]
    rw [if_neg (show ¬"Name required.".utf8ByteSize < 4 by decide)]
    exact if_pos can
  have advance : advanceRow afterFailure reading = some (2,1/10,1/2) := by
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [advanceRow,reading,WholeClick.SkimExample.reply,rowFailure,state,appendReturn,
      LifecycleClick.closesFailures,LifecycleClick.failurePrior,LifecycleClick.evidence,
      row,LifecycleHoleContext.Filled,LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.instrument]
    all_goals decide +kernel
  have words : reading.words.toList.all Char.isWhitespace ≠ true := by decide +kernel
  simp only [recoveredNote,skimNote,base,pre,skimChecked,Option.isSome_none,Bool.false_eq_true,if_false,advance,if_neg words]
  exact ⟨trivial,trivial,trivial⟩

theorem restoredState : recovered = state x (.typed q) (1/2) (afterFailure.trail ++ [.skim recoveredNote]) := by
  unfold recovered saveReading
  rw [noteData.2.1,noteData.2.2]
  unfold afterFailure tried bad
  rw [(LifecycleClick.run_failed_fill x q).1]
  rfl

theorem recoveredStore :
    let i := input3 (store' i₁ misses)
    skimStore i 1 reading "a" = some recovered ∧
    LifecycleClick.prior recovered (.attemptFill "initial") = 1/2 ∧
    chance (read recovered) = 2/3 ∧
    recoveredNote.raised = some (2,1/10,1/2) := by
  dsimp only
  rw [afterClick]
  have fed := failedFeed
  have saved : skimStore (atSave afterFailure) 1 reading "a" = some recovered := by
    unfold skimStore
    rw [fed,show SelectionRunRecord.dispose {pendingRaw with feasible := fun id => if id = "a" then fromSave (some afterFailure) else fromSave (V := Unit) none} = .ok account from disposed3]
    change Function.update (atSave afterFailure).saved "a" (some recovered) "a" = _
    simp
  refine ⟨saved,by rw [restoredState]; rfl,?_,noteData.2.1⟩
  · have h := skimChance afterFailure recoveredNote noteData.1
    change (fromSave (some (saveReading afterFailure recoveredNote))).val = _
    rw [h,show (fromSave (some afterFailure)).val = 2/11 from SelectionFeasibility.Example.failedOnce.2.2,noteData.2.2]
    exact SelectionSkim.readings.2.2.2.2.1

theorem wordsForRetry :
    workerHistory recovered {row x with hole := {(row x).hole with typing := .typed q}} =
      [.fill q (LifecycleClick.evidence .recordedMismatch) (1/2) (1/10),.skim recoveredNote] := by
  rw [restoredState]
  unfold afterFailure tried bad
  rw [(LifecycleClick.run_failed_fill x q).1]
  simp [workerHistory,state,row,LifecycleClick.answerFor,LifecycleClick.evidence,LifecycleClick.judge,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    LifecycleClick.appendReturn,noteData.2.1,noteData.2.2,reading]

theorem recoveredNext :
    let i := input3 (skimStore (input3 (store' i₁ misses)) 1 reading)
    let v := result .recordedMismatch
    click i v = .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] [])
      (drive v plannedLength recovered (seen x)) ∧
    LifecycleClick.prior ((store' i v "a").getD recovered) (.attemptFill "initial") = 1/10 ∧
    (i.fed.feasible "a").val = 2/3 ∧
    ((input3 (store' i v)).fed.feasible "a").val = 2/11 := by
  have work := restoredState
  have valid : ready recovered := by
    rw [work]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [ready,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,WholeClickDelivered.pending,LifecycleClick.judgments,
      LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.appendReturn,LifecycleClick.refresh,LifecycleClick.reanchor]
    rfl
  have planEq : plan recovered (seen x) [] = .act (.attemptFill "initial") [] [] := by
    rw [work]
    apply retryPlan
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,LifecycleClick.answerFor,
        LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,LifecycleClick.evidence]
  have saved : skimStore (input3 (store' i₁ misses)) 1 reading = (atSave recovered).saved := by
    funext id
    by_cases h : id = "a"
    · subst id; exact recoveredStore.1
    rw [show (atSave recovered).saved id = i₁.saved id from by simp [atSave,input3,h]]
    rw [otherSkim _ _ _ _ (by
      intro r row
      have atOne : lookup (input3 (store' i₁ misses)) 1 = some SelectionMissionField.Example.a := by
        rw [afterClick,lookup,failedFeed,show dispose {pendingRaw with feasible := fun id => if id = "a" then fromSave (some afterFailure) else fromSave (V := Unit) none} = .ok account from disposed3]
        rfl
      cases row.symm.trans atOne
      exact h),show (input3 (store' i₁ misses)).saved id = store' i₁ misses id from rfl]
    apply others_untouched
    intro a; rw [failedRun.1]; intro he; cases he; exact h rfl
  dsimp only
  rw [saved,show input3 (atSave recovered).saved = atSave recovered from rfl]
  have go := nextWork recovered valid recoveredStore.2.2.1 (result .recordedMismatch)
  rw [clearChancesClean _ (by rw [work]; rfl),planEq] at go
  let m := step recovered (seen x) (.attemptFill "initial") (result .recordedMismatch recovered (seen x) (.attemptFill "initial"))
  let f := state x (.typed q) (1/10) (recovered.trail ++ [secondEntry])
  have next : m.after = f := by
    unfold m f
    rw [work]
    unfold afterFailure tried bad
    rw [(LifecycleClick.run_failed_fill x q).1]
    simp [LifecycleClick.appendReturn,result,step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,LifecycleClick.canFill,
      LifecycleHoleRows.Available,state,row,LifecycleStart.start,evidence₂,LifecycleClick.evidence,LifecycleTurn.Examples.obs,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleSplit.repeatedRevision,LifecycleClick.update,LifecycleTurn.Examples.instrument,secondEntry]
    norm_num
  have stop : plan f (seen x) [] = .returned reason := by
    unfold f
    rw [work]
    apply SituatedMove.Example.lowPlan x q (show 2 ≤ plannedLength by decide) _ _
    · unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      rfl
    · unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      simp [LifecycleClick.reported,LifecycleClick.workerHistory,state,row,LifecycleClick.answerFor,
        LifecycleClick.appendReturn,reason,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
        LifecycleFirstFit.proposal,LifecycleClick.evidence,secondEntry]
  have held : m.heldResult = true := by
    unfold MoveOn.heldResult
    rw [next]
    simp [m,f,step,result,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,
      LifecycleClick.canFill,LifecycleHoleRows.Available,work,state,row,LifecycleStart.start,evidence₂,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleSplit.repeatedRevision,secondEntry]
  have final : store' (atSave recovered) (result .recordedMismatch) "a" =
      some (LifecycleClick.appendReturn f reason true) := by
    rw [store',go]
    simp only [show plannedLength = 4 from rfl,driveStepDefault,performed,planEq,show (SituatedMove.step (seen x) recovered (.attemptFill "initial")
        (result .recordedMismatch recovered (seen x) (.attemptFill "initial"))).2 = seen x from rfl,
      show extend [] recovered (seen x) (.attemptFill "initial")
        (result .recordedMismatch recovered (seen x) (.attemptFill "initial")) = [] from rfl,
      show step recovered (seen x) (.attemptFill "initial")
        (result .recordedMismatch recovered (seen x) (.attemptFill "initial")) = m from rfl,next,stop]
    simp [storeAt,closeStore,TraceOn.saved,held,Ending.advance,persistedReturn _ _ _ (show f.current = none from rfl)]
  refine ⟨go,?_,?_,?_⟩
  · rw [final]; rfl
  · change (fromSave ((atSave recovered).saved "a")).val = _
    rw [show (atSave recovered).saved "a" = some recovered from by simp [atSave,input3]]
    exact recoveredStore.2.2.1
  · change (fromSave (store' (atSave recovered) (result .recordedMismatch) "a")).val = _
    rw [final]
    change chance (belief (readings (LifecycleClick.appendReturn f reason true))) = _
    rw [returned]
    simp only [if_true,List.append_nil]
    have eq : readings f = [.recordedMismatch,.passingWitness,.recordedMismatch] := by
      unfold f
      rw [work]
      unfold afterFailure tried bad
      rw [(LifecycleClick.run_failed_fill x q).1]
      simp [readings,state,appendReturn,scan,observation,reset,keep,secondEntry,evidence₂,
        LifecycleClick.evidence,LifecycleClick.SkimNote.observed,noteData.1,noteData.2.2,reading,
        WholeClick.SkimExample.reply,SelectionSkim.observe,LifecycleTurn.Examples.obs]
    rw [eq,show [LifecycleTurn.ObservationValue.recordedMismatch,.passingWitness,.recordedMismatch] =
      SelectionSkim.observe .no ++ (SelectionSkim.observe .yes ++ [.recordedMismatch]) from rfl,
      SelectionSkim.readChance,SelectionSkim.readChance,mismatch,SelectionSkim.readings.2.2.2.2.1]
    exact SelectionSkim.readings.2.2.1


end
end DarkTower.WarMachine.SelectionFeasibility.Clicks.Answer
