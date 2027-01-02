import DarkTower.WarMachine.WholeClickMeasuredExamples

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


theorem operatorReturn :
    let s := SituatedMove.Example.operator x
    let ds : LifecycleClick.ReturnReasons := [("initial",[.operator])]
    click (atSave s) replies = .work (run raw) "a" (.returned ds)
      ⟨[],s,fixtureView "a",.returned ds,some .noList,[],none,none,false⟩ ∧
    store' (atSave s) replies "a" = some (LifecycleClick.appendReturn s ds false) :=
  stoppedAt _ (by simp [atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    input3,i₁,raw,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
    SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,LifecycleClick.resumeOn,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,LifecycleClick.delivered,
    LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff]; constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan]) rfl _ (LifecycleClick.refreshSame _ _ (by simp [SituatedMove.Example.operator,
    SituatedMove.Example.initial,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,
    LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start])) _ (SituatedMove.Example.onlyOperator x (show 2 ≤ plannedLength by decide))

theorem missingFit :
    let s := LifecycleClick.fitted x q
    let k := LifecycleClick.key (LifecycleClick.pattern x)
    click (atSave s) replies = .work (run raw) "a" (.missingPattern "initial" k)
      ⟨[],s,fixtureView "a",.missingPattern "initial" k,some .noList,[],none,none,false⟩ ∧
    store' (atSave s) replies = (atSave s).saved := by
  let s := LifecycleClick.fitted x q
  have id : s.mission.entry.id = "a" := by rw [show s = _ from LifecycleClick.fittedOne x q]; rfl
  have h : plan s (fixtureView "a") [] = .missingPattern "initial" (LifecycleClick.key (LifecycleClick.pattern x)) :=
    SituatedMove.Example.noPattern x q (show 2 ≤ plannedLength by decide)
  have same : LifecycleClick.refresh x s = s := by
    apply LifecycleClick.refreshSame
    rw [show s = _ from LifecycleClick.fittedOne x q]
    simp [LifecycleClick.state,LifecycleStart.row]
  dsimp only
  have fed : (atSave s).fed = raw := by
    rw [show s = _ from LifecycleClick.fittedOne x q]
    simp [atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,raw,
      show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]
  have cleanResume : clearChances (LifecycleClick.resume x (some s)) = s := by
    change clearChances (LifecycleClick.refresh x s) = s
    rw [same]
    exact clearChancesClean _ (by rw [show s = _ from LifecycleClick.fittedOne x q]; rfl)
  rw [store',click,atSave,handoff _ fed s (by rw [Function.update_self]; exact cleanResume) id,complete,h]
  simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,show (input3 (Function.update i₁.saved "a" (some (LifecycleClick.fitted x q)))).fuel = none from rfl,h]
  exact ⟨rfl,rfl⟩

theorem noSaveOnMissing (i : ClickInputOn V) (v : ReplyOn V) {r t row x s c id k ps}
    (h : decide i = .work r t row x s c (.missingPattern id k) ps)
    (missing : plan s c ps i.fuel = .missingPattern id k) :
    store' i v = i.saved := by
  rw [store',click,h,complete]
  simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,missing]
  rfl

def emptyView : LifecycleClick.View := ⟨"",x.text.contentHash,[]⟩
def emptyReply : Reply := fun _ _ _ => .supply []

theorem emptySupply (n : ℕ) (l : List LifecycleClick.Entry)
    (asked : LifecycleClick.needsWrite "initial" emptyView.textHash l.reverse = true)
    (clear : ¬ LifecycleClick.closed (LifecycleClick.state x .untyped (1/2) l) "initial" emptyView.textHash .write) :
    let t := drive emptyReply n (LifecycleClick.state x .untyped (1/2) l) emptyView
    t.moves.map Move.action = List.replicate n (.writePattern "initial") ∧
    t.ending = .lengthReached n ∧ t.last.trail.length = l.length + n ∧
    t.last.trail = l ++ List.replicate n (.rejected (.writePattern "initial") .noUsablePattern (.supply [])) := by
  have openRow (l : List LifecycleClick.Entry) : LifecycleClick.delivered (LifecycleClick.state x .untyped (1/2) l) = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  induction n generalizing l with
  | zero => rw [driveZero,if_neg (fun h => Bool.false_ne_true ((openRow l).symm.trans h))]; exact ⟨rfl,rfl,rfl,by simp [LifecycleClick.state]⟩
  | succ n ih =>
    have choose : plan (LifecycleClick.state x .untyped (1/2) l) emptyView [] =
        .act (.writePattern "initial") [] [] := by
      apply writePlan _ _ _ _ (openRow l) _ (by
        intro r hr
        simp [LifecycleClick.state,LifecycleStart.start] at hr
        subst r
        exact clear)
      have offer : LifecycleClick.offer emptyView (LifecycleClick.state x .untyped (1/2) l) (LifecycleStart.row x) = [.writePattern "initial"] := by
        have empty : LifecycleClick.fitsInHand emptyView (LifecycleClick.state x .untyped (1/2) l)
            (LifecycleStart.row x) = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro e he
          cases e <;> try rfl
          rename_i f d comparison
          cases d <;> try rfl
          simp [LifecycleClick.listedPattern,emptyView]
        rw [LifecycleClick.emptyOffer _ _ _ empty]
        simpa [LifecycleClick.state,LifecycleStart.row,asked] using clear
      simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
        LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at offer ⊢
      exact (congrArg (fun z => insert Action.stop z.toFinset) offer).trans (Finset.pair_comm _ _)
    simp only [driveStepDefault,performed,choose,emptyReply,step,SituatedMove.step,extend,LifecycleClick.apply,LifecycleClick.additions,LifecycleClick.publish,LifecycleClick.drafts,LifecycleClick.supplyTrail,LifecycleClick.copies,
      List.filterMap_nil,if_true,LifecycleClick.proposed,List.map_nil,List.nil_append,List.append_nil]
    have t := ih (l ++ [.rejected (.writePattern "initial") .noUsablePattern (.supply [])])
      (by simpa [LifecycleClick.needsWrite] using asked)
      (by simpa [LifecycleClick.closed,LifecycleClick.state] using clear)
    dsimp only at t
    rw [List.length_append,List.length_singleton] at t
    refine ⟨by rw [List.map_cons,List.replicate_succ]; exact congrArg (List.cons _) t.1,congrArg Ending.advance t.2.1,?_⟩
    exact ⟨t.2.2.1.trans (by omega),t.2.2.2.trans (by rw [List.replicate_succ,List.append_assoc]; rfl)⟩

def offered (n : ℕ) := {LifecycleClick.pattern x with patternId := toString n, patternHash := toString n}
def four := [offered 0,offered 1,offered 2,offered 3]
def fourView : LifecycleClick.View := ⟨LifecycleClick.passage,x.text.contentHash,LifecycleClick.samples (LifecycleClick.keys four)⟩
def decline (n : ℕ) : Verdict := .fit [(offered n,q,.doesNot)]
def declines : Reply := fun s _ _ => decline s.trail.length
def declined (n : ℕ) : LifecycleClick.Entry := .fitted (LifecycleClick.note (offered n) q (offered n).judge .doesNot) .doesNot (some ∅)
def declinedState (n : ℕ) := LifecycleClick.state x .untyped (1/2) ((List.range n).map declined)

theorem declineStep (n : ℕ) (h : n < 4) (ps : Supply Unit := []) :
    let s := declinedState n
    LifecycleClick.delivered s = false ∧ plan s fourView ps = .act (.fitRow "initial") [] [] ∧
    LifecycleClick.apply fourView s (.fitRow "initial") (declines s fourView (.fitRow "initial")) =
      declinedState (n+1) := by
  dsimp only
  constructor
  · simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  constructor
  · apply askPlan _ _ _ _ (by simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start])
    have offer : LifecycleClick.offer fourView (declinedState n) (LifecycleStart.row x) = [.fitRow "initial"] := by
      have noFit : LifecycleClick.fitsInHand fourView (declinedState n) (LifecycleStart.row x) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        simp [declinedState,LifecycleClick.state] at he
        obtain ⟨i,_,rfl⟩ := he
        rfl
      have noWrite : LifecycleClick.needsWrite "initial" fourView.textHash ((List.range n).map declined).reverse = false := by
        clear noFit h
        induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ,List.map_append,List.reverse_append]; exact ih
      rw [LifecycleClick.emptyOffer _ _ _ noFit]
      simp [declinedState,LifecycleClick.state,LifecycleStart.row,noWrite,declined]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,declinedState,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at offer ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) offer).trans (Finset.pair_comm _ _)
    apply SituatedNextMove.noTextList
    cases hp : List.range n <;> simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,declinedState,declined,hp]
  · have old : (offered n).patternHash ∉ LifecycleClick.answered "initial" fourView.textHash (declinedState n) := by
      simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
        List.filterMap_map,declined,LifecycleClick.note,LifecycleClick.citation,
        offered,LifecycleClick.pattern,LifecycleClick.patternOn,fourView]
    have listed : LifecycleClick.listedPattern fourView "initial" (offered n) := by
      refine ⟨rfl,rfl,?_⟩
      simp only [fourView,LifecycleClick.ViewOn.library,LifecycleClick.sampleKeys,LifecycleClick.keys]
      refine List.mem_map.mpr ⟨offered n,?_,rfl⟩
      interval_cases n <;> simp [four]
    have len : (declinedState n).trail.length = n := by simp [declinedState,LifecycleClick.state]
    have proper : LifecycleClick.mayJudge fourView (declinedState n) (offered n).patternHash (offered n).judge := by
      simp [fourView,LifecycleClick.samples,declinedState,LifecycleClick.state,declined]
    rw [declines,len]
    simp only [
      decline,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,
      LifecycleClick.recordFit,if_neg old,if_neg (not_not.mpr listed),if_pos proper]
    simp only [declinedState,List.range_succ,List.map_append,List.map_singleton]
    rw [show LifecycleClick.missing (LifecycleClick.state x .untyped (1/2) (List.map declined (List.range n))) "initial" (offered n) = ∅ from LifecycleClick.freshMissing x ()]
    rfl

theorem refusedRun :
    let t := drive declines plannedLength (LifecycleClick.resume x none) fourView
    t.moves.map Move.action = List.replicate 4 (.fitRow "initial") ∧
    t.moves.map Move.verdict = (List.range 4).map decline ∧
    LifecycleClick.answered "initial" x.text.contentHash t.last = ["0","1","2","3"] ∧
    t.ending = .lengthReached plannedLength ∧ t.last = declinedState 4 := by
  change (drive declines 4 (declinedState 0) fourView).moves.map Move.action = _ ∧
    (drive declines 4 (declinedState 0) fourView).moves.map Move.verdict = _ ∧
    LifecycleClick.answered "initial" x.text.contentHash (drive declines 4 (declinedState 0) fourView).last = _ ∧
    (drive declines 4 (declinedState 0) fourView).ending = _ ∧ (drive declines 4 (declinedState 0) fourView).last = _
  have stepAt (n k : ℕ) (ps : Supply Unit) (h : n < 4) :
      drive declines (k+1) (declinedState n) fourView ps =
        let v := decline n
        let z := drive declines k (declinedState (n+1)) fourView (ps ++ [offered n])
        {z with moves := step (declinedState n) fourView (.fitRow "initial") v :: z.moves,
                ending := z.ending.advance} := by
    have d := declineStep n h ps
    rw [driveStepDefault,d.2.1]
    dsimp only [performed]
    rw [show (step (declinedState n) fourView (.fitRow "initial")
      (declines (declinedState n) fourView (.fitRow "initial"))).after = declinedState (n+1) from d.2.2]
    rw [show declines (declinedState n) fourView (.fitRow "initial") = decline n from by
      simp [declines,declinedState,LifecycleClick.state]]
    rfl
  rw [stepAt 0 3 [] (by decide),stepAt 1 2 _ (by decide),stepAt 2 1 _ (by decide),stepAt 3 0 _ (by decide)]
  have out : LifecycleClick.delivered (declinedState 4) = false := by
    simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  simp only [driveZero,show 3 + 1 = 4 from rfl,out,Bool.false_eq_true,if_false,Ending.advance]
  exact ⟨rfl,rfl,by simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
    declined,LifecycleClick.note,LifecycleClick.citation,offered,LifecycleClick.pattern,LifecycleClick.patternOn,
    show List.range 4 = [0,1,2,3] from rfl]; decide +kernel,rfl,trivial⟩

def writtenRun : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then LifecycleClick.noneAnswer x else LifecycleClick.altReply x q
  | .writePattern _ => LifecycleClick.supply x
  | .typeHole .. => LifecycleClick.retry x q
  | _ => v₂

theorem writtenThenDelivered :
    let t := drive writtenRun plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)
    let u := drive writtenRun plannedLength t.last t.view
    t.moves.map Move.action = [.fitRow "initial",.writePattern "initial",.fitRow "initial",
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x))] ∧
    t.ending = .lengthReached 4 ∧ t.view = LifecycleClick.enlarged x ∧
    plan t.last t.view [] = .act (.attemptFill "initial") [] [] ∧
    u.moves.map Move.action = [.attemptFill "initial"] ∧ u.ending = .delivered := by
  let c := LifecycleClick.seen x
  let s := LifecycleClick.resume x none
  let a := LifecycleClick.click c s (LifecycleClick.noneAnswer x)
  let b := LifecycleClick.click c a (LifecycleClick.supply x)
  let d := LifecycleClick.next c a (LifecycleClick.supply x)
  let f := LifecycleClick.click d b (LifecycleClick.altReply x q)
  let e := LifecycleClick.click d f (LifecycleClick.retry x q)
  have h := LifecycleClick.writtenFit x q
  have openS : LifecycleClick.delivered s = false := LifecycleClick.freshOpen x ()
  have openA : LifecycleClick.delivered a = false := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp only [LifecycleClick.noneAnswer,LifecycleClick.apply]
    split <;> exact openS
  have openB : LifecycleClick.delivered b = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    exact openA
  have openF : LifecycleClick.delivered f = false := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,h.2.2.2.1]
    simp only [LifecycleClick.altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false]
    unfold LifecycleClick.delivered
    rw [LifecycleClick.fitKeeps]
    exact openB
  have notEmpty : b.trail.isEmpty = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    simp [LifecycleClick.supply,LifecycleClick.apply,LifecycleClick.supplyTrail]
    split_ifs <;> simp_all
  have first := freshFit
  have write := h.2.1
  have fit := h.2.2.2.1
  have typ := h.2.2.2.2.1
  have attempt := h.2.2.2.2.2.1
  have done := h.2.2.2.2.2.2.2
  have proposed : LifecycleClick.additions c a "initial" [.newPattern (LifecycleClick.draft x)] =
      [LifecycleClick.draft x] := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp [LifecycleClick.additions,LifecycleClick.usable,LifecycleClick.copied,LifecycleClick.samples,LifecycleClick.sampleParts,LifecycleClick.keys,LifecycleClick.draft,LifecycleClick.answered,LifecycleClick.refused,
      c,s,LifecycleClick.apply,LifecycleClick.resumeOn,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleClick.noneAnswer,LifecycleClick.alternative,LifecycleClick.pattern,
      LifecycleClick.patternOn,LifecycleStart.row,LifecycleStart.start,LifecycleClick.seen]
  let l : List LifecycleClick.Entry := [.noneFits "initial" x.text.contentHash "author" "no matching tension"]
  let m := l ++ [.written "initial" x.text.contentHash (LifecycleClick.authors [LifecycleClick.draft x])]
  let n := m ++ [LifecycleClick.altNote x q]
  have aa : a = LifecycleClick.state x .untyped (1/2) l := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp [LifecycleClick.apply,LifecycleClick.noneAnswer,c,s,LifecycleClick.seen,l,LifecycleClick.state,
      LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleStart.start,LifecycleStart.row]
  have bb : b = LifecycleClick.state x .untyped (1/2) m := by
    have result := LifecycleClick.writes c a "initial" [.newPattern (LifecycleClick.draft x)] write
    have diff : ¬ LifecycleClick.copied c (LifecycleClick.draft x) := by
      simp [c,LifecycleClick.copied,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.sampleParts,
        LifecycleClick.keys,LifecycleClick.draft]
    simp [LifecycleClick.supplyTrail,proposed,LifecycleClick.copies,diff] at result
    rw [aa] at result
    rw [show b = LifecycleClick.click c a _ from rfl,aa]
    exact result.2
  have ff : f = LifecycleClick.state x .untyped (1/2) n := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,fit,bb,show d = LifecycleClick.enlarged x from h.2.2.1]
    simp only [LifecycleClick.altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [LifecycleClick.acceptedFit _ _ _ _ _ (by
      simp [LifecycleClick.askable,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.answered,LifecycleClick.refused,m,l,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn]
      rfl) ⟨rfl,rfl⟩]
    rw [show LifecycleClick.missing (LifecycleClick.state x .untyped (1/2) m) "initial" (LifecycleClick.alternative x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl
  have writeP : plan a c [] = .act (.writePattern "initial") [] [] := by
    apply writePlan _ _ _ _ openA _ (by rw [aa]; simp [LifecycleClick.state,l])
    rw [aa]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer,
      LifecycleClick.typingKeys,LifecycleClick.fullInHand,l,LifecycleClick.needsWrite,c,LifecycleClick.seen,LifecycleClick.fitsInHand]
    exact Finset.pair_comm _ _
  have fitP : plan b d [LifecycleClick.alternative x] = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ openB
    rw [bb,show d = LifecycleClick.enlarged x from h.2.2.1]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer,
      LifecycleClick.typingKeys,LifecycleClick.fullInHand,m,l,LifecycleClick.needsWrite,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.fitsInHand]
    exact Finset.pair_comm _ _
    apply SituatedNextMove.noTextList
    rw [bb]
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,m,l]
  have typedP : plan f d [LifecycleClick.alternative x,LifecycleClick.alternative x] =
      .act (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x))) [] [] := by
    rw [ff,show d = LifecycleClick.enlarged x from h.2.2.1]
    have named : LifecycleClick.heldFit (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        "initial" (LifecycleClick.alternative x) q := by
      simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.refused,n,m,l,LifecycleClick.altNote,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.key,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.authors,LifecycleClick.samples]
    have ok : LifecycleFirstFit.openQuestion (LifecycleClick.alternative x) (LifecycleClick.judgments n) := by
      simp [LifecycleClick.judgments,n,m,l,LifecycleClick.altNote,LifecycleFirstFit.openQuestion]
    have one : LifecycleClick.fitsInHand (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        (LifecycleStart.row x) = [LifecycleClick.key (LifecycleClick.alternative x)] :=
      LifecycleClick.lastFit _ named (LifecycleClick.alternate x n ok) m rfl (by simp [m,l])
    apply typePlan _ _ _ (LifecycleClick.alternative x) ?_ _ (by simp)
      ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,LifecycleStart.row x,LifecycleClick.alternate x n ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,n,m,l])
    · exact LifecycleClick.freshOpen x ()
    have full := LifecycleClick.fullFit _ (s := LifecycleClick.state x .untyped (1/2) n)
      (r := LifecycleStart.row x) named (LifecycleClick.alternate x n ok)
        (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
    have keys := LifecycleClick.oneKey _ _ _ _ one full
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer] at keys ⊢
    simp [LifecycleClick.state,LifecycleStart.row,LifecycleStart.start] at full
    rw [keys,if_pos full]
    exact Finset.pair_comm (Action.stop) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)))
  have attemptP : plan e d [] = .act (.attemptFill "initial") [] [] := by
    rw [show e = LifecycleClick.click d f _ from rfl,ff,show d = LifecycleClick.enlarged x from h.2.2.1]
    have named : LifecycleClick.heldFit (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        "initial" (LifecycleClick.alternative x) q := by
      simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.refused,n,m,l,LifecycleClick.altNote,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.key,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.authors,LifecycleClick.samples]
    have ok : LifecycleFirstFit.openQuestion (LifecycleClick.alternative x) (LifecycleClick.judgments n) := by
      simp [LifecycleClick.judgments,n,m,l,LifecycleClick.altNote,LifecycleFirstFit.openQuestion]
    have one := LifecycleClick.lastFit (LifecycleClick.enlarged x) (s := LifecycleClick.state x .untyped (1/2) n)
      (r := LifecycleStart.row x) named (LifecycleClick.alternate x n ok) m rfl (by simp [m,l])
    rw [(LifecycleClick.altTyping x q n ok named one).2]
    apply fillPlan _ _ _ _
    · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
        LifecycleStart.row,LifecycleStart.start]
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
        LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]
      exact Finset.pair_comm _ _
    · rfl
    · rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [LifecycleClick.state,LifecycleStart.row] at hr
        subst r
        contradiction
      · simp [LifecycleClick.state,LifecycleStart.row] at hr
        subst r
        have seenReport := h.2.2.2.2
        simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,LifecycleStart.row,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at seenReport
  have firstStep : (step s c (.fitRow "initial") (LifecycleClick.noneAnswer x)).after = a := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]; rfl
  have writeStep : (step a c (.writePattern "initial") (LifecycleClick.supply x)).after = b := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,write]; rfl
  have fitStep : (step b d (.fitRow "initial") (LifecycleClick.altReply x q)).after = f := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,fit]; rfl
  have typeStep : (step f d (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)))
      (LifecycleClick.retry x q)).after = e := by
    rw [show e = LifecycleClick.click d f _ from rfl,LifecycleClick.click,typ]; rfl
  have last : (step e d (.attemptFill "initial") v₂).after = LifecycleClick.click d e v₂ := by
    rw [LifecycleClick.click,attempt]; rfl
  have firstP : plan s c [] = .act (.fitRow "initial") [] [] := first
  have finish : plan (LifecycleClick.click d e v₂) d [] = .heldAlready := by
    simp only [plan,SituatedReplan.compare,SituatedMove.decideMove]
    rw [show LifecycleClick.delivered (LifecycleClick.click d e v₂) = true from done]
    rfl
  dsimp only
  rw [show plannedLength = 4 from rfl]
  change (drive writtenRun 4 s c).moves.map Move.action = _ ∧
    (drive writtenRun 4 s c).ending = _ ∧ (drive writtenRun 4 s c).view = _ ∧
    plan (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view [] = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).moves.map Move.action = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).ending = _
  have next (n : ℕ) (u : SavedOn Unit) (v : ViewOn Unit) (ps : Supply Unit) (act : Action)
      (answer : Verdict) (after : SavedOn Unit) (view : ViewOn Unit) (supply : Supply Unit)
      (pick : plan u v ps = .act act [] []) (sent : writtenRun u v act = answer)
      (change : (step u v act answer).after = after) (look : (SituatedMove.step v u act answer).2 = view)
      (supplyEq : extend ps u v act answer = supply) :
      drive writtenRun (n+1) u v ps =
        let t := drive writtenRun n after view supply
        {t with moves := step u v act answer :: t.moves, ending := t.ending.advance} := by
    rw [driveStepDefault,pick]
    dsimp only [performed]
    rw [sent,change,look,supplyEq]
  rw [next 3 s c [] _ (LifecycleClick.noneAnswer x) a c [] firstP (by simp [writtenRun,show s.trail.isEmpty = true from rfl]) firstStep rfl rfl]
  dsimp only
  rw [next 2 a c [] _ (LifecycleClick.supply x) b d [LifecycleClick.alternative x] writeP rfl writeStep
    (congrArg Prod.snd (SituatedMove.sameStep c a _ _ write.symm))
    (by simp [extend,LifecycleClick.proposed,LifecycleClick.drafts,LifecycleClick.supply,proposed])]
  dsimp only
  rw [next 1 b d [LifecycleClick.alternative x] _ (LifecycleClick.altReply x q) f d [LifecycleClick.alternative x,LifecycleClick.alternative x]
    fitP (by simp [writtenRun,notEmpty]) fitStep rfl rfl]
  dsimp only
  rw [next 0 f d [LifecycleClick.alternative x,LifecycleClick.alternative x] _ (LifecycleClick.retry x q) e d [LifecycleClick.alternative x,LifecycleClick.alternative x]
    typedP rfl typeStep rfl rfl,driveZero]
  simp only [show LifecycleClick.delivered e = false from h.2.2.2.2.2.2.1,Bool.false_eq_true,if_false]
  rw [next 3 e d [] _ v₂ (LifecycleClick.click d e v₂) d [] attemptP rfl last rfl rfl,driveStepDefault,finish]
  exact ⟨rfl,rfl,h.2.2.1,attemptP,rfl,rfl⟩

/- A saved two-fact mission. Both rows are typed and the first needs the
second, so the second is attempted first. The run takes two of four moves. -/
end Example
end
end DarkTower.WarMachine.WholeClick
