import DarkTower.WarMachine.WholeClickTwoFacts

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

namespace Changed
open LifecycleClick (state pattern seen note evidence key)
open LifecycleStart (row)
def pin₂ : LiveField.SourcePin := ⟨"file","hash-2"⟩
def a₂ := {a with pin := some pin₂}
def raw₂ : Raw := {raw with
  pub := {raw.pub with sources := [("a",pin₂),("b",pin),("e",pin)]}
  roster := [e,a₂,b]}
def y := fromRow a₂ ⟨pin₂,pin₂.sha256,"receipt-2"⟩ (by decide)
def input₂ (st : Store) : ClickInput :=
  {input3 st with
    raw := raw₂
    text := fun id => if id = "a" then y.text else i₁.text id
    view := fun id => if id = "a" then seen y else fixtureView id}

def account₂ : Account :=
  [⟨a₂,.old (.old .candidate),["x"]⟩, ⟨b,.old .noBenefitStated,[]⟩, ⟨e,.old (.old .delivered),[]⟩]

theorem disposed₂ : dispose raw₂ = .ok account₂ := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw₂,raw, pub, a₂,a,b,e,SelectionMissionField.Example.row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl

theorem selectedSame (p : String → Bool) (f : String → SelectionLumped.Chance := raw.feasible) :
    selected (run {raw₂ with pending := p, feasible := f}) =
      selected (run {raw with pending := p, feasible := f}) := by
  let raw₂ := {raw₂ with pending := p, feasible := f}
  let raw := {raw with pending := p, feasible := f}
  have keep : selected (run raw₂) = selected (run raw) := by
    have h : SelectionRunRecord.failure raw₂ account₂ = none := by
      change SelectionRunRecord.failure Changed.raw₂ account₂ = none
      decide +kernel
    have h' : SelectionRunRecord.failure raw account = none := by
      change SelectionRunRecord.failure Example.raw account = none
      decide +kernel
    rw [(finishValid raw₂ account₂ (show dispose raw₂ = .ok account₂ from disposed₂) h ((SelectionFeasibility.stops _).1)).1,
      (finishValid raw account (show dispose raw = .ok account from disposed3) h' ((SelectionFeasibility.stops _).1)).1]
    change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu raw₂ account₂)
      (code account₂) raw₂.β raw₂.draw raw₂.budget) =
      SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu raw account)
        (code account) raw.β raw.draw raw.budget)
    have obsEq : obs raw₂ = obs raw := by
      funext i
      unfold obs
      simp only [raw₂,raw,Changed.raw₂,Example.raw,List.find?_cons,show a₂.id = a.id from rfl]
      split
      · rfl
      split
      · rfl
      · rfl
    have f : SelectionMissionField.facts (SelectionBenefitUnrealised.intake account₂) =
      SelectionMissionField.facts (SelectionBenefitUnrealised.intake account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have r : SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake account₂) =
      SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have c : code account₂ = code account := by
      unfold code
      rw [f,r]
    have n : (cs account₂).length = (cs account).length := by
      unfold cs
      rw [c,f]
      rfl
    have cEq : cs account₂ = cs account := by
      unfold cs
      rw [c,f]
      rfl
    have old : (cs account).map (fun c => c.units.image (·.pattern)) = [{0}] := by decide +kernel
    have new : (cs account₂).map (fun c => c.units.image (·.pattern)) = [{0}] := by rw [cEq]; exact old
    have same : menu raw₂ account₂ ≍ menu raw account := by
      unfold menu
      have chanceEq : numberedChance raw₂ account₂ = numberedChance raw account := by
        funext i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
      rw [obsEq,chanceEq]
      rw [SelectionRunRecord.Example.polEq account old,SelectionRunRecord.Example.polEq account₂ new]
      have e (i j : ℕ) (h : i = j) :
          SelectionMissionEvidence.missionMenu raw₂.store (obs raw) raw₂.A raw₂.promised (SelectionBenefitUnrealised.intake account₂)
            (fun _ : Fin i => SelectionBenefitScore.policy) raw₂.focus (numbered raw₂ account₂) raw₂.C (numberedChance raw account) ≍
          SelectionMissionEvidence.missionMenu raw.store (obs raw) raw.A raw.promised (SelectionBenefitUnrealised.intake account)
            (fun _ : Fin j => SelectionBenefitScore.policy) raw.focus (numbered raw account) raw.C (numberedChance raw account) := by
        cases h
        have rel : numbered raw₂ account₂ = numbered raw account := by
          funext u t
          cases t with
          | zero => rfl
          | succ t => cases t <;> rfl
        have link : (SelectionMissionEvidence.missionInputs raw.store (obs raw) raw.A raw.promised
            (SelectionBenefitUnrealised.intake account₂)).1 =
            (SelectionMissionEvidence.missionInputs raw.store (obs raw) raw.A raw.promised
            (SelectionBenefitUnrealised.intake account)).1 := by
          funext t
          cases t with
          | zero => rfl
          | succ t => cases t <;> rfl
        unfold SelectionMissionEvidence.missionMenu
        dsimp only
        rw [f,rel,show raw₂.store = raw.store from rfl,show raw₂.A = raw.A from rfl,
          show raw₂.promised = raw.promised from rfl,link]
        rfl
      exact e _ _ n
    have eq {p q : ℕ} (u : SelectionCascadeTrial.Menu p (SelectionMissionEvidence.Lookup String))
        (v : SelectionCascadeTrial.Menu q (SelectionMissionEvidence.Lookup String)) (h : p = q) (e : u ≍ v) :
        SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun u (code account₂) raw₂.β raw₂.draw raw₂.budget) =
        SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun v (code account) raw.β raw.draw raw.budget) := by
      subst q
      rw [eq_of_heq e,c]
      rfl
    exact eq (menu raw₂ account₂) (menu raw account) n same
  exact keep

def failedChance (id : String) : SelectionLumped.Chance :=
  if id = "a" then ⟨2/11, by norm_num, by norm_num⟩ else SelectionFeasibility.fromSave (V := Unit) none

theorem failedPick : selected (run {raw with feasible := failedChance}) = none := by
  obtain ⟨g,eq,hi⟩ := SelectionFeasibility.failedAny (3/5) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at eq
  refine (solePick _ (show dispose {raw with feasible := failedChance} = .ok account from disposed3)
    (show failure raw account = none by decide +kernel) rfl cost3.le pairs3 g ?_).trans (if_neg hi.not_gt)
  intro j
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  let u := menu {raw with feasible := failedChance} account
  dsimp only
  rw [show u.policies ((pairs u).get j).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get j).2 = 1 from (Prod.mk.inj h).2]
  change SelectionFeasibility.score SelectionFeasibility.preference (2/11)
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) .focused true 1 = _
  rw [SelectionMissionReading.priorQ]
  exact eq

theorem selected₂ : selected (run raw₂) = some 1 :=
  (selectedSame (fun _ => false)).trans result3.1.1

theorem handoff₂ (st : Store) (r : Raw) (fed : (input₂ st).fed = r) (pick : selected (run r) = some 1) (disposed : dispose r = .ok account₂) (z : Saved) (h : clearChances (LifecycleClick.resume y (st "a")) = z)
    (id : z.mission.entry.id = "a") :
    decide (input₂ st) = .work (run r) 1 a₂ y z (seen y) (plan z (seen y) []) := by
  have found : lookup (input₂ st) 1 = some a₂ := by simp [lookup,fed,disposed]; rfl
  unfold decide
  dsimp only
  simp only [fed, pick, found]
  dsimp only [input₂,input3]
  simp only [show a₂.kind ≠ .set [] by decide, show a₂.pin = some pin₂ from rfl,
    show a₂.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false,if_true,
    show y.text.source = pin₂ from rfl, show y.text.contentHash = pin₂.sha256 from rfl]
  rw [dif_neg (not_false)]
  change (if (clearChances (LifecycleClick.resume y (st "a"))).mission.entry.id ≠ "a" then Decision.error (run r) (.wrongSavedId "a")
    else Decision.work (run r) 1 a₂ y (clearChances (LifecycleClick.resume y (st "a")))
      (seen y) (plan (clearChances (LifecycleClick.resume y (st "a"))) (seen y) [])) = _
  rw [h,id]
  simp

def oldFit : Verdict := .fit [(pattern x,q,.doesNot)]
def firstReply : Reply := fun s _ _ => if s.trail.isEmpty then oldFit else .nothing
def oldNote : LifecycleClick.Entry := .fitted (note (pattern x) q (pattern x).judge .doesNot) .doesNot (some ∅)
def mismatch : LifecycleClick.Entry := .rejected (.fitRow "initial") .wrongAction .nothing
def history : List LifecycleClick.Entry := [oldNote,mismatch,mismatch,mismatch]
def before := state x .untyped (1/2) history

theorem refusedFirst :
    let t := drive firstReply plannedLength (LifecycleClick.resume x none) (seen x)
    click i₁ firstReply = .work (run raw) "a" (.act (.fitRow "initial") [] []) t ∧
    t.moves.map Move.action = List.replicate 4 (.fitRow "initial") ∧
    t.last = before ∧ t.ending = .lengthReached 4 ∧
    store' i₁ firstReply "a" = some (LifecycleClick.appendPassive before (.lengthReached 4 false false)) := by
  have d : click i₁ firstReply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (drive firstReply plannedLength (LifecycleClick.resume x none) (seen x)) := by
    rw [click,i₁,handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
      show fixtureView "a" = seen x from rfl,freshFit]
    simp only [startIssue,input3]
    rw [← driveIssue firstReply plannedLength (LifecycleClick.resume x none) (seen x)]
    rfl
  let l := [oldNote]
  have ask (t : List LifecycleClick.Entry) (ps : Supply Unit)
      (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) t) (row x) = [])
      (clear : LifecycleClick.needsWrite "initial" (seen x).textHash t.reverse = false)
      (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) t) "initial" (seen x).textHash .write) (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) t) = []) :
      plan (state x .untyped (1/2) t) (seen x) ps = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen x) (state x .untyped (1/2) t) (row x) = [.fitRow "initial"] := by
      rw [LifecycleClick.emptyOffer _ _ _ no]
      simpa [row,state,clear] using openWrite
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    exact plain
  have f : (step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).after =
      state x .untyped (1/2) l := by
    have named : LifecycleClick.askable (seen x) (LifecycleClick.resume x none) "initial" (pattern x) := by
      exact ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,by simp [LifecycleClick.answered,
        LifecycleClick.refused,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh]⟩
    simp only [step,SituatedMove.step,oldFit,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,
      if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit,if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show LifecycleClick.missing (LifecycleClick.resume x none) "initial" (pattern x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl
  have next (t : List LifecycleClick.Entry) :
      (step (state x .untyped (1/2) t) (seen x) (.fitRow "initial") .nothing).after =
        state x .untyped (1/2) (t ++ [mismatch]) := by rfl
  have openRow : LifecycleClick.delivered before = false := by
    simp [before,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]
  have t : drive firstReply plannedLength (LifecycleClick.resume x none) (seen x) =
      let a := step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit
      let b := step (state x .untyped (1/2) l) (seen x) (.fitRow "initial") .nothing
      let c := step (state x .untyped (1/2) (l ++ [mismatch])) (seen x) (.fitRow "initial") .nothing
      let e := step (state x .untyped (1/2) (l ++ [mismatch,mismatch])) (seen x) (.fitRow "initial") .nothing
      ⟨[a,b,c,e],before,seen x,.lengthReached 4,some .noList,[pattern x],none,none,false⟩ := by
    have later (t : List LifecycleClick.Entry) (k : ℕ)
        (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) t) (row x) = [])
        (clear : LifecycleClick.needsWrite "initial" (seen x).textHash t.reverse = false)
        (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) t) "initial" (seen x).textHash .write)
        (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) t) = [])
        (answer : firstReply (state x .untyped (1/2) t) (seen x) (.fitRow "initial") = .nothing) :
        drive firstReply (k+1) (state x .untyped (1/2) t) (seen x) [pattern x] =
          let z := drive firstReply k (state x .untyped (1/2) (t ++ [mismatch])) (seen x) [pattern x]
          {z with
            moves := step (state x .untyped (1/2) t) (seen x) (.fitRow "initial") .nothing :: z.moves
            ending := z.ending.advance} := by
      rw [driveStepDefault,ask t _ no clear openWrite plain]
      dsimp only [performed]
      rw [answer,next]
      rfl
    rw [show plannedLength = 4 from rfl,driveStepDefault,freshFit]
    dsimp only [performed]
    rw [show firstReply (LifecycleClick.resume x none) (seen x) (.fitRow "initial") = oldFit from rfl,
      f,show (SituatedMove.step (seen x) (LifecycleClick.resume x none) (.fitRow "initial") oldFit).2 = seen x from rfl,
      show extend [] (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit = [pattern x] from rfl,
      later l 2 rfl rfl (by simp [state,l,oldNote]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      later (l ++ [mismatch]) 1 rfl rfl (by simp [state,l,oldNote,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      later (l ++ [mismatch] ++ [mismatch]) 0 rfl rfl (by simp [state,l,oldNote,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      show state x .untyped (1/2) (l ++ [mismatch] ++ [mismatch] ++ [mismatch]) = before from rfl,driveZero]
    simp only [openRow,Bool.false_eq_true,if_false,Ending.advance]
    rfl
  dsimp only
  rw [store',d,t]
  exact ⟨rfl,rfl,rfl,rfl,by
    simp [storeAt,closeStore,saveMoves,plannedLength,TraceOn.saved,TraceOn.lengthEntry,MoveOn.typed,MoveOn.heldResult]
    rw [← one_div, next]
    have made : (step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).created = [oldNote] := by
      change ((step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).after.trail.drop _) = _
      rw [f]
      rfl
    simp only [TraceOn.left,List.flatMap_cons,made]
    rfl⟩

theorem afterLength :
    let i := input₂ (store' i₁ firstReply)
    click i replies = .noMission (run i.fed) ∧ store' i replies = i.saved := by
  dsimp only
  apply noMission
  have saved : store' i₁ firstReply = Function.update i₁.saved "a"
      (some (LifecycleClick.appendPassive before (.lengthReached 4 false false))) := by
    funext id
    by_cases h : id = "a"
    · subst id; rw [Function.update_self]; exact refusedFirst.2.2.2.2
    · rw [Function.update_of_ne h]
      apply others_untouched
      intro a
      rw [refusedFirst.1]
      intro he; cases he; exact h rfl
  rw [saved]
  have fed : (input₂ (Function.update i₁.saved "a" (some (LifecycleClick.appendPassive before
      (.lengthReached 4 false false))))).fed = {raw₂ with feasible := failedChance} := by
    have openRow : LifecycleClick.delivered before = false := by
      simp [before,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
    simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      show LifecycleClick.delivered (LifecycleClick.appendPassive before (.lengthReached 4 false false)) = false from openRow]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,before,LifecycleClick.appendPassive,
      LifecycleClick.judgments,history,oldNote,mismatch,state,SelectionRunRecord.Example.one,
      SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,
      SelectionFeasibility.scan,SelectionFeasibility.observation,failedChance]
    exact SelectionFeasibility.mismatch
  rw [fed]
  exact (selectedSame (fun _ => false) failedChance).trans failedPick

def revised := state y .untyped (1/2) history
def fitted₂ := state y .untyped (1/2) (history ++ [.fitted (note (pattern y) q) .fits (some ∅)])
def typed₂ := state y (.typed q) (1/2)
  (history ++ [.fitted (note (pattern y) q) .fits (some ∅),.typing (LifecycleClick.judge y q .adequate)])
def passed₂ := state y (.filled q) (9/10)
  (history ++ [.fitted (note (pattern y) q) .fits (some ∅),.typing (LifecycleClick.judge y q .adequate),
    .fill q (evidence .passingWitness) (1/2) (9/10)])

theorem revisedStart : LifecycleClick.resume y (some before) = revised ∧
    LifecycleClick.typingBelief revised "initial" = 1/2 ∧
    (pattern x).patternHash ∈ LifecycleClick.refused "initial" x.text.contentHash before ∧
    (pattern y).patternHash ∉ LifecycleClick.answered "initial" y.text.contentHash revised := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      revised,before,state,row,LifecycleStart.start,x,y,input3,pin,pin₂,fromRow,a₂]
    rfl
  · simp [LifecycleClick.refused,before,state,history,oldNote,LifecycleClick.note,LifecycleClick.citation,
      pattern,LifecycleClick.patternOn]
  · simp [LifecycleClick.answered,LifecycleClick.refused,revised,state,history,oldNote,mismatch,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂]

theorem revisedFit : plan revised (seen y) [] = .act (.fitRow "initial") [] [] ∧
    (step revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q)).after = fitted₂ := by
  constructor
  · apply askPlan _ _ _ _ (by simp [revised,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
      LifecycleClick.needsWrite,LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,row,revised,state,
      history,oldNote,mismatch,Finset.subset_iff]
    exact Finset.pair_comm _ _
    apply SituatedNextMove.noTextList
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,revised,history,oldNote]
  · have named : LifecycleClick.askable (seen y) revised "initial" (pattern y) :=
      ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,revisedStart.2.2.2⟩
    simp only [step,SituatedMove.step,LifecycleClick.fitReply,LifecycleClick.apply,List.isEmpty_cons,
      Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit,
      if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show LifecycleClick.missing revised "initial" (pattern y) = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (Finset.subset_univ _))]
    rfl

theorem revisedTyping :
    plan fitted₂ (seen y) [pattern y] = .act (.typeHole "initial" (key (pattern y))) [] [] ∧
    (step fitted₂ (seen y) (.typeHole "initial" (key (pattern y)))
      (LifecycleClick.proposal y q .adequate)).after = typed₂ := by
  have named : LifecycleClick.heldFit (seen y) fitted₂ "initial" (pattern y) q := by
    refine ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,⟨(pattern y).judge,.fits,some ∅,?_,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp [LifecycleClick.refused,fitted₂,state,history,oldNote,mismatch,LifecycleClick.note,
        LifecycleClick.citation,pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂,seen]
  have ok : LifecycleFirstFit.EligibleIndex (seen y).text fitted₂.mission (LifecycleClick.judgments fitted₂.trail)
      (LifecycleClick.single (pattern y)) (LifecycleClick.only (pattern y)) (row y) :=
    LifecycleClick.eligible y fitted₂.trail (by
      simp [LifecycleClick.judgments,fitted₂,state,history,oldNote,mismatch,LifecycleFirstFit.openQuestion])
  constructor
  · apply typePlan _ _ _ (pattern y) ?_ _ (by simp) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,row y,ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,fitted₂,history,oldNote])
    · exact LifecycleClick.freshOpen y ()
    have one : LifecycleClick.offer (seen y) fitted₂ (row y) = [.typeHole "initial" (key (pattern y))] := by
      have one := LifecycleClick.lastFit _ named ok history rfl (by simp [history,oldNote,mismatch])
      have full := LifecycleClick.fullFit _ (r := row y) named ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
      rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,fitted₂,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
      LifecycleClick.canFill,LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
  · change LifecycleClick.apply (seen y) fitted₂ (.typeHole "initial" (key (pattern y)))
      (LifecycleClick.proposal y q .adequate) = typed₂
    rw [LifecycleClick.proposal,show "initial" = (row y).hole.id from rfl,
      LifecycleClick.applyTyping _ _ _ _ named ok (LifecycleClick.oneComparison ok)]
    rfl

/-- The changed text reopens the question at resume. The actual preceding
length ending also lowers feasibility and is checked separately below. -/
theorem secondClick :
    let i := input₂ (Function.update i₁.saved "a" (some before))
    let v : Reply := fun _ _ a => match a with
      | .fitRow _ => LifecycleClick.fitReply y q
      | .typeHole .. => LifecycleClick.proposal y q .adequate
      | _ => v₂
    let t := drive v plannedLength revised (seen y)
    click i v = .work (run raw₂) "a" (.act (.fitRow "initial") [] []) t ∧
    t.moves.map Move.action = [.fitRow "initial",.typeHole "initial" (key (pattern y)),.attemptFill "initial"] ∧
    t.ending = .delivered ∧ store' i v "a" = some passed₂ := by
  let i := input₂ (Function.update i₁.saved "a" (some before))
  let v : Reply := fun _ _ a => match a with
    | .fitRow _ => LifecycleClick.fitReply y q
    | .typeHole .. => LifecycleClick.proposal y q .adequate
    | _ => v₂
  have d : decide i = .work (run raw₂) 1 a₂ y revised (seen y) (plan revised (seen y) []) :=
    handoff₂ _ raw₂ (by
      have openRow : LifecycleClick.delivered before = false := by
        simp [before,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff]
      simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
        i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
        openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,before,
        LifecycleClick.judgments,history,oldNote,mismatch,state,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]) selected₂ disposed₂ _ (by rw [show (Function.update i₁.saved "a" (some before)) "a" = some before from Function.update_self _ _ _]; exact (congrArg clearChances revisedStart.1).trans rfl) rfl
  have eq : click i v = .work (run raw₂) "a" (.act (.fitRow "initial") [] [])
      (drive v plannedLength revised (seen y)) := by
    rw [click,d,complete,revisedFit.1]
    simp only [show startIssue i a₂.id = some .noList from rfl]
    rw [← driveIssue v plannedLength revised (seen y)]
    rfl
  have fill : plan typed₂ (seen y) [pattern y] = .act (.attemptFill "initial") [] [] := by
    apply fillPlan _ _ _ _ (by simp [typed₂,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,typed₂,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
        LifecycleClick.canFill,LifecycleHoleRows.Available]
      exact Finset.pair_comm _ _
    · rfl
    · rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [typed₂,state,row] at hr
        subst r
        contradiction
      · simp [typed₂,state,row] at hr
        subst r
        simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,typed₂,state,row,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at h
  have pass : (step typed₂ (seen y) (.attemptFill "initial") v₂).after = passed₂ := by
    change LifecycleClick.apply (seen y) typed₂ (.attemptFill "initial") v₂ = passed₂
    have h := LifecycleClick.fillClick (seen y) y q (history ++ [.fitted (note (pattern y) q) .fits (some ∅),
      .typing (LifecycleClick.judge y q .adequate)]) .passingWitness (by rfl)
    rw [LifecycleClick.click,(LifecycleClick.fillChoice _ _ _ _ _ rfl).1] at h
    rw [typed₂,v₂,h]
    norm_num [passed₂,LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  have done : plan passed₂ (seen y) [pattern y] = .heldAlready :=
    SituatedMove.held _ _ _ _ (by simp [passed₂,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
  dsimp only
  refine ⟨eq,?_⟩
  rw [store',eq]
  have expand : drive v plannedLength revised (seen y) =
      let a := step revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q)
      let b := step fitted₂ (seen y) (.typeHole "initial" (key (pattern y))) (LifecycleClick.proposal y q .adequate)
      let c := step typed₂ (seen y) (.attemptFill "initial") v₂
      ⟨[a,b,c],passed₂,seen y,.delivered,some .noList,[pattern y],none,none,false⟩ := by
    rw [show plannedLength = 4 from rfl,driveStepDefault,revisedFit.1]
    dsimp only [performed]
    rw [show v revised (seen y) (.fitRow "initial") = LifecycleClick.fitReply y q from rfl,
      revisedFit.2,show (SituatedMove.step (seen y) revised (.fitRow "initial") (LifecycleClick.fitReply y q)).2 = seen y from rfl,
      show extend [] revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q) = [pattern y] from rfl,
      driveStepDefault,revisedTyping.1]
    dsimp only [performed]
    rw [show v fitted₂ (seen y) (.typeHole "initial" (key (pattern y))) = LifecycleClick.proposal y q .adequate from rfl,
      revisedTyping.2,show (SituatedMove.step (seen y) fitted₂ (.typeHole "initial" (key (pattern y)))
        (LifecycleClick.proposal y q .adequate)).2 = seen y from rfl,
      show extend [pattern y] fitted₂ (seen y) (.typeHole "initial" (key (pattern y)))
        (LifecycleClick.proposal y q .adequate) = [pattern y] from rfl,driveStepDefault,fill]
    dsimp only [performed]
    rw [show v typed₂ (seen y) (.attemptFill "initial") = v₂ from rfl,pass,
      show (SituatedMove.step (seen y) typed₂ (.attemptFill "initial") v₂).2 = seen y from rfl,
      show extend [pattern y] typed₂ (seen y) (.attemptFill "initial") v₂ = [pattern y] from rfl,driveStepDefault,done]
    rfl
  rw [expand]
  exact ⟨rfl,rfl,by simp [storeAt,closeStore,saveMoves,plannedLength,pass,show passed₂.current = none by rw [← pass]; simp [typed₂,state]]⟩

theorem keepStatement :
    let i := input₂ i₂.saved
    let s := LifecycleClick.first x q
    let t := drive replies plannedLength s (seen y)
    click i replies = .work (run {raw₂ with pending := (· == "a")}) "a" (.act (.attemptFill "initial") [] []) t ∧
    t.moves.map Move.action = [.attemptFill "initial"] ∧ t.ending = .delivered ∧
    store' i replies "a" = some (LifecycleClick.second x q) := by
  let s := LifecycleClick.first x q
  have t := LifecycleClick.run_two x q
  have h : LifecycleClick.resume y (i₂.saved "a") = s := by
    rw [fixture_click2.1]
    exact LifecycleClick.refreshTyped _ _ (by rw [t.2.1]; simp [state])
  have fed : (input₂ i₂.saved).fed = {raw₂ with pending := (· == "a")} := by
    simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₂,i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,t.2.2.2.1]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      rw [t.2.1]; rfl
    · funext id; by_cases eq : id = "a" <;> simp [eq,t.2.1]
      rfl
  have picked : selected (run {raw₂ with pending := (· == "a")}) = some 1 := by
    have eq : selected (run {raw₂ with pending := (· == "a")}) = selected (run {raw with pending := (· == "a")}) := by
      exact selectedSame (· == "a")
    rw [eq]
    exact typedSelected
  have decision := handoff₂ i₂.saved _ fed picked disposed₂ s ((congrArg clearChances h).trans (clearChancesClean _ (by rw [show s = _ from t.2.1]; rfl)))
    (by rw [show s = _ from t.2.1]; rfl)
  have pick : plan s (seen y) [] = .act (.attemptFill "initial") [] [] := by
    rw [show s = _ from t.2.1]
    apply fillPlan _ _ _ _ (by rw [← t.2.1]; exact t.2.2.2.1) _ rfl rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [state,row] at hr
        subst r
        contradiction
      · simp [state,row] at hr
        subst r
        simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,state,row,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at h
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available]
    exact Finset.pair_comm _ _
  have finish : (step s (seen y) (.attemptFill "initial") v₂).after = LifecycleClick.second x q := by
    rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]
    rfl
  have done : plan (LifecycleClick.second x q) (seen y) [] = .heldAlready :=
    SituatedMove.held _ _ _ _ t.2.2.2.2.2.2
  have eq : click (input₂ i₂.saved) replies = .work (run {raw₂ with pending := (· == "a")}) "a"
      (.act (.attemptFill "initial") [] []) (drive replies plannedLength s (seen y)) := by
    rw [click,decision,complete,pick]
    simp only [show startIssue (input₂ i₂.saved) a₂.id = some .noList from rfl]
    rw [← driveIssue replies plannedLength s (seen y)]
    rfl
  dsimp only
  refine ⟨eq,?_⟩
  rw [store',eq]
  have trace : drive replies plannedLength s (seen y) =
      ⟨[step s (seen y) (.attemptFill "initial") v₂],LifecycleClick.second x q,
        seen y,.delivered,some .noList,[],none,none,false⟩ := by
    rw [show plannedLength = 4 from rfl,driveStepDefault,pick]
    dsimp only [performed]
    rw [show replies s (seen y) (.attemptFill "initial") = v₂ from rfl,finish,
      show (SituatedMove.step (seen y) s (.attemptFill "initial") v₂).2 = seen y from rfl,
      show extend [] s (seen y) (.attemptFill "initial") v₂ = [] from rfl,driveStepDefault,done]
    rfl
  rw [trace]
  exact ⟨rfl,rfl,by simp [storeAt,closeStore,saveMoves,plannedLength,finish]⟩

def declineTyping : Verdict := LifecycleClick.proposal x q .inadequate
def oldReply : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then v₀ else .nothing
  | .typeHole .. => declineTyping
  | _ => .nothing

def declined := state x .untyped (1/2)
  [.fitted (note (pattern x) q) .fits (some ∅),.typing (LifecycleClick.judge x q .inadequate)]

theorem oldDecline :
    (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).after = declined := by
  let l : List LifecycleClick.Entry := [.fitted (note (pattern x) q) .fits (some ∅)]
  rw [LifecycleClick.fittedOne]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,state,l]⟩
  change LifecycleClick.apply (seen x) (state x .untyped (1/2) l)
    (.typeHole (row x).hole.id (key (pattern x))) (LifecycleClick.proposal x q .inadequate) = declined
  rw [LifecycleClick.proposal,LifecycleClick.applyTyping _ _ _ _ named ok (LifecycleClick.oneComparison ok)]
  rfl

theorem asksAgain (z : StartInput) (l : List LifecycleClick.Entry) (ps : Supply Unit)
    (none : ∀ i f t mark, LifecycleClick.EntryOn.noneFits i (seen z).textHash f t mark ∉ l)
    (old : ∀ (f : LifecycleClick.FitNote Unit) comparison, LifecycleClick.EntryOn.fitted f .fits comparison ∈ l →
      f.cited.textHash ≠ (seen z).textHash)
    (openWrite : ¬ LifecycleClick.closed (state z .untyped (1/2) l) (row z).hole.id (seen z).textHash .write) (plain : SituatedNextMove.extra (seen z) (state z .untyped (1/2) l) = []) :
    plan (state z .untyped (1/2) l) (seen z) ps = .act (.fitRow "initial") [] [] := by
  apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start])
  have one := LifecycleClick.newText (seen z) (state z .untyped (1/2) l) (row z) none old openWrite
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
    LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
  exact plain

def oldLast := state x .untyped (1/2) (declined.trail ++ [mismatch,mismatch])
def oldSave := LifecycleClick.appendPassive oldLast (.lengthReached 4 false false)

theorem oldClick : store' i₁ oldReply "a" = some oldSave := by
  have h := firstPair oldReply rfl declineTyping rfl
  dsimp only at h
  rw [oldDecline,show extend [pattern x] (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping =
    [pattern x] from rfl] at h
  have ask (l : List LifecycleClick.Entry) (ps : Supply Unit)
      (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) l) (row x) = [])
      (clear : LifecycleClick.needsWrite "initial" (seen x).textHash l.reverse = false)
      (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) l) "initial" (seen x).textHash .write) (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) l) = []) :
      plan (state x .untyped (1/2) l) (seen x) ps = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen x) (state x .untyped (1/2) l) (row x) = [.fitRow "initial"] := by
      rw [LifecycleClick.emptyOffer _ _ _ no]
      simpa [row,state,clear] using openWrite
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    exact plain
  let t := state x .untyped (1/2) (declined.trail ++ [mismatch])
  have a : plan declined (seen x) [pattern x] = .act (.fitRow "initial") [] [] := by
    apply ask _ _ _ rfl (by simp [state]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state])
    simp [LifecycleClick.fitsInHand,state,LifecycleClick.refused,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,seen,row]
    grind
  have stepOne : (step declined (seen x) (.fitRow "initial") .nothing).after = t := rfl
  have stepTwo : (step t (seen x) (.fitRow "initial") .nothing).after = oldLast := rfl
  have b' : plan t (seen x) [pattern x] = .act (.fitRow "initial") [] [] := by
    apply ask _ _ _ rfl (by simp [state,declined,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,declined])
    simp [LifecycleClick.fitsInHand,declined,state,LifecycleClick.refused,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,seen,row,mismatch]
    grind
  rw [store',h]
  rw [driveStepDefault,a]
  dsimp only [performed]
  rw [show oldReply declined (seen x) (.fitRow "initial") = .nothing from rfl,stepOne,
    show (SituatedMove.step (seen x) declined (.fitRow "initial") .nothing).2 = seen x from rfl,
    show extend [pattern x] declined (seen x) (.fitRow "initial") .nothing = [pattern x] from rfl,
    driveStepDefault,b']
  dsimp only [performed]
  rw [show oldReply t (seen x) (.fitRow "initial") = .nothing from rfl,stepTwo,
    show (SituatedMove.step (seen x) t (.fitRow "initial") .nothing).2 = seen x from rfl,
    show extend [pattern x] t (seen x) (.fitRow "initial") .nothing = [pattern x] from rfl,driveZero]
  have typed : (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).typed = false := by
    unfold MoveOn.typed
    rw [oldDecline]
    rfl
  simp [storeAt,closeStore,saveMoves,plannedLength,stepTwo,Ending.advance,TraceOn.saved,TraceOn.lengthEntry,typed,
    show fitStep.typed = false from rfl,show fitStep.heldResult = false from rfl,
    show (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).heldResult = false from rfl,
    show (step declined (seen x) (.fitRow "initial") .nothing).heldResult = false from rfl,
    show (step t (seen x) (.fitRow "initial") .nothing).heldResult = false from rfl,
    show (step declined (seen x) (.fitRow "initial") .nothing).typed = false from rfl,
    show (step t (seen x) (.fitRow "initial") .nothing).typed = false from rfl,
    show LifecycleClick.delivered oldLast = false from
    by simp [oldLast,state,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,row,LifecycleStart.start]]
  have made : fitStep.created = [.fitted (note (pattern x) q) .fits (some ∅)] := by
    change fitStep.after.trail.drop _ = _
    rw [firstSteps.1,LifecycleClick.fittedOne]
    rfl
  have unused : (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).created = [] := rfl
  simp only [TraceOn.left,List.flatMap_cons,made,unused]
  simp [MoveOn.created,remaining,previousBare,oldLast,declined,state,
    LifecycleClick.refused,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.judge,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    pattern,LifecycleClick.patternOn,seen,mismatch,step,row,oldSave,appendPassive]

def moved : StartInput :=
  {x with text := {x.text with source := {x.text.source with path := "elsewhere"}, receiptHash := "new"}}

theorem movedFile :
    let s := LifecycleClick.resume moved (some oldSave)
    s.mission.rows = (state moved .untyped (1/2) oldSave.trail).mission.rows ∧
    LifecycleClick.typingBelief s "initial" = 1/10 ∧
    (pattern x).patternHash ∈ LifecycleClick.refused "initial" moved.text.contentHash s ∧
    plan s (seen moved) [] = .act (.fitRow "initial") [] [] := by
  dsimp only
  have resumed : LifecycleClick.resume moved (some oldSave) = state moved .untyped (1/2) oldSave.trail := by
    simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      oldSave,LifecycleClick.appendPassive,oldLast,state,row,LifecycleStart.start,moved,x,input3,pin,fromRow]
  rw [resumed]
  refine ⟨rfl,?_,?_,?_⟩
  · norm_num [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide,moved]
  · simp [LifecycleClick.refused,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,moved]
  · apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen moved) (state moved .untyped (1/2) oldSave.trail) (row moved) =
        [.fitRow "initial"] := by
      let t := state moved .untyped (1/2) oldSave.trail
      have old : (pattern x).patternHash ∈ LifecycleClick.refused (row moved).hole.id (seen moved).textHash t := by
        simp [LifecycleClick.refused,t,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,LifecycleClick.patternOn,moved]
        rfl
      have empty : LifecycleClick.fitsInHand (seen moved) t (row moved) = [] := by
        unfold LifecycleClick.fitsInHand
        change List.filterMap _ [.fitted (note (pattern x) q) .fits (some ∅),.typing (LifecycleClick.judge x q .inadequate),
          mismatch,mismatch,.lengthReached 4 false false] = []
        simp only [mismatch,List.filterMap_cons,List.filterMap_nil]
        rw [if_neg]
        rintro ⟨p,h,_,good,_⟩
        have hash : p.patternHash = (pattern x).patternHash := congrArg (fun f => f.cited.hash) h
        exact good (hash.symm ▸ old)
      rw [LifecycleClick.emptyOffer _ _ _ empty]
      simp [t,LifecycleClick.needsWrite,state,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch]
      rfl
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    apply SituatedNextMove.noTextList
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,oldSave,LifecycleClick.appendPassive,oldLast,declined]

/- The approved fit is supplied with its original reading. The next click
uses today's pin, types once and attempts the row without asking again. -/
namespace MovedFit

def saved := LifecycleClick.fitted moved q
def current := LifecycleClick.resume x (some saved)
def input := {atSave saved with patterns := fun _ => [pattern moved]}
def response : Reply := fun _ _ act => match act with
  | .typeHole .. => LifecycleClick.proposal moved q .adequate
  | _ => v₂
def known : List LifecycleClick.Entry := [.fitted (note (pattern moved) q) .fits (some ∅)]

theorem resumed : current = state x .untyped (1/2) known := by
  rw [current,saved,LifecycleClick.fittedOne]
  simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
    moved,x,input3,pin,fromRow,state,row,LifecycleStart.start,known]

theorem canType :
    LifecycleClick.heldFit (seen x) current "initial" (pattern moved) q ∧
    LifecycleFirstFit.EligibleIndex (seen x).text current.mission
      (LifecycleClick.judgments current.trail) (LifecycleClick.single (pattern moved))
      (LifecycleClick.only (pattern moved)) (row x) := by
  rw [resumed]
  refine ⟨⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys,pattern,LifecycleClick.patternOn]⟩,
    ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [LifecycleClick.refused,state,known]⟩,?_⟩
  have e := LifecycleClick.eligible moved known (by simp [LifecycleFirstFit.openQuestion,
    LifecycleClick.judgments,known])
  refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,?_,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,?_,e.fresh,?_⟩
  · have c := e.fit.2.2.1
    exact ⟨rfl,by simp [LifecycleHoleContext.Filled,row],
      ⟨rfl,rfl,c.2.2⟩,rfl,by simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
         LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start],
      ⟨⟨(),by simp [LifecycleClick.single,LifecycleClick.only,pattern,LifecycleClick.patternOn]⟩,
       trivial,trivial,trivial⟩⟩
  · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,LifecycleClick.single,
      LifecycleClick.only,pattern,LifecycleClick.patternOn]
  · intro t h _ ne
    exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp h))).elim

theorem firstMove : plan current (seen x) [pattern moved] = .act typeStep.action [] [] := by
  have named := canType.1
  have ok := canType.2
  have one : LifecycleClick.offer (seen x) current (row x) =
      [.typeHole "initial" (key (pattern moved))] := by
    have full := LifecycleClick.fullFit _ named ok (LifecycleClick.oneComparison ok)
    rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ (LifecycleClick.lastFit _ named ok [] (by rw [resumed]; rfl) (by simp)) full,if_pos full]
    rfl
  apply typePlan _ _ _ (pattern moved) ?_ _ (by simp) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,row x,ok⟩
    (by apply SituatedNextMove.noTextList
        simp [resumed,LifecycleClick.workerReady,LifecycleClick.canFill,row,
          LifecycleSplit.parentStatement,state,known])
  · rw [resumed]
    exact LifecycleClick.freshOpen x ()
  rw [resumed] at one ⊢
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
    LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)

def typed := state x (.typed q) (1/2) (known ++ [.typing (LifecycleClick.judge x q .adequate)])
def done := state x (.filled q) (9/10) (typed.trail ++ [.fill q (evidence .passingWitness) (1/2) (9/10)])

theorem worked :
    (step current (seen x) typeStep.action (response current (seen x) typeStep.action)).after = typed ∧
    plan typed (seen x) [pattern moved] = .act (.attemptFill "initial") [] [] ∧
    (step typed (seen x) (.attemptFill "initial") v₂).after = done ∧ LifecycleClick.delivered done = true := by
  refine ⟨?_,?_,?_,?_⟩
  · change LifecycleClick.apply (seen x) current (.typeHole (row x).hole.id (key (pattern moved)))
      (.typing (pattern moved) q "adequacy-review" .adequate) = _
    rw [LifecycleClick.applyTyping _ _ _ _ canType.1 canType.2 (LifecycleClick.oneComparison canType.2)]
    unfold LifecycleFirstFit.write
    rw [resumed]
    rfl
  · have one : LifecycleClick.actions (seen x) typed = {.attemptFill "initial",.stop} :=
      SituatedMove.Example.typedMenu _ _ _ _
    apply fillPlan _ _ _ _ _ one rfl rfl (oneFactPlan _ _ _ one (by
      simp [typed,known,state,LifecycleClick.reported,LifecycleClick.workerHistory,row,LifecycleClick.judge,List.takeWhile_cons,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]) (by simp [typed,state]))
    simp [typed,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]
  · change LifecycleClick.apply (seen x) typed (.attemptFill "initial") v₂ = _
    rw [← show LifecycleClick.click (seen x) typed v₂ =
      LifecycleClick.apply (seen x) typed (.attemptFill "initial") v₂ from by
        rw [LifecycleClick.click]
        exact congrArg (fun a => LifecycleClick.apply (seen x) typed a v₂)
          (LifecycleClick.fillChoice (seen x) x q (1/2) _ rfl).1]
    rw [typed,v₂,LifecycleClick.fillClick _ _ _ _ _ (by rfl)]
    norm_num [done,typed,LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.instrument]
    rfl
  · simp [done,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]

theorem next :
    let t := drive response plannedLength current (seen x) [pattern moved]
    click input response = .work (run raw) "a" (.act typeStep.action [] []) t ∧
    t.moves.map MoveOn.action = [typeStep.action,.attemptFill "initial"] ∧
    t.last = done ∧ t.ending = .delivered ∧
    t.last.trail.head? = some (.fitted (note (pattern moved) q) .fits (some ∅)) := by
  have fed : input.fed = raw := by
    simp [input,atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,
      raw,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      saved,LifecycleClick.fittedOne,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,
      LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
      SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]
  have lookup : WholeClick.lookup input 1 = some a := by simp [WholeClick.lookup,fed,disposed3]; rfl
  have d : decide input = .work (run raw) 1 a x current (seen x) (.act typeStep.action [] []) [pattern moved] := by
    unfold decide
    dsimp only
    simp only [fed,result3.1.1,lookup]
    rw [dif_neg (show a.kind ≠ .set [] by decide)]
    rw [show a.pin = some pin from rfl]
    dsimp only
    rw [if_neg (show ¬ ((input.text a.id).source ≠ pin ∨ (input.text a.id).contentHash ≠ pin.sha256) from by
      simp [input,atSave,input3])]
    change (if (clearChances current).mission.entry.id ≠ "a" then _ else
      Decision.work (run raw) 1 a x (clearChances current) (seen x)
        (plan (clearChances current) (seen x) [pattern moved]) [pattern moved]) = _
    rw [clearChancesClean _ (by rw [resumed]; rfl)]
    rw [firstMove]
    simp [resumed,state,LifecycleStart.start,x,fromRow,show a.id = "a" from rfl]
  dsimp only
  rw [click,d]
  refine ⟨?_,?_⟩
  · simp only [complete,show a.id = "a" from rfl,show startIssue input "a" = some .noList from rfl]
    exact congrArg (ClickRecordOn.work _ _ _) (by rw [← driveIssue response plannedLength current (seen x) [pattern moved]]; rfl)
  · simp only [show plannedLength = 4 from rfl,driveStepDefault,performed,firstMove,worked.1,
      show (SituatedMove.step (seen x) current typeStep.action (response current (seen x) typeStep.action)).2 =
        seen x from rfl,show extend [pattern moved] current (seen x) typeStep.action
        (response current (seen x) typeStep.action) = [pattern moved] from rfl,worked.2.1,
      show response typed (seen x) (.attemptFill "initial") = v₂ from rfl,worked.2.2.1,
      show (SituatedMove.step (seen x) typed (.attemptFill "initial") v₂).2 = seen x from rfl,
      show extend [pattern moved] typed (seen x) (.attemptFill "initial") v₂ = [pattern moved] from rfl,
      show plan done (seen x) [pattern moved] = .heldAlready from SituatedMove.held _ _ _ _ worked.2.2.2]
    exact ⟨rfl,trivial,rfl,rfl⟩

end MovedFit

theorem typingChanged :
    let i := input₂ (store' i₁ oldReply)
    let s := LifecycleClick.resume y (i.saved "a")
    LifecycleClick.typingBelief oldSave "initial" = 1/10 ∧
    LifecycleClick.typingBelief s "initial" = 1/2 ∧
    SituatedFitRow.requestChance s "initial" = 1/4 ∧
    s.trail = oldSave.trail ∧
    plan s (seen y) [] = .act (.fitRow "initial") [] [] ∧
    click i replies = .noMission (run i.fed) := by
  dsimp only
  rw [show (input₂ (store' i₁ oldReply)).saved "a" = some oldSave from oldClick]
  have resumed : LifecycleClick.resume y (some oldSave) = state y .untyped (1/2) oldSave.trail := by
    simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      oldSave,LifecycleClick.appendPassive,oldLast,state,row,LifecycleStart.start,x,y,input3,pin,pin₂,fromRow,a₂]
    rfl
  rw [resumed]
  have prior : LifecycleClick.typingBelief (state y .untyped (1/2) oldSave.trail) "initial" = 1/2 := by
    simp [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂,LifecycleFirstStep.Defaults.provisional]
  refine ⟨?_,prior,SituatedFitRow.restartedRequest _ _ prior,rfl,?_,?_⟩
  · norm_num [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide]
  · have pick : plan (state y .untyped (1/2) oldSave.trail) (seen y) [] = .act (.fitRow "initial") [] [] := by
      apply asksAgain
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch]
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch,LifecycleClick.note,LifecycleClick.citation,pattern,
          LifecycleClick.patternOn,seen,x,y,input3,pin,pin₂,fromRow,a₂]
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch]
      · apply SituatedNextMove.noTextList
        simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,oldSave,LifecycleClick.appendPassive,oldLast,declined]
    exact pick
  · refine (noMission _ _ ?_).1
    have fed : (input₂ (store' i₁ oldReply)).fed = {raw₂ with feasible := failedChance} := by
      have openRow : LifecycleClick.delivered oldSave = false := by
        simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff]
      have saved : store' i₁ oldReply = Function.update i₁.saved "a" (some oldSave) := by
        funext id
        by_cases h : id = "a"
        · subst id; rw [Function.update_self]; exact oldClick
        · rw [Function.update_of_ne h]
          apply others_untouched
          intro a
          rw [firstPair oldReply rfl declineTyping rfl]
          intro he; cases he; exact h rfl
      rw [saved]
      simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
        i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,oldSave,LifecycleClick.appendPassive,oldLast,declined,
        LifecycleClick.judgments,mismatch,state,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation,failedChance]
      exact show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide
      exact SelectionFeasibility.mismatch
    rw [fed]
    exact (selectedSame (fun _ => false) failedChance).trans failedPick

end Changed

theorem no_benefit_today (st : Store) (fed : (input3 st).fed = raw) :
    SelectionBenefitRequired.revise b .candidate = .noBenefitStated ∧
    ∀ t, selected (run (input3 st).fed) = some t → lookup (input3 st) t ≠ some b := by
  refine ⟨rfl,?_⟩
  intro t h
  rw [fed] at h
  have e := Option.some.inj (h.symm.trans result3.1.1)
  rw [e, found3 _ fed]
  intro bad
  exact (by decide : "a" ≠ "b") (congrArg Row.id (Option.some.inj bad))

end Example
end
end DarkTower.WarMachine.WholeClick
