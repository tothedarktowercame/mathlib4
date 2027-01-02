import DarkTower.WarMachine.WholeClickRuntime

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

def raw : Raw := { SelectionRunRecord.Example.one with
  C := SelectionFeasibility.preference
  feasible := fun _ => SelectionFeasibility.fromSave (V := Unit) none
  pub := { pub with candidates := ["e","a","b"], sources := ["a","b","e"].map (·,pin) }
  roster := [e,a,b]
  draw := none
  budget := 39 }

def account : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩, ⟨b,.old .noBenefitStated,[]⟩, ⟨e,.old (.old .delivered),[]⟩]

theorem disposed3 : dispose raw = .ok account := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw, pub, a,b,e,SelectionMissionField.Example.row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl

abbrev m := menu raw account
abbrev y := expand m

theorem profile3 (d : SelectionStepLists.StepCode SelectionFieldReading.Example.lib)
    (h : d.pattern = (code account).pattern) (ho : d.order = (code account).order) :
    SelectionCandidateReading.profiles d m.facts m.field = [[0]] := by
  rw [SelectionCandidateReading.profiles]
  have e : m.field.map (SelectionCandidateReading.profile d m.facts) =
      m.field.map (SelectionCandidateReading.profile (code account) m.facts) := by
    congr 1
    funext c
    simp [SelectionCandidateReading.profile,SelectionFieldReading.active,h,ho]
  rw [e, show m.field.map (SelectionCandidateReading.profile (code account) m.facts) =
    [[0]] by decide +kernel]
  simp

theorem shape : (cs account).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  have h : cs account = SelectionCandidateReading.rows SelectionFieldReading.Example.code
      SelectionBenefitUnrealised.Example.facts' SelectionBenefitUnrealised.Example.field' := by
    unfold cs SelectionCandidateReading.rows SelectionCandidateReading.raw
    rw [SelectionBenefitUnrealised.Example.profilesNow.2,
      show SelectionCandidateReading.profiles (code account) (SelectionMissionField.facts (intake account))
        (SelectionMissionField.field (intake account)) = [[0]] from profile3 _ rfl rfl]
    rfl
  rw [h, SelectionBenefitUnrealised.Example.shape]
  exact SelectionBenefitRequired.Example.shape

theorem pairs3 : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs account).length = 1 := by simpa using congrArg List.length shape
  have h : ∀ i, bestTied m i = [1] := by
    intro i
    have p := congrFun (SelectionRunRecord.Example.polEq account shape) i
    have hs : survivors m i = [⟨1,1⟩] := by
      unfold survivors
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    have k : lastKey m i = fun _ _ => True := by
      unfold lastKey
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    simp [bestTied,hs,k,Finset.sort_singleton]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs account).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem cost3 : work m (code account) = 39 := by
  have h : (pairs m).length = 1 := by simpa using congrArg List.length pairs3
  rw [SelectionRunRecord.Example.workEq, work, h]
  have hw : SelectionBoundedChoice.work SelectionFieldReading.Example.code m.facts m.field = 24 := by
    unfold SelectionBoundedChoice.work SelectionCandidateReading.work
    have hc := profile3 SelectionFieldReading.Example.code rfl rfl
    rw [SelectionCandidateReading.constructionWork, hc]
    rw [SelectionCandidateReading.rows, SelectionCandidateReading.raw, hc]
    rw [show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
    exact (by rw [show m.field.length = 1 from rfl]; decide +kernel)
  rw [hw, show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
  decide +kernel

theorem score3 (j : Fin (N m)) : SelectionCascadeTrial.score y j =
    some (.ok (SelectionFeasibility.focusScore (3/5))) := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  dsimp only
  rw [show m.policies ((pairs m).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  change SelectionFeasibility.score SelectionFeasibility.preference
    (SelectionFeasibility.fromSave (V := Unit) none).val (SelectionR1.belowMass R1ThreeAxesWitness.uniform)
    .focused true 1 = _
  rw [SelectionFeasibility.noSave,SelectionMissionReading.priorQ]
  exact SelectionFeasibility.focusValue _ (by norm_num) (by norm_num)

def used : RunRecord → Option SelectionDraw.Draw
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.used rec.outcome
  | _ => none

theorem result3 : (selected (run raw) = some 1 ∧ used (run raw) = none) ∧
    SelectionRunRecord.stop raw account = .ok stop := by
  classical
  have hs : SelectionRunRecord.stop raw account = .ok stop :=
    (SelectionFeasibility.stops _).1
  have runEq := (finishValid raw account disposed3 (by decide +kernel) hs).1
  refine ⟨?_,hs⟩
  have chosen : SelectionExpandedExplanation.chosen (liveRun m (code account) temp none 39) = some 1 ∧
      SelectionExpandedExplanation.used (liveRun m (code account) temp none 39) = none := by
    rw [sameWithin _ _ _ _ _ cost3.le hs]
    have n : N m = 1 := by simpa using congrArg List.length pairs3
    letI : NeZero (N m) := ⟨by omega⟩
    let j : Fin (N m) := ⟨0, by omega⟩
    have one (i : Fin (N m)) : i = j := by apply Fin.ext; change i.val = 0; omega
    have ok : SelectionCascadeTrial.Admitted y := fun i => ⟨_,score3 i⟩
    have win : SelectionDecision.eligible y stop j :=
      ⟨by rw [forced]; rfl, _, score3 j, SelectionFeasibility.focusWins _ le_rfl (by norm_num)⟩
    have tie : SelectionDecision.tied y (keys m) ok (DarkTower.AIF.Habit.uniform _) temp stop =
        {SelectionDecision.key y (keys m) j} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,
          fun i _ => by rw [one i]⟩,rfl⟩
      · intro k hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        rw [one i]
    rw [SelectionDecision.run, dif_neg (show N m ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
      if_neg (show y.field ≠ [] from List.cons_ne_nil _ _),
      if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible y stop i from ⟨j,win⟩)), tie]
    simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionExpandedExplanation.used,SelectionDecision.key,forced]
    have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [pairs3, List.mem_singleton] at h
    exact (Prod.mk.inj h).2
  rw [runEq]
  exact chosen

def fixtureView (id : String) : LifecycleClick.View :=
  LifecycleClick.seen ⟨id,⟨pin,pin.sha256,"receipt"⟩,.none,by decide⟩
def input3 (st : Store) : ClickInput := ⟨raw, fun _ => ⟨pin,pin.sha256,"receipt"⟩, st,fixtureView,fun _ => (),fun _ => none,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none,WholeClickTables.initial⟩
def x := fromRow a ((input3 (fun _ => none)).text "a") (by decide)
def q := "The checker rejects empty names and accepts x"
def v₀ := LifecycleClick.fitReply x q
def v₁ : Verdict := LifecycleClick.proposal x q .adequate
def v₂ : Verdict := .fill q (LifecycleClick.evidence .passingWitness)
def i₁ := input3 (fun _ => none)
def i₂ := input3 (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))
def i₃ := input3 (Function.update i₂.saved "a" (some (LifecycleClick.second x q)))
def replies : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => v₂

theorem solePickAt {z : ℝ} (r : Raw) (h : dispose r = .ok account) (hc : failure r account = none)
    (hs : SelectionRunRecord.stop r account = .ok z)
    (budget : work (menu r account) (code account) ≤ r.budget)
    (pairs : (SelectionSurvivors.pairs (menu r account)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (g : ℝ) (scores : ∀ i, SelectionCascadeTrial.score (expand (menu r account)) i = some (.ok g)) :
    selected (run r) = if g < z then some 1 else none := by
  have n : N (menu r account) = 1 := by simpa using congrArg List.length pairs
  have ev := SelectionRunRecord.FeasibilityExample.outcomeAt r account h hc hs budget
    (List.cons_ne_nil _ _) (by omega) (fun _ => g) scores
  let j : Fin (N (menu r account)) := ⟨0,by omega⟩
  rcases ev with ⟨lo,eq⟩ | ⟨i,lt,_,_,eq⟩ | ⟨i,k,ne,_⟩
  · rw [eq,if_neg (lo j).not_gt]
  · have e := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2))
      (List.get_mem (SelectionSurvivors.pairs (menu r account)) i)
    rw [pairs,List.mem_singleton] at e
    rw [eq,if_pos lt,SelectionRunRecord.FeasibilityExample.atPair,(Prod.mk.inj e).2]
  · exact (ne (Fin.ext (by have a := i.isLt; have b := k.isLt; omega))).elim

theorem solePick (r : Raw) (h : dispose r = .ok account) (hc : failure r account = none)
    (pref : r.C = SelectionFeasibility.preference)
    (budget : work (menu r account) (code account) ≤ r.budget)
    (pairs : (SelectionSurvivors.pairs (menu r account)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (g : ℝ) (scores : ∀ i, SelectionCascadeTrial.score (expand (menu r account)) i = some (.ok g)) :
    selected (run r) = if g < SelectionFeasibility.stop then some 1 else none := by
  exact solePickAt r h hc (by rw [SelectionRunRecord.stop,pref]; exact (SelectionFeasibility.stops _).1)
    budget pairs g scores

def pendingRaw := {raw with pending := (· == "a")}

theorem pendingScore (p : SelectionLumped.Chance) (j : Fin (N m)) :
    SelectionCascadeTrial.score (expand (menu {pendingRaw with feasible := fun _ => p} account)) j =
      SelectionFeasibility.score SelectionFeasibility.preference p.val (5/7) .focused true 1 := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have pol := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  dsimp only
  let n := menu {pendingRaw with feasible := fun _ => p} account
  rw [show n.policies ((pairs n).get j).1 = SelectionBenefitScore.policy from pol,show ((pairs n).get j).2 = 1 from (Prod.mk.inj h).2]
  have read : n.reading ("a",.inl "x") = some (DarkTower.AIF.SlowUpdate.update R1ThreeAxesWitness.uniform
      R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num)) :=
    SelectionMissionEvidence.singlePending _ _ _ _ _ (show obs pendingRaw "a" = [true] by decide +kernel) rfl rfl
  change SelectionLumped.evaluate _ ((n.reading ("a",.inl "x")).bind fun v =>
    SelectionLumped.shape SelectionBenefitScore.policy {SelectionToken.ready} .focused (SelectionR1.belowMass v)) p.val = _
  rw [read,Option.bind_some,SelectionMissionReading.pendingQ]
  rfl

theorem typedSelected : selected (run pendingRaw) = some 1 := by
  have h := solePick pendingRaw disposed3 (by decide +kernel) rfl cost3.le pairs3
    (SelectionFeasibility.focusScore (5/7)) (by
      intro i
      change SelectionCascadeTrial.score (expand (menu {pendingRaw with feasible := fun _ => SelectionFeasibility.fromSave (V := Unit) none} account)) i = _
      rw [pendingScore,SelectionFeasibility.noSave]
      exact SelectionFeasibility.focusValue _ (by norm_num) (by norm_num))
  rw [h,if_pos (SelectionFeasibility.focusWins _ (by norm_num) le_rfl)]

theorem found3 (st : Store) (fed : (input3 st).fed = raw) : lookup (input3 st) 1 = some a := by
  simp [lookup, fed, disposed3]
  rfl

theorem handoff (st : Store) (fed : (input3 st).fed = raw) (z : Saved) (h : clearChances (LifecycleClick.resume x (st "a")) = z)
    (id : z.mission.entry.id = "a") :
    decide (input3 st) = .work (run raw) 1 a x z (fixtureView "a") (plan z (fixtureView "a") []) := by
  unfold decide
  dsimp only
  simp only [fed, result3.1.1, found3 _ fed]
  dsimp only [input3]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  change (if (clearChances (LifecycleClick.resume x (st "a"))).mission.entry.id ≠ "a" then _
    else Decision.work (run raw) 1 a x (clearChances (LifecycleClick.resume x (st "a")))
      (fixtureView "a") (plan (clearChances (LifecycleClick.resume x (st "a"))) (fixtureView "a") [])) = _
  rw [h, id]
  simp

def fitStep := step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀
def typeStep := step (LifecycleClick.fitted x q) (LifecycleClick.seen x)
  (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁

theorem firstSteps : fitStep.after = LifecycleClick.fitted x q ∧ typeStep.after = LifecycleClick.first x q := by
  constructor
  · rw [LifecycleClick.fitted,LifecycleClick.click,(LifecycleClick.run_two x q).1.1]; rfl
  · rw [LifecycleClick.first,LifecycleClick.click,(LifecycleClick.typedChoice x q).1]; rfl

theorem freshFit : plan (LifecycleClick.resume x none) (LifecycleClick.seen x) [] =
    .act (.fitRow "initial") [] [] := freshPlan x () _

theorem typeFitAtFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) : plan {LifecycleClick.fitted x q with current := cost} (LifecycleClick.seen x) [LifecycleClick.pattern x] =
    .act (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) [] [] := by
  let p := LifecycleClick.pattern x
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note p q) .fits (some ∅)]
  rw [LifecycleClick.fittedOne]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (LifecycleClick.seen x) ({LifecycleClick.state x .untyped (1/2) l with current := cost}) "initial" p q :=
    ⟨⟨rfl,rfl,by simp [p,LifecycleClick.seen,LifecycleClick.keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,LifecycleClick.state,l]⟩
  apply typePlan _ _ _ p ?_ _ (by simp [p]) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,LifecycleStart.row x,ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,l])
  · exact LifecycleClick.freshOpen x ()
  have one : LifecycleClick.offer (LifecycleClick.seen x) ({LifecycleClick.state x .untyped (1/2) l with current := cost})
      (LifecycleStart.row x) = [.typeHole "initial" (LifecycleClick.key p)] := by
    have one := LifecycleClick.lastFit (LifecycleClick.seen x) (s := {LifecycleClick.state x .untyped (1/2) l with current := cost})
      (r := LifecycleStart.row x) (p := p) (q := q) named ok [] rfl (by simp)
    have full := LifecycleClick.fullFit _ (s := {LifecycleClick.state x .untyped (1/2) l with current := cost})
      (r := LifecycleStart.row x) named ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
    rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)

theorem attemptWhen (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (win : LifecycleClick.liveWins cost (1/2)) (plain : cost.bind (·.chances) = none) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] := by
  rw [(LifecycleClick.run_two x q).2.1]
  apply fillWhen _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start])
  · exact by simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]; exact Finset.pair_comm _ _
  · rw [LifecycleClick.beats, LifecycleClick.priorWithoutReading
      {LifecycleClick.state x (.typed q) (1/2) _ with current := cost} _ plain]
    exact win
  · exact oneFactPlan _ _ "initial" (by simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]; exact Finset.pair_comm _ _) (by
      simp [LifecycleClick.state,LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleStart.row,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]) (by simp [LifecycleClick.state])

theorem attemptFitAtFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (base : (cost.getD LifecyclePreferenceTable.startReadout).learned = none)
    (plain : cost.bind (·.chances) = none) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] :=
  attemptWhen x cost ps (LifecycleClick.liveHalf _ base) plain

theorem typeFitAt (cost : Option LifecyclePreferenceTable.Readout) :
    plan {LifecycleClick.fitted x q with current := cost} (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act typeStep.action [] [] := typeFitAtFor x cost

theorem attemptFitAt (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (base : (cost.getD LifecyclePreferenceTable.startReadout).learned = none)
    (plain : cost.bind (·.chances) = none) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps =
      .act (.attemptFill "initial") [] [] := attemptFitAtFor x cost ps base plain

theorem typeFit : plan (LifecycleClick.fitted x q) (LifecycleClick.seen x) [LifecycleClick.pattern x] =
    .act typeStep.action [] [] := by
  have h := typeFitAt none
  rw [show {LifecycleClick.fitted x q with current := none} = LifecycleClick.fitted x q from persistedEq _ (currentFitted _ _)] at h
  exact h

theorem attemptFit (ps : Supply Unit) :
    plan (LifecycleClick.first x q) (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] :=
  by
    have h := attemptFitAt none ps rfl rfl
    rw [show {LifecycleClick.first x q with current := none} = LifecycleClick.first x q from persistedEq _ (currentFirst _ _)] at h
    exact h

theorem firstPair (v : Reply) (f : v (LifecycleClick.resume x none) (LifecycleClick.seen x) fitStep.action = v₀)
    (answer : Verdict) (t : v (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action = answer) :
    let second := step (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action answer
    click i₁ v = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (let z := drive v 2 second.after (LifecycleClick.seen x)
        (extend [LifecycleClick.pattern x] (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action answer)
       {z with moves := fitStep :: second :: z.moves, ending := z.ending.advance.advance, listIssue := some .noList}) := by
  rw [click,i₁,handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,freshFit]
  change v (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") = v₀ at f
  change v (LifecycleClick.fitted x q) (LifecycleClick.seen x)
    (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) = answer at t
  dsimp only
  simp only [show plannedLength = 4 from rfl,activeTablesOff,driveStepDefault,performed,show (input3 (fun _ => none)).fuel = none from rfl,freshFit,f,t,show (input3 (fun _ => none)).frame = none from rfl,
    show step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ = fitStep from rfl,
    firstSteps.1,show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.resume x none)
      (.fitRow "initial") v₀).2 = LifecycleClick.seen x from rfl,
    show extend [] (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ =
      [LifecycleClick.pattern x] from rfl,typeFit,show typeStep.action =
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) from rfl ]
  rfl

theorem firstMoves (v : Reply) (f : v (LifecycleClick.resume x none) (LifecycleClick.seen x) fitStep.action = v₀)
    (t : v (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action = v₁) :
    click i₁ v = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (let z := drive v 2 (LifecycleClick.first x q) (LifecycleClick.seen x) [LifecycleClick.pattern x]
       {z with moves := fitStep :: typeStep :: z.moves, ending := z.ending.advance.advance, listIssue := some .noList}) := by
  have h := firstPair v f v₁ t
  dsimp only at h
  rw [show step (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action v₁ = typeStep from rfl,
    firstSteps.2,show extend [LifecycleClick.pattern x] (LifecycleClick.fitted x q) (LifecycleClick.seen x)
      typeStep.action v₁ = [LifecycleClick.pattern x] from rfl] at h
  exact h

theorem fixture_click1 :
    click i₁ replies = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList,[LifecycleClick.pattern x],none,none,false⟩ ∧
    storeAt i₁.saved (click i₁ replies) 2 = i₂.saved ∧ store' i₁ replies = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂).after =
        LifecycleClick.second x q := by rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  have eq : click i₁ replies = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList,[LifecycleClick.pattern x],none,none,false⟩ := by
    rw [firstMoves replies rfl rfl]
    simp only [driveStepDefault,performed,attemptFit,replies,finish,
      show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.first x q) (.attemptFill "initial") v₂).2 = LifecycleClick.seen x from rfl,
      show extend [LifecycleClick.pattern x] (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂ = [LifecycleClick.pattern x] from rfl,
      show plan (LifecycleClick.second x q) (LifecycleClick.seen x) [LifecycleClick.pattern x] = .heldAlready from
        SituatedMove.held _ _ _ _ t.2.2.2.2.2.2]
    rfl
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    simp [storeAt,closeStore,saveMoves,firstSteps.2,i₂,input3]
  · rw [store',eq]
    simp [storeAt,closeStore,saveMoves,show plannedLength = 4 from rfl,finish,i₃,i₂,input3]

theorem fixture_click2 : i₂.saved "a" = some (LifecycleClick.first x q) ∧
    i₃.saved "a" = some (LifecycleClick.second x q) := by
  simp [i₂,i₃,input3]

/-- At the next selection the saved delivery removes this mission. -/
theorem fixture_click3 (v : Reply) (h : selected (run i₃.fed) = none) :
    click i₃ v = .noMission (run i₃.fed) ∧ store' i₃ v = i₃.saved := noMission _ _ h

end Example
end
end DarkTower.WarMachine.WholeClick
