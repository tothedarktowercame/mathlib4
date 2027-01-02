import DarkTower.WarMachine.WholeClick
import DarkTower.WarMachine.LifecyclePreferenceShift

/-!
Both entry points use feedOn. Each saved delivery joins the published flag
before selection. An adequate typing means pending work once per mission.
The existing benefit reading is joined by the saved feasibility chance and
its preference. A delivered single link releases needs. Only the register retires
peers by shared name.
This does not close a mission file or write a benefit register.
-/
namespace DarkTower.WarMachine.WholeClickDelivered
open WholeClick (Store ClickInput ClickRecord MissionId)
open SelectionRunRecord
open SelectionMissionField (Row)
open SelectionBenefitUnrealised (intake)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem ownChance (st u : WholeClick.StoreOn V) (r t : Raw) (id : String) (h : st id = u id) :
    (feedOn st r).feasible id = (feedOn u t).feasible id := congrArg SelectionFeasibility.fromSave h

theorem sameReading (st : WholeClick.StoreOn V) (r : Raw) (id : String) :
    (feedOn st (feedOn st r)).feasible id = (feedOn st r).feasible id := rfl

theorem numberedReading (st : WholeClick.StoreOn V) (r : Raw) (a : Account) (x : Row String)
    (t : R20Step.Target) (h : SelectionMissionField.atTarget (intake a) t = some x) :
    (menu (feedOn st r) a).feasible t = SelectionFeasibility.fromSave (st x.id) :=
  chanceById _ _ _ _ h

theorem safePreference (st : WholeClick.StoreOn V) (r : Raw) (a : Account)
    (p : String → SelectionLumped.Chance) (j : SelectionLumped.I (menu (feedOn st r) a)) :
    SelectionDecision.fault (SelectionSurvivors.expand (menu {feedOn st r with feasible := p} a)) j =
      SelectionDecision.fault (SelectionSurvivors.expand (menu (feedOn st r) a)) j :=
  unchangedFault _ _ p j SelectionFeasibility.massPos

theorem feedEnding (st : WholeClick.StoreOn V) (r : Raw) (a b : Account) (c d : R20Step.Candidate)
    (x y : Row String)
    (hx : SelectionMissionField.atTarget (intake a) c.target = some x)
    (hy : SelectionMissionField.atTarget (intake b) d.target = some y) (id : x.id = y.id) :
    SelectionGOverCascades.pickEnding (menu r a).focus (menu r a).rel (some c) =
      SelectionGOverCascades.pickEnding (menu (feedOn st r) b).focus (menu (feedOn st r) b).rel (some d) :=
  sameEnding _ _ _ _ _ _ _ _ hx hy id rfl

theorem feed_idem (st : WholeClick.StoreOn V) (r : Raw) : feedOn st (feedOn st r) = feedOn st r := by
  simp [feedOn, List.map_map, Function.comp_def, markOn, Row.id]

theorem feed_keeps (st : WholeClick.StoreOn V) (r : Row String) (h : r.mission.delivered = true) :
    (markOn st r).mission.delivered = true := by simp [markOn,h]

theorem feed_noneOn (r : Raw) : feedOn (V := V) (fun _ => none) r =
    {r with C := SelectionFeasibility.preference, feasible := fun _ => SelectionFeasibility.fromSave (V := V) none} := by
  have eq : markOn (V := V) (fun _ => none) = id := by funext x; simp [markOn]
  simp [feedOn, eq]

theorem feedFields (st : WholeClick.StoreOn V) (r : Raw) :
    feedOn st r = { r with
      roster := r.roster.map fun x =>
        { x with mission := { x.mission with
          delivered := x.mission.delivered || (st x.id).any LifecycleClick.delivered } }
      C := SelectionFeasibility.preference
      feasible := fun id => SelectionFeasibility.fromSave (st id)
      pending := fun id => r.pending id || (st id).any pending } := rfl

def readyOn (i : WholeClick.ClickInputOn V) : WholeClick.ClickInputOn V := { i with raw := i.fed }
@[simp] theorem readyFed (i : WholeClick.ClickInputOn V) : (readyOn i).fed = (readyOn i).raw :=
  by
    simp [readyOn,WholeClick.ClickInputOn.fed,feedOn, List.map_map,Function.comp_def,markOn,Row.id]

def clickOn (i : WholeClick.ClickInputOn V) (v : WholeClick.ReplyOn V) : WholeClick.ClickRecordOn V := WholeClick.click (readyOn i) v
def storeOn (i : WholeClick.ClickInputOn V) (v : WholeClick.ReplyOn V) := WholeClick.store' (readyOn i) v

theorem candidate (r : Raw) (t : R20Step.Target) (x : Row String)
    (h : (dispose r).toOption.bind (fun a => SelectionMissionField.atTarget (intake a) t) = some x) :
    x ∈ r.roster ∧ x.mission.delivered = false := by
  unfold dispose SelectionBenefitUnrealised.dispose SelectionBenefitRequired.dispose at h
  cases e : SelectionMissionField.dispose r.pub r.roster r.stated with
  | error d => rw [e] at h; cases h
  | ok ys =>
    rw [e] at h
    simp only [Except.map, Except.toOption, Option.bind_some, List.map_map, Function.comp_def] at h
    let a := ys.map fun z => SelectionBenefitUnrealised.entry r.stated r.roster z.1
    change SelectionMissionField.atTarget (intake a) t = some x at h
    unfold SelectionMissionField.atTarget at h
    split at h
    · contradiction
    have mem := List.mem_of_getElem? h
    simp [SelectionMissionField.candidates, intake, a, List.mem_filterMap] at mem
    obtain ⟨z, ⟨_,hz⟩, he⟩ := mem
    have eq : z = x ∧ SelectionBenefitUnrealised.reason r.stated r.roster z =
        .old (.old .candidate) := by
      unfold SelectionBenefitUnrealised.entry at he
      cases he' : SelectionBenefitUnrealised.reason r.stated r.roster z <;> simp [he'] at he
      next d => cases d <;> simp_all
    have hd := ((SelectionBenefitUnrealised.worthDoing _ _ _).mp eq.2).2.2.1
    unfold SelectionMissionField.dispose at e
    split at e <;> try contradiction
    dsimp only at e
    split at e <;> try contradiction
    cases e
    obtain ⟨u,hu,huv⟩ := List.mem_map.mp hz
    have ex : u = x := (Prod.mk.inj huv).1.trans eq.1
    exact ⟨ex ▸ (SelectionMissionField.sortedPerm _).mem_iff.mp hu, eq.1 ▸ hd⟩

theorem delivered_never_chosen (i : WholeClick.ClickInputOn V) (v : WholeClick.ReplyOn V) (id : MissionId)
    (s : LifecycleClick.SavedOn V) (hs : i.saved id = some s) (hd : LifecycleClick.delivered s = true)
    (r a trace) : clickOn i v ≠ .work r id a trace := by
  intro h
  obtain ⟨_,t,x,_,hx,eq⟩ := WholeClick.worked _ _ h
  rw [WholeClick.lookup,readyFed] at hx
  obtain ⟨mem,flag⟩ := candidate i.fed t x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  change z.id = id at eq
  simp [markOn,eq,hs,hd] at flag

theorem delivered_next (i : WholeClick.ClickInputOn V) (v : WholeClick.ReplyOn V) {r id a trace}
    (h : clickOn i v = .work r id a trace) (done : trace.ending = .delivered) :
    storeOn i v id = (if trace.moves.isEmpty then i.saved id else some (WholeClick.persisted trace.last)) ∧ ∀ u r' a' t',
      clickOn {i with saved := storeOn i v} u ≠ .work r' id a' t' := by
  unfold clickOn WholeClick.click at h
  cases d : WholeClick.decide (readyOn i) with
  | noMission | error => rw [d] at h; cases h
  | work r t row x s c act ps =>
    rw [d] at h
    cases h
    have bound := WholeClick.runBounds v WholeClick.plannedLength s c ps (readyOn i).frame (readyOn i).costs (readyOn i).preferences (readyOn i).fuel
    have hd := bound.2 done
    let t := WholeClick.drive v WholeClick.plannedLength s c ps (readyOn i).frame (readyOn i).costs (readyOn i).preferences (readyOn i).fuel
    have saved : storeOn i v row.id = (if t.moves.isEmpty then i.saved row.id else some (WholeClick.persisted t.last)) := by
      rw [storeOn,WholeClick.store',WholeClick.click,d,WholeClick.complete,WholeClick.storeAt,WholeClick.activeTablesOff,
          List.take_of_length_le bound.1,WholeClick.savedLast v _ s c _ _ ps (readyOn i).frame (readyOn i).costs (readyOn i).preferences (readyOn i).fuel]
      have ending : (WholeClick.drive v WholeClick.plannedLength s c ps (readyOn i).frame (readyOn i).costs (readyOn i).preferences (readyOn i).fuel).ending = .delivered := done
      simp only [WholeClick.closeStore,if_pos bound.1,ending]
      unfold t
      split <;> first | rfl | exact Function.update_self _ _ _
    refine ⟨saved,fun u => ?_⟩
    split at saved
    · rename_i h
      rw [WholeClick.emptyLast _ _ _ _ ps _ _ _ _ h,(WholeClick.chosen_is_layer1 _ d).2.2.2.2.1,WholeClick.workingDelivered] at hd
      cases e : (readyOn i).saved row.id with
      | none =>
        rw [e] at hd
        exact (Bool.false_ne_true ((LifecycleClick.resumeOpen x ((readyOn i).fact row.id)
          ((readyOn i).conditions row.id)).symm.trans hd)).elim
      | some z =>
        rw [e] at hd
        apply delivered_never_chosen _ u _ z (saved.trans e)
        rw [← LifecycleClick.refreshDelivered x z]
        cases l : (readyOn i).conditions row.id with
        | none => rw [l] at hd; exact hd
        | some a =>
          rw [l,LifecycleClick.resumeOn] at hd
          split at hd
          · rename_i ok
            have valid := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
            have fresh := LifecycleClick.resumeOpen x ((readyOn i).fact row.id) (some a)
            rw [LifecycleClick.resumeOn,if_pos valid] at fresh
            exact (Bool.false_ne_true (fresh.symm.trans hd)).elim
          · exact hd
    · exact delivered_never_chosen _ u _ _ saved hd

theorem available (st : WholeClick.StoreOn V) (r : Raw) (x : Row String) (hx : x ∈ r.roster)
    (b : String) (hb : x.mission.link = some b) (s : LifecycleClick.SavedOn V)
    (hs : st x.id = some s) (hd : LifecycleClick.delivered s = true) :
    SelectionBenefitUnrealised.held r.stated (feedOn st r).roster b = true := by
  apply (SelectionBenefitUnrealised.held_iff _ _ _).mpr
  exact .inr ⟨(markOn st x).mission, List.mem_map.mpr ⟨markOn st x, List.mem_map_of_mem hx, rfl⟩,
    hb, by simp [markOn,hs,hd]⟩

abbrev mark (st : Store) := markOn st
abbrev feed (st : Store) := feedOn st
abbrev ready (i : ClickInput) := readyOn i
abbrev click (i : ClickInput) (v : WholeClick.Reply) : ClickRecord := WholeClick.click (ready i) v
abbrev store' (i : ClickInput) (v : WholeClick.Reply) := WholeClick.store' (ready i) v

theorem feed_none (r : Raw) : feed (fun _ => none) r =
    {r with C := SelectionFeasibility.preference, feasible := fun _ => SelectionFeasibility.fromSave (V := Unit) none} :=
  feed_noneOn r

namespace Example
open WholeClick.Example
open SelectionMissionField.Example (a b e pin row pub)
open SelectionFeasibility (focusScore focusWins focusValue noSave)

open SelectionExpandedExplanation.Example (temp)

theorem saved1 : i₂.saved = Function.update i₁.saved "a" (some (LifecycleClick.first x q)) := by
  rfl

theorem saved2 : i₃.saved = Function.update i₂.saved "a" (some (LifecycleClick.second x q)) := by
  rfl

theorem ready1 : ready i₁ = i₁ := by simp [ready,readyOn,WholeClick.ClickInputOn.fed,i₁,input3,feed_noneOn,raw]
def typedRaw : Raw := {raw with pending := (· == "a")}
theorem afterFirst (r : Raw) (quiet : r.pending = fun _ => false)
    :
    feed i₂.saved r = {r with pending := typedRaw.pending, C := typedRaw.C, feasible := typedRaw.feasible} := by
  rw [saved1]
  have hd := (LifecycleClick.run_two x q).2.2.2.1
  have pendingA : pending (LifecycleClick.first x q) = true := by rw [(LifecycleClick.run_two x q).2.1]; rfl
  have same : r.roster.map (mark (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))) = r.roster := by
    conv_rhs => rw [← List.map_id r.roster]
    apply List.map_congr_left
    intro t _
    by_cases h : t.id = "a" <;> simp [mark,markOn,h,hd,i₁,input3]
  simp [feed,feedOn,same,quiet,typedRaw,raw]
  constructor
  · funext id
    by_cases h : id = "a" <;> simp [h,pendingA,i₁,input3]
  · funext id
    by_cases h : id = "a" <;> simp [h,i₁,input3]
    rw [(LifecycleClick.run_two x q).2.1]
    rfl

theorem ready2 : (ready i₂).raw = typedRaw := afterFirst raw rfl

def finishedA : Row String := { a with mission := { a.mission with delivered := true } }
def emptyRaw : Raw := {typedRaw with
  roster := [e,finishedA,b]
  feasible := fun id => if id = "a" then SelectionFeasibility.fromSave (some (LifecycleClick.second x q)) else SelectionFeasibility.fromSave (V := Unit) none}
def emptyAccount : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,⟨e,.old (.old .delivered),[]⟩]

theorem feed3 : (ready i₃).raw = emptyRaw := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  change feed i₃.saved raw = _
  rw [saved2,saved1]
  simp [feed,feedOn,raw,emptyRaw,typedRaw,finishedA,markOn,show a.id = "a" from rfl,show b.id = "b" from rfl,
    show e.id = "e" from rfl,i₁,input3,hd]
  constructor
  · funext id
    by_cases h : id = "a" <;> simp [h,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    rw [(LifecycleClick.run_two x q).2.2.2.2.2.1]
    rfl
  · funext id
    by_cases h : id = "a" <;> simp [h]

theorem disposed : dispose emptyRaw = .ok emptyAccount := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    emptyRaw,typedRaw,raw,pub,finishedA,a,b,e,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

def abstained : RunRecord → Prop
  | .finished _ _ _ _ rec => ∃ w b, rec.outcome = .ok ⟨w,b,.abstainEmptyField⟩
  | _ => False

theorem emptyEnd : abstained (run emptyRaw) ∧ selected (run emptyRaw) = none := by
  have hs : SelectionRunRecord.stop emptyRaw emptyAccount = .ok SelectionFeasibility.stop :=
    (SelectionFeasibility.stops _).1
  rw [(finishValid _ _ disposed (by decide +kernel) hs).1]
  let m := menu emptyRaw emptyAccount
  have hw : SelectionSurvivors.work m (code emptyAccount) = 0 := by decide +kernel
  have h : SelectionSurvivors.liveRun m (code emptyAccount) temp none 39 =
      .ok ⟨0,39,.abstainEmptyField⟩ := by
    have le : SelectionSurvivors.work m (code emptyAccount) ≤ 39 := by rw [hw]; decide
    rw [SelectionSurvivors.sameWithin _ _ _ _ _ le hs, hw]
    rw [SelectionDecision.run, dif_pos (show SelectionSurvivors.N m = 0 by decide +kernel)]
    rfl
  change (∃ w b, SelectionSurvivors.liveRun m (code emptyAccount) temp none 39 =
    .ok ⟨w,b,.abstainEmptyField⟩) ∧
    SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun m (code emptyAccount) temp none 39) = none
  rw [h]
  exact ⟨⟨_,_,rfl⟩,rfl⟩

theorem fixture_click3' (v : WholeClick.Reply) :
    click i₃ v = .noMission (run emptyRaw) ∧ abstained (run emptyRaw) ∧ store' i₃ v = i₃.saved := by
  have fed : (ready i₃).fed = emptyRaw := (readyFed i₃).trans feed3
  have h := WholeClick.noMission (ready i₃) v (by rw [fed]; exact emptyEnd.2)
  rw [fed] at h
  exact ⟨h.1,emptyEnd.1,h.2⟩

def d := row "d" (some 3) (.single "w") ["x"]
def raw4 : Raw := {raw with
  pub := {raw.pub with candidates := ["d","e","a","b"], sources := ("d",pin) :: raw.pub.sources}
  roster := [d,e,a,b] }
def before : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,
   ⟨d,.old (.old (.waiting "x")),["w"]⟩,⟨e,.old (.old .delivered),[]⟩]
def after : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,
   ⟨d,.old (.old .candidate),["w"]⟩,⟨e,.old (.old .delivered),[]⟩]
def next : ClickInput := {i₃ with raw := raw4}

theorem waiting : dispose raw4 = .ok before := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw4,raw,pub,d,a,b,e,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

theorem xAvailable : SelectionBenefitUnrealised.held (ready next).raw.stated (ready next).raw.roster "x" = true :=
  available i₃.saved raw4 a (by simp [raw4]) "x" rfl (LifecycleClick.second x q)
    fixture_click2.2 (LifecycleClick.run_two x q).2.2.2.2.2.2

theorem released : (ready next).raw.roster = [d,e,finishedA,b] ∧
    dispose (ready next).raw = .ok after := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  have hr : (ready next).raw.roster = [d,e,finishedA,b] := by
    change (feed i₃.saved raw4).roster = _
    rw [saved2,saved1]
    simp [feed,feedOn,raw4,finishedA,markOn,show a.id = "a" from rfl,show b.id = "b" from rfl,
      show e.id = "e" from rfl,show d.id = "d" from rfl,i₁,input3,hd]
  refine ⟨hr,?_⟩
  unfold dispose
  rw [hr]
  simp only [ready,readyOn,WholeClick.ClickInputOn.fed,next,feedOn,raw4,raw,pub,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,
    d,a,b,e,finishedA,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

open SelectionSurvivors
abbrev m₄ := menu (ready next).raw after

theorem pairSingle (r : Raw) (acc : Account)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (field : (menu r acc).field = [⟨1,1⟩])
    (readyFact : ((menu r acc).facts 1).giraffe.ready = true)
 : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs acc).length = 1 := by simpa using congrArg List.length shape
  have h : ∀ i, bestTied (menu r acc) i = [1] := by
    intro i
    have p : (menu r acc).policies i = SelectionBenefitScore.policy :=
      congrFun (SelectionRunRecord.Example.polEq acc shape) i
    have hs : survivors (menu r acc) i = [⟨1,1⟩] := by
      simp [survivors,p,field,SelectionBenefitScore.policy,R20Step.applySelectionCascade,
        R20Step.applySelectionStep]
      exact readyFact
    have k : lastKey (menu r acc) i = fun _ _ => True := by unfold lastKey; rw [p]; rfl
    simp [bestTied,hs,k,Finset.sort_singleton]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs acc).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem pair4 : (pairs m₄).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  pairSingle _ _ (by decide +kernel) rfl rfl

theorem cost4 : work m₄ (code after) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs m₄).length = 1 by simpa using congrArg List.length pair4]
  decide +kernel

theorem singleScoreAt (r : Raw) (acc : Account) (id benefit : String)
    (v : R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
    (read : (menu r acc).reading (id,.inl benefit) = some v)
    (ending : SelectionGOverCascades.pickEnding r.focus (numbered r acc) (some ⟨1,0⟩) = .focused)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (link : (some 1).bind (menu r acc).link = some (id,.inl benefit))
    (base : SelectionGOverCascades.initialTokens ((menu r acc).facts 1) = {SelectionGOverCascades.SelectionToken.ready})
    (j : Fin (N (menu r acc))) : SelectionCascadeTrial.score (expand (menu r acc)) j =
    SelectionFeasibility.score r.C ((menu r acc).feasible 1).val (SelectionR1.belowMass v) .focused true 1 := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs acc).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs (menu r acc)) j)
  rw [pair, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq acc shape) ((pairs (menu r acc)).get j).1
  dsimp only
  rw [show (menu r acc).policies ((pairs (menu r acc)).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2,
    show (menu r acc).link 1 = some (id,.inl benefit) from link]
  dsimp only
  rw [read,base,
    show SelectionGOverCascades.pickEnding (menu r acc).focus (menu r acc).rel (some ⟨1,0⟩) = _ from ending]
  rfl

theorem scoreSingle (r : Raw) (acc : Account) (id benefit : String)
    (v : R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
    (read : (menu r acc).reading (id,.inl benefit) = some v)
    (ending : SelectionGOverCascades.pickEnding r.focus (numbered r acc) (some ⟨1,0⟩) = .focused)
    (pref : r.C = SelectionFeasibility.preference)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (link : (some 1).bind (menu r acc).link = some (id,.inl benefit))
    (base : SelectionGOverCascades.initialTokens ((menu r acc).facts 1) = {SelectionGOverCascades.SelectionToken.ready})
    (fresh : (menu r acc).feasible 1 = SelectionFeasibility.fromSave (V := Unit) none)
    (lo : 0 < SelectionR1.belowMass v) (hi : SelectionR1.belowMass v < 1)
    (j : Fin (N (menu r acc))) : SelectionCascadeTrial.score (expand (menu r acc)) j =
    some (.ok (focusScore (SelectionR1.belowMass v))) := by
  rw [singleScoreAt r acc id benefit v read ending shape pair link base j,pref,fresh,noSave]
  exact focusValue _ lo hi

theorem selectSingle (r : Raw) (acc : Account) {g : ℝ} (lower : g < SelectionFeasibility.stop)
    (accountOk : dispose r = .ok acc) (noConflict : failure r acc = none)
    (hs : SelectionRunRecord.stop r acc = .ok SelectionFeasibility.stop)
    (temperature : r.β = temp) (draw : r.draw = none) (budget : r.budget = 39)
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (cost : work (menu r acc) (code acc) = 39)
    (field : (expand (menu r acc)).field ≠ [])
    (scores : ∀ j, SelectionCascadeTrial.score (expand (menu r acc)) j =
      some (.ok g)) :
    selected (run r) = some 1 := by
  classical
  rw [(finishValid _ _ accountOk noConflict hs).1]
  change SelectionExpandedExplanation.chosen (liveRun (menu r acc) (code acc) r.β r.draw r.budget) = _
  rw [temperature, draw, budget]
  rw [sameWithin _ _ _ _ _ cost.le hs]
  have n : N (menu r acc) = 1 := by simpa using congrArg List.length pair
  letI : NeZero (N (menu r acc)) := ⟨by omega⟩
  let j : Fin (N (menu r acc)) := ⟨0, by omega⟩
  have ok : SelectionCascadeTrial.Admitted (expand (menu r acc)) := fun i => ⟨_,scores i⟩
  have win : SelectionDecision.eligible (expand (menu r acc)) SelectionFeasibility.stop j :=
    ⟨by rw [forced]; rfl, _, scores j, lower⟩
  have tie : SelectionDecision.tied (expand (menu r acc)) (keys (menu r acc)) ok (DarkTower.AIF.Habit.uniform _) temp SelectionFeasibility.stop =
      {SelectionDecision.key (expand (menu r acc)) (keys (menu r acc)) j} := by
    have eq (i : Fin (N (menu r acc))) : i = j := by apply Fin.ext; change i.val = 0; omega
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,fun i _ => by rw [eq i]⟩,rfl⟩
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      rw [eq i]
  rw [SelectionDecision.run, dif_neg (show N (menu r acc) ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
    if_neg field,
    if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible (expand (menu r acc)) SelectionFeasibility.stop i from ⟨j,win⟩)), tie]
  simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionDecision.key,forced]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs acc).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs (menu r acc)) j)
  rw [pair, List.mem_singleton] at h
  exact (Prod.mk.inj h).2

theorem score4 (j : Fin (N m₄)) : SelectionCascadeTrial.score (expand m₄) j =
    some (.ok (focusScore (3/5))) := by
  have h : (ready next).raw.pending "d" = false := by
    change (feed i₃.saved raw4).pending "d" = false
    rw [saved2,saved1]; rfl
  have read : m₄.reading ("d",.inl "w") = some R1ThreeAxesWitness.uniform := by
    have e : obs (ready next).raw "d" = [] := by
      unfold obs
      rw [released.1]
      rw [show [d,e,finishedA,b].find? (·.id == "d") = some d from rfl]
      simp [reports,own,show (ready next).raw.records = [] from rfl,show d.id = "d" from rfl,h]
    simp only [m₄,menu,SelectionMissionEvidence.missionMenu,SelectionMissionEvidence.missionInputs,
      SelectionMissionEvidence.readFor,SelectionMissionReading.decode]
    simp only [SelectionMissionReading.readAt,e]; rfl
  simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle _ after "d" "w" _ read rfl rfl (by decide +kernel) pair4 rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num) j

theorem selected4 : selected (run (ready next).raw) = some 1 :=
  selectSingle _ _ (focusWins (3/5) le_rfl (by norm_num)) released.2 (by decide +kernel) ((SelectionFeasibility.stops _).1)
    rfl rfl rfl pair4 cost4 (List.cons_ne_nil _ _) score4

def f := row "f" (some 3) (.single "x")
def rawPeer : Raw := {raw with
  pub := {raw.pub with candidates := ["f","e","a","b"], sources := ("f",pin) :: raw.pub.sources}
  roster := [f,e,a,b] }
def peerBefore : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,
   ⟨e,.old (.old .delivered),[]⟩,⟨f,.old (.old .candidate),["x"]⟩]
def peerAfter : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,
   ⟨e,.old (.old .delivered),[]⟩,⟨f,.old (.old .candidate),["x"]⟩]
def peerNext : ClickInput := {i₃ with raw := rawPeer}

theorem peersBefore : dispose rawPeer = .ok peerBefore := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    rawPeer,raw,pub,f,a,b,e,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

theorem peersAfter : (ready peerNext).raw.roster = [f,e,finishedA,b] ∧
    dispose (ready peerNext).raw = .ok peerAfter := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  have hr : (ready peerNext).raw.roster = [f,e,finishedA,b] := by
    change (feed i₃.saved rawPeer).roster = _
    rw [saved2,saved1]
    simp [feed,feedOn,rawPeer,finishedA,markOn,show a.id = "a" from rfl,show b.id = "b" from rfl,
      show e.id = "e" from rfl,show f.id = "f" from rfl,i₁,input3,hd]
  refine ⟨hr,?_⟩
  unfold dispose
  rw [hr]
  simp only [ready,readyOn,WholeClick.ClickInputOn.fed,peerNext,feedOn,rawPeer,raw,pub,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,
    f,a,b,e,finishedA,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

def third := row "g" (some 4) (.single "z")
def three : Raw := {raw with
  pub := {raw.pub with candidates := ["g","a","f"], sources := ["a","f","g"].map (·,pin)}
  roster := [third,a,f]
  rel := fun id => if id = "f" then .focus else .usefulElsewhere}

theorem renumbered :
    let old := fun (_ : R20Step.Target) (t : R20Step.Target) =>
      if t = 2 then CTauClassPreference.TargetRelation.focus else .usefulElsewhere
    ∃ pre post, dispose three = .ok pre ∧ dispose (feed i₃.saved three) = .ok post ∧
      SelectionMissionField.atTarget (intake pre) 2 = some f ∧
      SelectionMissionField.atTarget (intake post) 1 = some f ∧
      (menu three pre).rel three.focus 2 = .focus ∧
      (menu (feed i₃.saved three) post).rel three.focus 1 = .focus ∧
      SelectionGOverCascades.pickEnding three.focus (numbered (feed i₃.saved three) post)
        (some ⟨1,0⟩) = .focused ∧
      old three.focus 1 = .usefulElsewhere ∧
      SelectionGOverCascades.pickEnding three.focus old (some ⟨1,0⟩) = .unrelated := by
  let pre : Account := [⟨a,.old (.old .candidate),["x"]⟩,⟨f,.old (.old .candidate),["x"]⟩,
    ⟨third,.old (.old .candidate),["z"]⟩]
  let post : Account := [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨f,.old (.old .candidate),["x"]⟩,
    ⟨third,.old (.old .candidate),["z"]⟩]
  refine ⟨pre,post,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · simp only [dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
      SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,three,raw,pub,
      third,f,a,row,Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,
      List.orderedInsert,String.le_iff_toList_le]
    rfl
  · have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
    have hr : (feed i₃.saved three).roster = [third,finishedA,f] := by
      rw [saved2,saved1]
      simp [feed,feedOn,three,finishedA,markOn,show a.id = "a" from rfl,show f.id = "f" from rfl,
        show third.id = "g" from rfl,i₁,input3,hd]
    unfold dispose
    rw [hr]
    simp only [feed,feedOn,three,raw,pub,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
      SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,
      third,f,a,finishedA,row,Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,
      List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
    rfl

abbrev mPeer := menu (ready peerNext).raw peerAfter

theorem pairPeer : (pairs mPeer).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  pairSingle _ _ (by decide +kernel) rfl rfl

theorem costPeer : work mPeer (code peerAfter) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs mPeer).length = 1 by simpa using congrArg List.length pairPeer]
  decide +kernel

theorem selectedPeer : selected (run (ready peerNext).raw) = some 1 :=
  selectSingle _ _ (focusWins (3/5) le_rfl (by norm_num)) peersAfter.2 (by decide +kernel) ((SelectionFeasibility.stops _).1)
    rfl rfl rfl pairPeer costPeer (List.cons_ne_nil _ _)
    (by
      intro j
      have read : mPeer.reading ("f",.inl "x") = some R1ThreeAxesWitness.uniform := by
        have e : obs (ready peerNext).raw "f" = [] := by
          unfold obs
          rw [peersAfter.1]
          rw [show [f,e,finishedA,b].find? (·.id == "f") = some f from rfl]
          have h : (ready peerNext).raw.pending "f" = false := by
            change (feed i₃.saved rawPeer).pending "f" = false
            rw [saved2,saved1]; rfl
          simp [reports,own,show (ready peerNext).raw.records = [] from rfl,show f.id = "f" from rfl,h]
        simp only [mPeer,menu,SelectionMissionEvidence.missionMenu,SelectionMissionEvidence.missionInputs,
      SelectionMissionEvidence.readFor,SelectionMissionReading.decode]
        simp only [SelectionMissionReading.readAt,e]; rfl
      simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle _ peerAfter "f" "x" _ read rfl rfl (by decide +kernel) pairPeer rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num) j)

def xd := LifecycleStart.fromRow d (next.text "d") (by decide)

theorem freshWith (z : LifecycleStart.StartInput) (tab : LifecycleCostLearning.Counts) (ps : WholeClick.Supply Unit)
    (book : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) :
    WholeClick.plan (WholeClick.afterReceipt (LifecycleClick.resume z none) ⟨tab,∅,0,0⟩ book)
      (LifecycleClick.seen z) ps = .act (.fitRow "initial") [] [] := by
  apply WholeClick.askPlan _ _ _ "initial"
  · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleClick.resume,LifecycleClick.resumeOn,
      LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.afterReceipt,LifecycleStart.start,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.resume,
      LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,WholeClick.afterReceipt,
      LifecycleStart.start,LifecycleStart.row,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.settled,LifecycleClick.needsWrite,LifecycleClick.typingKeys,
      LifecycleClick.fullInHand,LifecycleClick.fitsInHand,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff]
    exact Finset.pair_comm _ _
  · apply SituatedNextMove.noExtra
    intro r _
    rintro (h|h)
    · have miss := h.1.2.2.2.2
      simp [LifecycleClick.narrow,LifecycleClick.inHandParts,LifecycleSplit.singleMiss,
        WholeClick.afterReceipt,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,
        LifecycleClick.freshFor] at miss
    · cases t : r.hole.typing <;> simp [LifecycleClick.workerReady,LifecycleClick.reported,
        LifecycleClick.workerHistory,t,WholeClick.afterReceipt,LifecycleClick.resume,LifecycleClick.resumeOn,
        LifecycleClick.fresh,LifecycleClick.freshFor] at h

set_option maxHeartbeats 600000 in
theorem freshAt (i : ClickInput) (z : Row String) (v : WholeClick.Reply) (full : i.fuel = none)
    (chosen : selected (run (ready i).raw) = some 1)
    (lookup : WholeClick.lookup (ready i) 1 = some z)
    (nonempty : z.kind ≠ .set []) (pinned : z.pin = some pin)
    (text : (ready i).text z.id = ⟨pin,pin.sha256,"receipt"⟩)
    (empty : (ready i).saved z.id = none) (noList : i.conditions z.id = none)
    (view : i.view z.id = LifecycleClick.seen (LifecycleStart.fromRow z (i.text z.id) nonempty)) :
    let start := LifecycleStart.fromRow z (i.text z.id) nonempty
    let before := WholeClick.working i (LifecycleClick.resume start none)
    let action := SituatedMove.Result.act (.fitRow "initial") [] []
    click i v = .work (run (ready i).raw) z.id action
      (WholeClick.drive v WholeClick.plannedLength before (i.view z.id) (i.patterns z.id) i.frame i.costs i.preferences i.fuel) := by
  let start := LifecycleStart.fromRow z ⟨pin,pin.sha256,"receipt"⟩ nonempty
  have decision : WholeClick.decide (ready i) = .work (run (ready i).raw) 1 z start
      (WholeClick.working i (LifecycleClick.resume start none)) (i.view z.id) (.act (.fitRow "initial") [] []) (i.patterns z.id) := by
    unfold WholeClick.decide
    dsimp only
    rw [ready,readyFed]
    simp only [chosen, lookup, dif_neg nonempty, pinned, empty, text, ne_eq, not_true_eq_false, or_self, if_false]
    rw [show (ready i).conditions z.id = none from noList]
    have h : WholeClick.plan (WholeClick.working i (LifecycleClick.resume start none)) (LifecycleClick.seen start) (i.patterns z.id) = .act (.fitRow "initial") [] [] := by
      unfold WholeClick.working
      split
      · exact WholeClick.freshPlan start () _ (i.patterns z.id)
      exact freshWith start i.costs.counts _ i.preferences
    have library : (ready i).view z.id = LifecycleClick.seen start := by
      change i.view z.id = LifecycleClick.seen (LifecycleStart.fromRow z _ nonempty)
      rw [← text]; exact view
    rw [WholeClick.openingPlanOff]
    rw [show (ready i).fuel = none from full]
    change (if (WholeClick.working i (LifecycleClick.resume start none)).mission.entry.id ≠ z.id then
      WholeClick.Decision.error (run (ready i).raw) (.wrongSavedId z.id)
      else WholeClick.Decision.work (run (ready i).raw) 1 z start (WholeClick.working i (LifecycleClick.resume start none)) (i.view z.id)
        (WholeClick.plan (WholeClick.working i (LifecycleClick.resume start none)) ((ready i).view z.id) (i.patterns z.id)) (i.patterns z.id)) = _
    rw [library]
    rw [show WholeClick.plan (WholeClick.working i (LifecycleClick.resume start none)) (LifecycleClick.seen start) (i.patterns z.id) = _ from h]
    simp [WholeClick.working,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,start,LifecycleStart.fromRow,Row.id]
    split <;> rfl
  rw [click,WholeClick.click,decision,show i.text z.id = ⟨pin,pin.sha256,"receipt"⟩ from text]
  simp only [show (ready i).preferences = i.preferences from rfl,show (ready i).costs = i.costs from rfl,show (ready i).frame = i.frame from rfl]
  simp only [WholeClick.complete,WholeClick.activeTablesOff,show (ready i).fuel = none from full,full,WholeClick.startIssue,show (ready i).conditions z.id = none from noList]
  have ok (n : ℕ) (s : LifecycleClick.Saved) (c : LifecycleClick.View) (ps : WholeClick.Supply Unit)
      (tab : LifecycleCostLearning.Table) (book : LifecyclePreferenceTable.Book) :
      (WholeClick.drive v n s c ps i.frame tab book).listIssue = some .noList := by
    induction n generalizing s c ps tab book with
    | zero => rfl
    | succ n ih =>
      rw [WholeClick.driveStepDefault]
      split <;> try rfl
      cases e : i.frame <;> dsimp only <;> rw [e] at ih
      · exact ih _ _ _ _ _
      · split <;> first | rfl | exact ih _ _ _ _ _
  rw [← ok WholeClick.plannedLength (WholeClick.working i (LifecycleClick.resume start none)) (i.view z.id) (i.patterns z.id) i.costs i.preferences]

theorem freshSingle (i : ClickInput) (z : Row String) (v : WholeClick.Reply) (full : i.fuel = none) (frame : i.frame = none) (base : i.costs = LifecycleCostLearning.initial)
    (book : i.preferences = LifecyclePreferenceTable.initial)
    (chosen : selected (run (ready i).raw) = some 1)
    (lookup : WholeClick.lookup (ready i) 1 = some z)
    (nonempty : z.kind ≠ .set []) (pinned : z.pin = some pin)
    (text : (ready i).text z.id = ⟨pin,pin.sha256,"receipt"⟩)
    (empty : (ready i).saved z.id = none) (noList : i.conditions z.id = none)
    (view : i.view z.id = LifecycleClick.seen (LifecycleStart.fromRow z (i.text z.id) nonempty)) :
    let start := LifecycleStart.fromRow z (i.text z.id) nonempty
    let before := LifecycleClick.resume start none
    let action := SituatedMove.Result.act (.fitRow "initial") [] []
    click i v = .work (run (ready i).raw) z.id action
      (WholeClick.drive v WholeClick.plannedLength before (i.view z.id) (i.patterns z.id)) := by
  have h := freshAt i z v full chosen lookup nonempty pinned text empty noList view
  simp only [WholeClick.working,frame,base,book,full,show LifecycleCostLearning.initial.seen = ∅ from rfl,show LifecyclePreferenceTable.initial.lower.history.isEmpty = true from rfl, true_and,if_true] at h
  exact h

theorem freshD (v : WholeClick.Reply) :
    click next v = .work (run (ready next).raw) "d" (.act (.fitRow "initial") [] [])
      (WholeClick.drive v WholeClick.plannedLength (LifecycleClick.resume xd none) (next.view "d")) := by
  have lookup : WholeClick.lookup (ready next) 1 = some d := by
    simp [WholeClick.lookup,released.2]
    rfl
  have noneD : (ready next).saved "d" = none := by
    change i₃.saved "d" = none
    simp [saved2,saved1,i₁,input3]
  exact freshSingle next d v rfl rfl rfl rfl selected4 lookup (by decide) rfl rfl noneD rfl rfl

def xf := LifecycleStart.fromRow f (peerNext.text "f") (by decide)

theorem freshPeer (v : WholeClick.Reply) :
    click peerNext v = .work (run (ready peerNext).raw) "f" (.act (.fitRow "initial") [] [])
      (WholeClick.drive v WholeClick.plannedLength (LifecycleClick.resume xf none) (peerNext.view "f")) := by
  have lookup : WholeClick.lookup (ready peerNext) 1 = some f := by
    simp [WholeClick.lookup,peersAfter.2]
    rfl
  have noneF : (ready peerNext).saved "f" = none := by
    change i₃.saved "f" = none
    simp [saved2,saved1,i₁,input3]
  exact freshSingle peerNext f v rfl rfl rfl rfl selectedPeer lookup (by decide) rfl rfl noneF rfl rfl

theorem costBefore (r : Raw) (pair : (pairs (menu r before)).map (fun z => (z.1.val,z.2)) = [(0,1)]) :
    work (menu r before) (code before) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs (menu r before)).length = 1 by simpa using congrArg List.length pair]
  have h := cost3
  rw [SelectionRunRecord.Example.workEq, work, show (pairs m).length = 1 by simpa using congrArg List.length pairs3] at h
  exact h

theorem preChoice : selected (run raw4) = some 1 := by
  have pair := pairSingle raw4 before (by decide +kernel) rfl rfl
  apply selectSingle raw4 before (focusWins (3/5) le_rfl (by norm_num)) waiting (by decide +kernel)
    ((SelectionFeasibility.stops _).1) rfl rfl rfl pair (costBefore _ pair) (List.cons_ne_nil _ _)
  intro j
  simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle raw4 before "a" "x" R1ThreeAxesWitness.uniform rfl rfl rfl (by decide +kernel) pair rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num) j

def afterTyping := {raw4 with pending := typedRaw.pending}
theorem typedChoice (r : Raw) (acc : Account) (h : dispose r = .ok acc)
    (noConflict : failure r acc = none) (hc : r.C = SelectionFeasibility.preference)
    (tempEq : r.β = temp) (draw : r.draw = none) (budget : r.budget = 39)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (cost : work (menu r acc) (code acc) = 39) (field : (expand (menu r acc)).field ≠ [])
    (link : (some 1).bind (menu r acc).link = some ("a",.inl "x"))
    (base : SelectionGOverCascades.initialTokens ((menu r acc).facts 1) = {SelectionGOverCascades.SelectionToken.ready})
    (ending : SelectionGOverCascades.pickEnding r.focus (numbered r acc) (some ⟨1,0⟩) = .focused)
    (e : obs r "a" = [true]) (empty : r.store "a" = none)
    (absent : r.promised "a" = false) (channel : r.A = R1ThreeAxesWitness.pendingReading)
    (fresh : (menu r acc).feasible 1 = SelectionFeasibility.fromSave (V := Unit) none) :
    selected (run r) = some 1 := by
  apply selectSingle r acc (focusWins (5/7) (by norm_num) le_rfl)
    h noConflict (by rw [SelectionRunRecord.stop,hc]; exact (SelectionFeasibility.stops _).1) tempEq draw budget pair cost field
  intro j
  rw [← SelectionMissionReading.pendingQ]
  refine scoreSingle _ acc "a" "x" _ ?_ ending hc shape pair link base fresh (by rw [SelectionMissionReading.pendingQ]; norm_num) (by rw [SelectionMissionReading.pendingQ]; norm_num) j
  change (SelectionMissionEvidence.readFor r.store (obs r) r.A r.promised "a" (.single "x")).toOption.bind _ = _
  rw [channel]
  exact SelectionMissionEvidence.singlePending _ _ _ _ _ e empty absent

theorem chosen2 : selected (run typedRaw) = some 1 := by
  have pair := pairSingle typedRaw account shape rfl rfl
  exact typedChoice _ _ disposed3 (by decide +kernel) rfl rfl rfl rfl shape pair
    (by rw [SelectionRunRecord.Example.workEq, work, show (pairs (menu typedRaw account)).length = 1 by simpa using congrArg List.length pair]
        have h := cost3
        rw [SelectionRunRecord.Example.workEq, work, show (pairs m).length = 1 by simpa using congrArg List.length pairs3] at h
        exact h)
    (List.cons_ne_nil _ _) rfl rfl rfl (by decide +kernel) rfl rfl rfl rfl

theorem clicks_1_2_same :
    click i₁ replies = WholeClick.click i₁ replies ∧
    WholeClick.storeAt i₁.saved (click i₁ replies) 2 = i₂.saved ∧ store' i₁ replies = i₃.saved := by
  rw [click,store',ready1]
  exact ⟨rfl,fixture_click1.2⟩

def first4 : ClickInput := {i₁ with raw := raw4}
def second4 : ClickInput := {i₂ with raw := raw4}

theorem store4 : WholeClick.storeAt first4.saved (click first4 replies) 2 = i₂.saved ∧
    store' first4 replies = next.saved := by
  have first : (ready first4).raw = raw4 := by simp [ready,readyOn,WholeClick.ClickInputOn.fed,first4,i₁,input3,feed_noneOn,raw4,raw]
  have lookup : WholeClick.lookup (ready first4) 1 = some a := by
    simp [WholeClick.lookup,ready,readyFed,show (readyOn first4).raw = raw4 from first,waiting]
    rfl
  have eq : click first4 replies = .work (run raw4) "a" (.act (.fitRow "initial") [] [])
      (WholeClick.drive replies WholeClick.plannedLength (LifecycleClick.resume x none) (fixtureView "a")) := by
    rw [← first]
    exact freshSingle first4 a replies rfl rfl rfl rfl (by rw [first]; exact preChoice) lookup (by decide) rfl rfl rfl rfl rfl
  have d := handoff (fun _ => none) rfl (LifecycleClick.resume x none) rfl rfl
  have c := fixture_click1.2
  unfold WholeClick.store' at c
  rw [store',WholeClick.store',show WholeClick.click (ready first4) replies = _ from eq,eq]
  rw [show WholeClick.click i₁ replies = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (WholeClick.drive replies WholeClick.plannedLength (LifecycleClick.resume x none) (fixtureView "a")) by
    rw [WholeClick.click,i₁,d,WholeClick.complete,show fixtureView "a" = LifecycleClick.seen x from rfl,
      WholeClick.Example.freshFit]
    simp only [WholeClick.startIssue,input3]
    rw [← WholeClick.driveIssue replies WholeClick.plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)]
    rfl] at c
  exact c

namespace Peers
def base := {rawPeer with rel := fun _ => .other 0, budget := 92}
def changed := {base with pending := typedRaw.pending}
theorem nextInput : (ready {i₂ with raw := base}).raw = changed := afterFirst base rfl

theorem readings :
    let a := input changed peerBefore (show dispose changed = .ok peerBefore from peersBefore) SelectionFeasibility.stop
    SelectionExplanation.readValue a 1 = some (.updated 1,5/7) ∧
    SelectionExplanation.readValue a 2 = some (.prior,3/5) := by
  dsimp only
  constructor
  · have e : obs changed "a" = [true] := by decide +kernel
    change ((SelectionMissionReading.readAt changed.store (obs changed) changed.A changed.promised
      (.single "a")).map _).toOption.map _ = _
    simp only [SelectionMissionReading.readAt,e,show changed.store "a" = none from rfl,show changed.promised "a" = false from rfl,
      show changed.A = R1ThreeAxesWitness.pendingReading from rfl,Option.getD_none,Bool.false_and,
      Bool.false_eq_true,List.isEmpty_cons,if_false]
    have pos : 0 < R1ThreeAxes.evid R1ThreeAxesWitness.uniform.p R1ThreeAxesWitness.pendingReading [true] := by
      rw [R1ThreeAxesWitness.evid_pending]; norm_num
    simp only [dif_pos pos,Except.map,Except.toOption,Option.map_some,SelectionMissionReading.Read.q,
      Option.elim_some,SelectionMissionReading.pendingQ]
    rfl
  · rw [← SelectionMissionReading.priorQ]
    rfl

end Peers
namespace TwoFacts
open WholeClick.Example.TwoFacts
abbrev caseInput := WholeClick.Example.TwoFacts.input

theorem before : readyOn caseInput = caseInput := by
  have quiet : pending initial = false := rfl
  have openRow := firstMove.1
  simp [readyOn,WholeClick.ClickInputOn.fed,feedOn,markOn,caseInput,WholeClick.Example.TwoFacts.input,raw,show a.id = "a" from rfl,show b.id = "b" from rfl,
    show e.id = "e" from rfl,openRow]
  constructor
  · funext id
    by_cases h : id = "a" <;> simp [h,quiet]
  · funext id
    by_cases h : id = "a" <;> simp [h] <;> rfl

theorem once :
    clickOn caseInput reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
      ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none,false⟩ ∧
    storeOn caseInput reply "a" = some m₂.after ∧
    ∀ v r act trace, clickOn {caseInput with saved := storeOn caseInput reply} v ≠ .work r "a" act trace := by
  have eq : clickOn caseInput reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
      ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none,false⟩ := by
    rw [clickOn,before]
    exact whole.1
  have h := delivered_next caseInput reply eq rfl
  refine ⟨eq,h.1.trans ?_,h.2⟩
  exact congrArg some (WholeClick.persistedEq m₂.after (by simp [m₂,m₁,WholeClick.Example.TwoFacts.initial]))

end TwoFacts
end Example
end
end DarkTower.WarMachine.WholeClickDelivered

namespace DarkTower.WarMachine.WholeClickDelivered.Example.Measured
open WholeClick.Example WholeClick.Example.Measured
open SelectionMissionField.Example (pin a)
open SelectionRunRecord
open LifecycleCostLearning (Measurement Table Receipt)
open LifecycleClick (Action)
open scoped Classical
noncomputable section

def label (id : String) (cost : Measurement) : WholeClick.Frame Unit := fun _ _ a =>
  match a with
  | .fitRow _ => (id ++ "/fit",.whole .low)
  | .typeHole .. => (id ++ "/type",.whole .low)
  | _ => (id ++ "/attempt",cost)

def respond (z : LifecycleStart.StartInput) : WholeClick.Reply := fun _ _ a =>
  match a with
  | .fitRow _ => LifecycleClick.fitReply z q
  | .typeHole .. => LifecycleClick.proposal z q .adequate
  | _ => v₂

def opening (z : LifecycleStart.StartInput) (tab : Table)
    (book : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) :=
  if tab.seen = ∅ ∧ book.lower.history.isEmpty then LifecycleClick.resume z none
  else WholeClick.afterReceipt (LifecycleClick.resume z none) tab book

def two (tab : Table) (id : String) :=
  LifecycleCostLearning.carry tab [⟨id ++ "/fit",.fitRow,.whole .low⟩,
    ⟨id ++ "/type",.typeHole,.whole .low⟩]

def runPart (z : LifecycleStart.StartInput) (tab : Table) (id : String) (cost : Measurement)
    (book : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) :=
  WholeClick.drive (respond z) 4 (opening z tab book) (LifecycleClick.seen z) []
    (some (label id cost)) tab book

set_option maxHeartbeats 600000 in
theorem asks (z : LifecycleStart.StartInput) (tab : Table)
    (book : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) :
    WholeClick.plan (opening z tab book) (LifecycleClick.seen z) [] =
      .act (.fitRow "initial") [] [] := by
  unfold opening
  split
  · exact WholeClick.freshPlan z () _
  exact freshWith z tab.counts [] book

/-- The two preliminary steps have no lower outcome. Their IDs are
still consumed by the first receipt rule. -/
def beforeFit (book : LifecyclePreferenceTable.Book) (id : String) :=
  LifecyclePreferenceTable.observe book (some ⟨id ++ "/fit",.fitRow,.whole .low⟩) false false none

def beforeAttempt (book : LifecyclePreferenceTable.Book) (id : String) :=
  LifecyclePreferenceTable.observe (beforeFit book id) (some ⟨id ++ "/type",.typeHole,.whole .low⟩) false false none

/-- Unfold one fully measured step, keeping its recursive call intact. -/
theorem oneMeasured (v : WholeClick.Reply) (n : ℕ) (s : LifecycleClick.Saved)
    (c : LifecycleClick.View) (ps : WholeClick.Supply Unit) (f : WholeClick.Frame Unit)
    (tab : Table) (book : LifecyclePreferenceTable.Book) (a : Action)
    (r : Receipt) (pick : WholeClick.plan s c ps = .act a [] [])
    (mark : WholeClick.measure (some f) s c a = some r) (whole : r.level.isSome) :
    let m : WholeClick.Move := {WholeClick.step s c a (v s c a) with receipt := some r}
    let b := m.learn book
    let costs := LifecycleCostLearning.update tab r
    let rest := WholeClick.drive v n (WholeClick.afterReceipt m.after costs b)
      (SituatedMove.step c s a (v s c a)).2 (WholeClick.extend ps s c a (v s c a)) (some f) costs b
    WholeClick.drive v (n+1) s c ps (some f) tab book =
      {rest with moves := m :: rest.moves, ending := rest.ending.advance} := by
  have known : r.level.isNone = false := by cases h : r.level <;> simp [h] at whole ⊢
  simp only [WholeClick.driveStepDefault,WholeClick.performed,pick,mark,Option.any_some,Option.elim_some,known,Bool.false_eq_true,if_false]

set_option maxHeartbeats 1200000 in
theorem twoMovesAt (z : LifecycleStart.StartInput) (tab : Table) (id : String) (cost : Measurement)
    (book : LifecyclePreferenceTable.Book)
    (win : LifecycleClick.liveWins (some (LifecyclePreferenceTable.project (two tab id).counts (beforeAttempt book id))) (1/2)) :
    let t := runPart z tab id cost book
    t.moves.length = 3 ∧
    (t.moves[2]?).map (fun m => m.before.current) = some (some (LifecyclePreferenceTable.project (two tab id).counts (beforeAttempt book id))) ∧
    t.receipts = [⟨id ++ "/fit",.fitRow,.whole .low⟩,⟨id ++ "/type",.typeHole,.whole .low⟩,
      ⟨id ++ "/attempt",.attemptFill,cost⟩] ∧
    WholeClick.persisted t.last = LifecycleClick.second z q ∧
    t.ending = (match cost with | .whole _ => .delivered | _ => .unmeasured cost) ∧
    ∀ k, cost = .whole k →
      t.moves.foldl WholeClick.MoveOn.learn book = LifecyclePreferenceTable.observe (beforeAttempt book id)
        (some ⟨id ++ "/attempt",.attemptFill,.whole k⟩) true false (some (some .passingWitness,k)) := by
  let c := LifecycleClick.seen z
  let first := opening z tab book
  let next := LifecycleCostLearning.update tab ⟨id ++ "/fit",.fitRow,.whole .low⟩
  let s := WholeClick.afterReceipt (LifecycleClick.fitted z q) next (beforeFit book id)
  let t := WholeClick.afterReceipt (LifecycleClick.first z q) (two tab id) (beforeAttempt book id)
  have f : (WholeClick.step first c (.fitRow "initial") (LifecycleClick.fitReply z q)).after =
      {LifecycleClick.fitted z q with current := first.current} := by
    have named : LifecycleClick.listedPattern c "initial" (LifecycleClick.pattern z) := ⟨rfl,rfl,by simp [c,LifecycleClick.seen,LifecycleClick.keys]⟩
    rw [LifecycleClick.fittedOne]
    simp only [WholeClick.step,SituatedMove.step,LifecycleClick.fitReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit]
    simp only [if_neg (show (LifecycleClick.pattern z).patternHash ∉ LifecycleClick.answered "initial" c.textHash first from
      by unfold first opening; split <;> simp [WholeClick.afterReceipt,LifecycleClick.answered,LifecycleClick.refused,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh]),if_neg (not_not.mpr named)]
    rw [show LifecycleClick.missing first "initial" (LifecycleClick.pattern z) = ∅ by unfold first opening; split <;> exact LifecycleClick.freshMissing z ()]
    unfold first opening
    split <;> rfl
  have typed : WholeClick.plan s c [LifecycleClick.pattern z] =
      .act (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern z))) [] [] :=
    typeFitAtFor z _
  have ok : (WholeClick.step s c (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern z)))
      (LifecycleClick.proposal z q .adequate)).after = {LifecycleClick.first z q with current := s.current} :=
    typeStepFor z _
  have work : WholeClick.plan t c [LifecycleClick.pattern z] = .act (.attemptFill "initial") [] [] :=
    attemptWhen z _ _ win rfl
  have last : (WholeClick.step t c (.attemptFill "initial") v₂).after =
      {LifecycleClick.second z q with current := t.current} := by
    unfold t c WholeClick.afterReceipt WholeClick.step SituatedMove.step
    rw [(LifecycleClick.run_two z q).2.1,(LifecycleClick.run_two z q).2.2.2.2.2.1]
    simp [LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill,v₂]
    norm_num [LifecycleTurn.Examples.instrument,LifecyclePreferenceTable.project]
  let r₁ : Receipt := ⟨id ++ "/fit",.fitRow,.whole .low⟩
  let r₂ : Receipt := ⟨id ++ "/type",.typeHole,.whole .low⟩
  let r₃ : Receipt := ⟨id ++ "/attempt",.attemptFill,cost⟩
  let m₁ : WholeClick.Move := {WholeClick.step first c (.fitRow "initial") (LifecycleClick.fitReply z q)
    with receipt := some r₁}
  let m₂ : WholeClick.Move := {WholeClick.step s c (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern z)))
    (LifecycleClick.proposal z q .adequate) with receipt := some r₂}
  let m₃ : WholeClick.Move := {WholeClick.step t c (.attemptFill "initial") v₂ with receipt := some r₃}
  let p := [LifecycleClick.pattern z]
  let frame := some (label id cost)
  have read₁ : m₁.learn book = beforeFit book id := rfl
  have read₂ : m₂.learn (beforeFit book id) = beforeAttempt book id := rfl
  have firstStep : runPart z tab id cost book =
      let u := WholeClick.drive (respond z) 3 s c p frame next (beforeFit book id)
      {u with moves := m₁ :: u.moves, ending := u.ending.advance} := by
    unfold runPart
    rw [oneMeasured _ _ _ _ _ _ _ _ _ r₁ (asks z tab book) rfl rfl]
    dsimp only
    rw [show (respond z first c (.fitRow "initial")) = LifecycleClick.fitReply z q from rfl]
    let u := WholeClick.drive (respond z) 3 (WholeClick.afterReceipt m₁.after next (m₁.learn book)) c p frame next
      (m₁.learn book)
    change {u with moves := m₁ :: u.moves, ending := u.ending.advance} = _
    unfold u
    rw [read₁,show m₁.after = _ from f]
    rfl
  have secondStep : WholeClick.drive (respond z) 3 s c p frame next (beforeFit book id) =
      let u := WholeClick.drive (respond z) 2 t c p frame (two tab id) (beforeAttempt book id)
      {u with moves := m₂ :: u.moves, ending := u.ending.advance} := by
    rw [oneMeasured _ _ _ _ _ _ _ _ _ r₂ typed rfl rfl]
    dsimp only
    rw [show (respond z s c (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern z)))) =
      LifecycleClick.proposal z q .adequate from rfl]
    let u := WholeClick.drive (respond z) 2 (WholeClick.afterReceipt m₂.after (two tab id) (m₂.learn (beforeFit book id)))
      c p frame (two tab id) (m₂.learn (beforeFit book id))
    change {u with moves := m₂ :: u.moves, ending := u.ending.advance} = _
    unfold u
    rw [read₂,show m₂.after = _ from ok]
    rfl
  have thirdStep : WholeClick.drive (respond z) 2 t c p frame (two tab id) (beforeAttempt book id) =
      ⟨[m₃],(if r₃.level.isNone then m₃.after else
        WholeClick.afterReceipt m₃.after (LifecycleCostLearning.update (two tab id) r₃) (m₃.learn (beforeAttempt book id))),
        c,(match cost with | .whole _ => .delivered | _ => .unmeasured cost),some .noList,p,none,none,false⟩ := by
    rw [WholeClick.driveStepDefault,work]
    dsimp only
    rw [show WholeClick.measure frame t c (.attemptFill "initial") = some r₃ from rfl]
    cases cost <;> simp only [frame,r₃,Option.any_some,Option.elim_some,Receipt.level,Option.isNone_some,Option.isNone_none,
      Bool.false_eq_true,if_false,if_true]
    case whole k =>
      have d : LifecycleClick.delivered (WholeClick.afterReceipt m₃.after
        (LifecycleCostLearning.update (two tab id) r₃) (m₃.learn (beforeAttempt book id))) = true := by
        rw [show m₃.after = _ from last]
        exact (LifecycleClick.run_two z q).2.2.2.2.2.2
      have done := SituatedMove.held c (WholeClick.afterReceipt m₃.after
        (LifecycleCostLearning.update (two tab id) r₃) (m₃.learn (beforeAttempt book id))) p
        (show 2 ≤ WholeClick.plannedLength by decide) d
      let u := WholeClick.drive (respond z) 1 (WholeClick.afterReceipt m₃.after
        (LifecycleCostLearning.update (two tab id) r₃) (m₃.learn (beforeAttempt book id))) c p frame
        (LifecycleCostLearning.update (two tab id) r₃) (m₃.learn (beforeAttempt book id))
      change {u with moves := m₃ :: u.moves, ending := u.ending.advance} = _
      unfold u
      rw [WholeClick.driveStepDefault,show WholeClick.plan _ _ _ = .heldAlready from done]
      rfl
    all_goals rfl
  rw [firstStep,secondStep,thirdStep]
  dsimp only
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · rw [show m₃.after = _ from last]
    cases cost <;> exact WholeClick.persistedEq _ (WholeClick.currentSecond z q)
  · cases cost <;> rfl
  · intro j he
    subst cost
    simp only [List.foldl_cons,List.foldl_nil,read₁,read₂]
    unfold WholeClick.MoveOn.learn WholeClick.MoveOn.outcome
    rw [show m₃.after = _ from last,show m₃.before = t from rfl]
    unfold t WholeClick.afterReceipt
    rw [(LifecycleClick.run_two z q).2.2.2.2.2.1,(LifecycleClick.run_two z q).2.1]
    rfl

theorem twoMoves (z : LifecycleStart.StartInput) (tab : Table) (id : String) (cost : Measurement) :
    let t := runPart z tab id cost
    t.moves.length = 3 ∧
    (t.moves[2]?).map (fun m => m.before.current) = some (some (LifecyclePreferenceTable.project (two tab id).counts LifecyclePreferenceTable.initial)) ∧
    t.receipts = [⟨id ++ "/fit",.fitRow,.whole .low⟩,⟨id ++ "/type",.typeHole,.whole .low⟩,
      ⟨id ++ "/attempt",.attemptFill,cost⟩] ∧
    WholeClick.persisted t.last = LifecycleClick.second z q ∧
    t.ending = (match cost with | .whole _ => .delivered | _ => .unmeasured cost) :=
  by
    have h := twoMovesAt z tab id cost LifecyclePreferenceTable.initial (LifecycleClick.liveHalf _ (by
      simp [LifecyclePreferenceTable.project,beforeAttempt,beforeFit,LifecyclePreferenceTable.observe,
        LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,Receipt.level]))
    dsimp only at h
    refine ⟨h.1,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
    rw [h.2.1]
    simp [LifecyclePreferenceTable.project,beforeAttempt,beforeFit,LifecyclePreferenceTable.observe,
      LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,Receipt.level]

def one : WholeClick.ClickInput := {first4 with frame := some (label "a" (.whole .high))}
def more := WholeClick.carryTo (ready one) (respond x) (some (label "d" (.incomplete .medium ["judge"])))
def firstTable := LifecycleCostLearning.carry (two LifecycleCostLearning.initial "a")
  [⟨"a/attempt",.attemptFill,.whole .high⟩]

theorem firstWithCost (cost : Measurement) :
    let i := {first4 with frame := some (label "a" cost)}
    click i (respond x) = .work (run raw4) "a" (.act (.fitRow "initial") [] [])
      (runPart x LifecycleCostLearning.initial "a" cost) := by
  intro i
  have rawEq : (ready i).raw = raw4 := by
    simp [ready,readyOn,WholeClick.ClickInputOn.fed,i,first4,i₁,input3,feed_noneOn,raw4,raw]
  have atOne : WholeClick.lookup (ready i) 1 = some a := by
    simp [WholeClick.lookup,ready,readyFed,show (readyOn i).raw = raw4 from rawEq,waiting]
    rfl
  have h := freshAt i a (respond x) rfl (by rw [rawEq]; exact preChoice) atOne (by decide) rfl rfl rfl rfl rfl
  rw [rawEq] at h
  exact h

theorem actualFirst :
    click one (respond x) = .work (run raw4) "a" (.act (.fitRow "initial") [] [])
      (runPart x LifecycleCostLearning.initial "a" (.whole .high)) :=
  firstWithCost _

/-- The passing fill is saved before the cost cut. Delivery is read
from the save even though the ending reports the unknown cost. -/
theorem unknownDelivery (jobs : List String) :
    let i := {first4 with frame := some (label "a" (.unknown jobs))}
    let t := runPart x LifecycleCostLearning.initial "a" (.unknown jobs)
    click i (respond x) = .work (run raw4) "a" (.act (.fitRow "initial") [] []) t ∧
    t.ending = .unmeasured (.unknown jobs) ∧ t.costIssue = some (.unknown jobs) ∧
    storeOn i (respond x) "a" = some (LifecycleClick.second x q) ∧
    LifecycleClick.delivered (LifecycleClick.second x q) = true := by
  intro i t
  have h := twoMoves x LifecycleCostLearning.initial "a" (.unknown jobs)
  have cut : t.ending = .unmeasured (.unknown jobs) := h.2.2.2.2
  have last : t.moves.length = 3 := h.1
  have ran : click i (respond x) = .work (run raw4) "a" (.act (.fitRow "initial") [] []) t :=
    firstWithCost _
  refine ⟨ran,cut,by simp [WholeClick.TraceOn.costIssue,cut],?_,
    (LifecycleClick.run_two x q).2.2.2.2.2.2⟩
  have hs : WholeClick.saveMoves i.saved "a" t.moves =
      if t.moves.isEmpty then i.saved else Function.update i.saved "a" (some (WholeClick.persisted t.last)) :=
    WholeClick.savedLast (respond x) 4 (opening x LifecycleCostLearning.initial)
      (LifecycleClick.seen x) i.saved "a" [] (some (label "a" (.unknown jobs))) LifecycleCostLearning.initial
  have ne : t.moves.isEmpty = false := by cases m : t.moves <;> simp [m] at last ⊢
  change WholeClick.storeAt i.saved (click i (respond x)) WholeClick.plannedLength "a" = _
  rw [ran]
  change WholeClick.closeStore (WholeClick.saveMoves i.saved "a" (t.moves.take 4)) "a" t 4 "a" = _
  have bound : t.moves.length ≤ 4 := by omega
  rw [List.take_of_length_le bound,WholeClick.closeStore,if_pos bound,cut,hs,if_neg (by simp [ne])]
  exact (Function.update_self _ _ _).trans (congrArg some h.2.2.2.1)

theorem firstSaved : more.saved = next.saved ∧ more.costs = firstTable := by
  let t := runPart x LifecycleCostLearning.initial "a" (.whole .high)
  have h := twoMoves x LifecycleCostLearning.initial "a" (.whole .high)
  dsimp only at h
  have e := actualFirst
  change WholeClick.click (ready one) (respond x) = _ at e
  unfold more WholeClick.carryTo WholeClick.machineAt
  rw [e]
  dsimp only
  have last : t.moves.length = 3 := h.1
  have finish : t.ending = .delivered := h.2.2.2.2
  constructor
  · have hs := WholeClick.savedLast (respond x) 4 (opening x LifecycleCostLearning.initial)
      (LifecycleClick.seen x) i₁.saved "a" [] (some (label "a" (.whole .high))) LifecycleCostLearning.initial
    change WholeClick.saveMoves i₁.saved "a" t.moves = _ at hs
    have ne : t.moves.isEmpty = false := by cases m : t.moves <;> simp [m] at last ⊢
    rw [show (ready one).saved = i₁.saved from rfl,WholeClick.storeAt,WholeClick.closeStore,
      show WholeClick.plannedLength = 4 from rfl,List.take_of_length_le (show t.moves.length ≤ 4 by omega)]
    have test : (runPart x LifecycleCostLearning.initial "a" (.whole .high)).moves.length ≤ 4 := by rw [h.1]; decide
    rw [if_pos test,h.2.2.2.2,hs]
    change (if t.moves.isEmpty then _ else _) = _
    rw [if_neg (by simp [ne])]
    change Function.update i₁.saved "a" (some (WholeClick.persisted t.last)) = _
    rw [show WholeClick.persisted t.last = _ from h.2.2.2.1]
    change _ = i₃.saved
    rw [saved2,saved1,Function.update_idem]
  · change LifecycleCostLearning.carry LifecycleCostLearning.initial (t.receiptsAt 4) = _
    rw [WholeClick.finalCosts _ _ _ (by omega),WholeClick.TraceOn.costs,h.2.2.1]
    rfl

theorem afterPass :
    (LifecyclePreferenceTable.project (two firstTable "d").counts (beforeAttempt more.preferences "d")).preference =
      LifecyclePreferenceShift.learned .high := by
  let receipt : Receipt := ⟨"a/attempt",.attemptFill,.whole .high⟩
  let book := LifecyclePreferenceTable.observe (beforeAttempt LifecyclePreferenceTable.initial "a") (some receipt)
    true false (some (some .passingWitness,.high))
  have lower : more.preferences.lower = book.lower := by
    unfold more WholeClick.carryTo WholeClick.machineAt
    rw [show WholeClick.click (ready one) (respond x) = _ from actualFirst]
    dsimp only
    have h := twoMoves x LifecycleCostLearning.initial "a" (.whole .high)
    dsimp only at h
    rw [WholeClick.finalPreferences _ _ _ (by simp [WholeClick.ClickRecordOn.closedAt,h.1,WholeClick.plannedLength]),
      LifecyclePreferenceTable.closeKeepsLower]
    simp only [WholeClick.TraceOn.learnWait,h.2.2.2.2]
    have w := twoMovesAt x LifecycleCostLearning.initial "a" (.whole .high) LifecyclePreferenceTable.initial
      (LifecycleClick.liveHalf _ (by simp [LifecyclePreferenceTable.project,beforeAttempt,beforeFit,
        LifecyclePreferenceTable.observe,LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,Receipt.level]))
    dsimp only at w
    rw [show (ready one).preferences = LifecyclePreferenceTable.initial from rfl,w.2.2.2.2.2 .high rfl]
    rfl
  have observed : (beforeAttempt more.preferences "d").lower.counts = book.lower.counts ∧
      (beforeAttempt more.preferences "d").lower.history = book.lower.history := by
    simp [beforeAttempt,beforeFit,LifecyclePreferenceTable.observe,lower,book,
      LifecycleGuardedPreference.update,receipt,LifecyclePreferenceTable.initial,
      LifecycleGuardedPreference.ready,Receipt.level]
  unfold LifecyclePreferenceTable.project
  rw [observed.1,observed.2]
  have present : (book.lower.history.all fun e => e.2.1.1 != some .passingWitness) = false := by
    simp [book,beforeAttempt,beforeFit,LifecyclePreferenceTable.observe,receipt,Receipt.level,
      LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,LifecycleGuardedPreference.update]
  rw [present,if_neg (by decide : ¬ false = true)]
  let o : LifecycleTurnModel.SliceObservation := LifecyclePreferenceShift.passed .high
  have key : o ∉ LifecycleGuardedPreference.Provisional.B.guarded := by
    simp [o,LifecyclePreferenceShift.passed,LifecycleGuardedPreference.Provisional.B,
      LifecycleGuardedPreference.Provisional.moves,LifecycleGuardedPreference.settings]
  have step := LifecycleGuardedPreference.learnedStep LifecycleGuardedPreference.Provisional.B (LifecycleGuardedPreference.seed _)
    ⟨o,key⟩
  rw [LifecycleGuardedPreference.starting] at step
  have added : book.lower.counts = LifecycleGuardedPreference.learn LifecycleGuardedPreference.Provisional.B
      (LifecycleGuardedPreference.seed _) o := by
    simp [book,beforeAttempt,beforeFit,LifecyclePreferenceTable.observe,receipt,Receipt.level,
      LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,LifecycleGuardedPreference.update,o,LifecyclePreferenceShift.passed]
  rw [added]
  change LifecyclePreferenceLearning.hole
    (LifecycleGuardedPreference.weights LifecycleGuardedPreference.Provisional.B (LifecycleGuardedPreference.learn _ (LifecycleGuardedPreference.seed _) o)) = _
  exact congrArg LifecyclePreferenceLearning.hole step

theorem secondMoves :
    let t := runPart xd firstTable "d" (.incomplete .medium ["judge"]) more.preferences
    t.moves.length = 3 ∧
    (t.moves[2]?).map (fun m => m.before.current) = some (some (LifecyclePreferenceTable.project (two firstTable "d").counts (beforeAttempt more.preferences "d"))) ∧
    t.receipts = [⟨"d" ++ "/fit",.fitRow,.whole .low⟩,⟨"d" ++ "/type",.typeHole,.whole .low⟩,
      ⟨"d" ++ "/attempt",.attemptFill,.incomplete .medium ["judge"]⟩] ∧
    WholeClick.persisted t.last = LifecycleClick.second xd q ∧
    t.ending = .unmeasured (.incomplete .medium ["judge"]) :=
  by
    have h := twoMovesAt xd firstTable "d" (.incomplete .medium ["judge"]) more.preferences (by
      change LifecycleCostLearning.wins (two firstTable "d").counts (1/2)
        (LifecyclePreferenceTable.project (two firstTable "d").counts (beforeAttempt more.preferences "d")).preference
      rw [afterPass]
      exact LifecyclePreferenceShift.half _ _)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem secondClick :
    click more (respond xd) = .work (run (ready next).raw) "d" (.act (.fitRow "initial") [] [])
      (runPart xd firstTable "d" (.incomplete .medium ["judge"]) more.preferences) := by
  have rawEq : (ready more).raw = (ready next).raw := by
    change {feed more.saved raw4 with C := LifecyclePreferenceTable.selectionC more.preferences} =
      {feed next.saved raw4 with C := LifecyclePreferenceTable.selectionC next.preferences}
    rw [firstSaved.1]
    have h : more.preferences.upper.history = [] := by
      unfold more WholeClick.carryTo WholeClick.machineAt
      rw [show WholeClick.click (ready one) (respond x) = _ from actualFirst]
      dsimp only
      have t := twoMoves x LifecycleCostLearning.initial "a" (.whole .high)
      dsimp only at t
      rw [WholeClick.finalPreferences _ _ _ (by simp [WholeClick.ClickRecordOn.closedAt,t.1,WholeClick.plannedLength])]
      simp only [WholeClick.TraceOn.learnWait,t.2.2.2.2]
      have keep (ms : List WholeClick.Move) (b : LifecyclePreferenceTable.Book) :
          (ms.foldl WholeClick.MoveOn.learn b).upper = b.upper := by
        induction ms generalizing b with
        | nil => rfl
        | cons m ms ih =>
          rw [List.foldl_cons,ih]
          exact LifecyclePreferenceTable.moveKeepsUpper _ _ _ _ _
      change (List.foldl WholeClick.MoveOn.learn _ _).upper.history = []
      rw [keep]
      rfl
    simp [LifecyclePreferenceTable.selectionC,h,show next.preferences = LifecyclePreferenceTable.initial from rfl,
      LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready]
  have atOne : WholeClick.lookup (ready more) 1 = some d := by
    simp [WholeClick.lookup,rawEq,released.2]
    rfl
  have noneD : (ready more).saved "d" = none := by
    change more.saved "d" = none
    rw [firstSaved.1]
    change i₃.saved "d" = none
    simp [saved2,saved1,i₁,input3]
  have h := freshAt more d (respond xd) rfl (by rw [rawEq]; exact selected4) atOne (by decide) rfl rfl noneD rfl rfl
  rw [rawEq] at h
  change click more (respond xd) = .work _ _ _ (runPart xd more.costs "d" (.incomplete .medium ["judge"]) more.preferences) at h
  rw [firstSaved.2] at h
  exact h


def afterSecond := WholeClick.carryTo (ready more) (respond xd) none

theorem counted :
    afterSecond.costs.counts.conc .high .attemptFill = LifecycleCostLearning.seed.conc .high .attemptFill + 1 ∧
    afterSecond.costs.counts.conc .medium .attemptFill = LifecycleCostLearning.seed.conc .medium .attemptFill ∧
    afterSecond.costs.partialCount = 1 ∧ afterSecond.costs.unknown = 0 := by
  have h := secondMoves
  dsimp only at h
  have runD := secondClick
  change WholeClick.click (ready more) (respond xd) = _ at runD
  have endTable : afterSecond.costs =
      LifecycleCostLearning.carry firstTable
        [⟨"d/fit",.fitRow,.whole .low⟩,⟨"d/type",.typeHole,.whole .low⟩,⟨"d/attempt",.attemptFill,.incomplete .medium ["judge"]⟩] := by
    unfold afterSecond WholeClick.carryTo WholeClick.machineAt
    rw [runD]
    change LifecycleCostLearning.carry more.costs ((runPart xd firstTable "d" (.incomplete .medium ["judge"]) more.preferences).receiptsAt 4) = _
    rw [firstSaved.2,WholeClick.finalCosts _ _ _ (by rw [h.1]; decide),WholeClick.TraceOn.costs,h.2.2.1]
    rfl
  rw [endTable]
  simp [firstTable,two,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,
    LifecycleCostLearning.add]

theorem secondScores :
    let t := runPart xd firstTable "d" (.incomplete .medium ["judge"]) more.preferences
    let s := WholeClick.afterReceipt (LifecycleClick.first xd q) (two firstTable "d") (beforeAttempt more.preferences "d")
    let m : Finset Action := {.attemptFill "initial",.stop}
    (t.moves[2]?).map (fun a => a.before.current) = some s.current ∧
    LifecycleClick.holeScore s m ⟨.attemptFill "initial",Finset.mem_insert_self _ _⟩ =
      ↑(LifecycleFirstStep.typeG + (26/231 : ℝ) * Real.log 2) +
        (↑(LifecyclePreferenceShift.rise - LifecycleTurnEFE.attemptPrediction
          LifecycleFirstStep.Defaults.provisional.instrument (LifecycleCostLearning.forecast (two firstTable "d").counts .attemptFill).mass
          (LifecycleCostLearning.forecast (two firstTable "d").counts .stop).mass
          (max 0 (min 1 (1/2))) (LifecyclePreferenceShift.passed .high) * LifecyclePreferenceShift.reward .high) : EReal) ∧
    LifecycleClick.holeScore s m ⟨.stop,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      ↑(LifecycleFirstStep.stopG + Real.log 2 / 42) + (LifecyclePreferenceShift.rise : EReal) := by
  refine ⟨secondMoves.2.1,?_⟩
  let tab := two firstTable "d"
  have same (a : LifecycleCostLearning.Kind) (h : a = .attemptFill ∨ a = .stop) :
      LifecycleCostLearning.forecast tab.counts a = LifecycleCostLearning.forecast (LifecycleCostLearning.Example.after ["1"]).counts a := by
    have eq : (fun k => tab.counts.conc k a) = fun k => (LifecycleCostLearning.Example.after ["1"]).counts.conc k a := by
      funext k
      rcases h with rfl|rfl <;> simp [tab,two,firstTable,LifecycleCostLearning.Example.after,LifecycleCostLearning.Example.high,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,LifecycleCostLearning.add]
    unfold LifecycleCostLearning.forecast
    congr 1
    funext k
    rw [congrFun eq k,show (∑ j, tab.counts.conc j a) = _ from congrArg (fun f => ∑ j, f j) eq]
  have b := LifecycleCostLearning.Example.scores tab
  rw [same _ (.inl rfl),same _ (.inr rfl)] at b
  have charge := LifecycleCostLearning.Example.charged ["1"] 1 (by intro k; cases k <;> decide)
  rw [charge.1,charge.2,show ((5/21 : ℝ) + ↑(1:ℕ)) / (10+↑(1:ℕ)) = 26/231 by norm_num] at b
  dsimp only [LifecycleClick.holeScore,WholeClick.afterReceipt,Option.getD_some]
  rw [afterPass]
  rw [show LifecycleClick.prior {LifecycleClick.first xd q with current := some (LifecyclePreferenceTable.project (two firstTable "d").counts (beforeAttempt more.preferences "d"))}
    (.attemptFill "initial") = 1/2 by rw [(LifecycleClick.run_two xd q).2.1]; rfl]
  rw [show (LifecyclePreferenceTable.project (two firstTable "d").counts (beforeAttempt more.preferences "d")).costs = tab.counts from rfl,
    (LifecyclePreferenceShift.scores tab.counts .high (1/2)).1,
    (LifecyclePreferenceShift.scores tab.counts .high LifecycleFirstStep.Defaults.provisional.adequacy).2]
  exact ⟨congrArg (· + _) b.1,congrArg (· + _) b.2.2⟩
end
end DarkTower.WarMachine.WholeClickDelivered.Example.Measured
