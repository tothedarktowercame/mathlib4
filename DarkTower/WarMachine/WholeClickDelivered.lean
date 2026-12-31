import DarkTower.WarMachine.WholeClick

/-!
Use this click as the entry point. WholeClick.click composes the stages
without feedback. Here each saved delivery joins the published flag before
selection. Provisional ruling by claude-67: an adequate typing means pending
work once per mission. This interpretation changes no channel, prior or
preference. A delivered single link releases needs. Only the register retires
peers by shared name.
This does not close a mission file or write a benefit register.
-/
namespace DarkTower.WarMachine.WholeClickDelivered
open WholeClick (Store ClickInput ClickRecord MissionId)
open SelectionRunRecord
open SelectionMissionField (Row)
open SelectionBenefitUnrealised (intake)
noncomputable section

def mark (st : Store) (r : Row String) : Row String :=
  { r with mission := { r.mission with
      delivered := r.mission.delivered || (st r.id).any LifecycleClick.delivered } }

def pending {V : Type} [Fintype V] [DecidableEq V] (s : LifecycleClick.SavedOn V) :=
  (LifecycleClick.judgments s.trail).any fun b => decide (b.observation.verdict = .adequate)

def feed (st : Store) (r : Raw) : Raw :=
  { r with
    roster := r.roster.map (mark st)
    pending := fun id => r.pending id || (st id).any pending }

theorem feed_idem (st : Store) (r : Raw) : feed st (feed st r) = feed st r := by
  simp [feed, List.map_map, Function.comp_def, mark, Row.id]

theorem feed_keeps (st : Store) (r : Row String) (h : r.mission.delivered = true) :
    (mark st r).mission.delivered = true := by simp [mark,h]

theorem feed_none (r : Raw) : feed (fun _ => none) r = r := by
  have eq : mark (fun _ => none) = id := by funext x; simp [mark]
  simp [feed, eq]

theorem feed_only_delivered (st : Store) (r : Raw) :
    feed st r = { r with
      roster := r.roster.map fun x =>
        { x with mission := { x.mission with
          delivered := x.mission.delivered || (st x.id).any LifecycleClick.delivered } }
      pending := fun id => r.pending id || (st id).any pending } := rfl

def ready (i : ClickInput) : ClickInput := { i with raw := feed i.saved i.raw }
def click (i : ClickInput) (v : LifecycleClick.Verdict) := WholeClick.click (ready i) v
def store' (i : ClickInput) (v : LifecycleClick.Verdict) := WholeClick.store' (ready i) v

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

theorem delivered_never_chosen (i : ClickInput) (v : LifecycleClick.Verdict) (id : MissionId)
    (s : LifecycleClick.Saved) (hs : i.saved id = some s) (hd : LifecycleClick.delivered s = true)
    (r a u before after b) : click i v ≠ .work r id a u before after b := by
  intro h
  obtain ⟨_,t,x,_,hx,eq⟩ := WholeClick.worked _ _ h
  obtain ⟨mem,flag⟩ := candidate (feed i.saved i.raw) t x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  change z.id = id at eq
  simp [mark,eq,hs,hd] at flag

theorem available (st : Store) (r : Raw) (x : Row String) (hx : x ∈ r.roster)
    (b : String) (hb : x.mission.link = some b) (s : LifecycleClick.Saved)
    (hs : st x.id = some s) (hd : LifecycleClick.delivered s = true) :
    SelectionBenefitUnrealised.held r.stated (feed st r).roster b = true := by
  apply (SelectionBenefitUnrealised.held_iff _ _ _).mpr
  exact .inr ⟨(mark st x).mission, List.mem_map.mpr ⟨mark st x, List.mem_map_of_mem hx, rfl⟩,
    hb, by simp [mark,hs,hd]⟩

namespace Example
open WholeClick.Example
open SelectionMissionField.Example (a b e pin row pub)
open SelectionLiveInputs.Example (stop)
open SelectionExpandedExplanation.Example (temp)

theorem saved1 : i₂.saved = Function.update i₁.saved "a" (some (LifecycleClick.first x q)) := by
  change WholeClick.store' i₁ v₁ = _
  rw [WholeClick.store',fixture_click1.1]

theorem saved2 : i₃.saved = Function.update i₂.saved "a" (some (LifecycleClick.second x q)) := by
  change WholeClick.store' i₂ v₂ = _
  rw [WholeClick.store',fixture_click2.1]

theorem ready1 : ready i₁ = i₁ := by simp [ready,i₁,input3,feed_none]
def typedRaw : Raw := {raw with pending := (· == "a")}
theorem afterFirst (r : Raw) (quiet : r.pending = fun _ => false)
    :
    feed i₂.saved r = {r with pending := typedRaw.pending} := by
  rw [saved1]
  have hd := (LifecycleClick.run_two x q).2.2.2.1
  have pendingA : pending (LifecycleClick.first x q) = true := by rw [(LifecycleClick.run_two x q).2.1]; rfl
  have same : r.roster.map (mark (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))) = r.roster := by
    conv_rhs => rw [← List.map_id r.roster]
    apply List.map_congr_left
    intro t _
    by_cases h : t.id = "a" <;> simp [mark,h,hd,i₁,input3]
  simp [feed,same,quiet,typedRaw]
  funext id
  by_cases h : id = "a" <;> simp [h,pendingA,i₁,input3]

theorem ready2 : (ready i₂).raw = typedRaw := afterFirst raw rfl

def finishedA : Row String := { a with mission := { a.mission with delivered := true } }
def emptyRaw : Raw := {typedRaw with roster := [e,finishedA,b]}
def emptyAccount : Account :=
  [⟨finishedA,.old (.old .delivered),["x"]⟩,⟨b,.old .noBenefitStated,[]⟩,⟨e,.old (.old .delivered),[]⟩]

theorem feed3 : (ready i₃).raw = emptyRaw := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  change feed i₃.saved raw = _
  rw [saved2,saved1]
  simp [feed,raw,emptyRaw,typedRaw,finishedA,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,
    show e.id = "e" from rfl,i₁,input3,hd]
  funext id
  by_cases h : id = "a" <;> simp [h,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
  rw [(LifecycleClick.run_two x q).2.2.2.2.2.1]
  rfl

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
  have hs : SelectionRunRecord.stop emptyRaw emptyAccount = .ok stop :=
    SelectionRunRecord.Example.stopOk _ _ rfl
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

theorem fixture_click3' (v : LifecycleClick.Verdict) :
    click i₃ v = .noMission (run emptyRaw) ∧ abstained (run emptyRaw) ∧ store' i₃ v = i₃.saved := by
  have h := WholeClick.noMission (ready i₃) v (by rw [feed3]; exact emptyEnd.2)
  rw [feed3] at h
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
    fixture_click2.2.1 (LifecycleClick.run_two x q).2.2.2.2.2.2

theorem released : (ready next).raw.roster = [d,e,finishedA,b] ∧
    dispose (ready next).raw = .ok after := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  have hr : (ready next).raw.roster = [d,e,finishedA,b] := by
    change (feed i₃.saved raw4).roster = _
    rw [saved2,saved1]
    simp [feed,raw4,finishedA,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,
      show e.id = "e" from rfl,show d.id = "d" from rfl,i₁,input3,hd]
  refine ⟨hr,?_⟩
  unfold dispose
  rw [hr]
  simp only [ready,next,feed,raw4,raw,pub,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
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

theorem scoreSingle (r : Raw) (acc : Account) (id benefit : String)
    (v : R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
    (read : (menu r acc).reading (id,.inl benefit) = some v)
    (ending : SelectionGOverCascades.pickEnding r.focus r.rel (some ⟨1,0⟩) = .focused)
    (pref : r.C = SelectionBenefitScore.pref)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (link : (some 1).bind (menu r acc).link = some (id,.inl benefit))
    (base : SelectionGOverCascades.initialTokens ((menu r acc).facts 1) = {SelectionGOverCascades.SelectionToken.ready})
    (j : Fin (N (menu r acc))) : SelectionCascadeTrial.score (expand (menu r acc)) j =
    some (.ok (SelectionR1.riskTwo (SelectionR1.belowMass v) (11/23) (1/23) - 1/4)) := by
  rw [SelectionCascadeTrial.score, scoreAt]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs acc).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs (menu r acc)) j)
  rw [pair, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq acc shape) ((pairs (menu r acc)).get j).1
  unfold SelectionSurvivors.atTarget targetPolicy
  rw [show (menu r acc).policies ((pairs (menu r acc)).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  unfold SelectionCascadeScores.scorePolicy
  dsimp only
  rw [show (R20Step.cascadePick _ _ _).map (·.target) = some 1 from rfl,
    link]
  simp only [read, Option.map_some, Option.elim_some, base]
  rw [show R20Step.cascadePick _ _ _ = some ⟨1,0⟩ from rfl,
    show SelectionGOverCascades.pickEnding (menu r acc).focus (menu r acc).rel (some ⟨1,0⟩) = _ from ending,
    show (menu r acc).C = _ from pref]
  change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
    (SelectionR1.belowMass v) (SelectionR1.belowMass_mem v).1 (SelectionR1.belowMass_mem v).2 .focused 1 SelectionBenefitScore.pref) = _
  rw [SelectionBenefitScore.score]

theorem selectSingle (r : Raw) (acc : Account) {g : ℝ} (lower : g < SelectionLiveInputs.Example.stop)
    (accountOk : dispose r = .ok acc) (noConflict : failure r acc = none)
    (hs : SelectionRunRecord.stop r acc = .ok stop)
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
  have win : SelectionDecision.eligible (expand (menu r acc)) stop j :=
    ⟨by rw [forced]; rfl, _, scores j, lower⟩
  have tie : SelectionDecision.tied (expand (menu r acc)) (keys (menu r acc)) ok (DarkTower.AIF.Habit.uniform _) temp stop =
      {SelectionDecision.key (expand (menu r acc)) (keys (menu r acc)) j} := by
    have eq (i : Fin (N (menu r acc))) : i = j := by apply Fin.ext; change i.val = 0; omega
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,fun i _ => by rw [eq i]⟩,rfl⟩
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      rw [eq i]
  rw [SelectionDecision.run, dif_neg (show N (menu r acc) ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
    if_neg field,
    if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible (expand (menu r acc)) stop i from ⟨j,win⟩)), tie]
  simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionDecision.key,forced]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs acc).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs (menu r acc)) j)
  rw [pair, List.mem_singleton] at h
  exact (Prod.mk.inj h).2

theorem score4 (j : Fin (N m₄)) : SelectionCascadeTrial.score (expand m₄) j =
    some (.ok SelectionBenefitRequired.Example.G) := by
  have h : (ready next).raw.pending "d" = false := by
    change (feed i₃.saved raw4).pending "d" = false
    rw [saved2,saved1]; rfl
  have read : m₄.reading ("d",.inl "w") = some R1ThreeAxesWitness.uniform := by
    have e : obs (ready next).raw "d" = [] := by
      unfold obs
      rw [released.1]
      rw [show [d,e,finishedA,b].find? (·.id == "d") = some d from rfl]
      simp [reports,own,show (ready next).raw.records = [] from rfl,show d.id = "d" from rfl,h]
    change ((SelectionMissionReading.readAt _ (obs (ready next).raw) _ _ (.single "d")).map _).toOption.bind _ = _
    simp only [SelectionMissionReading.readAt,e]; rfl
  simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle _ after "d" "w" _ read rfl rfl (by decide +kernel) pair4 rfl rfl j

theorem selected4 : selected (run (ready next).raw) = some 1 :=
  selectSingle _ _ SelectionLiveInputs.Example.lower released.2 (by decide +kernel) (SelectionRunRecord.Example.stopOk _ _ rfl)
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
    simp [feed,rawPeer,finishedA,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,
      show e.id = "e" from rfl,show f.id = "f" from rfl,i₁,input3,hd]
  refine ⟨hr,?_⟩
  unfold dispose
  rw [hr]
  simp only [ready,peerNext,feed,rawPeer,raw,pub,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose,SelectionMissionField.ids,SelectionMissionField.sorted,
    f,a,b,e,finishedA,row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  rfl

abbrev mPeer := menu (ready peerNext).raw peerAfter

theorem pairPeer : (pairs mPeer).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  pairSingle _ _ (by decide +kernel) rfl rfl

theorem costPeer : work mPeer (code peerAfter) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs mPeer).length = 1 by simpa using congrArg List.length pairPeer]
  decide +kernel

theorem selectedPeer : selected (run (ready peerNext).raw) = some 1 :=
  selectSingle _ _ SelectionLiveInputs.Example.lower peersAfter.2 (by decide +kernel) (SelectionRunRecord.Example.stopOk _ _ rfl)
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
        change ((SelectionMissionReading.readAt _ (obs (ready peerNext).raw) _ _ (.single "f")).map _).toOption.bind _ = _
        simp only [SelectionMissionReading.readAt,e]; rfl
      simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle _ peerAfter "f" "x" _ read rfl rfl (by decide +kernel) pairPeer rfl rfl j)

def xd := LifecycleStart.fromRow d (next.text "d") (by decide)

theorem freshSingle (i : ClickInput) (z : Row String) (v : LifecycleClick.Verdict)
    (chosen : selected (run (ready i).raw) = some 1)
    (lookup : WholeClick.lookup (ready i) 1 = some z)
    (nonempty : z.kind ≠ .set []) (pinned : z.pin = some pin)
    (text : (ready i).text z.id = ⟨pin,pin.sha256,"receipt"⟩)
    (empty : (ready i).saved z.id = none)
    (view : i.view z.id = LifecycleClick.seen (LifecycleStart.fromRow z (i.text z.id) nonempty)) :
    let start := LifecycleStart.fromRow z (i.text z.id) nonempty
    let before := LifecycleClick.resume start none
    let action := LifecycleClick.Action.typeHole "initial"
    let after := LifecycleClick.apply (i.view z.id) before action v
    click i v = .work (run (ready i).raw) z.id action v before after (LifecycleClick.delivered after) := by
  let start := LifecycleStart.fromRow z ⟨pin,pin.sha256,"receipt"⟩ nonempty
  have decision : WholeClick.decide (ready i) = .work (run (ready i).raw) 1 z start
      (LifecycleClick.resume start none) (i.view z.id) (.typeHole "initial") := by
    unfold WholeClick.decide
    dsimp only
    simp only [chosen, lookup, dif_neg nonempty, pinned, empty, text, ne_eq, not_true_eq_false, or_self, if_false]
    have h := (LifecycleClick.run_two start q).1.1
    have library : (ready i).view z.id = LifecycleClick.seen start := by
      change i.view z.id = LifecycleClick.seen (LifecycleStart.fromRow z _ nonempty)
      rw [← text]; exact view
    change (if (LifecycleClick.resume start none).mission.entry.id ≠ z.id then
      WholeClick.Decision.error (run (ready i).raw) (.wrongSavedId z.id)
      else WholeClick.Decision.work (run (ready i).raw) 1 z start (LifecycleClick.resume start none) (i.view z.id)
        (LifecycleClick.choose ((ready i).view z.id) (LifecycleClick.resume start none))) = _
    rw [library,h]
    simp [LifecycleClick.resume,LifecycleStart.initial,LifecycleStart.start,start,LifecycleStart.fromRow,Row.id]
  rw [click,WholeClick.click,decision,show i.text z.id = ⟨pin,pin.sha256,"receipt"⟩ from text]
  rfl

theorem freshD (v : LifecycleClick.Verdict) :
    click next v = .work (run (ready next).raw) "d" (.typeHole "initial") v
      (LifecycleClick.resume xd none)
      (LifecycleClick.apply (next.view "d") (LifecycleClick.resume xd none) (.typeHole "initial") v)
      (LifecycleClick.delivered (LifecycleClick.apply (next.view "d") (LifecycleClick.resume xd none) (.typeHole "initial") v)) := by
  have lookup : WholeClick.lookup (ready next) 1 = some d := by
    simp [WholeClick.lookup,released.2]
    rfl
  have noneD : (ready next).saved "d" = none := by
    change i₃.saved "d" = none
    simp [saved2,saved1,i₁,input3]
  exact freshSingle next d v selected4 lookup (by decide) rfl rfl noneD rfl

def xf := LifecycleStart.fromRow f (peerNext.text "f") (by decide)

theorem freshPeer (v : LifecycleClick.Verdict) :
    click peerNext v = .work (run (ready peerNext).raw) "f" (.typeHole "initial") v
      (LifecycleClick.resume xf none)
      (LifecycleClick.apply (peerNext.view "f") (LifecycleClick.resume xf none) (.typeHole "initial") v)
      (LifecycleClick.delivered (LifecycleClick.apply (peerNext.view "f") (LifecycleClick.resume xf none) (.typeHole "initial") v)) := by
  have lookup : WholeClick.lookup (ready peerNext) 1 = some f := by
    simp [WholeClick.lookup,peersAfter.2]
    rfl
  have noneF : (ready peerNext).saved "f" = none := by
    change i₃.saved "f" = none
    simp [saved2,saved1,i₁,input3]
  exact freshSingle peerNext f v selectedPeer lookup (by decide) rfl rfl noneF rfl

theorem costBefore (r : Raw) (pair : (pairs (menu r before)).map (fun z => (z.1.val,z.2)) = [(0,1)]) :
    work (menu r before) (code before) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs (menu r before)).length = 1 by simpa using congrArg List.length pair]
  have h := cost3
  rw [SelectionRunRecord.Example.workEq, work, show (pairs m).length = 1 by simpa using congrArg List.length pairs3] at h
  exact h

theorem preChoice : selected (run raw4) = some 1 := by
  have pair := pairSingle raw4 before (by decide +kernel) rfl rfl
  apply selectSingle raw4 before SelectionLiveInputs.Example.lower waiting (by decide +kernel)
    (SelectionRunRecord.Example.stopOk _ _ rfl) rfl rfl rfl pair (costBefore _ pair) (List.cons_ne_nil _ _)
  intro j
  simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,SelectionBenefitRequired.Example.G] using scoreSingle raw4 before "a" "x" R1ThreeAxesWitness.uniform rfl rfl rfl (by decide +kernel) pair rfl rfl j

def afterTyping := {raw4 with pending := typedRaw.pending}
theorem typedChoice (r : Raw) (acc : Account) (h : dispose r = .ok acc)
    (noConflict : failure r acc = none) (hc : r.C = SelectionBenefitScore.pref)
    (tempEq : r.β = temp) (draw : r.draw = none) (budget : r.budget = 39)
    (shape : (cs acc).map (fun c => c.units.image (·.pattern)) = [{0}])
    (pair : (pairs (menu r acc)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (cost : work (menu r acc) (code acc) = 39) (field : (expand (menu r acc)).field ≠ [])
    (link : (some 1).bind (menu r acc).link = some ("a",.inl "x"))
    (base : SelectionGOverCascades.initialTokens ((menu r acc).facts 1) = {SelectionGOverCascades.SelectionToken.ready})
    (ending : SelectionGOverCascades.pickEnding r.focus r.rel (some ⟨1,0⟩) = .focused)
    (e : obs r "a" = [true]) (empty : r.store "a" = none)
    (absent : r.promised "a" = false) (channel : r.A = R1ThreeAxesWitness.pendingReading) :
    selected (run r) = some 1 := by
  apply selectSingle r acc (SelectionExpandedExplanation.Example.lower.trans SelectionLiveInputs.Example.lower)
    h noConflict (SelectionRunRecord.Example.stopOk _ _ hc) tempEq draw budget pair cost field
  intro j
  simp only [SelectionExpandedExplanation.Example.g,if_false, one_ne_zero,SelectionBenefitObservations.numbers.2.1]
  rw [← SelectionMissionReading.pendingQ]
  refine scoreSingle _ acc "a" "x" _ ?_ ending hc shape pair link base j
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
    (List.cons_ne_nil _ _) rfl rfl rfl (by decide +kernel) rfl rfl rfl

theorem clicks_1_2_same :
    click i₁ v₁ = WholeClick.click i₁ v₁ ∧ store' i₁ v₁ = i₂.saved ∧
    click i₂ v₂ = .work (run typedRaw) "a" (.attemptFill "initial") v₂ (LifecycleClick.first x q)
      (LifecycleClick.second x q) true ∧ store' i₂ v₂ = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have action : WholeClick.decide (ready i₂) = .work (run typedRaw) 1 a x (LifecycleClick.first x q) (i₂.view "a")
      (.attemptFill "initial") := by
    unfold WholeClick.decide
    dsimp only
    simp only [ready2,chosen2,show WholeClick.lookup (ready i₂) 1 = some a by
      simp [WholeClick.lookup,ready2,show dispose typedRaw = .ok account from disposed3]; rfl]
    simp only [show a.kind ≠ .set [] by decide,show a.pin = some pin from rfl,show a.id = "a" from rfl]
    rw [show (ready i₂).saved "a" = some (LifecycleClick.first x q) from fixture_click1.2.1]
    simp [ready,i₂,input3]
    change (if (LifecycleClick.first x q).mission.entry.id = "a" then _ else _) = _
    rw [if_pos (show (LifecycleClick.first x q).mission.entry.id = "a" by rw [t.2.1]; rfl)]
    change WholeClick.Decision.work (run typedRaw) 1 a x (LifecycleClick.first x q) (i₂.view "a") (LifecycleClick.choose (i₂.view "a") (LifecycleClick.first x q)) = _
    rw [show i₂.view "a" = LifecycleClick.seen x from rfl,t.2.2.2.2.1.1]
    rfl
  have step : click i₂ v₂ = .work (run typedRaw) "a" (.attemptFill "initial") v₂ (LifecycleClick.first x q)
      (LifecycleClick.second x q) true := by
    rw [click,WholeClick.click,action]
    have eq : LifecycleClick.apply (LifecycleClick.seen x) (LifecycleClick.first x q) (.attemptFill "initial") v₂ = LifecycleClick.second x q := by
      unfold LifecycleClick.second LifecycleClick.click
      rw [t.2.2.2.2.1.1]; rfl
    rw [WholeClick.complete,show i₂.view "a" = LifecycleClick.seen x from rfl,eq]
    rw [t.2.2.2.2.2.2]; rfl
  refine ⟨by rw [click,ready1],by rw [store',ready1]; rfl,step,?_⟩
  change WholeClick.store' (ready i₂) v₂ = _
  rw [WholeClick.store',show WholeClick.click (ready i₂) v₂ = _ from step,saved2]
  rfl

def first4 : ClickInput := {i₁ with raw := raw4}
def second4 : ClickInput := {i₂ with raw := raw4}

theorem store4 : store' first4 v₁ = i₂.saved ∧ store' second4 v₂ = next.saved := by
  have work (i : ClickInput) (h : dispose (ready i).raw = .ok before)
      (choice : selected (run (ready i).raw) = some 1) (v : LifecycleClick.Verdict) :
      store' i v = WholeClick.store' {i with raw := raw} v := by
    have lookup : WholeClick.lookup (ready i) 1 = some a := by
      simp [WholeClick.lookup,h]
      rfl
    have right := found3 i.saved
    unfold store' WholeClick.store' WholeClick.click WholeClick.decide
    dsimp only
    simp only [choice, lookup, show (ready i).text = i.text from rfl, show (ready i).saved = i.saved from rfl, show (ready i).view = i.view from rfl,
      show WholeClick.lookup {i with raw := raw} 1 = some a from right, result3.1.1]
    simp only [dif_neg (show a.kind ≠ .set [] by decide), show a.pin = some pin from rfl]
    by_cases hh : (i.text a.id).source ≠ pin ∨ (i.text a.id).contentHash ≠ pin.sha256
    · simp [hh,WholeClick.complete]
    let z := LifecycleClick.resume (LifecycleStart.fromRow a (i.text a.id) (by decide)) (i.saved a.id)
    by_cases he : z.mission.entry.id ≠ a.id <;> simp [hh,z] at he ⊢
    all_goals simp [he,WholeClick.complete]
  have first : (ready first4).raw = raw4 := by simp [ready,first4,i₁,input3,feed_none]
  refine ⟨work first4 (by rw [first]; exact waiting) (by rw [first]; exact preChoice) v₁, ?_⟩
  have hr : (ready second4).raw = afterTyping := afterFirst raw4 rfl
  have pair := pairSingle afterTyping before (by decide +kernel) rfl rfl
  exact work second4 (by rw [hr]; exact waiting) (by
    rw [hr]
    exact typedChoice _ _ waiting (by decide +kernel) rfl rfl rfl rfl (by decide +kernel)
      pair (costBefore _ pair) (List.cons_ne_nil _ _) rfl rfl rfl (by decide +kernel) rfl rfl rfl) v₂

namespace Peers
def base := {rawPeer with rel := fun _ _ => .other 0, budget := 92}
def changed := {base with pending := typedRaw.pending}
theorem nextInput : (ready {i₂ with raw := base}).raw = changed := afterFirst base rfl

theorem readings :
    let a := input changed peerBefore (show dispose changed = .ok peerBefore from peersBefore) stop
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
end Example
end
end DarkTower.WarMachine.WholeClickDelivered
