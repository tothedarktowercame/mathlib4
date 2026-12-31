import DarkTower.WarMachine.WholeClick

/-!
Use this click as the entry point. WholeClick.click composes the stages
without feedback. Here each saved delivery joins the published flag before
selection. The existing single-link availability rule applies provisionally.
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

def feed (st : Store) (r : Raw) : Raw :=
  { r with roster := r.roster.map (mark st) }

theorem feed_idem (st : Store) (r : Raw) : feed st (feed st r) = feed st r := by
  simp [feed, List.map_map, Function.comp_def, mark, Row.id]

theorem feed_keeps (st : Store) (r : Row String) (h : r.mission.delivered = true) :
    (mark st r).mission.delivered = true := by simp [mark,h]

theorem feed_none (r : Raw) : feed (fun _ => none) r = r := by
  have eq : mark (fun _ => none) = id := by funext x; simp [mark]
  simp [feed, eq]

theorem feed_only_delivered (st : Store) (r : Raw) :
    feed st r = { r with roster := r.roster.map fun x =>
      { x with mission := { x.mission with
        delivered := x.mission.delivered || (st x.id).any LifecycleClick.delivered } } } := rfl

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
theorem ready2 : ready i₂ = i₂ := by
  have hd := (LifecycleClick.run_two x q).2.2.2.1
  have eq : feed i₂.saved raw = raw := by
    rw [saved1]
    simp [feed,raw,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      i₁,input3,hd]
  exact congrArg (fun r => { i₂ with raw := r }) eq

theorem clicks_1_2_same :
    click i₁ v₁ = WholeClick.click i₁ v₁ ∧ store' i₁ v₁ = i₂.saved ∧
    click i₂ v₂ = WholeClick.click i₂ v₂ ∧ store' i₂ v₂ = i₃.saved := by
  simp only [click,store',ready1,ready2]
  exact ⟨trivial,rfl,trivial,rfl⟩

def finishedA : Row String := { a with mission := { a.mission with delivered := true } }
def emptyRaw : Raw := {raw with roster := [e,finishedA,b]}
def emptyAccount : Account :=
  [⟨finishedA,.old (.old .delivered),[]⟩,⟨b,.old .noBenefitStated,[]⟩,⟨e,.old (.old .delivered),[]⟩]

theorem feed3 : (ready i₃).raw = emptyRaw := by
  have hd := (LifecycleClick.run_two x q).2.2.2.2.2.2
  change feed i₃.saved raw = _
  rw [saved2,saved1]
  simp [feed,raw,emptyRaw,finishedA,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,
    show e.id = "e" from rfl,i₁,input3,hd]

theorem disposed : dispose emptyRaw = .ok emptyAccount := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    emptyRaw,raw,pub,finishedA,a,b,e,row,Row.id,List.map_cons,List.map_nil,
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
  [⟨finishedA,.old (.old .delivered),[]⟩,⟨b,.old .noBenefitStated,[]⟩,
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

theorem pair4 : (pairs m₄).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs after).length = 1 := by decide +kernel
  have h : ∀ i, bestTied m₄ i = [1] := by
    intro i
    have p : m₄.policies i = SelectionBenefitScore.policy :=
      congrFun (SelectionRunRecord.Example.polEq after (by decide +kernel)) i
    have hs : survivors m₄ i = [⟨1,1⟩] := by unfold survivors; rw [p]; rfl
    have k : lastKey m₄ i = fun _ _ => True := by unfold lastKey; rw [p]; rfl
    simp [bestTied,hs,k,Finset.sort_singleton]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs after).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem cost4 : work m₄ (code after) = 39 := by
  rw [SelectionRunRecord.Example.workEq, work, show (pairs m₄).length = 1 by simpa using congrArg List.length pair4]
  decide +kernel

theorem score4 (j : Fin (N m₄)) : SelectionCascadeTrial.score (expand m₄) j =
    some (.ok SelectionBenefitRequired.Example.G) := by
  rw [SelectionCascadeTrial.score, scoreAt]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs after).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs m₄) j)
  rw [pair4, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq after (by decide +kernel)) ((pairs m₄).get j).1
  unfold SelectionSurvivors.atTarget targetPolicy
  rw [show m₄.policies ((pairs m₄).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  have read : m₄.reading (.inl "w") = some R1ThreeAxesWitness.uniform := by
    change (SelectionMissionReading.readAt raw.store (obs raw) raw.A raw.promised (.single "w")).toOption.bind _ = _
    rw [show obs raw = SelectionMissionReading.Example.quiet from SelectionRunRecord.Example.op1]
    rfl
  unfold SelectionCascadeScores.scorePolicy
  dsimp only
  rw [show (R20Step.cascadePick _ _ _).map (·.target) = some 1 from rfl,
    show (some 1).bind m₄.link = some (.inl "w") from rfl]
  simp only [read, Option.map_some]
  change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (SelectionR1.belowMass_mem _).1
    (SelectionR1.belowMass_mem _).2 .focused 1 SelectionBenefitScore.pref) = _
  rw [SelectionBenefitScore.score, SelectionMissionReading.priorQ]
  rfl

theorem selected4 : selected (run (ready next).raw) = some 1 := by
  classical
  have hs : SelectionRunRecord.stop (ready next).raw after = .ok stop :=
    SelectionRunRecord.Example.stopOk _ _ rfl
  rw [(finishValid _ _ released.2 (by decide +kernel) hs).1]
  change SelectionExpandedExplanation.chosen (liveRun m₄ (code after) temp none 39) = _
  rw [sameWithin _ _ _ _ _ cost4.le hs]
  have n : N m₄ = 1 := by simpa using congrArg List.length pair4
  letI : NeZero (N m₄) := ⟨by omega⟩
  let j : Fin (N m₄) := ⟨0, by omega⟩
  have ok : SelectionCascadeTrial.Admitted (expand m₄) := fun i => ⟨_,score4 i⟩
  have win : SelectionDecision.eligible (expand m₄) stop j :=
    ⟨by rw [forced]; rfl, _, score4 j, SelectionLiveInputs.Example.lower⟩
  have tie : SelectionDecision.tied (expand m₄) (keys m₄) ok (DarkTower.AIF.Habit.uniform _) temp stop =
      {SelectionDecision.key (expand m₄) (keys m₄) j} := by
    have eq (i : Fin (N m₄)) : i = j := by apply Fin.ext; change i.val = 0; omega
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,fun i _ => by rw [eq i]⟩,rfl⟩
    · intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      rw [eq i]
  rw [SelectionDecision.run, dif_neg (show N m₄ ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
    if_neg (show (expand m₄).field ≠ [] from List.cons_ne_nil _ _),
    if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible (expand m₄) stop i from ⟨j,win⟩)), tie]
  simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionDecision.key,forced]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs after).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs m₄) j)
  rw [pair4, List.mem_singleton] at h
  exact (Prod.mk.inj h).2

def xd := LifecycleStart.fromRow d (next.text "d") (by decide)

theorem freshD (v : LifecycleClick.Verdict) :
    click next v = .work (run (ready next).raw) "d" (.typeHole "initial") v
      (LifecycleClick.resume xd none)
      (LifecycleClick.apply (LifecycleClick.resume xd none) (.typeHole "initial") v)
      (LifecycleClick.delivered (LifecycleClick.apply (LifecycleClick.resume xd none) (.typeHole "initial") v)) := by
  have lookup : WholeClick.lookup (ready next) 1 = some d := by
    simp [WholeClick.lookup,released.2]
    rfl
  have noneD : (ready next).saved "d" = none := by
    change i₃.saved "d" = none
    simp [saved2,saved1,i₁,input3]
  have decision : WholeClick.decide (ready next) = .work (run (ready next).raw) 1 d xd
      (LifecycleClick.resume xd none) (.typeHole "initial") := by
    unfold WholeClick.decide
    dsimp only
    simp only [selected4,lookup,show d.kind ≠ .set [] by decide,show d.pin = some pin from rfl,
      show d.id = "d" from rfl,noneD]
    have h := (LifecycleClick.run_two xd q).1.1
    simp only [show (ready next).text "d" = ⟨pin,pin.sha256,"receipt"⟩ from rfl, ne_eq, not_true_eq_false, or_self, if_false]
    change (if (LifecycleClick.resume xd none).mission.entry.id ≠ "d" then WholeClick.Decision.error (run (ready next).raw) (.wrongSavedId "d") else
      WholeClick.Decision.work (run (ready next).raw) 1 d xd (LifecycleClick.resume xd none) (LifecycleClick.choose (LifecycleClick.resume xd none))) = _
    rw [h]
    simp [LifecycleClick.resume,LifecycleStart.initial,LifecycleStart.start,xd,LifecycleStart.fromRow,d,row,Row.id]
  rw [click,WholeClick.click,decision]
  rfl

theorem preChoice : selected (run raw4) = some 1 := by
  have hs : SelectionRunRecord.stop raw4 before = .ok stop := SelectionRunRecord.Example.stopOk _ _ rfl
  rw [(finishValid _ _ waiting (by decide +kernel) hs).1]
  have hr := result3.1.1
  rw [(finishValid _ _ disposed3 (by decide +kernel) result3.2).1] at hr
  exact hr

def first4 : ClickInput := {i₁ with raw := raw4}
def second4 : ClickInput := {i₂ with raw := raw4}

theorem store4 : store' first4 v₁ = i₂.saved ∧ store' second4 v₂ = next.saved := by
  have work (i : ClickInput) (h : (ready i).raw = raw4) (v : LifecycleClick.Verdict) :
      store' i v = WholeClick.store' {i with raw := raw} v := by
    have lookup : WholeClick.lookup (ready i) 1 = some a := by
      simp [WholeClick.lookup,h,waiting]
      rfl
    have right := found3 i.saved
    unfold store' WholeClick.store' WholeClick.click WholeClick.decide
    dsimp only
    simp only [h, preChoice, lookup, show (ready i).text = i.text from rfl, show (ready i).saved = i.saved from rfl,
      show WholeClick.lookup {i with raw := raw} 1 = some a from right, result3.1.1]
    simp only [dif_neg (show a.kind ≠ .set [] by decide), show a.pin = some pin from rfl]
    by_cases hh : (i.text a.id).source ≠ pin ∨ (i.text a.id).contentHash ≠ pin.sha256
    · simp [hh,WholeClick.complete]
    let z := LifecycleClick.resume (LifecycleStart.fromRow a (i.text a.id) (by decide)) (i.saved a.id)
    by_cases he : z.mission.entry.id ≠ a.id <;> simp [hh,z] at he ⊢
    all_goals simp [he,WholeClick.complete]
  refine ⟨work first4 (by simp [ready,first4,i₁,input3,feed_none]) v₁, ?_⟩
  have hr : (ready second4).raw = raw4 := by
    have hd := (LifecycleClick.run_two x q).2.2.2.1
    change feed i₂.saved raw4 = _
    rw [saved1]
    simp [feed,raw4,mark,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      show d.id = "d" from rfl,i₁,input3,hd]
  exact work second4 hr v₂

end Example
end
end DarkTower.WarMachine.WholeClickDelivered
