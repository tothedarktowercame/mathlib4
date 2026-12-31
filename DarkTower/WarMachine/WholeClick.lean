import DarkTower.WarMachine.SelectionRunRecord
import DarkTower.WarMachine.LifecycleClick

/-!
Run selection before asking for a verdict. Only the selected row can supply
the starting mission and only its saved entry can change. A completed local
mission stays completed. The next publication still has its own delivery flag.
-/
namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading)
open LifecycleClick (Saved Action Verdict)
open R20Step (Target)
noncomputable section

abbrev MissionId := String
abbrev Store := MissionId → Option Saved

structure ClickInput where
  raw : Raw
  text : MissionId → MissionReading
  saved : Store
  view : MissionId → LifecycleClick.View

inductive Failure where
  | missingTarget (t : Target)
  | emptySet (id : MissionId)
  | missingPin (id : MissionId)
  | staleReading (id : MissionId)
  | wrongSavedId (id : MissionId)
  deriving DecidableEq

inductive Decision where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (t : Target) (row : Row String) (start : StartInput)
      (before : Saved) (view : LifecycleClick.View) (action : Action)

def lookup (i : ClickInput) (t : Target) : Option (Row String) :=
  (dispose i.raw).toOption.bind fun a => atTarget (intake a) t

def decide (i : ClickInput) : Decision :=
  let r := run i.raw
  match selected r with
  | none => .noMission r
  | some t => match lookup i t with
    | none => .error r (.missingTarget t)
    | some row =>
      let text := i.text row.id
      if h : row.kind = .set [] then .error r (.emptySet row.id)
      else match row.pin with
        | none => .error r (.missingPin row.id)
        | some pin =>
          if text.source ≠ pin ∨ text.contentHash ≠ pin.sha256 then .error r (.staleReading row.id)
          else
            let x := fromRow row text h
            let s := LifecycleClick.resume x (i.saved row.id)
            if s.mission.entry.id ≠ row.id then .error r (.wrongSavedId row.id)
            else .work r t row x s (i.view row.id) (LifecycleClick.choose (i.view row.id) s)

inductive ClickRecord where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (id : MissionId) (action : Action) (verdict : Verdict)
      (before after : Saved) (delivered : Bool)

def complete (d : Decision) (v : Verdict) : ClickRecord :=
  match d with
  | .noMission r => .noMission r
  | .error r e => .error r e
  | .work r _ row _ s view a =>
    let after := LifecycleClick.apply view s a v
    .work r row.id a v s after (LifecycleClick.delivered after)

def click (i : ClickInput) (v : Verdict) : ClickRecord := complete (decide i) v

def proposals (d : Decision) (v : Verdict) :=
  match d with
  | .work _ _ _ _ s _ a => LifecycleClick.proposed s a v
  | _ => []

def store' (i : ClickInput) (v : Verdict) : Store :=
  match click i v with
  | .work _ id _ _ _ after _ => Function.update i.saved id (some after)
  | _ => i.saved

theorem click_total (i : ClickInput) (v : Verdict) : ∃ w, click i v = w := ⟨_, rfl⟩

inductive Case where
  | noMission | error (why : Failure) | work (id : MissionId) (a : Action)

def Decision.kind : Decision → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ _ row _ _ _ a => .work row.id a

def ClickRecord.kind : ClickRecord → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ id a _ _ _ _ => .work id a

theorem exactly_one (i : ClickInput) (v : Verdict) :
    ∃! c, (click i v).kind = c ∧ (decide i).kind = c := by
  have eq : (click i v).kind = (decide i).kind := by
    unfold click
    cases decide i <;> rfl
  exact ⟨_, ⟨eq,rfl⟩, fun _ h => h.2.symm⟩

theorem noMission (i : ClickInput) (v : Verdict) (h : selected (run i.raw) = none) :
    click i v = .noMission (run i.raw) ∧ store' i v = i.saved := by
  have e : click i v = .noMission (run i.raw) := by simp [click, decide, h, complete]
  exact ⟨e, by rw [store',e]⟩

theorem others_untouched (i : ClickInput) (v : Verdict) (id : MissionId)
    (h : ∀ a, (click i v).kind ≠ .work id a) : store' i v id = i.saved id := by
  unfold store'
  cases e : click i v with
  | noMission | error => rfl
  | work r j a _ _ _ _ =>
    have ne : id ≠ j := by intro eq; subst j; exact h a (by rw [e]; rfl)
    simp [ne]

theorem chosen_is_layer1 (i : ClickInput) {r t row x s c a}
    (h : decide i = .work r t row x s c a) :
    r = run i.raw ∧ selected r = some t ∧ lookup i t = some row ∧
    x.id = row.id ∧ s = LifecycleClick.resume x (i.saved row.id) ∧ a = LifecycleClick.choose (i.view row.id) s ∧ c = i.view row.id := by
  unfold decide at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by assumption, by assumption, rfl, rfl, rfl,rfl⟩

theorem worked (i : ClickInput) (v : Verdict) {r id a u s z b}
    (h : click i v = .work r id a u s z b) :
    r = run i.raw ∧ ∃ t row, selected r = some t ∧ lookup i t = some row ∧ row.id = id := by
  unfold click at h
  cases d : decide i with
  | noMission | error => rw [d] at h; cases h
  | work r' t row x before view act =>
    rw [d] at h
    cases h
    have e := chosen_is_layer1 i d
    exact ⟨e.1, t, row, e.2.1, e.2.2.1, rfl⟩

namespace Example
open SelectionMissionField.Example (a b e pin pub)
open SelectionSurvivors SelectionGOverCascades
open SelectionBenefitRequired.Example (G)
open SelectionLiveInputs.Example (stop)
open SelectionExpandedExplanation.Example (temp)

def raw : Raw := { SelectionRunRecord.Example.one with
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

theorem score3 (j : Fin (N m)) : SelectionCascadeTrial.score y j = some (.ok G) := by
  rw [SelectionCascadeTrial.score, scoreAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  unfold SelectionSurvivors.atTarget targetPolicy
  rw [show m.policies ((pairs m).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  have read : m.reading ("a",.inl "x") = some R1ThreeAxesWitness.uniform := by
    rfl
  unfold SelectionCascadeScores.scorePolicy
  dsimp only
  rw [show (R20Step.cascadePick _ _ _).map (·.target) = some 1 from rfl]
  rw [show (some 1).bind m.link = some ("a",.inl "x") from rfl]
  simp only [read, Option.map_some]
  change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionToken.ready}
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (SelectionR1.belowMass_mem _).1
    (SelectionR1.belowMass_mem _).2 .focused 1 SelectionBenefitScore.pref) = _
  rw [SelectionBenefitScore.score, SelectionMissionReading.priorQ]
  rfl

def used : RunRecord → Option SelectionDraw.Draw
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.used rec.outcome
  | _ => none

theorem result3 : (selected (run raw) = some 1 ∧ used (run raw) = none) ∧
    SelectionRunRecord.stop raw account = .ok stop := by
  classical
  have hs : SelectionRunRecord.stop raw account = .ok stop :=
    SelectionRunRecord.Example.stopOk _ _ rfl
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
      ⟨by rw [forced]; rfl, G, score3 j, SelectionLiveInputs.Example.lower⟩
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
def input3 (st : Store) : ClickInput := ⟨raw, fun _ => ⟨pin,pin.sha256,"receipt"⟩, st,fixtureView⟩
def x := fromRow a ((input3 (fun _ => none)).text "a") (by decide)
def q := "The checker rejects empty names and accepts x"
def v₁ : Verdict := LifecycleClick.proposal x q .adequate
def v₂ : Verdict := .fill q (LifecycleClick.evidence .passingWitness)
def i₁ := input3 (fun _ => none)
def i₂ := input3 (store' i₁ v₁)
def i₃ := input3 (store' i₂ v₂)

theorem found3 (st : Store) : lookup (input3 st) 1 = some a := by
  simp [lookup, input3, disposed3]
  rfl

theorem handoff (st : Store) (z : Saved) (h : LifecycleClick.resume x (st "a") = z)
    (id : z.mission.entry.id = "a") :
    decide (input3 st) = .work (run raw) 1 a x z (fixtureView "a") (LifecycleClick.choose (fixtureView "a") z) := by
  unfold decide
  dsimp only
  simp only [show (input3 st).raw = raw from rfl, result3.1.1, found3]
  dsimp only [input3]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  change (if (LifecycleClick.resume x (st "a")).mission.entry.id ≠ "a" then _
    else Decision.work (run raw) 1 a x (LifecycleClick.resume x (st "a"))
      (fixtureView "a") (LifecycleClick.choose (fixtureView "a") (LifecycleClick.resume x (st "a")))) = _
  rw [h, id]
  simp

theorem fixture_click1 :
    click i₁ v₁ = .work (run raw) "a" (.typeHole "initial") v₁ (LifecycleClick.resume x none)
      (LifecycleClick.first x q) false ∧
    i₂.saved "a" = some (LifecycleClick.first x q) ∧
    (LifecycleClick.first x q).mission.rows =
      [{ LifecycleStart.row x with hole := { (LifecycleStart.row x).hole with typing := .typed q } }] ∧
    (LifecycleClick.first x q).trail.length = 1 := by
  have t := LifecycleClick.run_two x q
  have step : click i₁ v₁ = .work (run raw) "a" (.typeHole "initial") v₁
      (LifecycleClick.resume x none) (LifecycleClick.first x q) false := by
    rw [click, i₁, handoff _ (LifecycleClick.resume x none) rfl rfl]
    change ClickRecord.work _ _ _ _ _ (LifecycleClick.first x q) (LifecycleClick.delivered (LifecycleClick.first x q)) = _
    rw [show fixtureView "a" = LifecycleClick.seen x from rfl,t.1.1,t.2.2.2.1]
    rfl
  refine ⟨step,?_,?_,?_⟩
  · simp [i₂,input3,store',step]
  · rw [t.2.1]; rfl
  · rw [t.2.1]; rfl

theorem fixture_click2 :
    click i₂ v₂ = .work (run raw) "a" (.attemptFill "initial") v₂ (LifecycleClick.first x q)
      (LifecycleClick.second x q) true ∧ i₃.saved "a" = some (LifecycleClick.second x q) ∧
    (LifecycleClick.second x q).mission.rows = [{ LifecycleStart.row x with
      hole := { (LifecycleStart.row x).hole with typing := .filled q }, belief := some (9/10) }] ∧
    (LifecycleClick.second x q).trail.length = 2 := by
  have t := LifecycleClick.run_two x q
  have step : click i₂ v₂ = .work (run raw) "a" (.attemptFill "initial") v₂
      (LifecycleClick.first x q) (LifecycleClick.second x q) true := by
    rw [click, i₂, handoff _ (LifecycleClick.first x q) (by change LifecycleClick.resume x (i₂.saved "a") = _; rw [fixture_click1.2.1]; rfl)
      (by rw [t.2.1]; rfl)]
    change ClickRecord.work _ _ _ _ _ (LifecycleClick.second x q) (LifecycleClick.delivered (LifecycleClick.second x q)) = _
    rw [show fixtureView "a" = LifecycleClick.seen x from rfl,t.2.2.2.2.1.1,t.2.2.2.2.2.2]
    rfl
  refine ⟨step, by simp [i₃,input3,store',step], ?_⟩
  rw [t.2.2.2.2.2.1]
  exact ⟨rfl,rfl⟩

theorem fixture_click3 (v : Verdict) :
    click i₃ v = .work (run raw) "a" .done v (LifecycleClick.second x q)
      (LifecycleClick.second x q) true ∧ store' i₃ v = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have step : click i₃ v = .work (run raw) "a" .done v (LifecycleClick.second x q)
      (LifecycleClick.second x q) true := by
    rw [click, i₃, handoff _ (LifecycleClick.second x q)
      (by change LifecycleClick.resume x (i₃.saved "a") = _; rw [fixture_click2.2.1]; rfl) (by rw [t.2.2.2.2.2.1]; rfl)]
    rw [(LifecycleClick.done_stays (fixtureView "a") _ t.2.2.2.2.2.2 v).1]
    simp [complete,LifecycleClick.apply,t.2.2.2.2.2.2]
    rfl
  refine ⟨step, ?_⟩
  rw [store',step]
  change Function.update _ _ _ = _
  rw [← fixture_click2.2.1,Function.update_eq_self]

theorem no_benefit_today (st : Store) :
    SelectionBenefitRequired.revise b .candidate = .noBenefitStated ∧
    ∀ t, selected (run (input3 st).raw) = some t → lookup (input3 st) t ≠ some b := by
  refine ⟨rfl,?_⟩
  intro t h
  have e := Option.some.inj (h.symm.trans result3.1.1)
  rw [e, found3]
  intro bad
  exact (by decide : "a" ≠ "b") (congrArg Row.id (Option.some.inj bad))

end Example
end
end DarkTower.WarMachine.WholeClick
