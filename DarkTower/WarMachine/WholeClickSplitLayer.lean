import DarkTower.WarMachine.SituatedSplitOrder
namespace DarkTower.WarMachine.WholeClick.SplitExample
open scoped Classical
open DarkTower.AIF.CascadeBuild (factWeight factBase)
open LifecycleClick LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleFirstStep.Defaults
open LifecycleSplit
open LifecycleSplit.Example (a b pattern reading)
open LifecycleSplit.Example.Refusal (input)
noncomputable section

section Layer
open SelectionRunRecord SelectionSurvivors SelectionGOverCascades
abbrev mission := {SelectionMissionField.Example.a with pin := some input.text.source}
def freshRaw := {WholeClick.Example.raw with
  pub := {WholeClick.Example.raw.pub with sources :=
    [("a",input.text.source),("b",SelectionMissionField.Example.pin),("e",SelectionMissionField.Example.pin)]}
  roster := [SelectionMissionField.Example.e,mission,SelectionMissionField.Example.b]}
def account : Account :=
  [⟨mission,.old (.old .candidate),["x"]⟩, ⟨SelectionMissionField.Example.b,.old .noBenefitStated,[]⟩,
    ⟨SelectionMissionField.Example.e,.old (.old .delivered),[]⟩]
theorem disposed : dispose freshRaw = .ok account := by
  simp only [SelectionRunRecord.dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    freshRaw,WholeClick.Example.raw,SelectionMissionField.Example.pub,mission,SelectionMissionField.Example.a,
    SelectionMissionField.Example.b,SelectionMissionField.Example.e,SelectionMissionField.Example.row,
    SelectionMissionField.Row.id,List.map_cons,List.map_nil,List.insertionSort,List.foldr_cons,List.foldr_nil,
    List.orderedInsert,String.le_iff_toList_le]
  rfl
set_option maxHeartbeats 1000000 in
theorem pickedFor (pending : String → Bool) (p : String → SelectionLumped.Chance) (g : ℝ)
    (score : ∀ i : Fin (N WholeClick.Example.m), SelectionCascadeTrial.score
      (expand (menu {WholeClick.Example.raw with feasible := p, pending := pending} WholeClick.Example.account)) i =
        some (.ok g)) :
    selected (run {freshRaw with feasible := p, pending := pending}) =
      if g < SelectionFeasibility.stop then some 1 else none := by
  let freshRaw := {freshRaw with feasible := p, pending := pending}
  let source := {WholeClick.Example.raw with feasible := p, pending := pending}
  have codes : code account = code WholeClick.Example.account := by
    unfold code
    have facts : SelectionMissionField.facts (SelectionBenefitUnrealised.intake account) =
        SelectionMissionField.facts (SelectionBenefitUnrealised.intake WholeClick.Example.account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have ranks : SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake account) =
        SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake WholeClick.Example.account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    rw [facts,ranks]
  have fields : SelectionMissionField.field (SelectionBenefitUnrealised.intake account) =
      SelectionMissionField.field (SelectionBenefitUnrealised.intake WholeClick.Example.account) := rfl
  have facts : SelectionMissionField.facts (SelectionBenefitUnrealised.intake account) =
      SelectionMissionField.facts (SelectionBenefitUnrealised.intake WholeClick.Example.account) := by
    funext t
    cases t with
    | zero => rfl
    | succ t => cases t <;> rfl
  have same : menu freshRaw account ≍ menu source WholeClick.Example.account := by
    let mk := fun (l : List R20Step.Candidate) (g : R20Step.Target → SelectionFacts)
        (k : SelectionStepLists.StepCode SelectionFieldReading.Example.lib)
        (data : SelectionRunRecord.Account) (r : SelectionRunRecord.Raw) =>
      let a := SelectionCandidateReading.rows k g l
      let ps := fun (i : Fin a.length) =>
        let used := SelectionPolicyConstruction.patterns (SelectionStepLists.base k) (a.get i)
        (⟨used,used.flatMap k.steps⟩ : SelectionPolicy)
      SelectionMissionEvidence.missionMenu r.store (obs r) r.A r.promised (SelectionBenefitUnrealised.intake data)
        ps r.focus (numbered r data) r.C (numberedChance r data)
    change mk (SelectionMissionField.field _) (SelectionMissionField.facts _) (code account) account freshRaw ≍
      mk (SelectionMissionField.field _) (SelectionMissionField.facts _) (code WholeClick.Example.account)
        WholeClick.Example.account source
    rw [codes,facts,fields]
    have o : obs freshRaw = obs source := by
      funext i
      by_cases a : i = "a"
      · subst i; rfl
      by_cases b : i = "b"
      · subst i; rfl
      by_cases e : i = "e"
      · subst i; rfl
      simp [obs,freshRaw,source,SplitExample.freshRaw,WholeClick.Example.raw,mission,SelectionMissionField.Example.a,
        SelectionMissionField.Example.b,SelectionMissionField.Example.e,SelectionMissionField.Example.row,
        SelectionMissionField.Row.id,show ("a" == i) = false by simp [Ne.symm a],
        show ("b" == i) = false by simp [Ne.symm b],show ("e" == i) = false by simp [Ne.symm e]]
    have link : (SelectionMissionEvidence.missionInputs freshRaw.store (obs source)
        freshRaw.A freshRaw.promised (SelectionBenefitUnrealised.intake account)).1 =
        (SelectionMissionEvidence.missionInputs freshRaw.store (obs source)
        freshRaw.A freshRaw.promised (SelectionBenefitUnrealised.intake WholeClick.Example.account)).1 := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have numberedEq : numbered freshRaw account = numbered WholeClick.Example.raw WholeClick.Example.account := by
      funext f t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have chance : numberedChance freshRaw account = numberedChance source WholeClick.Example.account := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    unfold mk
    rw [o,numberedEq,chance]
    unfold SelectionMissionEvidence.missionMenu
    dsimp only
    rw [fields,facts,link]
    rfl
  have count : (cs account).length = (cs WholeClick.Example.account).length := by
    unfold cs
    rw [codes,facts,fields]
  have sameMenu : ∀ {n k : ℕ} (a : SelectionCascadeTrial.Menu n (SelectionMissionEvidence.Lookup String))
        (b : SelectionCascadeTrial.Menu k (SelectionMissionEvidence.Lookup String)), n = k → a ≍ b →
      ((pairs a).map (fun z => (z.1.val,z.2)) = (pairs b).map (fun z => (z.1.val,z.2)) ∧
      (∀ i, SelectionCascadeTrial.score (expand a) i =
        some (.ok g)) ↔
      (pairs b).map (fun z => (z.1.val,z.2)) = (pairs b).map (fun z => (z.1.val,z.2)) ∧
      (∀ i, SelectionCascadeTrial.score (expand b) i = some (.ok g))) := by
    intros n k a b e h
    subst k
    cases eq_of_heq h
    rfl
  have prop := (sameMenu _ _ count same).mpr ⟨rfl,score⟩
  have pair := prop.1.trans WholeClick.Example.pairs3
  have n : N (menu freshRaw account) = 1 := by
    simpa using congrArg List.length pair
  have scores : ∀ i, SelectionCascadeTrial.score (expand (menu freshRaw account)) i =
      some (.ok g) := by
    exact prop.2
  have ev := SelectionRunRecord.FeasibilityExample.outcome freshRaw account disposed
    (by simp [SelectionRunRecord.failure,SelectionMissionField.candidates,SelectionBenefitUnrealised.intake,account,
      SelectionRunRecord.relevant,SelectionRunRecord.own,freshRaw,SplitExample.freshRaw,WholeClick.Example.raw,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
      SelectionBenefitObservations.table,SelectionBenefitObservations.bad])
    rfl (by
      have workSame : ∀ {n k : ℕ} (a : SelectionCascadeTrial.Menu n (SelectionMissionEvidence.Lookup String))
        (b : SelectionCascadeTrial.Menu k (SelectionMissionEvidence.Lookup String)), n = k → a ≍ b →
        work a (code account) = work b (code account) := by
        intros n k a b e h
        subst k
        cases eq_of_heq h
        rfl
      rw [workSame _ _ count same,codes]; exact WholeClick.Example.cost3.le)
    (by exact List.cons_ne_nil _ _) (by omega)
    (fun _ => g) scores
  rcases ev with ⟨lo,eq⟩ | ⟨i,lt,_,_,eq⟩ | ⟨i,k,ne,_⟩
  · rw [if_neg (lo ⟨0,by omega⟩).not_gt]; exact eq
  · rw [if_pos lt,eq,SelectionRunRecord.FeasibilityExample.atPair]
    have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × R20Step.Target =>
      (z.1.val,z.2)) (List.get_mem (pairs (menu freshRaw account)) i)
    rw [pair,List.mem_singleton] at h
    exact congrArg some (Prod.mk.inj h).2
  · exact (ne (Fin.ext (by have a := i.isLt; have b := k.isLt; omega))).elim
theorem pickedWith (p : String → SelectionLumped.Chance) (g : ℝ)
    (score : ∀ i : Fin (N WholeClick.Example.m), SelectionCascadeTrial.score
      (expand (menu {WholeClick.Example.raw with feasible := p} WholeClick.Example.account)) i =
        some (.ok g)) :
    selected (run {freshRaw with feasible := p}) =
      if g < SelectionFeasibility.stop then some 1 else none :=
  pickedFor WholeClick.Example.raw.pending p g score

set_option maxHeartbeats 1000000 in
theorem pickedAfterReport :
    selected (run {freshRaw with pending := (· == "a"), feasible := WholeClick.Example.Changed.failedChance}) = none := by
  obtain ⟨g,eq,hi⟩ := SelectionFeasibility.failedAny (5/7) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at eq
  refine (pickedFor _ _ g ?_).trans (if_neg hi.not_gt)
  intro j
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  let m := WholeClick.Example.m
  let a := WholeClick.Example.account
  let u := menu {WholeClick.Example.raw with pending := (· == "a"), feasible := WholeClick.Example.Changed.failedChance} a
  have h := List.mem_map_of_mem (f := fun z : Fin (cs a).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs m) j)
  rw [WholeClick.Example.pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq a WholeClick.Example.shape) ((pairs m).get j).1
  dsimp only
  rw [show u.policies ((pairs u).get j).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get j).2 = 1 from (Prod.mk.inj h).2]
  have read : u.reading ("a",.inl "x") = some (DarkTower.AIF.SlowUpdate.update R1ThreeAxesWitness.uniform
      R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num)) :=
    SelectionMissionEvidence.singlePending _ _ _ _ _ (show obs WholeClick.Example.pendingRaw "a" = [true] by decide +kernel) rfl rfl
  change SelectionLumped.evaluate _ ((u.reading ("a",.inl "x")).bind fun v =>
    SelectionLumped.shape SelectionBenefitScore.policy {SelectionToken.ready} .focused (SelectionR1.belowMass v)) (2/11) = _
  rw [read,Option.bind_some,SelectionMissionReading.pendingQ]
  exact eq

theorem pickedFirst : selected (run freshRaw) = some 1 := by
  have pick := pickedWith freshRaw.feasible _ WholeClick.Example.score3
  rw [if_pos (SelectionFeasibility.focusWins _ le_rfl (by norm_num))] at pick
  exact pick

theorem pickedAfterFailure :
    selected (run {freshRaw with feasible := WholeClick.Example.Changed.failedChance}) = none := by
  obtain ⟨g,eq,hi⟩ := SelectionFeasibility.failedAny (3/5) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at eq
  refine (pickedWith _ g ?_).trans (if_neg hi.not_gt)
  intro j
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  let m := WholeClick.Example.m
  let a := WholeClick.Example.account
  let u := menu {WholeClick.Example.raw with feasible := WholeClick.Example.Changed.failedChance} a
  have h := List.mem_map_of_mem (f := fun z : Fin (cs a).length × R20Step.Target => (z.1.val,z.2))
    (List.get_mem (pairs m) j)
  rw [WholeClick.Example.pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq a WholeClick.Example.shape) ((pairs m).get j).1
  dsimp only
  rw [show u.policies ((pairs u).get j).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get j).2 = 1 from (Prod.mk.inj h).2]
  change SelectionFeasibility.score SelectionFeasibility.preference (2/11)
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) .focused true 1 = _
  rw [SelectionMissionReading.priorQ]
  exact eq

end Layer
end
end DarkTower.WarMachine.WholeClick.SplitExample
