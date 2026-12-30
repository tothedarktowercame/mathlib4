import DarkTower.WarMachine.SelectionExpandedExplanation
/-!
Publication, linked decoder conflicts and the empty-chain score precede the
expanded run. The state slice and its provenance are inputs. Only the last
stage needs a live input. The five pattern mappings are fixed and the rank
and gate keys are computed from the current ledger.
-/
namespace DarkTower.WarMachine.SelectionRunRecord
open SelectionMissionField (Row Ledger Link field facts rankKey)
open SelectionBenefitUnrealised (Entry intake)
open SelectionMissionReading (Key)
open SelectionBenefitObservations (Record State decode sources table bad)
open SelectionGOverCascades SelectionStepLists SelectionCandidateReading
open SelectionFieldReading.Example (lib)
open DarkTower.AIF Carriers PolicyPrecision
open R20Step (Target)
open scoped Classical
noncomputable section
structure Raw where
  pub : LiveField.LiveFieldPublication
  roster : List (Row String)
  stated : String → Bool
  records : List (Record String)
  slice : String × ℕ
  unread : ℕ
  store : String → Option (R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
  promised : String → Bool
  A : ProbabilityKernel R1ThreeAxes.BenefitState Bool
  focus : Target
  rel : Target → Target → R20Step.TargetRelation
  C : Fin 1 → ProbabilityKernel Unit CTauClassPreference.EndingClass
  β : PolicyTemperature
  draw : Option SelectionDraw.Draw
  budget : ℕ
abbrev Account := List (Entry String)
abbrev Evidence := LiveField.LiveFieldPublication × List (String × Option LiveField.SourcePin)
abbrev Conflict := String × String × ℕ × List State
abbrev Context := Evidence × (String × ℕ) × Account × List ℕ × List Conflict
abbrev Contributors := List (String × List String)
inductive RunRecord where
  | publication (input : Evidence) (why : SelectionMissionField.Refusal)
  | decoder (ctx : Context) (why : Conflict)
  | stop (ctx : Context) (supports : List (CascadeSpec.PatternId × ℕ))
      (profiles : List (List CascadeSpec.PatternId × List Target)) (original added budget : ℕ)
      (why : CascadeCoApplyG.Refusal)
  | finished {n p : ℕ} (slice : String × ℕ) (ignoredConflicts : List Conflict)
      (contributors : Contributors) (unread : ℕ) (record : SelectionExpandedExplanation.Explanation String n p)
variable (r : Raw) (a : Account)
def evidence : Evidence := (r.pub,r.roster.map fun x => (x.id,x.pin))
def dispose := SelectionBenefitUnrealised.dispose r.pub r.roster r.stated
def links := ((SelectionMissionField.candidates (intake a)).filterMap fun x =>
  match x.kind with | .single b => some b | _ => none).dedup
def obs (b : String) := match decode r.records b with | .ok xs => xs | .error _ => []
def contributors : Contributors := (links a).map fun b => (b,(sources r.records b).toOption.getD [])
def conflicts (b : String) : List Conflict :=
  (bad (table r.records b)).sort.map fun k =>
    let (m,t) := ofLex k
    (b,m,t,[State.started,.backlog,.notInRun,.completed].filter fun s => decide ((m,t,s) ∈ table r.records b))
def ignored := ((r.records.flatMap (·.about)).dedup.filter (· ∉ links a)).flatMap (conflicts r)
def failure := ((links a).flatMap (conflicts r)).head?
def context : Context := (evidence r,r.slice,a,SelectionExplanation.counts a,ignored r a)
def code : StepCode lib :=
  { SelectionFieldReading.Example.code with steps := fun p => match p with
    | .findOutBeforeBuilding => findOut (fun t => (facts (intake a) t).giraffe) (rankKey (intake a))
    | .servesAWay => [.gate fun c => (facts (intake a) c.target).placedWork]
    | p => SelectionFieldReading.Example.steps p }
abbrev cs := rows (code a) (facts (intake a)) (field (intake a))
abbrev Index := Fin (cs a).length
def pol (i : Index a) : SelectionPolicy :=
  let ps := SelectionPolicyConstruction.patterns (base (code a)) ((cs a).get i)
  ⟨ps,ps.flatMap (code a).steps⟩
def menu := SelectionMissionReading.menu r.store (obs r) r.A r.promised (intake a) (pol a) r.focus r.rel r.C
def full : SelectionBoundedChoice.Full (code a) (facts (intake a)) (field (intake a)) (Key String) := by
  refine ⟨rfl,fun _ p _ => by cases p <;> exact List.cons_ne_nil _ _,menu r a,rfl,rfl,?_,?_⟩
  · intro i
    let c := (cs a).get i
    obtain ⟨_,_,h⟩ := commonWitness _ _ _ c (List.get_mem _ i)
    have ok : c.units.toList.find? (fun u => ((code a).pattern u.pattern).isNone) = none := by
      apply List.find?_eq_none.mpr
      intro u hu
      obtain ⟨p,hp,_⟩ := h u (Finset.mem_toList.mp hu)
      simp [hp]
    change compile (code a) c = .ok (pol a i)
    rw [compile,SelectionPolicyConstruction.compile,show c.units.toList.find?
      (fun u => ((base (code a)).pattern u.pattern).isNone) = none from ok]
    rfl
  · refine ⟨SelectionDecision.code,fun i j _ h => ?_⟩
    have inj : Function.Injective SelectionDecision.tag := by intro x y; cases x <;> cases y <;> simp [SelectionDecision.tag]
    have eq := List.map_injective_iff.mpr inj h
    exact congrArg (fun ps => SelectionPolicy.mk ps (ps.flatMap (code a).steps)) eq
def input (h : dispose r = .ok a) (g : ℝ) : SelectionExplanation.Input String Bool lib (cs a).length :=
  ⟨r.pub,r.roster,r.stated,a,h,code a,full r a,r.store,obs r,r.A,r.promised,rfl,rfl,
    Habit.uniform _,r.β,g,r.draw,r.budget⟩
def stop := SelectionLiveInputs.stopScore (facts (intake a)) 1 r.C
def stopped (d : CascadeCoApplyG.Refusal) : RunRecord :=
  let f := facts (intake a)
  let xs := field (intake a)
  let supports := (code a).order.filterMap fun i => ((code a).pattern i).map fun p =>
    (i, SelectionFieldReading.support f xs p)
  let groups := (profiles (code a) f xs).map fun ps =>
    (ps,(xs.filter fun c => profile (code a) f c == ps).map (·.target))
  .stop (context r a) supports groups (SelectionBoundedChoice.work (code a) f xs)
    ((SelectionSurvivors.pairs (menu r a)).length * (SelectionBudget.longest (code a) * lib.card * xs.length + lib.card))
    r.budget d
def finish (x : SelectionExplanation.Input String Bool lib (cs a).length) :=
  RunRecord.finished r.slice (ignored r a) (contributors r a) r.unread (SelectionExpandedExplanation.explain x)
def run : RunRecord :=
  match h : dispose r with
  | .error d => .publication (evidence r) d
  | .ok a => match failure r a with
    | some c => .decoder (context r a) c
    | none => match stop r a with
      | .error d => stopped r a d
      | .ok g => finish r a (input r a h g)
def Valid (w : RunRecord) : Prop :=
  (∃ d, dispose r = .error d ∧ w = .publication (evidence r) d) ∨
  ∃ a, ∃ h : dispose r = .ok a,
    (∃ c, failure r a = some c ∧ w = .decoder (context r a) c) ∨
    failure r a = none ∧ ((∃ d, stop r a = .error d ∧ w = stopped r a d) ∨
      ∃ g, stop r a = .ok g ∧ w = finish r a (input r a h g))
theorem complete : Valid r (run r) := by
  unfold run
  split
  · rename_i d h; exact .inl ⟨d,h,rfl⟩
  · rename_i a h
    refine .inr ⟨a,h,?_⟩
    split
    · rename_i c hc; exact .inl ⟨c,hc,rfl⟩
    · rename_i hc
      refine .inr ⟨hc,?_⟩
      split
      · rename_i d hd; exact .inl ⟨d,hd,rfl⟩
      · rename_i g hg; exact .inr ⟨g,hg,rfl⟩
theorem agrees {w} (h : Valid r w) : w = run r := by
  rcases h with ⟨d,h,rfl⟩ | ⟨a,h,⟨c,hc,rfl⟩ | ⟨hc,⟨d,hd,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  all_goals unfold run
  all_goals split <;> rename_i eq <;> rw [h] at eq <;> cases eq
  · rfl
  · rw [hc]
  · rw [hc,hd]
  · rw [hc,hg]
theorem unique {v w} (h : Valid r v) (k : Valid r w) : v = w := (agrees r h).trans (agrees r k).symm
def stage : RunRecord → ℕ
  | .publication .. => 0 | .decoder .. => 1 | .stop .. => 2 | .finished .. => 3
theorem exactlyOne {w} (h : Valid r w) : stage w = stage (run r) := congrArg stage (agrees r h)
def selected : RunRecord → Option Target
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.chosen rec.outcome
  | _ => none
theorem live (h : dispose r = .ok a) {g} (hg : stop r a = .ok g) :
    SelectionLiveInputs.Live (input r a h g) := by
  refine ⟨?_,rfl⟩
  change (stop r a).toOption = some g
  rw [hg]; rfl
theorem sound {w t} (h : Valid r w) (ht : selected w = some t) :
    ∃ a, ∃ d : dispose r = .ok a, ∃ g, stop r a = .ok g ∧
      SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run (input r a d g)) = some t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨a,d,⟨_,_,rfl⟩ | ⟨_,⟨_,_,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  · cases ht
  · cases ht
  · cases ht
  · exact ⟨a,d,g,hg,ht⟩
theorem readsDecoded (h : failure r a = none) (b : String) (hb : b ∈ links a) :
    decode r.records b = .ok (obs r b) ∧
    SelectionMissionReading.readAt r.store (obs r) r.A r.promised (.single b) =
      SelectionMissionReading.readAt r.store (fun _ => obs r b) r.A r.promised (.single b) := by
  have e := (List.flatMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp h)) b hb
  have nil := List.map_eq_nil_iff.mp e
  refine ⟨?_,rfl⟩
  unfold obs decode sources SelectionBenefitObservations.check
  rw [nil]
  rfl
theorem certified {w} (h : Valid r w) (hw : stage w = 3) :
    ∃ a, ∃ d : dispose r = .ok a, ∃ g, w = finish r a (input r a d g) ∧
      SelectionExpandedExplanation.Valid (input r a d g) (SelectionExpandedExplanation.explain (input r a d g)) ∧
      ∀ b ∈ links a, decode r.records b = .ok ((input r a d g).obs b) := by
  rcases h with ⟨_,_,rfl⟩ | ⟨a,d,⟨_,_,rfl⟩ | ⟨hc,⟨_,_,rfl⟩ | ⟨g,hg,rfl⟩⟩⟩
  · cases hw
  · cases hw
  · cases hw
  · exact ⟨a,d,g,rfl,SelectionExpandedExplanation.complete _ (live r a d hg),
      fun b hb => (readsDecoded r a hc b hb).1⟩
theorem finishValid (h : dispose r = .ok a) (hc : failure r a = none) {g} (hg : stop r a = .ok g) :
    run r = finish r a (input r a h g) ∧
    SelectionExpandedExplanation.Valid (input r a h g) (SelectionExpandedExplanation.explain (input r a h g)) :=
  ⟨(agrees r (.inr ⟨a,h,.inr ⟨hc,.inr ⟨g,hg,rfl⟩⟩⟩)).symm,
    SelectionExpandedExplanation.complete _ (live r a h hg)⟩
namespace Example
open SelectionExpandedExplanation.Example (first second temp history)
abbrev value := SelectionLiveInputs.Example.stop
def raw (x : SelectionExplanation.Input String Bool lib 1) (rs : List (Record String)) : Raw :=
  ⟨x.pub,x.roster,x.stated,rs,("slice",1),7,x.store,x.promised,x.A,x.full.menu.focus,
    x.full.menu.rel,x.full.menu.C,x.β,x.draw,x.budget⟩
def one := raw first []
def two := raw (second 1) (history 1)
abbrev A := first.account
abbrev B := (second 1).account
theorem h1 : dispose one = .ok A := first.disposed
theorem h2 : dispose two = .ok B := (second 1).disposed
theorem ok1 : failure one A = none := by decide +kernel
theorem ok2 : failure two B = none := by decide +kernel
theorem stopOk (r : Raw) (a : Account) (h : r.C = SelectionBenefitScore.pref) :
    SelectionRunRecord.stop r a = .ok value := by
  unfold SelectionRunRecord.stop
  rw [h]
  have e := SelectionLiveInputs.Example.value (facts (intake a))
  cases t : SelectionLiveInputs.stopScore (facts (intake a)) 1 SelectionBenefitScore.pref <;>
    simp [SelectionLiveInputs.stopValue,t,Except.toOption] at e
  exact congrArg Except.ok e
abbrev X := input one A h1 value
abbrev Y := input two B h2 value
theorem firstRun : run one = finish one A X := (finishValid _ _ h1 ok1 (stopOk _ _ rfl)).1
theorem secondRun : run two = finish two B Y := (finishValid _ _ h2 ok2 (stopOk _ _ rfl)).1
theorem contributed : contributors two B = [("x",[]),("y",["0"])] := by decide +kernel
theorem size1 : (cs A).length = 1 := by
  have h := congrArg List.length SelectionBenefitRequired.Example.shape
  rw [List.length_map] at h
  exact h
theorem size2 : (cs B).length = 1 := by
  have h := congrArg List.length SelectionBenefitRequired.Example.shape
  rw [List.length_map] at h
  rw [cs,show facts (intake B) = SelectionBenefitRequired.Example.f from (SelectionExpandedExplanation.Example.inputs 1).1]
  exact h
theorem op1 : obs one = first.obs := by
  funext b
  simp [obs,one,raw,decode,sources,SelectionBenefitObservations.check,table,
    SelectionBenefitObservations.bad,SelectionBenefitObservations.active,Except.map,first,
    SelectionLiveInputs.Example.one,SelectionExplanation.Example.first,SelectionMissionReading.Example.quiet]
theorem op2 : obs two = (second 1).obs := by
  funext b
  by_cases e : b = "y"
  · subst b; decide +kernel
  · simp [obs,two,raw,decode,sources,SelectionBenefitObservations.check,table,
      SelectionBenefitObservations.bad,SelectionBenefitObservations.active,Except.map,history,e,
      second,SelectionExpandedExplanation.Example.obs]
theorem polEq (a : Account)
    (hc : (cs a).map (fun c => c.units.image (·.pattern)) = [{0}]) :
    pol a = fun _ => SelectionBenefitScore.policy := by
  funext i
  have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern)) (List.get_mem (cs a) i)
  rw [hc,List.mem_singleton] at e
  simp only [pol,SelectionPolicyConstruction.patterns,e]
  rfl
theorem eq1 : menu one A ≍ SelectionExplanation.m first := by
  have hc : (cs A).map (fun c => c.units.image (·.pattern)) = [{0}] :=
    SelectionBenefitRequired.Example.shape
  unfold menu
  rw [op1,polEq _ hc]
  have e (i j : ℕ) (h : i = j) :
      SelectionMissionReading.menu one.store first.obs one.A one.promised (intake A)
        (fun _ : Fin i => SelectionBenefitScore.policy) one.focus one.rel one.C ≍
      SelectionMissionReading.menu one.store first.obs one.A one.promised (intake A)
        (fun _ : Fin j => SelectionBenefitScore.policy) one.focus one.rel one.C := by cases h; rfl
  exact e _ _ size1
theorem eq2 : menu two B ≍ SelectionExplanation.m (second 1) := by
  have hc : (cs B).map (fun c => c.units.image (·.pattern)) = [{0}] := by
    unfold cs
    rw [show facts (intake B) = SelectionBenefitRequired.Example.f from (SelectionExpandedExplanation.Example.inputs 1).1]
    exact SelectionBenefitRequired.Example.shape
  unfold menu
  rw [op2,polEq _ hc]
  have e (i j : ℕ) (h : i = j) :
      SelectionMissionReading.menu two.store (second 1).obs two.A two.promised (intake B)
        (fun _ : Fin i => SelectionBenefitScore.policy) two.focus two.rel two.C ≍
      SelectionMissionReading.menu two.store (second 1).obs two.A two.promised (intake B)
        (fun _ : Fin j => SelectionBenefitScore.policy) two.focus two.rel two.C := by cases h; rfl
  exact e _ _ size2
theorem workEq (a : Account) {n : ℕ} (m : SelectionCascadeTrial.Menu n (Key String)) :
    SelectionSurvivors.work m (code a) = SelectionSurvivors.work m SelectionFieldReading.Example.code := by
  have t : SelectionBudget.longest (code a) = SelectionBudget.longest SelectionFieldReading.Example.code :=
    by unfold SelectionBudget.longest; congr 1; funext p; cases p <;> rfl
  unfold SelectionSurvivors.work SelectionBoundedChoice.work SelectionCandidateReading.work
  rw [t]
  rfl
theorem matchRun {n m : ℕ} (u : SelectionCascadeTrial.Menu n (Key String))
    (v : SelectionCascadeTrial.Menu m (Key String)) (e : n = m) (h : u ≍ v)
    (a : Account) (draw) : SelectionSurvivors.N u = SelectionSurvivors.N v ∧ SelectionSurvivors.liveRun u (code a) temp draw 92 ≍
      SelectionSurvivors.liveRun v SelectionFieldReading.Example.code temp draw 92 := by
  subst m; cases eq_of_heq h
  unfold SelectionSurvivors.liveRun
  rw [workEq]
  exact ⟨rfl,HEq.rfl⟩
theorem chosenA : selected (run one) = some 1 ∧
    (SelectionExpandedExplanation.explain X).outcome ≍ (SelectionExpandedExplanation.explain first).outcome := by
  rw [firstRun]
  have h := matchRun _ _ size1 eq1 A (some ⟨0⟩)
  refine ⟨?_,h.2⟩
  have e := SelectionExpandedExplanation.Example.accepted.2.1
  change SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run X) = _
  rw [← e]
  exact SelectionExpandedExplanation.Example.target _ _ h.1 h.2
theorem chosenC : selected (run two) = some 2 ∧ stage (run two) = 3 ∧ two.unread = 7 := by
  rw [secondRun]
  have h := matchRun _ _ size2 eq2 B none
  refine ⟨?_,rfl,rfl⟩
  change SelectionExpandedExplanation.chosen (SelectionExpandedExplanation.run Y) = _
  rw [← SelectionExpandedExplanation.Example.single.2]
  exact SelectionExpandedExplanation.Example.target _ _ h.1 h.2
def dup := {one with pub := {one.pub with candidates := "a" :: one.pub.candidates}}
theorem duplicate : run dup = .publication (evidence dup) (.duplicate "a") :=
  (agrees dup (.inl ⟨_,by
    simp only [dispose,SelectionBenefitUnrealised.dispose,SelectionBenefitRequired.dispose,SelectionMissionField.dispose,
      SelectionMissionField.ids,dup,one,raw,first,SelectionLiveInputs.Example.one,SelectionExplanation.Example.first,
      SelectionMissionField.Example.pub,List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
    rfl,rfl⟩)).symm
def clash (b : String) : Raw := {one with records := [⟨"a",[b],1,.started⟩,⟨"a",[b],1,.backlog⟩]}
theorem conflict : run (clash "x") = .decoder (context (clash "x") A) ("x","a",1,[.started,.backlog]) :=
  (agrees (clash "x") (.inr ⟨A,h1,.inl ⟨("x","a",1,[.started,.backlog]),by decide +kernel,rfl⟩⟩)).symm
theorem alteredTime : ¬ Valid (clash "x") (.decoder (context (clash "x") A) ("x","a",2,[.started,.backlog])) := by
  intro h
  have e := agrees _ h
  rw [conflict] at e
  cases e
theorem alteredSources : ¬ Valid two (.finished two.slice (ignored two B) [] two.unread
    (SelectionExpandedExplanation.explain Y)) := by
  intro h
  have e := agrees _ h
  rw [secondRun,finish,contributed] at e
  cases e
def badStop := {one with C := fun _ => CascadeEFE.point .focused}
theorem stopFailure : run badStop = stopped badStop A .inadmissibleRisk :=
  (agrees badStop (.inr ⟨A,h1,.inr ⟨ok1,.inl ⟨_,SelectionLiveInputs.Example.noStop _,rfl⟩⟩⟩)).symm
theorem unrelated : ignored (clash "z") A = [("z","a",1,[.started,.backlog])] ∧
    selected (run (clash "z")) = some 1 := by
  refine ⟨by decide +kernel,?_⟩
  have h : obs (clash "z") = obs one := by
    funext b
    by_cases e : b = "z"
    · subst b; decide +kernel
    · simp [obs,clash,one,raw,decode,sources,SelectionBenefitObservations.check,table,
        SelectionBenefitObservations.bad,SelectionBenefitObservations.active,Except.map,e]
  rw [(finishValid (clash "z") A h1 (by decide +kernel) (stopOk _ _ rfl)).1,← chosenA.1,firstRun]
  change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu (clash "z") A) _ _ _ _) =
    SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu one A) _ _ _ _)
  unfold menu
  rw [h]; rfl
end Example
end
end DarkTower.WarMachine.SelectionRunRecord
