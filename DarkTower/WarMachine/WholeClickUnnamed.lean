import DarkTower.WarMachine.WholeClickDelivered

/-!
The entry click feeds saved delivery into one field. An open unnamed row
uses the uniform prior. Eligible named alternatives take priority, with
ordinary mass and draw rules within the supported group. The scoring key
for an unnamed row is local to the menu. The actual row still starts with
the task of naming the benefit. The widened record needs its own checker.
-/
namespace DarkTower.WarMachine.WholeClickUnnamed
open WholeClick (ClickInput ClickRecord Decision)
open SelectionRunRecord
open SelectionMissionField (Row Link kind)
open SelectionBenefitUnrealised (intake Entry)
open SelectionCascadeTrial SelectionSurvivors
open DarkTower.AIF PolicyPrecision
open R20Step (Target)
open scoped Classical
noncomputable section

def entry (r : Raw) (x : Row String) : Entry String :=
  if x.kind = .none then ⟨x,.old (.old (SelectionMissionField.reason r.stated r.roster x)),[]⟩
  else SelectionBenefitUnrealised.entry r.stated r.roster x

def dispose (r : Raw) :=
  (SelectionMissionField.dispose r.pub r.roster r.stated).map fun xs => xs.map fun x => entry r x.1

def menu (r : Raw) (a : Account) :=
  let m : Menu (cs a).length (SelectionMissionEvidence.Lookup String) := SelectionRunRecord.menu r a
  { m with
    link := fun (t : Target) => if kind (intake a) t = Link.none then some ("", Sum.inr []) else m.link t
    reading := fun (k : SelectionMissionEvidence.Lookup String) => if k.2 = Sum.inr [] then some R1ThreeAxesWitness.uniform else m.reading k }

theorem unnamedCandidate (r : Raw) (x : Row String) (h : x.kind = .none)
    (openRow : SelectionMissionField.reason r.stated r.roster x = .candidate) :
    (entry r x).status = .old (.old .candidate) := by
  simp [entry,h,openRow]

theorem prior (r : Raw) (a : Account) (t : Target) (h : kind (intake a) t = .none) :
    (menu r a).link t = some ("",.inr []) ∧
    (menu r a).reading ("",.inr []) = some R1ThreeAxesWitness.uniform ∧
    SelectionR1.belowMass R1ThreeAxesWitness.uniform = 3/5 :=
  ⟨by simp [menu,h],by simp [menu],SelectionMissionReading.priorQ⟩

theorem sameScore (p : SelectionGOverCascades.SelectionPolicy) (f : Finset SelectionGOverCascades.SelectionToken)
    (e : CTauClassPreference.EndingClass) (r : Raw) :
    let b := R1ThreeAxesWitness.uniform
    SelectionBenefitScore.benefitScore p f (SelectionR1.belowMass b)
      (SelectionR1.belowMass_mem b).1 (SelectionR1.belowMass_mem b).2 e 1 r.C =
    SelectionBenefitScore.benefitScore p f (3/5) (by norm_num) (by norm_num) e 1 r.C := by
  simp [SelectionMissionReading.priorQ]

section
variable {n : ℕ} {B : Type} (m : Menu n B) (named : Fin n → Prop) (s : ℝ)
def priority : Prop := ∃ i, named i ∧ SelectionDecision.eligible m s i

def habit : Habit (Policy (Fin n) 1) :=
  ⟨fun p => if priority m named s ∧ ¬ named (p 0) then 0 else 1, fun p => by split_ifs <;> norm_num⟩

theorem ordinary (h : ¬ priority m named s) :
    habit m named s = Habit.uniform _ := by
  unfold habit Habit.uniform
  congr 1
  funext p
  simp [h]

variable [NeZero n] (ok : Admitted m) (β : PolicyTemperature)
theorem unnamed_scores_lower (hp : priority m named s) {i j : Fin n} (hi : named i) (hj : ¬ named j) :
    mass m ok (habit m named s) β j < mass m ok (habit m named s) β i := by
  let g := fun k => (ok k).choose
  have score (k) : SelectionCascadeTrial.score m k = some (.ok (g k)) := (ok k).choose_spec
  rw [taskMass _ _ _ _ g score, taskMass _ _ _ _ g score]
  unfold extendedPolicyPosterior
  let w (p : Policy (Fin n) 1) := extendedPolicyWeight β (habit m named s) (fun _ => 0) (fun l => ↑(g (l 0))) p
  have hw (p : Policy (Fin n) 1) : w p = ENNReal.ofReal ((habit m named s).weight p *
      Real.exp (-(policyPrecision β * g (p 0)))) := by
    simp [w,extendedPolicyWeight,← EReal.coe_mul,← EReal.coe_neg,EReal.exp_coe,
      ENNReal.ofReal_mul ((habit m named s).nonneg p)]
  have pos : 0 < w (fun _ => i) := by rw [hw]; simp [habit,hi,Real.exp_pos]
  apply ENNReal.div_lt_div_right
  · exact (pos.trans_le (Finset.single_le_sum (f := w) (fun _ _ => zero_le) (Finset.mem_univ _))).ne'
  · exact ENNReal.sum_ne_top.mpr fun p _ => by change w p ≠ ⊤; rw [hw]; exact ENNReal.ofReal_ne_top
  · change w (fun _ => j) < w (fun _ => i)
    rw [hw]
    simpa [habit,hp,hj] using pos

theorem namedWins (hp : priority m named s) {j : Fin n}
    (h : SelectionDecision.best m ok (habit m named s) β s j) : named j := by
  obtain ⟨i,hi,he⟩ := hp
  by_contra hn
  exact (unnamed_scores_lower m named s ok β ⟨i,hi,he⟩ hi hn).not_ge (h.2 i he)

theorem unnamedWins (hp : ¬ priority m named s) {j : Fin n} (he : SelectionDecision.eligible m s j) :
    ∃ i, ¬ named i ∧ SelectionDecision.best m ok (habit m named s) β s i := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.univ.filter (SelectionDecision.eligible m s))
    (mass m ok (habit m named s) β) ⟨j,by simp [he]⟩
  have e := (Finset.mem_filter.mp hi).2
  exact ⟨i,fun h => hp ⟨i,h,e⟩,e,fun k hk => hm k (by simp [hk])⟩

variable (k : SelectionDecision.Keying m) (d : Option SelectionDraw.Draw)
theorem namedOnly (same : ∀ i j, pick m i = pick m j → named i → named j) (hp : priority m named s) {a is tied u}
    (h : SelectionDecision.decide m k ok (habit m named s) β s d = .ok (.chosen a is tied u)) :
    ∀ j ∈ is, named j := by
  obtain ⟨_,_,_,i,hi,_,best,all⟩ := SelectionDecision.sound _ _ _ _ _ _ h
  intro j hj
  exact same i j ((all i hi).1.trans (all j hj).1.symm) (namedWins m named s ok β hp best)

theorem reach (hp : ¬ priority m named s) {j : Fin n} (he : SelectionDecision.eligible m s j)
    (field : m.field ≠ []) (draw : (SelectionDecision.drawAt
      (SelectionDecision.tied m k ok (Habit.uniform _) β s) d).isSome) :
    ∃ a is t u, SelectionDecision.decide m k ok (habit m named s) β s d =
      .ok (.chosen a is t u) ∧ ∃ i ∈ is, ¬ named i := by
  rw [ordinary _ _ _ hp]
  unfold SelectionDecision.decide
  rw [if_neg field, if_neg (not_not.mpr ⟨j,he⟩)]
  obtain ⟨⟨a,u⟩,ha⟩ := Option.isSome_iff_exists.mp draw
  rw [ha]
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (SelectionDecision.drawSound ha).1
  exact ⟨_,_,_,_,rfl,i,(SelectionDecision.members m k i i).mpr ⟨rfl,rfl⟩,
    fun hn => hp ⟨i,hn,(Finset.mem_filter.mp hi).2.1⟩⟩

end

section
open SelectionExpandedExplanation (Explanation Result chosen used)
variable (r : Raw) (a : Account) (g : ℝ)
abbrev y := expand (menu r a)
def named (j : Fin (N (menu r a))) : Prop :=
  kind (intake a) ((pairs (menu r a)).get j).2 ≠ .none
theorem sameTarget (i j : Fin (N (menu r a))) (h : pick (y r a) i = pick (y r a) j) :
    named r a i → named r a j := by
  rw [forced,forced,Option.some.injEq] at h
  unfold named
  rw [h]
  exact id

def weights := habit (y r a) (named r a) g
def outcome : Result (N (menu r a)) :=
  let w := work (menu r a) (code a)
  if r.budget < w then .error (.inr (.overBudget w r.budget))
  else receipt w r.budget (SelectionDecision.run (y r a) (keys (menu r a)) (weights r a g) r.β g r.draw)

theorem noUnnamed (hp : priority (y r a) (named r a) g) {w b alt is tied u}
    (h : outcome r a g = .ok ⟨w,b,.chosen alt is tied u⟩) :
    ∀ j ∈ is, named r a j := by
  unfold outcome at h
  dsimp only at h
  split at h
  · cases h
  unfold SelectionDecision.run at h
  split at h
  · split at h <;> cases h
  split at h
  · rename_i hn ok
    letI : NeZero (N (menu r a)) := ⟨hn⟩
    cases e : SelectionDecision.decide (y r a) (keys (menu r a)) ok (weights r a g) r.β g r.draw with
    | error err => rw [e] at h; cases h
    | ok o =>
      rw [e] at h
      cases h
      exact namedOnly _ _ _ ok _ _ _ (sameTarget r a) hp e
  · cases h

def comparison : Option (SelectionExplanation.Comparison (N (menu r a))) :=
  if work (menu r a) (code a) ≤ r.budget then
    if hn : N (menu r a) = 0 then none else if h : Admitted (y r a) then
      letI : NeZero (N (menu r a)) := ⟨hn⟩
      some ⟨List.ofFn (mass (y r a) h (weights r a g) r.β),
        Finset.univ.filter (SelectionDecision.eligible (y r a) g),
        SelectionDecision.tied (y r a) (keys (menu r a)) h (weights r a g) r.β g,
        used (outcome r a g)⟩
    else none
  else none

def alternative (j : Fin (N (menu r a))) : SelectionExpandedExplanation.Alternative String (cs a).length :=
  let u := (pairs (menu r a)).get j
  let k := kind (intake a) u.2
  let read := if k = .none then some (SelectionMissionReading.Origin.prior, (3/5:ℝ))
    else (SelectionMissionEvidence.readFor r.store (obs r) r.A r.promised
      ((SelectionMissionField.atTarget (intake a) u.2).map Row.id |>.getD "") k).toOption.map
      fun t => (t.origin,t.q)
  let parts : Option (ℝ × ℝ) := do
    let .ok _ ← score (y r a) j | none
    let c ← SelectionCascadeTrial.source (y r a) j
    let p := SelectionBenefitScore.pat ((y r a).policies j)
    let law := SelectionCascadeTrial.forecastOf (y r a) j c
    return (∑ z, CascadeEFE.klTerm (law z) (((y r a).C 0).mass () z),
      CascadeCoApplyGNovelty.expectedNovelty p c.counts c.initial 0)
  ⟨u,k,read,parts.map Prod.fst,parts.map Prod.snd,score (y r a) j,
    SelectionLumped.chanceAt (menu r a) j,SelectionLumped.label (menu r a) j,(menu r a).C⟩

def explain : Explanation String (cs a).length (N (menu r a)) :=
  let m := menu r a
  let f := m.facts
  let xs := m.field
  let supports := (code a).order.filterMap fun i => ((code a).pattern i).map fun p =>
    (i, SelectionFieldReading.support f xs p)
  let groups := (SelectionCandidateReading.profiles (code a) f xs).map fun ps =>
    (ps,(xs.filter fun c => SelectionCandidateReading.profile (code a) f c == ps).map (·.target))
  let line := fun i =>
    let p := m.policies i
    SelectionExpandedExplanation.Structural.mk i p.patterns p.steps ((survivors m i).map (·.target))
      (bestTied m i) (p.steps.any SelectionExpandedExplanation.ordered)
      (decide (SelectionRankEvidence.rankStep (SelectionMissionField.rankKey (intake a)) ∈ p.steps))
  let rows := List.ofFn line
  let o := outcome r a g
  let ranking := (chosen o).map fun t =>
    let readRank := fun j => (line ((pairs m).get j).1).rank
    let chosenRank := match o with
      | .ok ⟨_,_,.chosen _ js _ _⟩ => js.toList.any readRank
      | _ => false
    let top := (R20Step.cascadePick [SelectionRankEvidence.rankStep (SelectionMissionField.rankKey (intake a))]
      (fun t => (f t).giraffe) xs).map (·.target)
    (t, SelectionMissionField.rankKey (intake a) t, rows.any (·.rank), chosenRank, top,
      ((List.finRange (N m)).filter fun j => pick (y r a) j == top).map fun j => (j,score (y r a) j))
  let w := work m (code a)
  let orig := SelectionBoundedChoice.work (code a) f xs
  ⟨r.pub.ref,a,SelectionExplanation.counts a,supports,groups,
    if w ≤ r.budget then some rows else none,
    if w ≤ r.budget then some (List.ofFn (alternative r a)) else none,
    g,comparison r a g,o,orig,w-orig,r.budget,ranking⟩

end

def run (r : Raw) : RunRecord :=
  match dispose r with
  | .error d => .publication (evidence r) d
  | .ok a => match failure r a with
    | some c => .decoder (context r a) c
    | none => match stop r a with
      | .error d => stopped r a d
      | .ok g => .finished r.slice (ignored r a) (contributors r a) r.unread (explain r a g)

def lookup (r : Raw) (t : Target) :=
  (dispose r).toOption.bind fun a => SelectionMissionField.atTarget (intake a) t

def hand (i : ClickInput) (r : RunRecord) (t : Target) (row : Row String) : Decision :=
  let text := i.text row.id
  if h : row.kind = .set [] then .error r (.emptySet row.id)
  else match row.pin with
    | none => .error r (.missingPin row.id)
    | some pin =>
      if text.source ≠ pin ∨ text.contentHash ≠ pin.sha256 then .error r (.staleReading row.id)
      else
        let x := LifecycleStart.fromRow row text h
        let s := WholeClick.working i (LifecycleClick.resume x (i.saved row.id))
        if s.mission.entry.id ≠ row.id then .error r (.wrongSavedId row.id)
        else .work r t row x s (i.view row.id) (WholeClick.plan s (i.view row.id) (i.patterns row.id) i.fuel) (i.patterns row.id)

def decide (i : ClickInput) : Decision :=
  let z := WholeClickDelivered.ready i
  if ∀ x ∈ i.raw.roster, x.kind ≠ .none then WholeClick.decide z
  else
    let r := run z.raw
    match selected r with
    | none => .noMission r
    | some t => match lookup z.raw t with
      | none => .error r (.missingTarget t)
      | some row => hand z r t row

def click (i : ClickInput) (v : WholeClick.Reply) := WholeClick.complete (decide i) v (WholeClick.startIssue i) i.frame i.costs i.preferences i.fuel
def store' (i : ClickInput) (v : WholeClick.Reply) : WholeClick.Store :=
  WholeClick.storeAt i.saved (click i v) WholeClick.plannedLength

theorem firstAction (x : LifecycleStart.StartInput) (h : x.benefits = .none) :
    LifecycleStart.startingHole x = (LifecycleStart.row x,.nameBenefit) ∧
    WholeClick.plan (LifecycleClick.resume x none) (LifecycleClick.seen x) [] = .act (.fitRow "initial") [] [] :=
  ⟨(LifecycleStart.no_benefit_first_step x h).2,WholeClick.freshPlan x () _⟩

theorem named_field (i : ClickInput) (v : WholeClick.Reply)
    (h : ∀ x ∈ i.raw.roster, x.kind ≠ .none) :
    click i v = WholeClickDelivered.click i v ∧ store' i v = WholeClickDelivered.store' i v := by
  unfold store' click decide
  dsimp only
  rw [if_pos h]
  exact ⟨rfl,rfl⟩

namespace Example
open WholeClick.Example (raw x q v₁ v₂ replies)
open SelectionMissionField.Example (a b e pin pub)
open SelectionBenefitScore SelectionGOverCascades SelectionGOverCascades.SelectionToken
abbrev stopG := SelectionFeasibility.stop
open SelectionFeasibility (focusScore focusWins focusValue noSave)
def blockedValue := stopG + (2/3)*Real.log (2/3) + (1-2/3)*Real.log ((1-2/3)*10) - 1/4

theorem blockedWin : blockedValue < stopG := by
  obtain ⟨g,h,lo⟩ := SelectionFeasibility.freshBlocked (3/5) .focused 1 le_rfl
  rw [SelectionFeasibility.initial,SelectionFeasibility.blockedScore (by norm_num) (by norm_num)] at h
  have eq := Except.ok.inj (Option.some.inj h)
  norm_num at eq
  unfold blockedValue
  norm_num
  linarith
open SelectionBenefitRequired.Example (G)
open SelectionExpandedExplanation.Example (temp)
open CascadeCoApplyG CascadeCoApplyGNovelty CascadeEFE Proof2.ContainmentOrder
open CTauClassPreference Holes SelectionR1 SelectionGOverChains PatternThetaNovelty Proof2.CoApplicationKernel

def mixed := { raw with budget := 120 }
def onlyB := { mixed with pub := { pub with candidates := ["b"], sources := [("b",pin)] }, roster := [b] }
def after := { WholeClickDelivered.Example.emptyRaw with budget := 120 }
def both : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩,⟨b,.old (.old .candidate),[]⟩,⟨e,.old (.old .delivered),[]⟩]
def lone : Account := [⟨b,.old (.old .candidate),[]⟩]
def last : Account := [⟨WholeClickDelivered.Example.finishedA,.old (.old .delivered),["x"]⟩,
  ⟨b,.old (.old .candidate),[]⟩,⟨e,.old (.old .delivered),[]⟩]

theorem accounts : dispose mixed = .ok both ∧ dispose onlyB = .ok lone ∧ dispose after = .ok last := by
  simp only [dispose, SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    mixed,onlyB,after,WholeClickDelivered.Example.emptyRaw,WholeClickDelivered.Example.typedRaw,WholeClickDelivered.Example.finishedA,
    raw,pub,a,b,e,SelectionMissionField.Example.row,Row.id,List.map_cons,List.map_nil,
    List.insertionSort,List.foldr_cons,List.foldr_nil,List.orderedInsert,String.le_iff_toList_le]
  exact ⟨rfl,rfl,rfl⟩

theorem unnamedG (p : SelectionPolicy) (hp : p.patterns = [.findOutBeforeBuilding]) :
    benefitScore p {undetermined} (3/5) (by norm_num) (by norm_num) .focused 1 pref =
      .ok (SelectionLiveInputs.Example.stop - 1/4) := by
  let c := benefitCandidate p {undetermined} (3/5) (by norm_num) (by norm_num) .focused
  have no (i j : Fin p.patterns.length) : ¬ containmentOrder (pat p) i j := by
    have hi := i.isLt
    have hj := j.isLt
    simp [hp] at hi hj
    have eq : i = j := Fin.ext (by omega)
    exact fun h => h.1 eq
  have ac : acyclicDescent (containmentOrder (pat p)) := fun i =>
    not_reach_of_none i (no i) i
  have fr : enabledFrontier (pat p) (containmentOrder (pat p)) {undetermined} = Finset.univ := by
    ext i
    simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨by simp [pat,hp,interpret,mkPattern,CascadeTransition.guard],
      fun j _ => not_reach_of_none i (no i) j⟩
  have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction c.initial (coKernel (pat p)) (t.val + 1)) c.observation) (pref t) :=
    fun t _ d _ _ => by fin_cases t; exact positive d
  have amb (z : ProbabilityKernel Unit (Finset SelectionToken)) : CascadeEFE.ambiguity z c.observation = 0 := by
    have hz (s) : CascadeEFE.entropy (c.observation.mass s) = 0 := by
      unfold CascadeEFE.entropy; rw [Finset.sum_eq_zero, neg_zero]
      exact fun d _ => by simp only [c, benefitCandidate, finiteKernel]; split <;> simp
    simp [CascadeEFE.ambiguity, hz]
  change (match (if _ : acyclicDescent (containmentOrder (pat p)) then
      scoreWithKernel c.initial c.observation (coKernel (pat p)) 1 pref
    else Except.error .cyclicContainment) with
    | .error d => Except.error d
    | .ok g => Except.ok (g - totalNovelty (pat p) c.counts c.initial 1)) = _
  rw [dif_pos ac, scoreWithKernel, dif_pos adm]
  simp only [totalG,totalNovelty,Fin.sum_univ_one,stepG,CascadeEFE.risk,amb,add_zero]
  congr 1; apply congrArg₂ (· - ·)
  · change (∑ d, klTerm (SelectionBenefitScore.outcome p {undetermined} (3/5) (by norm_num) (by norm_num) .focused d)
      ((pref 0).mass () d)) = _
    unfold SelectionBenefitScore.outcome; simp_rw [predict]
    rw [show (Finset.univ : Finset EndingClass) = {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
    have hc : canBegin ∉ coStep (pat p) {undetermined} := by simp [coStep,pat,hp,interpret,mkPattern]
    simp only [predEnding,initialR1,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    norm_num [observedClassR1,hc,show canBegin ≠ benefitBelow by decide, pref,classKernel,classPreference,terminalPreference,klTerm,SelectionLiveInputs.Example.stop,SelectionLiveInputs.Example.stop]
    simp (disch := decide) [Finset.sum_insert, show EndingClass.notYetEvaluated ≠ .focused by decide,
      show EndingClass.notYetEvaluated ≠ .related by decide, show EndingClass.notYetEvaluated ≠ .unrelated by decide,
      show EndingClass.notYetEvaluated ≠ .stopTheLine by decide]
    norm_num
  · simp only [c,expectedNovelty,prediction,benefitCandidate,finiteKernel,initialR1,add_mul,Finset.sum_add_distrib,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [SelectionBenefitScore.frontier, fr]
    simp [novelty_11,hp]
    ring
abbrev m := menu mixed both
abbrev bOnly := menu onlyB lone
abbrev bLast := menu after last

theorem profiles : SelectionCandidateReading.profiles (code both) (SelectionMissionField.facts (intake both))
      (SelectionMissionField.field (intake both)) = [[0],[3]] := by
    rw [SelectionCandidateReading.profiles]
    rw [show (SelectionMissionField.field (intake both)).map
      (SelectionCandidateReading.profile (code both) (SelectionMissionField.facts (intake both))) =
      [[0],[3]] by decide +kernel]
    apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide)
    exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr (by simp [or_comm])

theorem shape : (cs both).map (fun c => c.units.image (·.pattern)) = [{0},{3}] := by
  rw [show cs both = SelectionCandidateReading.Example.cs by
    unfold cs SelectionCandidateReading.Example.cs SelectionCandidateReading.rows SelectionCandidateReading.raw
    rw [profiles,SelectionCandidateReading.Example.distinct]
    rfl]
  exact SelectionCandidateReading.Example.shape

theorem patterns (i : Fin (cs both).length) :
    (m.policies i).patterns = if i.val = 0 then [.onlyWhatCanStartNow] else [.findOutBeforeBuilding] := by
  have h := congrArg (fun xs => xs[i.val]?) shape
  rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt] at h
  have n : (cs both).length = 2 := by simpa using congrArg List.length shape
  have hi := i.isLt
  have e : i.val = 0 ∨ i.val = 1 := by omega
  change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code both)) ((cs both).get i) = _
  simp only [Option.map_some] at h
  have hh : ((cs both).get i).units.image (·.pattern) = if i.val = 0 then {0} else {3} := by
    rcases e with e | e <;> simp [e] at h ⊢ <;> exact h
  rw [SelectionPolicyConstruction.patterns,hh]
  rcases e with e | e <;> rw [e]
  all_goals rfl

theorem pairMixed : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1),(1,2)] := by
  have n : (cs both).length = 2 := by simpa using congrArg List.length shape
  have h (i : Fin (cs both).length) : bestTied m i = [i.val+1] := by
    have e : i.val = 0 ∨ i.val = 1 := by have hi := i.isLt; omega
    have st : (m.policies i).steps = (m.policies i).patterns.flatMap (code both).steps := rfl
    unfold bestTied survivors lastKey
    rw [st, patterns]
    rcases e with e | e <;> rw [e] <;> simp [next,code,SelectionFieldReading.Example.steps,
      SelectionStepLists.findOut,SelectionStepLists.gate,SelectionRankEvidence.rankStep,
      R20Step.applySelectionCascade,R20Step.applySelectionStep,show m.field = [⟨1,1⟩,⟨2,1⟩] from rfl,
      show (SelectionMissionField.facts (intake both) 1).giraffe.status = .ready from rfl,show (SelectionMissionField.facts (intake both) 2).giraffe.status = .undetermined from rfl,
      show (facts m 1).status = .ready from rfl,show (facts m 2).status = .undetermined from rfl,
      R20Step.GiraffeFacts.ready,Finset.sort_singleton,List.insertionSort]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs both).length).flatMap (fun i => [(i.val,i.val+1)]) = _
  rw [n]
  rfl

theorem onePair (r : Raw) (a : Account) (h : (menu r a).field = [⟨1,1⟩])
    (hu : (facts (menu r a) 1).status = .undetermined)
    (hs : (cs a).map (fun c => c.units.image (·.pattern)) = [{3}]) :
    (pairs (menu r a)).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs a).length = 1 := by simpa using congrArg List.length hs
  have t (i : Fin (cs a).length) : bestTied (menu r a) i = [1] := by
    have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern)) (List.get_mem (cs a) i)
    rw [hs,List.mem_singleton] at e
    have st : ((menu r a).policies i).steps = SelectionStepLists.findOut (facts (menu r a))
         (SelectionMissionField.rankKey (intake a)) := by
      change ((SelectionPolicyConstruction.patterns (SelectionStepLists.base (code a)) ((cs a).get i)).flatMap _) = _
      rw [SelectionPolicyConstruction.patterns,e]
      rfl
    unfold bestTied survivors lastKey
    rw [st,h]
    simp [next,SelectionStepLists.findOut,SelectionStepLists.gate,SelectionRankEvidence.rankStep,R20Step.applySelectionCascade,R20Step.applySelectionStep,
      hu,Finset.sort_singleton,List.insertionSort]
  simp only [pairs,t, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs a).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem pairLone : (pairs bOnly).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  onePair _ _ rfl rfl (by decide +kernel)

theorem pairLast : (pairs bLast).map (fun z => (z.1.val,z.2)) = [(0,1)] :=
  onePair _ _ rfl rfl (by decide +kernel)

theorem costs : work m (code both) = 120 ∧ work bOnly (code lone) = 39 ∧ work bLast (code last) = 39 := by
  constructor
  · rw [SelectionRunRecord.Example.workEq, work, show (pairs m).length = 2 by simpa using congrArg List.length pairMixed]
    unfold SelectionBoundedChoice.work SelectionCandidateReading.work
    have hp : SelectionCandidateReading.profiles SelectionFieldReading.Example.code m.facts m.field = [[0],[3]] := profiles
    rw [SelectionCandidateReading.constructionWork,hp,SelectionCandidateReading.rows,SelectionCandidateReading.raw,hp,
      show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel,
      show m.field.length = 2 from rfl]
    decide +kernel
  constructor
  · rw [SelectionRunRecord.Example.workEq,work,show (pairs bOnly).length = 1 by simpa using congrArg List.length pairLone]
    decide +kernel
  · rw [SelectionRunRecord.Example.workEq,work,show (pairs bLast).length = 1 by simpa using congrArg List.length pairLast]
    decide +kernel

theorem scoreB (r : Raw) (a : Account) (j : Fin (N (menu r a))) (t : Target)
    (ht : ((pairs (menu r a)).get j).2 = t) (hk : kind (intake a) t = .none)
    (hf : initialTokens ((menu r a).facts t) = {undetermined})
    (hp : ((menu r a).policies ((pairs (menu r a)).get j).1).patterns = [.findOutBeforeBuilding])
    (hc : r.C = SelectionFeasibility.preference) (he : pickEnding r.focus (numbered r a) (some ⟨t,0⟩) = .focused)
    (fresh : (menu r a).feasible t = SelectionFeasibility.fromSave (V := Unit) none) :
    score (y r a) j = some (.ok (blockedValue)) := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  dsimp only
  rw [ht,show (menu r a).link t = some ("",.inr []) from (prior r a t hk).1]
  dsimp only
  rw [(prior r a t hk).2.1,hf,show pickEnding (menu r a).focus (menu r a).rel (some ⟨t,0⟩) = _ from he,show (menu r a).C = _ from hc,fresh,noSave]
  have form : SelectionLumped.shape ((menu r a).policies ((pairs (menu r a)).get j).1) {undetermined}
      .focused (belowMass R1ThreeAxesWitness.uniform) = some (3/5,.focused,false,1) := by
    let p := (menu r a).policies ((pairs (menu r a)).get j).1
    have ph : p.patterns = [.findOutBeforeBuilding] := hp
    have fire : SelectionLumped.firing p {undetermined} = Finset.univ := by
      ext i
      simp [SelectionLumped.firing,SelectionBenefitScore.pat,ph,interpret,mkPattern,CascadeTransition.guard]
    change SelectionLumped.shape p _ _ _ = _
    simp [SelectionLumped.shape,fire,ph,SelectionBenefitScore.pat,interpret,mkPattern,SelectionMissionReading.priorQ]
  rw [Option.bind_some,form]
  change SelectionFeasibility.score SelectionFeasibility.preference (2/3) (3/5) .focused false 1 = _
  rw [SelectionFeasibility.blockedScore (by norm_num) (by norm_num)]
  simp [blockedValue]

theorem scoreWith (os : String → Bool) (v : R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
    (read : (menu {mixed with pending := os} both).reading ("a",.inl "x") = some v)
    (lo : 0 < belowMass v) (hi : belowMass v < 1)
    (j : Fin (N (menu {mixed with pending := os} both))) : score (y {mixed with pending := os} both) j =
    some (.ok (if ((pairs (menu {mixed with pending := os} both)).get j).2 = 1 then focusScore (belowMass v) else blockedValue)) := by
  let m := menu {mixed with pending := os} both
  change score (expand m) j = some (.ok (if ((pairs m).get j).2 = 1 then _ else _))
  have pat (i : Fin (cs both).length) : (m.policies i).patterns = if i.val = 0 then [.onlyWhatCanStartNow] else [.findOutBeforeBuilding] := patterns i
  have h := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs m) j)
  have pair : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1),(1,2)] := pairMixed
  rw [pair,List.mem_cons,List.mem_singleton] at h
  rcases h with h | h
  · have ht := (Prod.mk.inj h).2
    rw [if_pos ht,SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
    dsimp only
    rw [ht,show m.link 1 = some ("a",.inl "x") from rfl]
    dsimp only
    rw [show m.reading ("a",.inl "x") = some v from read,
      show m.policies ((pairs m).get j).1 = policy from by
        have e := pat ((pairs m).get j).1
        rw [if_pos (Prod.mk.inj h).1] at e
        change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code both)) ((cs both).get ((pairs m).get j).1) = _ at e
        change SelectionPolicy.mk _ _ = policy
        rw [e]; rfl]
    change SelectionFeasibility.score SelectionFeasibility.preference (SelectionFeasibility.fromSave (V := Unit) none).val (belowMass v) .focused true 1 = _
    rw [noSave]
    exact focusValue _ lo hi
  · rw [if_neg (by rw [(Prod.mk.inj h).2]; decide)]
    exact scoreB {mixed with pending := os} both j 2 (Prod.mk.inj h).2 rfl rfl (by rw [pat,if_neg (by rw [(Prod.mk.inj h).1]; decide)]) rfl rfl rfl

theorem scoreMixed (j : Fin (N m)) : score (y mixed both) j =
    some (.ok (if ((pairs m).get j).2 = 1 then focusScore (3/5) else blockedValue)) := by
  simpa only [SelectionMissionReading.priorQ,SelectionBenefitRequired.Example.G] using
    scoreWith mixed.pending R1ThreeAxesWitness.uniform rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num) j

theorem scoreOne (r : Raw) (a : Account) (h : (pairs (menu r a)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (hk : kind (intake a) 1 = .none) (hf : initialTokens ((menu r a).facts 1) = {undetermined})
    (hs : (cs a).map (fun c => c.units.image (·.pattern)) = [{3}])
    (hc : r.C = SelectionFeasibility.preference) (he : pickEnding r.focus (numbered r a) (some ⟨1,0⟩) = .focused)
    (fresh : (menu r a).feasible 1 = SelectionFeasibility.fromSave (V := Unit) none)
    (j : Fin (N (menu r a))) : score (y r a) j = some (.ok (blockedValue)) := by
  have t := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs (menu r a)) j)
  rw [h,List.mem_singleton] at t
  apply scoreB r a j 1 (Prod.mk.inj t).2 hk hf _ hc he fresh
  have e := List.mem_map_of_mem (f := fun c => c.units.image (·.pattern))
    (List.get_mem (cs a) ((pairs (menu r a)).get j).1)
  rw [hs,List.mem_singleton] at e
  change SelectionPolicyConstruction.patterns (SelectionStepLists.base (code a)) _ = _
  rw [SelectionPolicyConstruction.patterns,e]
  rfl

theorem selects (r : Raw) (a : Account) (h : dispose r = .ok a) (hf : failure r a = none)
    (hc : r.C = SelectionFeasibility.preference) (hw : work (menu r a) (code a) ≤ r.budget) (field : (y r a).field ≠ [])
    [NeZero (N (menu r a))] (ok : Admitted (y r a)) (j : Fin (N (menu r a)))
    (best : SelectionDecision.best (y r a) ok (weights r a stopG) r.β stopG j)
    (unique : ∀ i, i ≠ j → ¬ SelectionDecision.best (y r a) ok (weights r a stopG) r.β stopG i) :
    selected (run r) = some ((pairs (menu r a)).get j).2 ∧ WholeClick.Example.used (run r) = none := by
  have n := NeZero.ne (N (menu r a))
  have tie : SelectionDecision.tied (y r a) (keys (menu r a)) ok (weights r a stopG) r.β stopG =
      {SelectionDecision.key (y r a) (keys (menu r a)) j} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,best⟩,rfl⟩
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      by_cases e : i = j
      · rw [e]
      · exact (unique i e (Finset.mem_filter.mp hi).2).elim
  simp only [run,h,hf,show stop r a = .ok stopG from by rw [stop,hc]; exact (SelectionFeasibility.stops _).1]
  change SelectionExpandedExplanation.chosen (outcome r a stopG) = _ ∧ SelectionExpandedExplanation.used (outcome r a stopG) = _
  rw [outcome,if_neg (not_lt.mpr hw),SelectionDecision.run,dif_neg n,dif_pos ok,SelectionDecision.decide,
    if_neg field,if_neg (not_not.mpr ⟨j,best.1⟩),tie]
  simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionExpandedExplanation.used,SelectionDecision.key,forced]

theorem originalBudget : outcome raw both stopG = .error (.inr (.overBudget 120 39)) := by
  have hw : work (menu raw both) (code both) = 120 := costs.1
  unfold outcome
  dsimp only
  rw [hw,if_pos (show raw.budget < 120 by decide)]
  rfl

theorem mixedChoice (os : String → Bool) (g : ℝ) (lower : g < stopG)
    (scores : ∀ j : Fin (N (menu {mixed with pending := os} both)), score (y {mixed with pending := os} both) j =
      some (.ok (if ((pairs (menu {mixed with pending := os} both)).get j).2 = 1 then g else blockedValue))) :
    selected (run {mixed with pending := os}) = some 1 ∧ WholeClick.Example.used (run {mixed with pending := os}) = none := by
  let mixed := {mixed with pending := os}
  let m := menu mixed both
  have pair : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1),(1,2)] := pairMixed
  have n : N m = 2 := by simpa using congrArg List.length pair
  letI : NeZero (N m) := ⟨by omega⟩
  let j : Fin (N m) := ⟨0,by omega⟩
  have ht (i : Fin (N m)) : ((pairs m).get i).2 = i.val + 1 := by
    have e := congrArg (fun xs => xs[i.val]?) pair
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
    have hi := i.isLt
    have z : i.val = 0 ∨ i.val = 1 := by omega
    rcases z with z | z <;> simp [z] at e ⊢ <;> exact e.2
  have ok : Admitted (y mixed both) := fun i => ⟨_,scores i⟩
  have win : SelectionDecision.eligible (y mixed both) stopG j := by
    refine ⟨by rw [forced]; rfl, g, ?_,lower⟩
    have sj : score (y mixed both) j = some (.ok (if ((pairs m).get j).2 = 1 then g else blockedValue)) := scores j
    rw [sj,if_pos (ht j)]
  have pos : priority (y mixed both) (named mixed both) stopG := ⟨j,by rw [named,ht j]; change kind (intake both) 1 ≠ .none; decide +kernel,win⟩
  have eq (i) (hi : named mixed both i) : i = j := by
    unfold named at hi
    rw [ht i] at hi
    apply Fin.ext
    change i.val = 0
    by_contra he
    have hi₀ : i.val < N m := i.isLt
    rw [show i.val = 1 by omega] at hi
    exact hi rfl
  have best : SelectionDecision.best (y mixed both) ok (weights mixed both stopG) mixed.β stopG j :=
    ⟨win,fun i _ => by
      by_cases hi : named mixed both i
      · rw [eq i hi]
      · exact (unnamed_scores_lower _ _ _ ok mixed.β pos pos.choose_spec.1 hi).le.trans
          (by rw [eq _ pos.choose_spec.1]; exact le_rfl)⟩
  have result := selects mixed both accounts.1 (show failure Example.mixed both = none by decide +kernel) rfl costs.1.le
    (List.cons_ne_nil _ _) ok j best (fun i ne h => ne (eq i (namedWins _ _ _ ok _ pos h)))
  rw [ht j] at result
  exact result

theorem resultMixed : selected (run mixed) = some 1 ∧ WholeClick.Example.used (run mixed) = none :=
  mixedChoice _ _ (focusWins (3/5) le_rfl (by norm_num)) scoreMixed

def mixedAfter := {mixed with pending := WholeClickDelivered.Example.typedRaw.pending}
theorem resultAfter : selected (run mixedAfter) = some 1 := by
  refine (mixedChoice _ _ (focusWins (5/7) (by norm_num) le_rfl) ?_).1
  intro j
  rw [← SelectionMissionReading.pendingQ]
  refine scoreWith _ _ ?_ (by rw [SelectionMissionReading.pendingQ]; norm_num) (by rw [SelectionMissionReading.pendingQ]; norm_num) _
  exact SelectionMissionEvidence.singlePending _ _ _ _ _ (by decide +kernel) rfl rfl

theorem resultOne (r : Raw) (a : Account) (h : dispose r = .ok a) (hf : failure r a = none)
    (hc : r.C = SelectionFeasibility.preference) (hw : work (menu r a) (code a) ≤ r.budget) (field : (y r a).field ≠ [])
    (p : (pairs (menu r a)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (s : ∀ j, score (y r a) j = some (.ok (blockedValue))) :
    selected (run r) = some 1 ∧ WholeClick.Example.used (run r) = none := by
  have n : N (menu r a) = 1 := by simpa using congrArg List.length p
  letI : NeZero (N (menu r a)) := ⟨by omega⟩
  let j : Fin (N (menu r a)) := ⟨0,by omega⟩
  have eq (i : Fin (N (menu r a))) : i = j := by apply Fin.ext; change i.val = 0; omega
  have ok : Admitted (y r a) := fun i => ⟨_,s i⟩
  have win : SelectionDecision.eligible (y r a) stopG j :=
    ⟨by rw [forced]; rfl,_,s j,blockedWin⟩
  have result := selects r a h hf hc hw field ok j ⟨win,fun i _ => by rw [eq i]⟩
    (fun i ne _ => ne (eq i))
  have t := List.mem_map_of_mem (f := fun z => (z.1.val,z.2)) (List.get_mem (pairs (menu r a)) j)
  rw [p,List.mem_singleton] at t
  rw [(Prod.mk.inj t).2] at result
  exact result

theorem resultLone : selected (run onlyB) = some 1 ∧ WholeClick.Example.used (run onlyB) = none :=
  resultOne _ _ accounts.2.1 (by decide +kernel) rfl (costs.2.1.trans_le (by decide)) (List.cons_ne_nil _ _)
    pairLone (scoreOne _ _ pairLone rfl rfl (by decide +kernel) rfl rfl rfl)

theorem resultLast : selected (run after) = some 1 ∧ WholeClick.Example.used (run after) = none :=
  resultOne _ _ accounts.2.2 (by decide +kernel) rfl (costs.2.2.trans_le (by decide)) (List.cons_ne_nil _ _)
    pairLast (scoreOne _ _ pairLast rfl rfl (by decide +kernel) rfl rfl rfl)

def i1 := { WholeClick.Example.i₁ with raw := mixed }
def i2 := { i1 with saved := WholeClick.storeAt i1.saved (click i1 replies) 2 }
def i3 := { i1 with saved := store' i1 replies }
def alone := { i1 with raw := onlyB }
def xb := LifecycleStart.fromRow b (i1.text "b") (by decide)
def name := "The benefit is a reproducible check"
def v : LifecycleClick.Verdict := LifecycleClick.proposal xb name .adequate

theorem step (i : ClickInput) (r : Raw) (t : Target) (row : Row String) (z : LifecycleStart.StartInput)
    (s : LifecycleClick.Saved) (hu : ¬ ∀ x ∈ i.raw.roster, x.kind ≠ .none)
    (hr : (WholeClickDelivered.ready i).raw = r) (ht : selected (run r) = some t)
    (hl : lookup r t = some row) (h : row.kind ≠ .set []) (hp : row.pin = some pin)
    (hx : LifecycleStart.fromRow row (i.text row.id) h = z) (text : i.text row.id = ⟨pin,pin.sha256,"receipt"⟩)
    (hs : WholeClick.working i (LifecycleClick.resume z (i.saved row.id)) = s) (id : s.mission.entry.id = row.id) :
    decide i = .work (run r) t row z s (i.view row.id) (WholeClick.plan s (i.view row.id) (i.patterns row.id) i.fuel) (i.patterns row.id) := by
  unfold decide
  dsimp only
  rw [if_neg hu,hr,ht]
  simp only [hl, hand, dif_neg h, hp, show (WholeClickDelivered.ready i).text row.id = i.text row.id from rfl,
    show (WholeClickDelivered.ready i).saved row.id = i.saved row.id from rfl,
    show (WholeClickDelivered.ready i).view row.id = i.view row.id from rfl, hx]
  rw [if_neg (show ¬ ((i.text row.id).source ≠ pin ∨ (i.text row.id).contentHash ≠ pin.sha256) from by simp [text]),show WholeClick.working (WholeClickDelivered.ready i) (LifecycleClick.resume z (i.saved row.id)) = s from hs,if_neg (not_not.mpr id)]
  rfl

theorem fixture_click1 :
    click i1 replies = .work (run mixed) "a" (.act (.fitRow "initial") [] [])
      (WholeClick.drive replies WholeClick.plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)) ∧
    i2.saved = WholeClick.Example.i₂.saved := by
  have d := step i1 mixed 1 a x (LifecycleClick.resume x none)
    (by intro h; exact h b (by simp [i1,mixed,raw]) rfl)
    (WholeClickDelivered.feed_none _) resultMixed.1 (by simp [lookup,accounts.1]; rfl)
    (by decide) rfl rfl rfl rfl rfl
  have c : click i1 replies = .work (run mixed) "a" (.act (.fitRow "initial") [] [])
      (WholeClick.drive replies WholeClick.plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)) := by
    rw [click,d,show i1.view a.id = LifecycleClick.seen x from rfl,show i1.patterns a.id = [] from rfl,show i1.fuel = none from rfl,WholeClick.Example.freshFit]
    simp only [WholeClick.complete,show WholeClick.startIssue i1 a.id = some .noList from rfl]
    rw [← WholeClick.driveIssue replies WholeClick.plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)]
    rfl
  refine ⟨c,?_⟩
  have h := WholeClick.Example.fixture_click1.2.1
  rw [WholeClick.click,WholeClick.Example.i₁,WholeClick.Example.handoff _ rfl (LifecycleClick.resume x none) rfl rfl,
    WholeClick.complete,show WholeClick.Example.fixtureView "a" = LifecycleClick.seen x from rfl,WholeClick.Example.freshFit] at h
  change WholeClick.storeAt i1.saved (click i1 replies) 2 = _
  rw [c]; exact h

theorem fixture_click2 : i3.saved = WholeClick.Example.i₃.saved := by
  have h := WholeClick.Example.fixture_click1.2.2
  rw [WholeClick.store',WholeClick.click,WholeClick.Example.i₁,WholeClick.Example.handoff _ rfl (LifecycleClick.resume x none) rfl rfl,
    WholeClick.complete,show WholeClick.Example.fixtureView "a" = LifecycleClick.seen x from rfl,
    WholeClick.Example.freshFit] at h
  change store' i1 replies = _
  rw [store',fixture_click1.1]; exact h

def naming : WholeClick.Reply := fun _ _ a =>
  if a = .fitRow "initial" then LifecycleClick.fitReply xb name else v
def firstMove : ClickRecord → Option WholeClick.Move
  | .work _ _ _ t => t.moves.head?
  | _ => none

theorem unnamed_today (i : ClickInput) (r : Raw) (full : i.fuel = none) (frame : i.frame = none) (base : i.costs = LifecycleCostLearning.initial)
    (book : i.preferences = LifecyclePreferenceTable.initial) (hu : ¬ ∀ x ∈ i.raw.roster, x.kind ≠ .none)
    (hr : (WholeClickDelivered.ready i).raw = r) (ht : selected (run r) = some 1)
    (hl : lookup r 1 = some b) (hs : i.saved "b" = none)
    (text : i.text "b" = ⟨pin,pin.sha256,"receipt"⟩)
    (library : i.view b.id = LifecycleClick.seen xb) :
    firstMove (click i naming) = some ⟨.fitRow "initial",LifecycleClick.fitReply xb name,(LifecycleClick.resume xb none),
      LifecycleClick.fitted xb name,[],[],none,none,none,none⟩ ∧
    LifecycleStart.startingHole xb = (LifecycleStart.row xb,.nameBenefit) ∧
    (LifecycleClick.first xb name).mission.entry.link = none ∧
    (LifecycleClick.first xb name).mission.rows =
      [{ LifecycleStart.row xb with hole := { (LifecycleStart.row xb).hole with typing := .typed name } }] ∧
    (LifecycleClick.first xb name).trail.length = 2 := by
  have t := LifecycleClick.run_two xb name
  have d := step i r 1 b xb (LifecycleClick.resume xb none) hu hr ht hl (by decide) rfl
    (by rw [show b.id = "b" from rfl,text]; rfl) text (by rw [show b.id = "b" from rfl,hs,WholeClick.working,base,book]; rfl) rfl
  refine ⟨?_,(LifecycleStart.no_benefit_first_step xb rfl).2,?_⟩
  · have chosen : WholeClick.plan (LifecycleClick.resume xb none) (LifecycleClick.seen xb) (i.patterns b.id) =
        .act (.fitRow "initial") [] [] := WholeClick.freshPlan xb () _ _
    rw [click,d,library,full,chosen]
    have eq : LifecycleClick.apply (LifecycleClick.seen xb) (LifecycleClick.resume xb none)
        (.fitRow "initial") (LifecycleClick.fitReply xb name) = LifecycleClick.fitted xb name := by
      rw [LifecycleClick.fitted,LifecycleClick.click,t.1.1]
    simp only [WholeClick.complete,firstMove,frame,base,book,show WholeClick.plannedLength = 4 from rfl,
      WholeClick.driveStepDefault,WholeClick.performed,chosen,naming,if_true,WholeClick.step,SituatedMove.step,eq]
    rfl
  · rw [t.2.1]; exact ⟨rfl,rfl,rfl⟩

theorem fixture_click3 : firstMove (click i3 naming) = some
    ⟨.fitRow "initial",LifecycleClick.fitReply xb name,LifecycleClick.resume xb none,LifecycleClick.fitted xb name,[],[],none,none,none,none⟩ := by
  have hr : (WholeClickDelivered.ready i3).raw = after := by
    change WholeClickDelivered.feed i3.saved mixed = _
    rw [fixture_click2]
    exact congrArg (fun r : Raw => {r with budget := 120}) WholeClickDelivered.Example.feed3
  exact (unnamed_today i3 after rfl rfl rfl rfl (by intro h; exact h b (by simp [i3,i1,mixed,raw]) rfl) hr resultLast.1
    (by simp [lookup,accounts.2.2]; rfl)
    (by rw [fixture_click2,WholeClickDelivered.Example.saved2,WholeClickDelivered.Example.saved1]
        simp [WholeClick.Example.i₁,WholeClick.Example.input3]) rfl rfl).1

theorem only_b : firstMove (click alone naming) = some
    ⟨.fitRow "initial",LifecycleClick.fitReply xb name,LifecycleClick.resume xb none,LifecycleClick.fitted xb name,[],[],none,none,none,none⟩ :=
  (unnamed_today alone onlyB rfl rfl rfl rfl (by intro h; exact h b (by simp [alone,onlyB]) rfl)
    (by change WholeClickDelivered.feed (fun _ => none) onlyB = _; rw [WholeClickDelivered.feed_none]; rfl) resultLone.1 (by simp [lookup,accounts.2.1]; rfl) rfl rfl rfl).1

end Example
end
end DarkTower.WarMachine.WholeClickUnnamed
