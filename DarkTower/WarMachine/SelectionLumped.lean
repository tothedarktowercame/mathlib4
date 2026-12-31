import DarkTower.WarMachine.SelectionSurvivors

/-!
For the five selection patterns there are no containment edges. A class
needs just q, the ending, the canBegin bit and the number of enabled
occurrences. Missing readings share a separate class. Grouping uses an
explicit equality test for the reading carrier. The decision retains the
original indices and keys, and compares individual masses as in unit 5.
-/
namespace DarkTower.WarMachine.SelectionLumped
open SelectionSurvivors SelectionCascadeTrial SelectionGOverCascades SelectionToken
open SelectionR1
open SelectionBenefitScore (pat benefitScore benefitCandidate outcome predict)
open SelectionGOverChains CTauClassPreference
open CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty Proof2.ContainmentOrder
open Proof2.CoApplicationKernel Holes DarkTower.AIF PolicyPrecision
open scoped Classical
noncomputable section

abbrev Key := Option (ℝ × EndingClass × Bool × ℕ)
def firing (p : SelectionPolicy) (s : Finset SelectionToken) :=
  Finset.univ.filter fun i => CascadeTransition.guard (pat p i) s
def shape (p : SelectionPolicy) (s : Finset SelectionToken) (e : EndingClass) (q : ℝ) : Key :=
  let f := firing p s
  some (q,e,decide (canBegin ∈ s ∪ f.biUnion (fun i => (pat p i).produces)),f.card)
def predictMass (q : ℝ) (e : EndingClass) (b : Bool) (d : EndingClass) :=
  if b then (if e = d then q else 0) + (if .unrelated = d then 1-q else 0)
  else if .notYetEvaluated = d then (1:ℝ) else 0
def termsOf (k : Key) := k.map fun (q,e,b,n) => (predictMass q e b, n * (1/4:ℝ))
def assess (C : Fin 1 → ProbabilityKernel Unit EndingClass) :
    Option ((EndingClass → ℝ) × ℝ) → SelectionMissionChoice.Score
  | none => none
  | some (P,nov) =>
    if ∀ d, P d ≠ 0 → 0 < (C 0).mass () d then
      some (.ok ((∑ d, klTerm (P d) ((C 0).mass () d)) - nov))
    else some (.error .inadmissibleRisk)
def evaluate (C : Fin 1 → ProbabilityKernel Unit EndingClass) (k : Key) := assess C (termsOf k)

theorem formula (p : SelectionPolicy) (s : Finset SelectionToken) (hb : benefitBelow ∉ s)
    (e : EndingClass) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (C : Fin 1 → ProbabilityKernel Unit EndingClass) :
    some (benefitScore p s q lo hi e 1 C) = evaluate C (shape p s e q) := by
  have no (i j) : ¬ containmentOrder (pat p) i j := by
    intro h
    have dis (x y : SelectionPattern) : ¬ ((interpret x).produces ∩ (interpret y).consumes).Nonempty := by
      cases x <;> cases y <;> decide
    exact dis _ _ h.2
  have ac : acyclicDescent (containmentOrder (pat p)) :=
    fun i => not_reach_of_none i (no i) i
  have fr : enabledFrontier (pat p) (containmentOrder (pat p)) s = firing p s := by
    ext i
    simp [enabledFrontier,firing,show ∀ j, ¬ Reach (containmentOrder (pat p)) i j from
      fun j => not_reach_of_none i (no i) j]
  let c := benefitCandidate p s q lo hi e
  let P := push (prediction c.initial (coKernel (pat p)) 1) c.observation
  let b := decide (canBegin ∈ coStep (pat p) s)
  have law (d) : P.mass () d = predictMass q e b d := by
    change outcome p s q lo hi e d = _
    rw [outcome,predict]
    have hn : benefitBelow ∉ coStep (pat p) s := by
      simp [coStep,hb,pat]
      exact fun i _ => (benefitBelow_inert _).2.2
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : canBegin ∈ coStep (pat p) s <;>
      simp [observedClassR1,predictMass,b,h,hn,show canBegin ≠ benefitBelow by decide]
    all_goals split_ifs <;> ring
  have nov : expectedNovelty (pat p) c.counts c.initial 0 = (firing p s).card * (1/4:ℝ) := by
    simp only [expectedNovelty,prediction,c,benefitCandidate,finiteKernel,initialR1,add_mul,
      Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [SelectionBenefitScore.frontier,fr]
    simp [novelty_11]; ring
  have amb (a : ProbabilityKernel Unit (Finset SelectionToken)) : CascadeEFE.ambiguity a c.observation = 0 := by
    have hz (t) : CascadeEFE.entropy (c.observation.mass t) = 0 := by
      unfold CascadeEFE.entropy; rw [Finset.sum_eq_zero,neg_zero]
      exact fun d _ => by simp only [c,benefitCandidate,finiteKernel]; split <;> simp
    simp [CascadeEFE.ambiguity,hz]
  have adm : (∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction c.initial (coKernel (pat p)) (t.val+1)) c.observation) (C t)) ↔
      ∀ d, predictMass q e b d ≠ 0 → 0 < (C 0).mass () d := by
    rw [Fin.forall_fin_one]
    change PreferenceRiskSeparation.riskAdmissible P (C 0) ↔ _
    simp [PreferenceRiskSeparation.riskAdmissible,show P.support () = Finset.univ.toList from rfl,law]
  change some (scoreCascadeCoN c 1 C) = _
  simp only [scoreCascadeCoN,scoreCascadeCo,show c.patterns = some (pat p) from rfl,
    dif_pos ac,scoreWithKernel,shape,evaluate,termsOf,Option.map_some,assess]
  have eb : decide (canBegin ∈ s ∪ (firing p s).biUnion (fun i => (pat p i).produces)) = b := by
    simp [b,coStep,fr]
  rw [eb]
  by_cases h : ∀ d, predictMass q e b d ≠ 0 → 0 < (C 0).mass () d
  · rw [dif_pos (adm.mpr h),if_pos h]
    simp only [totalG,totalNovelty,Fin.sum_univ_one,Fin.val_zero,zero_add,stepG,CascadeEFE.risk,amb,add_zero,nov]
    simp_rw [show ∀ d, (push (prediction c.initial (coKernel (pat p)) 1) c.observation).mass () d =
        predictMass q e b d from law]
  · rw [dif_neg (mt adm.mp h),if_neg h]

variable {n : ℕ} {B : Type} (m : Menu n B)
abbrev I := Fin (N m)
def label (i : I m) : Key :=
  let (r,t) := (pairs m).get i
  let f := shape (m.policies r) (initialTokens (m.facts t)) (pickEnding m.focus m.rel (some ⟨t,0⟩))
  match m.link t with
  | none => f 1
  | some l => (m.reading l).bind fun b => f (belowMass b)

theorem scoredBy (i : I m) : score (expand m) i = evaluate m.C (label m i) := by
  rw [score,scoreAt]
  simp only [atTarget,SelectionCascadeScores.scorePolicy,targetPolicy,R20Step.cascadePick,
    R20Step.applySelectionCascade,R20Step.applySelectionStep,label,List.foldl_cons,List.foldl_nil,
    List.filter_cons,List.filter_nil,decide_true,ite_true,List.head?_cons,Option.map_some,Option.bind_some,Option.elim_some]
  have hb (t) : benefitBelow ∉ initialTokens (m.facts t) := by
    simp [initialTokens,apply_ite (fun x : Finset SelectionToken => benefitBelow ∈ x)]
  cases h : m.link ((pairs m).get i).2 with
  | none => exact formula _ _ (hb _) _ _ zero_le_one le_rfl _
  | some l =>
    simp only [Option.bind]
    cases m.reading l with
    | none => rfl
    | some b => exact formula _ _ (hb _) _ _ (belowMass_mem b).1 (belowMass_mem b).2 _

theorem sameTerms (i j : I m) (h : termsOf (label m i) = termsOf (label m j)) :
    score (expand m) i = score (expand m) j := by
  rw [scoredBy,scoredBy,evaluate,evaluate,h]

theorem sameScore (i j : I m) (h : label m i = label m j) : score (expand m) i = score (expand m) j :=
  sameTerms m i j (congrArg termsOf h)

def classes {K : Type} [DecidableEq K] (f : Fin n → K) := Finset.univ.image f
def members {K : Type} [DecidableEq K] (f : Fin n → K) (k : K) := Finset.univ.filter fun i => f i = k
def size {K : Type} [DecidableEq K] (f : Fin n → K) (k : K) := (members f k).card

theorem partition {K : Type} [DecidableEq K] (f : Fin n → K) (i : Fin n) (k : K) :
    i ∈ members f k ↔ f i = k := by simp [members]

theorem regroup {K R : Type} [DecidableEq K] [AddCommMonoid R] (f : Fin n → K) (v : K → R) :
    (∑ i, v (f i)) = ∑ k ∈ classes f, size f k • v k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := classes f)
    (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold size members
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => congrArg v (Finset.mem_filter.mp hi).2

def weight (β : PolicyTemperature) (g : ℝ) : ENNReal := ENNReal.ofReal (Real.exp (-g/β.beta))
def value (s : SelectionMissionChoice.Score) := (s.bind Except.toOption).getD 0
def g (k : Key) := value (evaluate m.C k)
def Z (β : PolicyTemperature) := ∑ k ∈ classes (label m), size (label m) k • weight β (g m k)
def share (β : PolicyTemperature) (k : Key) := weight β (g m k) / Z m β

variable (h : Admitted (expand m)) (β : PolicyTemperature)
include h
theorem valid (i : I m) : score (expand m) i = some (.ok (g m (label m i))) := by
  obtain ⟨v,hv⟩ := h i
  rw [scoredBy] at hv
  simp [scoredBy,g,hv,value,Except.toOption]

variable [NeZero (N m)]
theorem lumpedMass (i : I m) :
    mass (expand m) h (Habit.uniform _) β i = share m β (label m i) := by
  rw [taskMass _ _ _ _ _ (valid m h)]
  unfold extendedPolicyPosterior share Z
  have hw (π : Policy (I m) 1) :
      extendedPolicyWeight β (Habit.uniform _) (fun _ => 0) (fun p => ↑(g m (label m (p 0)))) π =
        weight β (g m (label m (π 0))) := by
    simp [extendedPolicyWeight,Habit.uniform,← EReal.coe_mul,← EReal.coe_neg,EReal.exp_coe,
      weight,policyPrecision,div_eq_mul_inv,mul_comm]
  simp_rw [hw]
  congr 1
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (I m)) (fun p => weight β (g m (label m (p 0))))
    (fun j => weight β (g m (label m j))) (fun _ => rfl)).trans (regroup (label m) (fun k => weight β (g m k)))

theorem classMass (k : Key) :
    (∑ i ∈ members (label m) k, mass (expand m) h (Habit.uniform _) β i) =
      size (label m) k • share m β k := by
  unfold size
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [lumpedMass,(partition _ _ _).mp hi]

theorem prefers (i j : I m) :
    mass (expand m) h (Habit.uniform _) β j ≤ mass (expand m) h (Habit.uniform _) β i ↔
      g m (label m i) ≤ g m (label m j) := by
  have lt {i j : I m} (a : g m (label m i) < g m (label m j)) :=
    massLt _ h (Habit.uniform _) β _ (valid m h) (fun _ => rfl) one_pos a
  refine ⟨fun a => le_of_not_gt fun b => (lt b).not_ge a,fun a => ?_⟩
  rcases a.eq_or_lt with e|e
  · rw [lumpedMass,lumpedMass,share,share,e]
  · exact (lt e).le

omit [NeZero (N m)] in
theorem good (s : ℝ) (i : I m) : SelectionDecision.eligible (expand m) s i ↔ g m (label m i) < s := by
  simp [SelectionDecision.eligible,forced,valid m h]

theorem eligibleMass (s : ℝ) (k : Key) :
    (∑ i ∈ (members (label m) k).filter (SelectionDecision.eligible (expand m) s),
      mass (expand m) h (Habit.uniform _) β i) =
    if g m k < s then size (label m) k • share m β k else 0 := by
  by_cases hk : g m k < s
  · rw [if_pos hk,Finset.filter_true_of_mem, classMass]
    intro i hi
    rw [good m h, (partition _ _ _).mp hi]
    exact hk
  · rw [if_neg hk,Finset.filter_false_of_mem,Finset.sum_empty]
    intro i hi
    rw [good m h, (partition _ _ _).mp hi]
    exact hk

omit h
open SelectionDecision (Alternative Refusal Outcome)
def fault {p : ℕ} (v : SelectionMissionChoice.Score) (i : Fin p) : Option (Refusal p) :=
  match v with
  | none => some (.missing i)
  | some (.error e) => some (.refused i e)
  | some (.ok _) => none

/-- A class is addressed by its key. The caller supplies its score table v,
the member-to-class map f and the original decision keys a. The size of
each class is the cardinality of its fibre. Unit 5 compares individual
masses, so sizes enter the normalizer, not the winning-key comparison. -/
def choose {p : ℕ} (f : Fin p → Key) (v : Key → SelectionMissionChoice.Score)
    (a : Fin p → Alternative) (empty : Bool) (s : ℝ) (d : Option SelectionDraw.Draw) :
    Except (Refusal p) (Outcome p) :=
  if p = 0 then if empty then .ok .abstainEmptyField else .error .emptyMenu
  else
    let bad := Finset.univ.filter fun i => (fault (v (f i)) i).isSome
    if hb : bad.Nonempty then
      .error ((fault (v (f (bad.min' hb))) (bad.min' hb)).get (Finset.mem_filter.mp (bad.min'_mem hb)).2)
    else if empty then .ok .abstainEmptyField
    else
      let active := (classes f).filter fun k => value (v k) < s
      if ¬ active.Nonempty then .ok .stopEpoch
      else
        let win := active.filter fun k => ∀ j ∈ active, value (v k) ≤ value (v j)
        let tied := (Finset.univ.filter fun i => f i ∈ win).image a
        match SelectionDecision.drawAt tied d with
        | none => .error .draw
        | some (u,r) => .ok (.chosen u (members a u) tied r)

omit [NeZero (N m)] in
theorem lumpedDecision (β : PolicyTemperature) (s : ℝ) (d : Option SelectionDraw.Draw) :
    choose (label m) (evaluate m.C) (SelectionDecision.key (expand m) (keys m))
      (decide ((expand m).field = [])) s d =
    SelectionDecision.run (expand m) (keys m) (Habit.uniform _) β s d := by
  let y := expand m
  let bad := Finset.univ.filter fun i => (SelectionDecision.fault y i).isSome
  have faults (i : I m) : fault (evaluate m.C (label m i)) i = SelectionDecision.fault y i := by
    rw [← scoredBy]; rfl
  unfold choose SelectionDecision.run
  simp only [faults,decide_eq_true_eq]
  split
  · rfl
  rename_i hn
  by_cases ok : Admitted y
  · letI : NeZero (N m) := ⟨hn⟩
    have clean : ¬ bad.Nonempty := by
      rintro ⟨i,hi⟩
      have hh := (Finset.mem_filter.mp hi).2
      obtain ⟨g,hg⟩ := ok i
      simp [SelectionDecision.fault,hg] at hh
    rw [dif_neg clean,dif_pos ok,SelectionDecision.decide]
    let active := (classes (label m)).filter fun k => g m k < s
    have ea : active.Nonempty ↔ ∃ i, SelectionDecision.eligible y s i := by
      simp [active,classes,Finset.Nonempty,y,good m ok]
    have win : (Finset.univ.filter fun i => label m i ∈
        (active.filter fun k => ∀ j ∈ active, g m k ≤ g m j)) =
        Finset.univ.filter (SelectionDecision.best y ok (Habit.uniform _) β s) := by
      ext i
      simp only [active,classes,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,
        SelectionDecision.best,y,good m ok,prefers m ok β]
      refine ⟨fun h => ⟨h.1.2,fun j hj => h.2 _ ⟨⟨j,rfl⟩,hj⟩⟩,fun h => ⟨⟨⟨i,rfl⟩,h.1⟩,?_⟩⟩
      rintro _ ⟨⟨j,rfl⟩,hj⟩; exact h.2 j hj
    simp only [active,g,y] at ea win
    simp only [ea,win,SelectionDecision.tied]
    rfl
  · have hb : bad.Nonempty := by
      by_contra he
      apply ok
      intro i
      have hi : ¬ (SelectionDecision.fault y i).isSome := fun hf => he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
      cases hi' : score y i with
      | none => simp [SelectionDecision.fault,hi'] at hi
      | some z => cases z with
        | error e => simp [SelectionDecision.fault,hi'] at hi
        | ok g => exact ⟨g,rfl⟩
    rw [dif_pos hb,dif_neg ok]

end
noncomputable section
variable {n : ℕ} {B : Type} (m : Menu n B)
variable {L : CascadeSpec.Library} (d : SelectionStepLists.StepCode L)
def lumpedWork :=
  SelectionBoundedChoice.work d m.facts m.field +
    (classes (label m)).card * (SelectionBudget.longest d * L.card * m.field.length + L.card - 1) + N m

theorem workLe (hl : 0 < L.card) : lumpedWork m d ≤ work m d := by
  let c := SelectionBudget.longest d * L.card * m.field.length + L.card
  have pos : 0 < c := by unfold c; omega
  have le : (classes (label m)).card ≤ N m := Finset.card_image_le.trans (by simp [N])
  unfold lumpedWork work
  change _ + _ * (c-1) + N m ≤ _ + N m * c
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ N m * (c-1) + N m := Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _
    _ = _ := by rw [← Nat.mul_succ, show (c-1).succ = c by omega]

def run (_β : PolicyTemperature) (draw : Option SelectionDraw.Draw) (budget : ℕ) :
    Except (SelectionLiveInputs.Failure (N m)) (SelectionBudget.Outcome (N m)) :=
  if budget < lumpedWork m d then .error (.inr (.overBudget (lumpedWork m d) budget))
  else match SelectionLiveInputs.stopScore m.facts 1 m.C with
    | .error e => .error (.inl e)
    | .ok s => receipt (lumpedWork m d) budget
        (choose (label m) (evaluate m.C) (SelectionDecision.key (expand m) (keys m))
          (decide ((expand m).field = [])) s draw)

theorem refusesOver (β : PolicyTemperature) (draw) (budget) (h : budget < lumpedWork m d) :
    run m d β draw budget = .error (.inr (.overBudget (lumpedWork m d) budget)) := by
  rw [run,if_pos h]

theorem sameRun (β : PolicyTemperature) (draw) (budget) (h : work m d ≤ budget) (hl : 0 < L.card) :
    run m d β draw budget = (liveRun m d β draw budget).map fun o => {o with work := lumpedWork m d} := by
  rw [run,liveRun,if_neg (not_lt.mpr h),if_neg (not_lt.mpr ((workLe m d hl).trans h))]
  cases SelectionLiveInputs.stopScore m.facts 1 m.C with
  | error _ => rfl
  | ok s =>
    dsimp only
    rw [lumpedDecision m β]
    cases SelectionDecision.run (expand m) (keys m) (Habit.uniform _) β s draw <;> rfl

namespace Example
open SelectionSurvivors.Example (A stop)
open SelectionDecision.Example (a b)
open SelectionMissionReading.Example (empty absent)
abbrev G₀ := SelectionBenefitRequired.Example.G
open SelectionBenefitScore (policy pref)
def K (q : ℝ) : Key := some (q,.focused,true,1)
theorem readyShape (q : ℝ) : shape policy {ready} .focused q = K q := by
  have f : firing policy {ready} = {0} := by
    ext i; fin_cases i; decide
  simp [shape,K,f,pat,policy,interpret,mkPattern]

theorem first (i : I A) : label A i = K (3/5) := by
  have e := SelectionSurvivors.Example.two
  unfold label
  generalize hp : (pairs A).get i = x
  have hx : x ∈ [(0,1),(0,2)] := by rw [← e,← hp]; exact List.get_mem _ _
  simp at hx
  rcases hx with rfl|rfl <;> change shape policy {ready} .focused (belowMass R1ThreeAxesWitness.uniform) = _ <;>
    rw [readyShape,SelectionMissionReading.priorQ]
theorem oneClass : classes (label A) = {K (3/5)} ∧ size (label A) (K (3/5)) = 2 := by
  have len : N A = 2 := congrArg List.length SelectionSurvivors.Example.two
  haveI : NeZero (N A) := ⟨by omega⟩
  rw [show label A = fun _ => K (3/5) from funext first]
  simp [classes,size,members,Finset.image_const,len,I]

def trial : Menu 1 (SelectionMissionEvidence.Lookup String) :=
  let rows := ["x","y","z"].map fun v =>
    (SelectionMissionField.Example.row v (some 1) (.single v), SelectionMissionField.Disposition.candidate)
  SelectionMissionEvidence.missionMenu empty (fun v => if v = "z" then [true] else [])
    R1ThreeAxesWitness.pendingReading absent rows (fun _ => policy) 1 R20Step.outerExampleRelation pref

theorem three : pairs trial = [(0,1),(0,2),(0,3)] := by
  have s : survivors trial 0 = [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩] := rfl
  have k : lastKey trial 0 = fun _ _ => True := rfl
  simp [pairs,List.finRange_succ,bestTied,s,k,Finset.sort_insert,Finset.sort_singleton]

abbrev H := riskTwo (5/7) (11/23) (1/23) - 1/4
def ix : Fin 3 ≃ I trial := finCongr (congrArg List.length three).symm
theorem pairAt (i : Fin 3) : (pairs trial).get (ix i) = (0,i.val+1) := by
  change (pairs trial)[i.val]'(ix i).isLt = _
  fin_cases i <;> simp [three]
theorem triple (i : Fin 3) : label trial (ix i) = if i = 2 then K (5/7) else K (3/5) := by
  unfold label
  rw [pairAt]
  fin_cases i
  · change shape policy {ready} .focused (belowMass R1ThreeAxesWitness.uniform) = K (3/5)
    rw [readyShape,SelectionMissionReading.priorQ]
  · change shape policy {ready} .focused (belowMass R1ThreeAxesWitness.uniform) = K (3/5)
    rw [readyShape,SelectionMissionReading.priorQ]
  · have er : trial.reading ("z",.inl "z") = some (R1ThreeAxes.update R1ThreeAxesWitness.uniform
        R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num)) := by
      simp [trial,SelectionMissionEvidence.missionMenu,SelectionMissionEvidence.missionInputs,SelectionMissionEvidence.readFor,Except.map,SelectionMissionReading.decode,
        SelectionMissionReading.readAt,empty,absent,R1ThreeAxesWitness.evid_pending,Except.toOption]
    change (trial.reading ("z",.inl "z")).bind (fun b => shape policy {ready} .focused (belowMass b)) = K (5/7)
    rw [er]
    change shape policy {ready} .focused (belowMass (R1ThreeAxes.update R1ThreeAxesWitness.uniform
      R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num))) = K (5/7)
    rw [readyShape,SelectionMissionReading.pendingQ]

theorem twoClasses : classes (label trial) = {K (3/5),K (5/7)} ∧
    size (label trial) (K (3/5)) = 2 ∧ size (label trial) (K (5/7)) = 1 := by
  have eq (k : Key) : k ∈ classes (label trial) ↔ k = K (3/5) ∨ k = K (5/7) := by
    simp [classes,← ix.exists_congr_right,triple,Fin.exists_fin_succ]
    grind
  have count (k : Key) : size (label trial) k =
      ∑ i : Fin 3, if label trial (ix i) = k then 1 else 0 := by
    rw [size,members,Finset.card_filter]
    exact Fintype.sum_equiv ix.symm _ _ fun i => by rw [Equiv.apply_symm_apply]
  refine ⟨Finset.ext fun k => by simpa using eq k, ?_, ?_⟩ <;>
    rw [count,Fin.sum_univ_three] <;> norm_num [triple,K] <;> decide

theorem val (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    evaluate pref (K q) = some (.ok (riskTwo q (11/23) (1/23) - 1/4)) := by
  rw [← readyShape,← formula _ _ (by simp) _ _ lo hi,SelectionBenefitScore.score]
theorem Gs (i : Fin 3) : score (expand trial) (ix i) = some (.ok (if i = 2 then H else G₀)) := by
  rw [scoredBy,triple]
  split
  · exact val (5/7) (by norm_num) (by norm_num)
  · exact val (3/5) (by norm_num) (by norm_num)
def ok : Admitted (expand trial) := fun i => by obtain ⟨j,rfl⟩ := ix.surjective i; exact ⟨_,Gs j⟩
instance : NeZero (N trial) := ⟨by rw [N,three]; decide⟩
def temp : PolicyTemperature := ⟨1,one_pos⟩
theorem masses (i : Fin 3) :
    mass (expand trial) ok (Habit.uniform _) temp (ix i) =
      (if i = 2 then weight temp H else weight temp G₀) / (2 * weight temp G₀ + weight temp H) := by
  rw [lumpedMass,share,Z,twoClasses.1,Finset.sum_insert (by norm_num [K]),Finset.sum_singleton,
    twoClasses.2.1,twoClasses.2.2,triple]
  have a : g trial (K (3/5)) = G₀ := by
    unfold g; rw [show trial.C = pref from rfl,val _ (by norm_num) (by norm_num)]; rfl
  have b : g trial (K (5/7)) = H := by
    unfold g; rw [show trial.C = pref from rfl,val _ (by norm_num) (by norm_num)]; rfl
  split <;> simp [a,b,nsmul_eq_mul]

theorem lower : H < G₀ := by
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 25/21 by norm_num)
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/7 by norm_num)
  have c := Real.log_lt_log (show (0:ℝ) < 3/22 by norm_num) (show (3:ℝ)/22 < (2^2)⁻¹ by norm_num)
  rw [Real.log_inv,Real.log_pow] at c
  unfold H G₀ SelectionBenefitRequired.Example.G riskTwo
  rw [show (5:ℝ)/7/(11/23) = 25/21 * (3/5/(11/23)) by norm_num,
      show (1-(5:ℝ)/7)/(1/23) = 5/7 * ((1-3/5)/(1/23)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      show (3:ℝ)/5/(11/23) = 3/22 * ((1-3/5)/(1/23)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  norm_num at a b c ⊢
  linarith [Real.log_two_gt_d9]

theorem picked : choose (label trial) (evaluate trial.C) (SelectionDecision.key (expand trial) (keys trial))
    (decide ((expand trial).field = [])) stop none =
    .ok (.chosen (toLex (some 3,[0])) {ix 2} {toLex (some 3,[0])} none) := by
  rw [lumpedDecision _ temp, SelectionDecision.run,dif_neg (NeZero.ne _),dif_pos ok,SelectionDecision.decide]
  have eligible (i : Fin 3) : SelectionDecision.eligible (expand trial) stop (ix i) := by
    refine ⟨by rw [forced]; rfl,_,Gs i,?_⟩
    split
    · exact lower.trans SelectionLiveInputs.Example.lower
    · exact SelectionLiveInputs.Example.lower
  have best : Finset.univ.filter (SelectionDecision.best (expand trial) ok (Habit.uniform _) temp stop) = {ix 2} := by
    ext j; obtain ⟨i,rfl⟩ := ix.surjective j
    rw [Finset.mem_filter,Finset.mem_singleton,ix.injective.eq_iff]
    simp only [Finset.mem_univ,true_and,SelectionDecision.best,eligible,true_and]
    have eq (k : Fin 3) : g trial (label trial (ix k)) = if k = 2 then H else G₀ :=
      Except.ok.inj (Option.some.inj ((valid trial ok _).symm.trans (Gs k)))
    constructor
    · intro h
      have z := (prefers trial ok temp _ _).mp (h _ (eligible 2))
      rw [eq,eq,if_pos rfl] at z
      split at z
      · assumption
      · exact (lower.not_ge z).elim
    · rintro rfl j _
      obtain ⟨k,rfl⟩ := ix.surjective j
      rw [prefers,eq,eq,if_pos rfl]; split <;> first | exact le_rfl | exact lower.le
  have key (i : Fin 3) : SelectionDecision.key (expand trial) (keys trial) (ix i) =
      toLex (some (i.val+1),[0]) := by
    unfold SelectionDecision.key
    rw [forced]
    rw [pairAt]; rfl
  have group : SelectionDecision.group (expand trial) (keys trial) (toLex (some 3,[0])) = {ix 2} := by
    ext j; obtain ⟨i,rfl⟩ := ix.surjective j
    simp [SelectionDecision.group,key,ix.injective.eq_iff]
    fin_cases i <;> decide
  rw [if_neg (show (expand trial).field ≠ [] from List.cons_ne_nil _ _),
    if_neg (not_not.mpr ⟨ix 2,eligible 2⟩),SelectionDecision.tied,best,Finset.image_singleton,key,
    SelectionDecision.drawAt,if_pos (Finset.card_singleton _)]
  simp [Finset.sort_singleton]
  exact ⟨rfl,group,rfl⟩

theorem firstScore (i : I A) : score (expand A) i = some (.ok G₀) := by
  rw [scoredBy,first]
  exact val (3/5) (by norm_num) (by norm_num)
def firstOK : Admitted (expand A) := fun i => ⟨_,firstScore i⟩
instance : NeZero (N A) := ⟨by rw [N,SelectionSurvivors.Example.two]; decide⟩
theorem half (β : PolicyTemperature) (i : I A) :
    mass (expand A) firstOK (Habit.uniform _) β i = 1/2 := by
  rw [lumpedMass,share,Z,first,oneClass.1,Finset.sum_singleton,oneClass.2]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  conv_lhs => lhs; rw [← one_mul (weight _ _)]
  rw [ENNReal.mul_div_mul_right] <;> simp [weight,Real.exp_pos]
theorem firstDraw (β : PolicyTemperature) :
    choose (label A) (evaluate A.C) (SelectionDecision.key (expand A) (keys A))
      (decide ((expand A).field = [])) stop (some ⟨0⟩) ≍
    (Except.ok (.chosen a (SelectionDecision.group SelectionSurvivors.Example.M
      SelectionSurvivors.Example.k a) {a,b} (some ⟨0⟩)) : Except (SelectionDecision.Refusal 2) (SelectionDecision.Outcome 2)) := by
  rw [lumpedDecision _ β]
  have r := runCongr (congrArg List.length SelectionSurvivors.Example.two)
    (packEq A SelectionSurvivors.Example.two) (keys A) SelectionSurvivors.Example.k rfl β stop (some ⟨0⟩)
  have e := SelectionSurvivors.Example.draw β (some ⟨0⟩)
  rw [SelectionDecision.Example.draws.1] at e
  exact r.trans (heq_of_eq e)
end Example
end
end DarkTower.WarMachine.SelectionLumped
