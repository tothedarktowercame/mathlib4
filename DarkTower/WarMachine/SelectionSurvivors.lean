import DarkTower.WarMachine.SelectionLiveInputs

/-!
Run each compiled row on the field. Keep all survivors at the last order's
best key, or all survivors if there was no order. A later gate filters
before this comparison. Expand by target with a singleton gate for scoring.
The compiled patterns stay intact. The original rows are the provenance
of these gates. The expanded explanation is left to a separate unit.
-/
namespace DarkTower.WarMachine.SelectionSurvivors
open R20Step (Candidate Target SelectionStep GiraffeFacts applySelectionStep applySelectionCascade cascadePick)
open SelectionCascadeTrial SelectionGOverCascades DarkTower.AIF PolicyPrecision
open scoped Classical
noncomputable section
abbrev Order := Candidate → Candidate → Prop
def next (f : Target → GiraffeFacts) (r : Order) : SelectionStep → Order
  | .order k => fun a b => k a ≤ k b
  | .byUnblocks => fun a b => (f b.target).unblocks ≤ (f a.target).unblocks
  | .byCone => fun a b => (f b.target).cone ≤ (f a.target).cone
  | _ => r
variable {n : ℕ} {B : Type} (m : Menu n B)
def facts (t : Target) := (m.facts t).giraffe
def survivors (i : Fin n) := applySelectionCascade (m.policies i).steps (facts m) m.field
def lastKey (i : Fin n) := (m.policies i).steps.foldl (next (facts m)) (fun _ _ => True)
def bestTied (i : Fin n) :=
  (((survivors m i).filter fun a => decide (∀ b ∈ survivors m i, lastKey m i a b)).map
    (·.target)).toFinset.sort
theorem sorted (f : Target → GiraffeFacts) (steps : List SelectionStep) (xs : List Candidate)
    (r : Order) (h : xs.Pairwise r) :
    (applySelectionCascade steps f xs).Pairwise (steps.foldl (next f) r) := by
  have desc (k : Candidate → ℕ) (ys : List Candidate) :
      (ys.insertionSort fun a b => k b ≤ k a).Pairwise (fun a b => k b ≤ k a) := by
    letI : Std.Total (fun a b => k b ≤ k a) := ⟨fun _ _ => le_total _ _⟩
    letI : IsTrans Candidate (fun a b => k b ≤ k a) := ⟨fun _ _ _ a b => le_trans b a⟩
    exact List.pairwise_insertionSort _ _
  induction steps generalizing xs r with
  | nil => exact h
  | cons s ss ih =>
    apply ih
    cases s with
    | gate _ | readyGate => exact h.filter _
    | order k =>
      letI : Std.Total (fun a b => k a ≤ k b) := ⟨fun _ _ => le_total _ _⟩
      letI : IsTrans Candidate (fun a b => k a ≤ k b) := ⟨fun _ _ _ => le_trans⟩
      exact List.pairwise_insertionSort (fun a b => k a ≤ k b) xs
    | byUnblocks => exact desc (fun a => (f a.target).unblocks) xs
    | byCone => exact desc (fun a => (f a.target).cone) xs
theorem headIsOne (i : Fin n) {t} (h : pick m i = some t) : t ∈ bestTied m i := by
  have ord : (survivors m i).Pairwise (lastKey m i) := sorted _ _ _ _ (by
    induction m.field with
    | nil => simp
    | cons a xs ih => exact List.pairwise_cons.mpr ⟨fun _ _ => trivial,ih⟩)
  have hr : ∀ a, lastKey m i a a := by
    suffices ∀ (ss : List SelectionStep) (r : Order), (∀ a, r a a) → ∀ a, ss.foldl (next (facts m)) r a a from
      this _ _ (fun _ => trivial)
    intro ss
    induction ss with
    | nil => exact fun _ h => h
    | cons s ss ih => intro r hr; apply ih; cases s <;> simp [next,hr]
  change ((survivors m i).head?.map (·.target)) = some t at h
  cases e : survivors m i with
  | nil => simp [e] at h
  | cons a xs =>
    rw [e] at h ord
    cases h
    have top : ∀ b ∈ survivors m i, lastKey m i a b := by
      rw [e]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hr _
      · exact (List.pairwise_cons.mp ord).1 _ hb
    exact Finset.mem_sort _ |>.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨e.symm ▸ List.mem_cons_self,decide_eq_true top⟩)))
def canonical (xs : List Candidate) : List Candidate :=
  ((xs.map fun c => toLex (c.target,c.reach)).insertionSort (· ≤ ·)).map fun z => ⟨(ofLex z).1,(ofLex z).2⟩
theorem canonPerm (xs : List Candidate) : (canonical xs).Perm xs := by
  simpa [canonical,List.map_map,Function.comp_def] using
    (List.perm_insertionSort (· ≤ ·) (xs.map fun c => toLex (c.target,c.reach))).map
      (fun z => (⟨(ofLex z).1,(ofLex z).2⟩ : Candidate))
theorem perm (f : Target → GiraffeFacts) (ss : List SelectionStep) {xs ys} (h : xs.Perm ys) :
    (applySelectionCascade ss f xs).Perm (applySelectionCascade ss f ys) := by
  induction ss generalizing xs ys with
  | nil => exact h
  | cons s ss ih =>
    apply ih
    cases s with
    | gate _ | readyGate => exact h.filter _
    | order _ | byUnblocks | byCone =>
      exact (List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm)
theorem tiedPerm (ys) (h : m.field.Perm ys) (i : Fin n) :
    bestTied {m with field := ys} i = bestTied m i := by
  let m' := {m with field := ys}
  have e : (survivors m' i).Perm (survivors m i) := perm _ _ h.symm
  have eq : ∀ a, (∀ b ∈ survivors m' i, lastKey m' i a b) ↔
      ∀ b ∈ survivors m i, lastKey m i a b := by
    intro a; simp only [e.mem_iff]; rfl
  unfold bestTied
  have fe : (survivors m' i).filter (fun a => decide (∀ b ∈ survivors m' i, lastKey m' i a b)) =
      (survivors m' i).filter (fun a => decide (∀ b ∈ survivors m i, lastKey m i a b)) := by
    congr 1; funext a; exact decide_eq_decide.mpr (eq a)
  change (((survivors m' i).filter (fun a => decide (∀ b ∈ survivors m' i, lastKey m' i a b))).map (·.target)).toFinset.sort = _
  rw [fe, List.toFinset_eq_of_perm _ _ ((e.filter _).map _)]
def pairs := (List.finRange n).flatMap fun i => (bestTied m i).map (i, ·)
def targetPolicy (i : Fin n) (t : Target) : SelectionPolicy :=
  ⟨(m.policies i).patterns, [.gate fun a => decide (a.target = t)]⟩
def pack (xs : List (Fin n × Target)) : Menu xs.length B :=
  ⟨fun j => targetPolicy m (xs.get j).1 (xs.get j).2,canonical m.field,
    m.facts,m.link,m.reading,m.focus,m.rel,m.C,m.feasible⟩
def expand := pack m (pairs m)
theorem packEq {xs ys} (e : xs = ys) : pack m xs ≍ pack m ys := by cases e; rfl
theorem orderFree (ys) (h : m.field.Perm ys) : expand {m with field := ys} ≍ expand m := by
  have ep : pairs {m with field := ys} = pairs m := by
    unfold pairs
    congr 1; funext i; rw [tiedPerm m ys h]
  have ec : canonical ys = canonical m.field := by
    unfold canonical
    congr 1
    exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).trans ((h.symm.map _).trans (List.perm_insertionSort _ _).symm))
  unfold expand
  refine (packEq _ ep).trans ?_
  simp [pack, targetPolicy,ec]
theorem forced (j : Fin (pairs m).length) : pick (expand m) j = some ((pairs m).get j).2 := by
  obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp (List.get_mem (pairs m) j)
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp ht
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_toFinset.mp ((Finset.mem_sort _).mp ht))
  have mem := (canonPerm m.field).mem_iff.mpr (R20Step.applySelectionCascade_mem (List.mem_filter.mp ha).1)
  have ex : a ∈ (canonical m.field).filter fun z => decide (z.target = t) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true ea⟩
  change (((canonical m.field).filter fun z => decide (z.target = ((pairs m).get j).2)).head?.map (·.target)) = _
  rw [← eq]
  cases e : (canonical m.field).filter (fun z => decide (z.target = t)) with
  | nil => simp [e] at ex
  | cons c cs =>
    have hc := List.mem_filter.mp (e.symm ▸ List.mem_cons_self : c ∈ (canonical m.field).filter fun z => decide (z.target = t))
    simp [of_decide_eq_true hc.2]
def atTarget (i : Fin n) (t : Target) := SelectionCascadeScores.scorePolicy (targetPolicy m i t)
  [⟨t,0⟩] m.facts m.link m.reading m.focus m.rel 1 m.C m.feasible
theorem scoreAt (j : Fin (pairs m).length) :
    row (expand m) j = atTarget m ((pairs m).get j).1 ((pairs m).get j).2 := by
  have hp := forced m j
  unfold pick row SelectionCascadeScores.scorePolicy at hp
  dsimp only at hp
  unfold row atTarget SelectionCascadeScores.scorePolicy
  dsimp only
  cases e : cascadePick ((expand m).policies j).steps (fun t => ((expand m).facts t).giraffe) (expand m).field with
  | none => simp [e] at hp
  | some a =>
    rw [e] at hp
    have eq := Option.some.inj hp
    change a.target = ((pairs m).get j).2 at eq
    simp [targetPolicy,cascadePick,R20Step.applySelectionCascade,R20Step.applySelectionStep,
      SelectionGOverCascades.pickEnding,eq]
    rfl
theorem singleton (j : Fin (pairs m).length) (h : bestTied m ((pairs m).get j).1 = [((pairs m).get j).2])
    (hp : (pick m ((pairs m).get j).1).isSome) :
    row (expand m) j = row m ((pairs m).get j).1 := by
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hp
  have mem := headIsOne m _ ht
  rw [h,List.mem_singleton] at mem
  rw [scoreAt]
  unfold pick row SelectionCascadeScores.scorePolicy at ht
  unfold atTarget row SelectionCascadeScores.scorePolicy
  dsimp only at ht ⊢
  cases e : cascadePick (m.policies ((pairs m).get j).1).steps (fun t => (m.facts t).giraffe) m.field with
  | none => rw [e] at ht; cases ht
  | some a =>
    rw [e] at ht
    have eq : a.target = ((pairs m).get j).2 := (Option.some.inj ht).trans mem
    simp [targetPolicy,cascadePick,R20Step.applySelectionCascade,R20Step.applySelectionStep,
      SelectionGOverCascades.pickEnding,eq]
    rfl
def keys : SelectionDecision.Keying (expand m) := ⟨SelectionDecision.code,by
  intro i j hp hc
  rw [forced,forced] at hp
  have inj : Function.Injective SelectionDecision.tag := by intro a b; cases a <;> cases b <;> simp [SelectionDecision.tag]
  have e := List.map_injective_iff.mpr inj hc
  exact congrArg₂ SelectionPolicy.mk e (congrArg (fun t => [SelectionStep.gate fun a => decide (a.target = t)]) (Option.some.inj hp))⟩
theorem runCongr {p q : ℕ} {u : Menu p B} {v : Menu q B} (h : p = q) (e : u ≍ v)
    (k : SelectionDecision.Keying u) (l : SelectionDecision.Keying v) (hc : k.code = l.code)
    (β : PolicyTemperature) (s : ℝ) (draw) :
    SelectionDecision.run u k (Habit.uniform _) β s draw ≍ SelectionDecision.run v l (Habit.uniform _) β s draw := by
  subst q
  cases eq_of_heq e
  cases k; cases l; cases hc; rfl
theorem decisionFree (ys) (h : m.field.Perm ys) (β : PolicyTemperature) (s : ℝ) (draw) :
    SelectionDecision.run (expand {m with field := ys}) (keys _) (Habit.uniform _) β s draw ≍
    SelectionDecision.run (expand m) (keys m) (Habit.uniform _) β s draw := by
  apply runCongr _ (orderFree m ys h) _ _ rfl
  unfold pairs
  simp only [tiedPerm m ys h]
variable {L : CascadeSpec.Library} (d : SelectionStepLists.StepCode L)
def work := SelectionBoundedChoice.work d m.facts m.field + (pairs m).length *
  (SelectionBudget.longest d * L.card * m.field.length + L.card)
theorem bound (hn : n ≤ 24) : (pairs m).length ≤ 24 * m.field.length := by
  have len (ss : List SelectionStep) (xs : List Candidate) : (applySelectionCascade ss (facts m) xs).length ≤ xs.length := by
    induction ss generalizing xs with
    | nil => exact le_rfl
    | cons s ss ih =>
      apply (ih (applySelectionStep (facts m) xs s)).trans
      cases s <;> simp [applySelectionStep,List.length_insertionSort,List.length_filter_le]
  rw [pairs,List.length_flatMap]
  apply le_trans (List.sum_le_card_nsmul _ m.field.length ?_)
  · rw [List.length_map,List.length_finRange,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rw [List.length_map,bestTied,Finset.length_sort]
    apply (List.toFinset_card_le _).trans
    rw [List.length_map]
    apply (List.length_filter_le _ _).trans
    exact len _ _
abbrev N := (pairs m).length
def receipt {p : ℕ} (w b : ℕ) : Except (SelectionDecision.Refusal p) (SelectionDecision.Outcome p) →
    Except (SelectionLiveInputs.Failure p) (SelectionBudget.Outcome p)
  | .error e => .error (.inr (.decision e))
  | .ok o => .ok ⟨w,b,o⟩
def liveRun (β : PolicyTemperature) (draw : Option SelectionDraw.Draw) (budget : ℕ) :
    Except (SelectionLiveInputs.Failure (N m)) (SelectionBudget.Outcome (N m)) :=
  if budget < work m d then .error (.inr (.overBudget (work m d) budget))
  else match SelectionLiveInputs.stopScore m.facts 1 m.C with
    | .error e => .error (.inl e)
    | .ok g => receipt (work m d) budget (SelectionDecision.run (expand m) (keys m) (Habit.uniform _) β g draw)
theorem refusesOver (β : PolicyTemperature) (draw) (budget) (h : budget < work m d) :
    liveRun m d β draw budget = .error (.inr (.overBudget (work m d) budget)) := by
  rw [liveRun,if_pos h]
theorem sameWithin (β : PolicyTemperature) (draw) (budget) (h : work m d ≤ budget) {g}
    (hs : SelectionLiveInputs.stopScore m.facts 1 m.C = .ok g) :
    liveRun m d β draw budget = receipt (work m d) budget
      (SelectionDecision.run (expand m) (keys m) (Habit.uniform _) β g draw) := by
  rw [liveRun,if_neg (not_lt.mpr h),hs]

namespace Example
open SelectionBenefitRequired.Example (G ledger)
open SelectionFieldReading.Example (code)
open SelectionMissionReading.Example (empty absent)
open SelectionDecision.Example (a b)
abbrev A := SelectionBenefitRequired.Example.m
abbrev C := SelectionBenefitUnrealised.Example.m
theorem ready : bestTied A 0 = [1,2] := by
  have s : survivors A 0 = [⟨1,1⟩,⟨2,1⟩] := rfl
  have k : lastKey A 0 = fun _ _ => True := rfl
  unfold bestTied
  simp [s,k,Finset.sort_insert,Finset.sort_singleton]
theorem one : bestTied C 0 = [1] := by
  have s : survivors C 0 = [⟨1,1⟩] := rfl
  have k : lastKey C 0 = fun _ _ => True := rfl
  unfold bestTied
  simp [s,k,Finset.sort_singleton]
theorem two : pairs A = [(0,1),(0,2)] := by simp [pairs,ready,List.finRange_succ]
theorem cost : work A code = 92 := by
  rw [work,two,show SelectionBoundedChoice.work code A.facts A.field = 42 from SelectionBenefitRequired.Example.cost]
  have h : SelectionBudget.longest code = 2 := by decide +kernel
  rw [h]; rfl
def updated := SelectionMissionEvidence.missionMenu empty (fun v => if v = "y" then [true] else [])
  R1ThreeAxesWitness.pendingReading absent ledger (fun _ : Fin 1 => SelectionBenefitScore.policy)
  1 R20Step.outerExampleRelation SelectionBenefitScore.pref
theorem setPrior : updated.reading ("c",.inr ["y","z"]) = some R1ThreeAxesWitness.uniform ∧
    updated.reading ("a",.inl "x") = some R1ThreeAxesWitness.uniform := ⟨rfl,rfl⟩
def M := pack A [(0,1),(0,2)]
def k : SelectionDecision.Keying M := ⟨SelectionDecision.code,fun i j hp _ => by
  fin_cases i <;> fin_cases j <;> first | rfl | cases hp⟩
theorem scores (i : Fin 2) : score M i = some (.ok G) := by
  unfold score row
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  fin_cases i <;> change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionToken.ready}
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (SelectionR1.belowMass_mem _).1 (SelectionR1.belowMass_mem _).2 .focused 1 SelectionBenefitScore.pref) = _
  all_goals rw [SelectionBenefitScore.score,SelectionMissionReading.priorQ]; rfl
theorem afterReport : pairs updated = [(0,1),(0,2)] ∧
    ∀ i : Fin 2, row (pack updated [(0,1),(0,2)]) i = row M i := by
  refine ⟨two,?_⟩
  intro i; fin_cases i <;> rfl
def ok : Admitted M := fun i => ⟨_,scores i⟩
variable (β : PolicyTemperature)
theorem masses (i : Fin 2) : mass M ok (Habit.uniform _) β i = 1/2 := by
  rw [taskMass _ _ _ _ (fun _ => G) scores]
  simp [extendedPolicyPosterior,extendedPolicyWeight,Habit.uniform,← EReal.coe_mul]
  conv_lhs => lhs; rw [← one_mul (EReal.exp _)]
  rw [ENNReal.mul_div_mul_right] <;> simp [-EReal.coe_mul]
abbrev stop := SelectionLiveInputs.Example.stop
theorem tied : SelectionDecision.tied M k ok (Habit.uniform _) β stop = {a,b} := by
  have e : ∀ i, SelectionDecision.eligible M stop i := fun i =>
    ⟨by fin_cases i <;> rfl,_,scores i,SelectionLiveInputs.Example.lower⟩
  have h : Finset.univ.filter (SelectionDecision.best M ok (Habit.uniform _) β stop) = Finset.univ := by
    exact Finset.filter_true_of_mem fun i _ => ⟨e i,fun j _ => by rw [masses,masses]⟩
  rw [SelectionDecision.tied,h,show (Finset.univ : Finset (Fin 2)) = {0,1} by decide]
  simp only [Finset.image_insert,Finset.image_singleton]
  rfl
theorem draw (d : Option SelectionDraw.Draw) :
    SelectionDecision.run M k (Habit.uniform _) β stop d =
      match SelectionDecision.drawAt {a,b} d with
      | none => .error .draw
      | some (v,u) => .ok (.chosen v (SelectionDecision.group M k v) {a,b} u) := by
  rw [SelectionDecision.run,dif_neg (by decide),dif_pos ok,SelectionDecision.decide,
    if_neg (show M.field ≠ [] from List.cons_ne_nil _ _),
    if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible M stop i from
      ⟨0,by rfl,_,scores 0,SelectionLiveInputs.Example.lower⟩)), tied]
  cases SelectionDecision.drawAt {a,b} d with | none => rfl | some p => cases p; rfl
theorem missing : SelectionDecision.run M k (Habit.uniform _) β stop none = .error .draw := by
  rw [draw,SelectionDecision.drawAt,if_neg (by decide : ({a,b} : Finset _).card ≠ 1)]
  rfl
theorem reverse : expand {A with field := A.field.reverse} ≍ expand A ∧
    pick {A with field := A.field.reverse} 0 = some 2 ∧ pick A 0 = some 1 :=
  ⟨orderFree _ _ (List.reverse_perm _).symm,rfl,rfl⟩
theorem unchanged : pairs C = [(0,1)] ∧ row (pack C [(0,1)]) 0 = row C 0 := by
  refine ⟨by simp [pairs,one,List.finRange_succ],rfl⟩
theorem atLimit (d : Option SelectionDraw.Draw) :
    liveRun A code β d 92 ≍ receipt 92 92 (SelectionDecision.run M k (Habit.uniform _) β stop d) := by
  have hs : SelectionLiveInputs.stopScore A.facts 1 A.C = .ok stop := by
    have e := SelectionLiveInputs.Example.value A.facts
    cases t : SelectionLiveInputs.stopScore A.facts 1 SelectionBenefitScore.pref <;>
      simp [SelectionLiveInputs.stopValue,t,Except.toOption] at e
    exact t.trans (congrArg Except.ok e)
  rw [sameWithin _ _ _ _ _ cost.le hs,cost]
  have e : expand A ≍ M := packEq A two
  have hr := runCongr (congrArg List.length two) e (keys A) k rfl β stop d
  have lift {p q : ℕ} (h : p = q) (x : Except (SelectionDecision.Refusal p) (SelectionDecision.Outcome p))
      (y : Except (SelectionDecision.Refusal q) (SelectionDecision.Outcome q)) (e : x ≍ y) :
      receipt 92 92 x ≍ receipt 92 92 y := by
    subst q; cases eq_of_heq e; rfl
  exact lift (congrArg List.length two) _ _ hr
theorem threshold (draw) : liveRun A code β draw 91 = .error (.inr (.overBudget 92 91)) := by
  rw [refusesOver _ _ _ _ _ (by rw [cost]; decide), cost]
end Example
end
end DarkTower.WarMachine.SelectionSurvivors
