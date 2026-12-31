import DarkTower.WarMachine.SelectionBudget
import DarkTower.WarMachine.SelectionMissionReading
/-!
A field supplies guard counts and a reading in library order. Shared consumes
give the components of the five interpreted patterns. At k = 0 we reserve
guard, component and row slots before scoring the whole construction.
Retractions at positive k, readers for the four guard flags, joint set beliefs,
the explanation record and Q11 remain open. The guard witness for compiled
rows is proved here on the fixture.
-/
namespace DarkTower.WarMachine.SelectionFieldReading
open CascadeSpec SelectionGOverCascades SelectionStepLists
open R20Step (Candidate Target)
noncomputable section
variable {L : Library} (d : StepCode L) (facts : Target → SelectionFacts) (field : List Candidate)
def support (x : SelectionPattern) :=
  field.countP fun a => decide (CascadeTransition.guard (interpret x) (initialTokens (facts a.target)))
def applicable (x : SelectionPattern) := decide (0 < support facts field x)
def active := d.order.filter fun i => (d.pattern i).any (applicable facts field)
/-- The three components are cliques, so no transitive closure is needed. -/
def component : SelectionPattern → ℕ
  | .prepareTheGround => 1
  | .findOutBeforeBuilding => 2
  | _ => 0
theorem shared (x y : SelectionPattern) :
    component x = component y ↔ ((interpret x).consumes ∩ (interpret y).consumes).Nonempty := by
  cases x <;> cases y <;> decide
def label (i : PatternId) := (d.pattern i).map component
def groups := ((active d facts field).map (label d)).reverse.dedup.reverse
def fragments := (groups d facts field).map fun k =>
  (active d facts field).filter fun i => label d i == k
def cite (i : PatternId) : Option (Citation L) :=
  if h : i ∈ L then some ⟨i,h⟩ else none
def fieldReading : Reading L :=
  ⟨(fragments d facts field).map fun xs => ⟨xs.filterMap cite⟩⟩
theorem cited (i : PatternId) :
    i ∈ (fieldReading d facts field).citedPatterns ↔
      i ∈ L ∧ ∃ x, d.pattern i = some x ∧ applicable facts field x = true := by
  have ha : i ∈ active d facts field ↔ i ∈ L ∧ ∃ x, d.pattern i = some x ∧ applicable facts field x = true := by
    rw [active, List.mem_filter, ← List.mem_toFinset, d.covers]
    cases d.pattern i <;> simp
  simp only [fieldReading, Reading.citedPatterns, List.mem_toFinset, List.mem_flatMap,
    List.mem_map, fragments, groups, List.mem_reverse, List.mem_dedup]
  constructor
  · rintro ⟨_, ⟨_, ⟨k, _, rfl⟩, rfl⟩, c, hc, rfl⟩
    obtain ⟨j, hj, hc⟩ := List.mem_filterMap.mp hc
    unfold cite at hc
    split at hc <;> cases hc
    exact ha.mp (List.mem_of_mem_filter hj)
  · intro h
    have hi := ha.mpr h
    exact ⟨_, ⟨_, ⟨label d i, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩, ⟨i, h.1⟩,
      List.mem_filterMap.mpr ⟨i, List.mem_filter.mpr ⟨hi, beq_self_eq_true _⟩, dif_pos h.1⟩, rfl⟩
theorem orderFree {other : List Candidate} (h : field.Perm other) :
    fieldReading d facts field = fieldReading d facts other := by
  have eq : applicable facts field = applicable facts other := by
    funext x; unfold applicable support; rw [h.countP_eq]
  simp only [fieldReading, fragments, groups, active, eq]

def volume {α : Type} (xs : List (List α)) := (xs.map List.length).prod
theorem altCount {α : Type} (xs : List (List α)) : (alternatives xs).length = volume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [alternatives, List.length_flatMap, ih, volume]
theorem unitsBound (fs : List (List PatternId)) (n : ℕ) (ne : ∀ xs ∈ fs, xs ≠ []) :
    volume ((fragmentUnitsAux n (fs.map fun xs => (⟨xs.filterMap cite⟩ : Fragment L))).filter (· ≠ []))
      ≤ volume fs := by
  induction fs generalizing n with
  | nil => simp [volume, fragmentUnitsAux]
  | cons x xs ih =>
    let us := unitsAt n (⟨x.filterMap cite⟩ : Fragment L)
    have h : us.length ≤ x.length := by
      have len (qs : List (Citation L)) (j : ℕ) : (unitsAtAux n j qs).length = qs.length := by
        induction qs generalizing j <;> simp_all [unitsAtAux]
      exact (len _ _).trans_le (List.length_filterMap_le _ _)
    change volume ((us :: _).filter _) ≤ x.length * volume xs
    rw [List.filter_cons]
    split
    · exact Nat.mul_le_mul h (ih _ (fun y hy => ne y (List.mem_cons_of_mem _ hy)))
    · have hp := List.length_pos_iff.mpr (ne x (by simp))
      exact (ih _ (fun y hy => ne y (List.mem_cons_of_mem _ hy))).trans (Nat.le_mul_of_pos_left _ hp)

variable (g : PatternGraph L) (p : Params) (ret : RetractionSpec L)
abbrev reading := fieldReading d facts field
abbrev members := (construct (reading d facts field) g p ret).members
theorem rowsAtZero (hk : p.k = 0) :
    members d facts field g p ret = structuralDedup (allReadingCascades (reading d facts field)) ∧
    (members d facts field g p ret).length ≤ volume (fragments d facts field) + 1 := by
  refine ⟨construct_k_zero _ _ _ _ hk, ?_⟩
  apply (policy_count_le_reading_plus_k _ _ _ _).trans
  rw [hk, add_zero]
  apply Nat.add_le_add
  · apply (List.length_filter_le _ _).trans
    apply (List.length_filterMap_le _ _).trans
    rw [altCount]
    apply unitsBound
    intro xs hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    simp only [groups, List.mem_reverse, List.mem_dedup, List.mem_map] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hi, beq_self_eq_true _⟩)
  · apply (List.length_filter_le _ _).trans
    change (match cascadeOfUnits? (supportedUnits (reading d facts field)).flatten with
      | some c => [c] | none => []).length ≤ 1
    split <;> simp
def mapped := (d.order.filter fun i => (d.pattern i).isSome).length
def constructionWork := mapped d * field.length + mapped d ^ 2 + volume (fragments d facts field) + 1
def work := constructionWork d facts field +
  SelectionBudget.work d (reading d facts field) g p ret field.length
theorem workBound (hk : p.k = 0) :
    work d facts field g p ret ≤ L.card * field.length + L.card ^ 2 + (L.card ^ L.card + 1) +
      (L.card ^ L.card + 1) * (SelectionBudget.longest d * L.card * field.length + L.card) := by
  have n : d.order.length = L.card := by rw [← List.toFinset_card_of_nodup d.unique, d.covers]
  have m : mapped d ≤ L.card := (List.length_filter_le _ _).trans n.le
  have a : (active d facts field).length ≤ L.card := (List.length_filter_le _ _).trans n.le
  have v : volume (fragments d facts field) ≤ L.card ^ L.card := by
    apply (List.prod_le_pow_card _ L.card ?_).trans
    · have h : (fragments d facts field).length ≤ L.card := by
        simp only [fragments, groups, List.length_map, List.length_reverse]
        exact (List.dedup_sublist _).length_le.trans (by simpa using a)
      rw [List.length_map]
      by_cases z : L.card = 0
      · rw [show (fragments d facts field).length = 0 by omega, z]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) h
    · intro k hk
      obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hk
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact (List.length_filter_le _ _).trans a
  have hm := Nat.mul_le_mul_right field.length m
  have hz := Nat.pow_le_pow_left m 2
  exact Nat.add_le_add (by unfold constructionWork; omega)
    (Nat.mul_le_mul_right _ ((rowsAtZero d facts field g p ret hk).2.trans (Nat.add_le_add_right v 1)))
namespace Example
open SelectionMissionField.Example (ledger)
open SelectionMissionReading.Example (empty quiet absent)
open SelectionMissionField (rankKey)
open SelectionGOverCascades.SelectionPattern
abbrev lib : Library := {0,1,2,3,4}
def f := SelectionMissionField.facts ledger
def xs := SelectionMissionField.field ledger
def steps : SelectionPattern → List R20Step.SelectionStep
  | .findOutBeforeBuilding => findOut (fun t => (f t).giraffe) (rankKey ledger)
  | .onlyWhatCanStartNow => [.readyGate]
  | .prepareTheGround => [.byCone]
  | .whatOthersWaitOnFirst => [.byUnblocks]
  | .servesAWay => [.gate fun a => (f a.target).placedWork]
def code : StepCode lib :=
  ⟨[0,1,2,3,4], by decide, by decide, fun i =>
    [onlyWhatCanStartNow, prepareTheGround, whatOthersWaitOnFirst, findOutBeforeBuilding, servesAWay][i]?, steps⟩
def graph : PatternGraph lib := ⟨∅, by simp⟩
def params : Params := ⟨0, fun _ => 0⟩
def ret0 : RetractionSpec lib := ⟨fun _ _ _ => [], by simp, by simp, by simp, by simp, by simp, by simp⟩
abbrev cs := members code f xs graph params ret0
theorem counts : [onlyWhatCanStartNow, prepareTheGround, whatOthersWaitOnFirst,
    findOutBeforeBuilding, servesAWay].map (support f xs) = [2,0,0,1,0] := by decide +kernel
theorem pieces : fragments code f xs = [[0],[3]] := by decide +kernel
theorem twice (a b : Cascade lib) (h : a = b) : structuralDedup [a,b] = [a] := by
  subst b; rw [structuralDedup]; simp [structurallyDifferent, structuralDedup]
theorem shape : cs.map (fun x => x.units.image (·.pattern)) = [{0,3}] := by
  rw [show cs = _ from construct_k_zero _ _ _ _ rfl]
  have he : reading code f xs = ⟨[⟨[⟨0, by decide⟩]⟩, ⟨[⟨3, by decide⟩]⟩]⟩ := by
    rw [reading, fieldReading, pieces]; rfl
  rw [he]
  simp +decide [allReadingCascades, readingCascades, readingFactsB, rawReadingCascades, lib,
    supportedUnits, fragmentUnitsAux, unitsAt, unitsAtAux, alternatives, cascadeOfUnits?,
    directedEdges, adjacentFragments, overlapPairs, readingFragment]
  refine ⟨_, twice _ _ rfl, ?_⟩
  simp
open SelectionCascadeTrial SelectionBenefitScore DarkTower.AIF PolicyPrecision
theorem count : cs.length = 1 := by simpa using congrArg List.length shape
def pol : SelectionPolicy := ⟨[onlyWhatCanStartNow, findOutBeforeBuilding],
  [.readyGate, gate (fun t => (f t).giraffe), SelectionRankEvidence.rankStep (rankKey ledger)]⟩
theorem compiled (i : Fin cs.length) : compile code (cs.get i) = .ok pol := by
  have h : (cs.get i).units.image (·.pattern) = {0,3} := by
    have eq := congrArg (fun ys : List Library => ys[i.val]?) shape
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (i.isLt.trans_le count.le))
    rw [List.getElem?_map, List.getElem?_eq_getElem i.isLt] at eq
    exact Option.some.inj (eq.trans (by rw [hi]; rfl))
  have ok : (cs.get i).units.toList.find? (fun u => (code.pattern u.pattern).isNone) = none := by
    apply List.find?_eq_none.mpr
    intro u hu
    have hh := Finset.mem_image_of_mem (fun x => x.pattern) (Finset.mem_toList.mp hu)
    rw [h] at hh
    simp at hh
    rcases hh with e | e <;> simp [code, e]
  unfold compile SelectionPolicyConstruction.compile
  simp only [base, ok, SelectionPolicyConstruction.patterns, h]
  rfl
def m := SelectionMissionReading.menu empty quiet R1ThreeAxesWitness.pendingReading absent ledger
  (fun _ : Fin cs.length => pol) 1 R20Step.outerExampleRelation pref
def full : SelectionBudget.Full code (reading code f xs) graph params ret0 (SelectionMissionReading.Key String) :=
  ⟨fun _ x _ => by cases x <;> exact List.cons_ne_nil _ _, m, compiled,
    ⟨SelectionDecision.code, fun _ _ _ _ => rfl⟩⟩
theorem everyRowFires (i : Fin cs.length) (x : SelectionPattern) (h : x ∈ (m.policies i).patterns) :
    ∃ a ∈ xs, CascadeTransition.guard (interpret x) (initialTokens (f a.target)) := by
  change x ∈ [onlyWhatCanStartNow, findOutBeforeBuilding] at h
  simp at h
  rcases h with rfl | rfl
  · exact ⟨⟨1,1⟩, by rw [xs, SelectionMissionField.Example.values.1]; simp, by decide +kernel⟩
  · exact ⟨⟨2,1⟩, by rw [xs, SelectionMissionField.Example.values.1]; simp, by decide +kernel⟩
theorem noPick (i : Fin cs.length) : pick m i = none := by
  simp only [pick, row, m, SelectionMissionReading.menu, SelectionCascadeScores.scorePolicy,
    pol, SelectionMissionField.Example.values.1, R20Step.cascadePick, R20Step.applySelectionCascade,
    List.foldl_cons, List.foldl_nil, R20Step.applySelectionStep, gate, SelectionRankEvidence.rankStep,
    List.filter, R20Step.GiraffeFacts.ready]
  rfl
theorem admitted : Admitted m := by
  intro i
  have hp := noPick i
  unfold pick row SelectionCascadeScores.scorePolicy at hp
  unfold SelectionCascadeTrial.score row
  rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
  dsimp only at hp ⊢
  rw [hp]; simp only [Option.bind_none, Option.some.injEq]
  let a := benefitCandidate pol ∅ 1 zero_le_one le_rfl .stopTheLine
  have ac : acyclicDescent (Proof2.ContainmentOrder.containmentOrder (pat pol)) :=
    fun i => SelectionGOverChains.not_reach_of_none i (by
      intro j; fin_cases i <;> fin_cases j <;> simp [Proof2.ContainmentOrder.containmentOrder, pat, pol, interpret, mkPattern]) i
  have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (CascadeEFE.push (CascadeEFE.prediction a.initial (CascadeCoApplyG.coKernel (pat pol)) (t.val + 1))
        a.observation) (pref t) := fun t _ d _ _ => by fin_cases t; exact positive d
  change ∃ v, GOverCascades.cascadeGrainG a 1 pref = .ok v
  simp only [GOverCascades.cascadeGrainG, CascadeCoApplyGNovelty.scoreCascadeCoN,
    CascadeCoApplyG.scoreCascadeCo, show a.patterns = some (pat pol) from rfl, dif_pos ac,
    CascadeCoApplyG.scoreWithKernel, dif_pos adm]
  exact ⟨_, rfl⟩

theorem costs : constructionWork code f xs = 42 ∧
    SelectionBudget.work code (reading code f xs) graph params ret0 xs.length = 35 ∧
    work code f xs graph params ret0 = 77 := by
  have h : SelectionBudget.longest code = 2 := by
    apply le_antisymm
    · exact Finset.sup_le fun x _ => by cases x <;> decide
    · exact Finset.le_sup (f := fun x => (code.steps x).length) (Finset.mem_univ findOutBeforeBuilding)
  have a : constructionWork code f xs = 42 := by rw [constructionWork, pieces]; rfl
  have b : SelectionBudget.work code (reading code f xs) graph params ret0 xs.length = 35 := by
    rw [SelectionBudget.work, h, show SelectionBudget.rows (reading code f xs) graph params ret0 = 1 from count]
    rfl
  exact ⟨a,b,by rw [work,a,b]⟩
theorem decision (β : PolicyTemperature) (s : ℝ) :
    SelectionBudget.Bounded.run code (reading code f xs) graph params ret0 full
      (Habit.uniform _) β s none (77 - constructionWork code f xs) = .ok ⟨35,35,.stopEpoch⟩ := by
  rw [costs.1]
  have hw : SelectionBudget.work code (reading code f xs) graph params ret0 full.menu.field.length = 35 := costs.2.1
  rw [SelectionBudget.Bounded.sameWithin _ _ _ _ _ _ _ _ _ _ _ hw.le, hw]
  have result : SelectionDecision.run full.menu full.keys (Habit.uniform _) β s none = .ok .stopEpoch := by
    rw [SelectionDecision.run, dif_neg (show cs.length ≠ 0 by rw [count]; decide),
      dif_pos (show Admitted full.menu from admitted), SelectionDecision.decide]
    rw [if_neg (by simp [full, m, SelectionMissionReading.menu, SelectionMissionField.Example.values.1])]
    exact if_pos (by rintro ⟨i,hi⟩; have h : (pick m i).isSome = true := hi.1; rw [noPick] at h; contradiction)
  rw [result]
theorem undetermined : fragments code f [⟨2,1⟩] = [[3]] ∧
    (members code f [⟨2,1⟩] graph params ret0).length = 1 := by
  have h : fragments code f [⟨2,1⟩] = [[3]] := by decide +kernel
  refine ⟨h, ?_⟩
  rw [show members code f [⟨2,1⟩] graph params ret0 = _ from construct_k_zero _ _ _ _ rfl]
  rw [reading, fieldReading, h]
  simp +decide [allReadingCascades, readingCascades, readingFactsB, rawReadingCascades, lib,
    supportedUnits, fragmentUnitsAux, unitsAt, unitsAtAux, alternatives, cascadeOfUnits?, cite,
    directedEdges, adjacentFragments, overlapPairs, readingFragment]
  exact congrArg List.length (twice _ _ rfl)
theorem noGrowth : fragments code f [⟨1,1⟩,⟨2,1⟩] = [[0],[3]] ∧
    (members code f [⟨1,1⟩,⟨2,1⟩] graph params ret0).length = 1 := by
  have h : fragments code f [⟨1,1⟩,⟨2,1⟩] = [[0],[3]] := by decide +kernel
  refine ⟨h, ?_⟩
  have r : reading code f [⟨1,1⟩,⟨2,1⟩] = reading code f xs := by rw [reading, reading, fieldReading, fieldReading, h, pieces]
  exact (congrArg (fun z => (construct z graph params ret0).members.length) r).trans count
def blank (_ : Target) : SelectionFacts := ⟨⟨.notReady,0,0⟩,false,false,false,false⟩
theorem noGuard : (reading code blank xs).fragments = [] ∧
    members code blank xs graph params ret0 = [] := by
  have h : fragments code blank xs = [] := by decide +kernel
  have e : (reading code blank xs).fragments = [] := by rw [reading, fieldReading, h]; rfl
  exact ⟨e, empty_reading_empty_policy_set _ _ _ _ e⟩
def vacant : Menu (members code blank xs graph params ret0).length String :=
  ⟨fun _ => pol, xs, blank, fun _ => none, fun _ => none, 1, R20Step.outerExampleRelation, pref, fun _ => SelectionLumped.certainChance⟩
theorem emptyMenu (β : PolicyTemperature) (s : ℝ) :
    SelectionDecision.run vacant ⟨SelectionDecision.code, fun _ _ _ _ => rfl⟩
      (Habit.uniform _) β s none = .error .emptyMenu := by
  rw [SelectionDecision.run, dif_pos (by rw [noGuard.2]; rfl)]
  exact if_neg (by simp [vacant, xs, SelectionMissionField.Example.values.1])
end Example
end
end DarkTower.WarMachine.SelectionFieldReading
