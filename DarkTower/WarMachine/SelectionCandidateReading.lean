import DarkTower.WarMachine.SelectionFieldReading
/-!
Candidate profiles supersede the field-wide fragments of SelectionFieldReading
for menu construction. Each reading uses only guards satisfied together.
We keep distinct nonempty profiles in lexicographic order and deduplicate
their rows structurally at k = 0. Positive k, readers for the four guard
flags, joint set beliefs, the explanation record and Q11 remain open. The combined charge is computed
here. Its general bound and the multi-reading budget wrapper remain open.
-/
namespace DarkTower.WarMachine.SelectionCandidateReading
open CascadeSpec SelectionGOverCascades SelectionStepLists SelectionFieldReading
open R20Step (Candidate Target)
noncomputable section
variable {L : Library} (d : StepCode L) (facts : Target → SelectionFacts) (field : List Candidate)
def profile (a : Candidate) := active d facts [a]
def profiles := ((field.map (profile d facts)).filter (· ≠ [])).toFinset.sort (· ≤ ·)
theorem orderFree {other : List Candidate} (h : field.Perm other) :
    profiles d facts field = profiles d facts other := by
  unfold profiles
  rw [List.toFinset_eq_of_perm _ _ ((h.map _).filter _)]
theorem memProfiles (xs : List PatternId) :
    xs ∈ profiles d facts field ↔ xs ≠ [] ∧ ∃ a ∈ field, profile d facts a = xs := by
  simp [profiles, and_comm]
def pieces (xs : List PatternId) := ((xs.map (label d)).reverse.dedup.reverse).map fun k =>
  xs.filter fun i => label d i == k
def readingOf (xs : List PatternId) : Reading L :=
  ⟨(pieces d xs).map fun ys => ⟨ys.filterMap cite⟩⟩
def raw := (profiles d facts field).flatMap fun xs => allReadingCascades (readingOf d xs)
def rows := structuralDedup (raw d facts field)
theorem emptyRows (h : profiles d facts field = []) : rows d facts field = [] := by
  rw [rows, raw, h, List.flatMap_nil, structuralDedup]
theorem identity {c : Cascade L} {xs : List (Cascade L)} (h : c ∈ xs) :
    ∃ b ∈ structuralDedup xs, b.structuralIdentity = c.structuralIdentity := by
  induction xs using structuralDedup.induct with
  | case1 => simp at h
  | case2 a xs ih =>
    rw [structuralDedup]
    by_cases e : a.structuralIdentity = c.structuralIdentity
    · exact ⟨a, by simp, e⟩
    have hc : c ∈ xs.filter (structurallyDifferent a) := by
      exact List.mem_filter.mpr ⟨(List.mem_cons.mp h).resolve_left (by rintro rfl; contradiction),
        by simp [structurallyDifferent,e]⟩
    have hh : ∃ b ∈ structuralDedup (xs.filter (structurallyDifferent a)), b.structuralIdentity = c.structuralIdentity := by
      simpa using ih (by simpa using hc)
    obtain ⟨b,hb,eq⟩ := hh
    exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩
theorem grows (a : Candidate) (c : Cascade L) (hc : c ∈ rows d facts field) :
    ∃ b ∈ rows d facts (a :: field), b.structuralIdentity = c.structuralIdentity := by
  apply identity
  obtain ⟨xs,hx,h⟩ := List.mem_flatMap.mp (mem_structuralDedup hc)
  obtain ⟨ne,y,hy,eq⟩ := (memProfiles _ _ _ _).mp hx
  exact List.mem_flatMap.mpr ⟨xs,(memProfiles _ _ _ _).mpr ⟨ne,y,List.mem_cons_of_mem _ hy,eq⟩,h⟩

theorem provenance (r : Reading L) (c : Cascade L) (hc : c ∈ allReadingCascades r)
    (u : CascadeSpec.Unit L) (hu : u ∈ c.units) : u.pattern ∈ r.citedPatterns := by
  have pick (xs : List (CascadeSpec.Unit L)) (h : cascadeOfUnits? xs = some c) : u ∈ xs := by
    unfold cascadeOfUnits? at h
    dsimp only at h
    split at h <;> cases h
    exact List.mem_toFinset.mp hu
  have inside : u ∈ (supportedUnits r).flatten := by
    rcases List.mem_append.mp hc with ha | ho
    · obtain ⟨xs, hx, eq⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter ha)
      have sub (ys : List (List (CascadeSpec.Unit L))) (zs : List (CascadeSpec.Unit L))
          (hz : zs ∈ alternatives ys) : zs ⊆ ys.flatten := by
        induction ys generalizing zs with
        | nil => simp [alternatives] at hz; simp [hz]
        | cons y ys ih =>
          obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
          obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_append.mpr (.inl hv)
          · exact List.mem_append.mpr (.inr (ih w hw hz))
      exact sub _ _ hx (pick xs eq)
    · have h := List.mem_of_mem_filter ho
      change c ∈ (match cascadeOfUnits? (supportedUnits r).flatten with
        | some a => [a] | none => []) at h
      split at h
      · rename_i v eq
        rw [← List.mem_singleton.mp h] at eq
        exact pick _ eq
      · simp at h
  obtain ⟨xs, hx, h⟩ := List.mem_flatten.mp inside
  have step (fs : List (Fragment L)) (n : ℕ) (hxs : xs ∈ fragmentUnitsAux n fs) :
      ∃ f ∈ fs, ∃ a ∈ f.citations, a.pattern = u.pattern := by
    induction fs generalizing n with
    | nil => simp [fragmentUnitsAux] at hxs
    | cons f fs ih =>
      rcases List.mem_cons.mp hxs with eq | tail
      · rw [eq] at h
        have hit (qs : List (Citation L)) (j : ℕ) (hh : u ∈ unitsAtAux n j qs) :
            ∃ a ∈ qs, a.pattern = u.pattern := by
          induction qs generalizing j with
          | nil => simp [unitsAtAux] at hh
          | cons a qs ind =>
            rcases List.mem_cons.mp hh with rfl | rest
            · exact ⟨a, by simp, rfl⟩
            · obtain ⟨b, hb, e⟩ := ind _ rest
              exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
        exact ⟨f, by simp, hit _ _ h⟩
      · obtain ⟨a, ha, e⟩ := ih _ tail
        exact ⟨a, List.mem_cons_of_mem _ ha, e⟩
  obtain ⟨f, hf, a, ha, e⟩ := step r.fragments 0 (List.mem_of_mem_filter hx)
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨a, ha, e⟩⟩)
theorem commonWitness (c : Cascade L) (hc : c ∈ rows d facts field) :
    ∃ a ∈ field, ∀ u ∈ c.units, ∃ x, d.pattern u.pattern = some x ∧
      CascadeTransition.guard (interpret x) (initialTokens (facts a.target)) := by
  obtain ⟨xs,hx,hr⟩ := List.mem_flatMap.mp (mem_structuralDedup hc)
  obtain ⟨_,a,ha,rfl⟩ := (memProfiles _ _ _ _).mp hx
  refine ⟨a,ha,fun u hu => ?_⟩
  have cit : u.pattern ∈ (fieldReading d facts [a]).citedPatterns := provenance _ c hr u hu
  obtain ⟨x,eq,hi⟩ := ((cited d facts [a] _).mp cit).2
  exact ⟨x,eq,by simpa only [applicable, support, decide_eq_true_eq, List.countP_pos_iff, List.mem_singleton, exists_eq_left] using hi⟩
def charge (xs : List PatternId) := xs.length ^ 2 + (allReadingCascades (readingOf d xs)).length
def constructionWork := mapped d * field.length + field.length ^ 2 +
  ((profiles d facts field).map (charge d)).sum
def work := constructionWork d facts field + (rows d facts field).length *
  (SelectionBudget.longest d * L.card * field.length + L.card)
theorem rowCount (xs : List PatternId) :
    (allReadingCascades (readingOf d xs)).length ≤ volume (pieces d xs) + 1 := by
  rw [allReadingCascades,List.length_append]
  apply Nat.add_le_add
  · apply (List.length_filter_le _ _).trans
    apply (List.length_filterMap_le _ _).trans
    rw [altCount]
    apply unitsBound
    intro ys hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_reverse,List.mem_dedup,List.mem_map] at hk
    obtain ⟨i,hi,rfl⟩ := hk
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hi,beq_self_eq_true _⟩)
  · apply (List.length_filter_le _ _).trans
    change (match cascadeOfUnits? (supportedUnits (readingOf d xs)).flatten with
      | some c => [c] | none => []).length ≤ 1
    split <;> simp
namespace Example
open SelectionFieldReading.Example (code f xs)
open SelectionMissionField.Example (ledger)
open SelectionMissionReading.Example (empty quiet absent one)
open SelectionGOverCascades.SelectionPattern
open SelectionCascadeTrial SelectionBenefitScore SelectionR1 R1ThreeAxes
open DarkTower.AIF PolicyPrecision
abbrev lib := SelectionFieldReading.Example.lib
abbrev cs := rows code f xs
theorem candidates : xs.map (profile code f) = [[0],[3],[0]] := by decide +kernel
theorem distinct : profiles code f xs = [[0],[3]] := by
  rw [profiles,candidates]
  apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide)
  exact (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).mpr (by simp [or_comm])
theorem pair (a b c d : Cascade lib) (h : a = b) (e : c = d) (ha : a.units.image (·.pattern) = {0}) (hc : c.units.image (·.pattern) = {3}) :
    (structuralDedup [a,b,c,d]).map (fun c => c.units.image (·.pattern)) = [{0},{3}] := by
  have ne : a.structuralIdentity ≠ c.structuralIdentity := by
    intro h
    have hh := congrArg (fun z : StructuralIdentity => z.units.image Prod.snd) h
    simp [Cascade.structuralIdentity, Finset.image_image] at hh
    change a.units.image (·.pattern) = c.units.image (·.pattern) at hh
    rw [ha,hc] at hh; contradiction
  subst b d
  rw [structuralDedup]
  simp [structurallyDifferent, ne, SelectionFieldReading.Example.twice _ _ rfl, ha, hc]
theorem shape : cs.map (fun c => c.units.image (·.pattern)) = [{0},{3}] := by
  unfold cs rows raw
  rw [distinct]
  simp +decide [readingOf,pieces,code,label,component,cite,allReadingCascades,
    readingCascades, readingFactsB, rawReadingCascades, supportedUnits, fragmentUnitsAux,
    unitsAt, unitsAtAux, alternatives, cascadeOfUnits?, directedEdges, adjacentFragments,
    overlapPairs, readingFragment]
  exact pair _ _ _ _ rfl rfl (by simp) (by simp)
def pol : Fin 2 → SelectionPolicy := ![policy, ⟨[findOutBeforeBuilding], code.steps findOutBeforeBuilding⟩]
theorem compiled : cs.map (compile code) = [.ok (pol 0), .ok (pol 1)] := by
  have h (c : Cascade lib) (hc : c.units.image (·.pattern) = {0} ∨ c.units.image (·.pattern) = {3}) :
      compile code c = .ok (if c.units.image (·.pattern) = {0} then pol 0 else pol 1) := by
    have ok : c.units.toList.find? (fun u => (code.pattern u.pattern).isNone) = none := by
      apply List.find?_eq_none.mpr
      intro u hu
      have hh := Finset.mem_image_of_mem (fun x => x.pattern) (Finset.mem_toList.mp hu)
      rcases hc with e | e <;> rw [e] at hh <;> simp [code, show u.pattern = _ from Finset.mem_singleton.mp hh]
    unfold compile SelectionPolicyConstruction.compile
    simp only [base, ok, SelectionPolicyConstruction.patterns]
    rcases hc with e | e <;> rw [e] <;> simp [code, pol, policy, SelectionFieldReading.Example.steps, Except.map]
  let fn : Library → Except (SelectionPolicyConstruction.CompileFailure lib) SelectionPolicy := fun t => Except.ok (if t = {0} then pol 0 else pol 1)
  calc
    _ = (cs.map (fun c => c.units.image (·.pattern))).map fn := by
      rw [List.map_map]; apply List.map_congr_left
      intro c hc; exact h c (by simpa [shape] using List.mem_map_of_mem (f := fun c : Cascade lib => c.units.image (·.pattern)) hc)
    _ = _ := by rw [shape]; simp [fn]
def m (os : String → List Bool) := SelectionMissionReading.menu empty os R1ThreeAxesWitness.pendingReading
  absent ledger pol 1 R20Step.outerExampleRelation pref
def q (b : Bool) : ℝ := if b then 5/7 else 3/5
def stream (b : Bool) := if b then one else quiet
def G (b : Bool) : Fin 2 → ℝ := ![riskTwo (q b) (11/23) (1/23) - 1/4, Real.log (23/3) - 1/4]
theorem picks (b : Bool) : pick (m (stream b)) 0 = some 1 ∧ pick (m (stream b)) 1 = some 2 := ⟨rfl,rfl⟩
theorem scores (b : Bool) (i : Fin 2) : SelectionCascadeTrial.score (m (stream b)) i = some (.ok (G b i)) := by
  rcases show i = 0 ∨ i = 1 by fin_cases i <;> simp with rfl | rfl
  · have h : (m (stream b)).reading (.inl "x") = some (if b then
        update R1ThreeAxesWitness.uniform R1ThreeAxesWitness.pendingReading [true]
          (by rw [R1ThreeAxesWitness.evid_pending]; norm_num) else R1ThreeAxesWitness.uniform) := by
      cases b
      · rfl
      · simp [m, stream, SelectionMissionReading.menu, SelectionMissionReading.menuInputs,
          SelectionMissionReading.readAt, SelectionMissionReading.decode, empty, absent, one,
          R1ThreeAxesWitness.evid_pending, Except.toOption]
    have hp := (picks b).1
    unfold pick row SelectionCascadeScores.scorePolicy at hp
    unfold SelectionCascadeTrial.score row
    rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
    dsimp only at hp ⊢
    rw [hp]
    change ((m (stream b)).reading (.inl "x")).map _ = _
    rw [h]; cases b
    · exact congrArg (fun z => some z) ((SelectionBenefitScore.score _ _ _).trans (by simp [SelectionMissionReading.priorQ, G, q]))
    · exact congrArg (fun z => some z) ((SelectionBenefitScore.score _ _ _).trans (by simp [SelectionMissionReading.pendingQ, G, q]))
  · have h := SelectionStepLists.Example.score false
    rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)] at h
    rw [show R20Step.cascadePick (SelectionStepLists.Example.policy false).steps
      (fun t => (SelectionStepLists.Example.facts t).giraffe) SelectionStepLists.Example.field = _ from
        SelectionStepLists.Example.picks.1] at h
    have hp := (picks b).2
    unfold pick row SelectionCascadeScores.scorePolicy at hp
    unfold SelectionCascadeTrial.score row
    rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
    dsimp only at hp ⊢
    rw [hp]
    exact congrArg Prod.snd h
def admitted (b : Bool) : Admitted (m (stream b)) := fun i => ⟨_, scores b i⟩
theorem lower (b : Bool) : G b 0 < G b 1 := by
  let t := q b
  have ht : 3/5 ≤ t ∧ t ≤ 5/7 := by cases b <;> norm_num [t,q]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < t*3/11 by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 3*(1-t) by linarith)
  have a : Real.log (t/(11/23)) = Real.log (23/3) + Real.log (t*3/11) := by
    rw [← Real.log_mul (by norm_num) (by linarith : t*3/11 ≠ 0)]
    congr 1; ring
  have z : Real.log ((1-t)/(1/23)) = Real.log (23/3) + Real.log (3*(1-t)) := by
    rw [← Real.log_mul (by norm_num) (by linarith : 3*(1-t) ≠ 0)]
    congr 1; ring
  change riskTwo t _ _ - 1/4 < Real.log (23/3) - 1/4
  rw [riskTwo,a,z]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-t by linarith), mul_nonneg (show 0 ≤ t-3/5 by linarith)
      (show 0 ≤ 5/7-t by linarith)]
def keys (b : Bool) : SelectionDecision.Keying (m (stream b)) := ⟨SelectionDecision.code, by
  intro i j hp _
  fin_cases i <;> fin_cases j <;> simp [show pick (m (stream b)) 0 = some 1 from (picks b).1,
    show pick (m (stream b)) 1 = some 2 from (picks b).2] at hp ⊢⟩
variable (β : PolicyTemperature)
theorem masses (b : Bool) :
    mass _ (admitted b) (Habit.uniform _) β 1 < mass _ (admitted b) (Habit.uniform _) β 0 :=
  massLt _ _ _ _ _ (scores b) (fun _ => rfl) one_pos (lower b)
theorem massValues (b : Bool) (i : Fin 2) :
    mass _ (admitted b) (Habit.uniform _) β i =
      extendedPolicyPosterior β (Habit.uniform (Policy (Fin 2) 1)) (fun _ => 0) (fun π => ↑(G b (π 0))) (fun _ => i) :=
  taskMass _ _ _ _ _ (scores b) i
theorem decision (b : Bool) (s : ℝ) (hs : G b 0 < s) :
    SelectionDecision.run (m (stream b)) (keys b) (Habit.uniform _) β s none =
      .ok (.chosen (SelectionDecision.key _ (keys b) 0) {0} {SelectionDecision.key _ (keys b) 0} none) := by
  classical
  let k := keys b
  let h := admitted b
  have hw : SelectionDecision.eligible (m (stream b)) s 0 :=
    ⟨by rw [(picks b).1]; rfl, _, scores b 0, hs⟩
  have ht : SelectionDecision.tied _ k h (Habit.uniform _) β s = {SelectionDecision.key _ k 0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, ?_⟩, rfl⟩
      intro j _
      fin_cases j
      · exact le_rfl
      · exact (masses β b).le
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      fin_cases i
      · rfl
      · exact False.elim ((masses β b).not_ge ((Finset.mem_filter.mp hi).2.2 0 hw))
  have hg : SelectionDecision.group _ k (SelectionDecision.key _ k 0) = {0} := by
    ext j; rw [SelectionDecision.members]
    fin_cases j <;> simp [(picks b).1, (picks b).2]
  rw [SelectionDecision.run, dif_neg (by decide), dif_pos h]
  change SelectionDecision.decide _ k h _ _ _ _ = _
  simp [SelectionDecision.decide, show (m (stream b)).field ≠ [] from by
    simp [m, SelectionMissionReading.menu, SelectionMissionField.Example.values.1],
    show ∃ i, SelectionDecision.eligible (m (stream b)) s i from ⟨0,hw⟩, ht, SelectionDecision.drawAt, hg, k]

theorem costs : constructionWork code f xs = 30 ∧ work code f xs = 100 := by
  have n : cs.length = 2 := by simpa using congrArg List.length shape
  have h : SelectionBudget.longest code = 2 :=
    le_antisymm (Finset.sup_le fun x _ => by cases x <;> decide)
      (Finset.le_sup (f := fun x => (code.steps x).length) (Finset.mem_univ findOutBeforeBuilding))
  have a : constructionWork code f xs = 30 := by
    rw [constructionWork, distinct]
    rfl
  exact ⟨a, by rw [work,a,h,show (rows code f xs).length = 2 from n]; rfl⟩

def placed (t : Target) : SelectionFacts := { f t with placedWork := true }
theorem control : profile code placed ⟨1,1⟩ = [0,4] ∧ pieces code [0,4] = [[0,4]] := by decide +kernel
theorem controlRows :
    (allReadingCascades (readingOf code [0,4])).map (fun c => c.units.image (·.pattern)) =
      [{0},{4},{0,4}] := by rfl
end Example
end
end DarkTower.WarMachine.SelectionCandidateReading
