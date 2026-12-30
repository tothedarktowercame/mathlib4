import DarkTower.WarMachine.SelectionBenefitUnrealised
/-!
Reserve the combined construction and selection charge before scoring.
Every constructed member has its own compiled index. An excess refuses
the whole run. The bounds count the specified logical slots, not sort
comparisons or the production of the publication account.
-/
namespace DarkTower.WarMachine.SelectionBoundedChoice
open CascadeSpec SelectionGOverCascades SelectionStepLists SelectionCandidateReading
open SelectionCascadeTrial DarkTower.AIF PolicyPrecision SelectionDraw
open R20Step (Target Candidate)
noncomputable section
variable {L : Library} (d : StepCode L) (facts : Target → SelectionFacts) (field : List Candidate)
abbrev work := SelectionCandidateReading.work d facts field
abbrev Refusal := SelectionBudget.Refusal
abbrev Outcome := SelectionBudget.Outcome
structure Full (B : Type) (count : ℕ := (rows d facts field).length) where
  size : count = (rows d facts field).length
  sound : SelectionBudget.Sound d
  menu : Menu count B
  sameField : menu.field = field
  sameFacts : menu.facts = facts
  compiled : ∀ i, compile d ((rows d facts field).get (Fin.cast size i)) = .ok (menu.policies i)
  keys : SelectionDecision.Keying menu
namespace Bounded
variable {B : Type} {count : ℕ} (m : Full d facts field B count)
  (E : Habit (Policy (Fin count) 1)) (β : PolicyTemperature)
  (stopG : ℝ) (draw : Option Draw) (budget : ℕ)
def run : Except (Refusal count) (Outcome count) :=
  if budget < work d facts field then .error (.overBudget (work d facts field) budget)
  else match SelectionDecision.run m.menu m.keys E β stopG draw with
    | .error e => .error (.decision e)
    | .ok o => .ok ⟨work d facts field, budget, o⟩
theorem refusesOver (h : budget < work d facts field) :
    run d facts field m E β stopG draw budget = .error (.overBudget (work d facts field) budget) := by
  simp only [run, if_pos h]
theorem sameWithin (h : work d facts field ≤ budget) :
    run d facts field m E β stopG draw budget =
      match SelectionDecision.run m.menu m.keys E β stopG draw with
      | .error e => .error (.decision e)
      | .ok o => .ok ⟨work d facts field, budget, o⟩ := by
  simp only [run, if_neg (not_lt.mpr h)]
theorem monotone {budget' : ℕ} (le : budget ≤ budget') {o}
    (h : run d facts field m E β stopG draw budget = .ok o) :
    run d facts field m E β stopG draw budget' = .ok {o with budget := budget'} := by
  have hw : work d facts field ≤ budget := by
    by_contra hn
    rw [refusesOver _ _ _ _ _ _ _ _ _ (not_le.mp hn)] at h
    cases h
  rw [sameWithin _ _ _ _ _ _ _ _ _ hw] at h
  rw [sameWithin _ _ _ _ _ _ _ _ _ (hw.trans le)]
  split at h
  · cases h
  · cases h; rfl
end Bounded
theorem workBound :
    work d facts field ≤ L.card * field.length + field.length ^ 2 +
      field.length * (L.card ^ 2 + (L.card ^ L.card + 1)) +
      field.length * (L.card ^ L.card + 1) * (SelectionBudget.longest d * L.card * field.length + L.card) := by
  have len : d.order.length = L.card := by rw [← List.toFinset_card_of_nodup d.unique,d.covers]
  have m : SelectionFieldReading.mapped d ≤ L.card := (List.length_filter_le _ _).trans len.le
  have a : (profiles d facts field).length ≤ field.length := by
    rw [profiles, Finset.length_sort]
    exact (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans (List.length_map _).le)
  have size (xs) (h : xs ∈ profiles d facts field) : xs.length ≤ L.card := by
    obtain ⟨_,u,_,rfl⟩ := (memProfiles _ _ _ _).mp h
    exact (List.length_filter_le _ _).trans len.le
  have bound (xs) (h : xs ∈ profiles d facts field) :
      (allReadingCascades (readingOf d xs)).length ≤ L.card ^ L.card + 1 := by
    apply (rowCount d xs).trans
    apply Nat.add_le_add_right
    have z := size xs h
    apply (List.prod_le_pow_card _ L.card ?_).trans
    · have h' : (pieces d xs).length ≤ L.card := by
        simp only [pieces,List.length_map,List.length_reverse]
        exact (List.dedup_sublist _).length_le.trans (by simpa using z)
      rw [List.length_map]
      exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr ((memProfiles _ _ _ _).mp h).1) z) h'
    · intro k hk
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hk
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact (List.length_filter_le _ _).trans z
  have sum (f : List PatternId → ℕ) (k : ℕ) (hf : ∀ xs ∈ profiles d facts field, f xs ≤ k) :
      ((profiles d facts field).map f).sum ≤ field.length * k := by
    apply (List.sum_le_card_nsmul _ k ?_).trans
    · rw [List.length_map, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ a
    · intro i hi; obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hi; exact hf xs hx
  have nr : (rows d facts field).length ≤ field.length * (L.card ^ L.card + 1) := by
    apply (length_structuralDedup_le _).trans
    rw [raw,List.length_flatMap]
    exact sum _ _ bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _)
    (sum _ _ fun xs hx => Nat.add_le_add (Nat.pow_le_pow_left (size xs hx) _) (bound xs hx)))
    (Nat.mul_le_mul_right _ nr)
namespace Five
open SelectionFieldReading.Example (code lib)
def possible : List (List PatternId) :=
  [[0],[1],[2],[3],[4],[0,1],[0,2],[0,4],[1,2],[1,3],[1,4],[2,4],
   [0,1,2],[0,1,4],[0,2,4],[1,2,4],[0,1,2,4]]
def keys (xs : List PatternId) := (allReadingCascades (readingOf code xs)).map Cascade.structuralIdentity
def catalogue := (possible.map (fun xs => (keys xs).getLast?)) ++
  [(keys [0,1,2])[1]?, (keys [0,1,4])[1]?, (keys [0,2])[1]?, (keys [0,4])[1]?,
   (keys [0,2,4])[2]?, (keys [1,2,4])[1]?, (keys [0,1,2,4])[2]?]
theorem inCatalogue (xs : List PatternId) (h : xs ∈ possible) (x : StructuralIdentity)
    (hx : x ∈ keys xs) : some x ∈ catalogue := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
  have eq : (keys xs)[i]? = some x := (List.getElem?_eq_getElem hi).trans (congrArg some e)
  rw [← eq]
  simp only [possible, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have hi' : i < 4 := lt_of_lt_of_le hi (by decide +kernel)
  all_goals interval_cases i <;> try exact False.elim ((by decide +kernel : ¬ _ ) hi)
  · exact List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨1, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨1, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨2, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨2, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨3, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨3, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨4, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨4, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨5, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨5, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨19, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨6, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨20, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨7, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨8, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨8, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨9, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨9, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨10, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨10, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨2, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨20, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨11, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨5, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨17, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨12, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨5, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨18, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨13, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨19, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨21, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨14, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨8, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨22, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨15, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨5, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨17, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨23, by decide +kernel, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨16, by decide +kernel, rfl⟩
def sample (st : R20Step.ReadinessStatus) (u v pl need later non : Bool) : SelectionFacts :=
  ⟨⟨st,u.toNat,v.toNat⟩,pl,need,later,non⟩
theorem finite : ∀ st u v pl need later non,
    let xs := profile code (fun _ => sample st u v pl need later non) ⟨1,1⟩
    xs ≠ [] → xs ∈ possible := by decide +kernel
theorem allowed (F : Target → SelectionFacts) (a : Candidate) :
    profile code F a ≠ [] → profile code F a ∈ possible := by
  let x := F a.target
  let y := sample x.giraffe.status (decide (0 < x.giraffe.unblocks)) (decide (0 < x.giraffe.cone))
    x.placedWork x.unmetNeed x.namedLaterItem x.nonWorkPlacement
  have eq : initialTokens x = initialTokens y := by
    by_cases h : 0 < x.giraffe.unblocks <;> by_cases k : 0 < x.giraffe.cone <;>
      simp [y,sample,initialTokens,h,k]
  have e : profile code F a = profile code (fun _ => y) ⟨1,1⟩ := by
    have h : SelectionFieldReading.applicable F [a] = SelectionFieldReading.applicable (fun _ => y) [⟨1,1⟩] := by
      funext i; simp only [SelectionFieldReading.applicable, SelectionFieldReading.support,
        List.countP_cons,List.countP_nil, show F a.target = x from rfl,eq]
    rw [profile, profile, SelectionFieldReading.active, SelectionFieldReading.active, h]
  rw [e]; exact finite _ _ _ _ _ _ _
theorem rowsBound (F : Target → SelectionFacts) (ys : List Candidate) :
    (rows code F ys).length ≤ 24 := by
  let f := fun c : Cascade lib => some c.structuralIdentity
  have nd : ((rows code F ys).map f).Nodup :=
    List.pairwise_map.mpr ((structuralDedup_pairwise _).imp fun h e => h (Option.some.inj e))
  have sub : (rows code F ys).map f ⊆ catalogue := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
    obtain ⟨xs,hx,hr⟩ := List.mem_flatMap.mp (mem_structuralDedup hc)
    obtain ⟨ne,a,_,rfl⟩ := (memProfiles _ _ _ _).mp hx
    exact inCatalogue _ (allowed F a ne) _ (List.mem_map_of_mem hr)
  have size := (nd.subperm sub).length_le
  rw [List.length_map] at size
  exact size
theorem unique : (catalogue.map (fun x => x.map StructuralIdentity.units)).Nodup := by decide +kernel
theorem charges : (possible.map (charge code)).sum = 129 := by decide +kernel
def witness (i : Target) : SelectionFacts :=
  let xs := possible[i]?.getD []
  sample (if 3 ∈ xs then .undetermined else .ready) (decide (2 ∈ xs)) (decide (1 ∈ xs))
    (decide (4 ∈ xs)) (decide (0 ∉ xs)) true false
def fieldAll : List Candidate := (List.range 17).map fun i => ⟨i,1⟩
theorem sharp : (rows code witness fieldAll).length = 24 := by
  let f := fun c : Cascade lib => some c.structuralIdentity
  have take (xs : List PatternId) (j : ℕ) (hj : j < (keys xs).length) (hx : xs ∈ possible) :
      (keys xs)[j]? ∈ (rows code witness fieldAll).map f := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have mem : possible[i] ∈ profiles code witness fieldAll := by
      have e : ∀ i : Fin 17, profile code witness ⟨i.val,1⟩ = possible[i.val] ∧ possible[i.val] ≠ [] :=
        by decide +kernel
      have z := e ⟨i,hi⟩
      exact (memProfiles _ _ _ _).mpr ⟨z.2,_,List.mem_map_of_mem (List.mem_range.mpr hi),z.1⟩
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.getElem_mem (l := keys possible[i]) hj)
    obtain ⟨b,hb,eb⟩ := identity (xs := raw code witness fieldAll) (List.mem_flatMap.mpr ⟨_,mem,hc⟩)
    rw [List.getElem?_eq_getElem hj, ← eq, ← eb]
    exact List.mem_map_of_mem hb
  have sub : catalogue ⊆ (rows code witness fieldAll).map f := by
    intro x h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp h
      rw [List.getLast?_eq_getElem?]
      apply take _ _ _ hx
      have pos : ∀ i : Fin 17, 0 < (keys possible[i.val]).length := by decide +kernel
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
      have : 0 < (keys possible[i]).length := pos ⟨i,hi⟩
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact take _ _ (by decide +kernel) (by decide +kernel)
  have size := ((List.Nodup.of_map _ unique).subperm sub).length_le
  rw [List.length_map] at size
  exact le_antisymm (rowsBound _ _) size
end Five
namespace Example
open SelectionFieldReading.Example (code)
open SelectionBenefitScore (policy)
abbrev A := SelectionBenefitRequired.Example.m
abbrev C := SelectionBenefitUnrealised.Example.m
def single {B : Type} (m : Menu 1 B) (k : SelectionDecision.Keying m)
    (h : (rows code m.facts m.field).map (compile code) = [.ok policy])
    (hp : ∀ i, m.policies i = policy) : Full code m.facts m.field B 1 := by
  have len : 1 = (rows code m.facts m.field).length := by simpa using (congrArg List.length h).symm
  refine ⟨len, fun _ x _ => by cases x <;> exact List.cons_ne_nil _ _, m,rfl,rfl,?_,k⟩
  intro i
  obtain ⟨c,hc,eq⟩ := List.map_eq_singleton_iff.mp h
  rw [hp]
  have hi : ((rows code m.facts m.field).get (Fin.cast len i)) = c := by
    simp [hc]
  rw [hi]; exact eq
def first := single C SelectionBenefitUnrealised.Example.keys
  (by change (rows code SelectionBenefitUnrealised.Example.facts' SelectionBenefitUnrealised.Example.field').map _ = _
      rw [SelectionBenefitUnrealised.Example.shape]; exact SelectionBenefitRequired.Example.compiled) (fun _ => rfl)
def second := single A SelectionBenefitRequired.Example.keys SelectionBenefitRequired.Example.compiled (fun _ => rfl)
variable (β : PolicyTemperature) (s : ℝ)
theorem at24 (h : SelectionBenefitRequired.Example.G < s) :
    Bounded.run _ _ _ first (Habit.uniform _) β s none 24 =
      .ok ⟨24,24,.chosen (SelectionDecision.key C SelectionBenefitUnrealised.Example.keys 0)
        {0} {SelectionDecision.key C SelectionBenefitUnrealised.Example.keys 0} none⟩ := by
  have hw : work code C.facts C.field = 24 := SelectionBenefitUnrealised.Example.cost
  rw [Bounded.sameWithin _ _ _ _ _ _ _ _ _ hw.le, hw]
  have result := SelectionBenefitUnrealised.Example.decision β s h
  change SelectionDecision.run first.menu first.keys (Habit.uniform _) β s none = _ at result
  rw [result]
theorem at23 : Bounded.run _ _ _ first (Habit.uniform _) β s none 23 = .error (.overBudget 24 23) := by
  have hw : work code C.facts C.field = 24 := SelectionBenefitUnrealised.Example.cost
  rw [Bounded.refusesOver _ _ _ _ _ _ _ _ _ (by rw [hw]; decide), hw]
theorem at42 (h : SelectionBenefitRequired.Example.G < s) :
    Bounded.run _ _ _ second (Habit.uniform _) β s none 42 =
      .ok ⟨42,42,.chosen (SelectionDecision.key A SelectionBenefitRequired.Example.keys 0)
        {0} {SelectionDecision.key A SelectionBenefitRequired.Example.keys 0} none⟩ := by
  have hw : work code A.facts A.field = 42 := SelectionBenefitRequired.Example.cost
  rw [Bounded.sameWithin _ _ _ _ _ _ _ _ _ hw.le, hw]
  have result := SelectionBenefitRequired.Example.decision β s h
  change SelectionDecision.run second.menu second.keys (Habit.uniform _) β s none = _ at result
  rw [result]
theorem at41 : Bounded.run _ _ _ second (Habit.uniform _) β s none 41 = .error (.overBudget 42 41) := by
  have hw : work code A.facts A.field = 42 := SelectionBenefitRequired.Example.cost
  rw [Bounded.refusesOver _ _ _ _ _ _ _ _ _ (by rw [hw]; decide), hw]
end Example
end
end DarkTower.WarMachine.SelectionBoundedChoice
