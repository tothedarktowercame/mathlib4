import DarkTower.WarMachine.SituatedSplitRow

/-!
# Entry 5b: credit in the split forecast

Carry SituatedHandOver.weight through the fill branch of
LifecyclePlanBoundary.creditRule. The parts are fresh, and a need is
settled here by crediting its part. A goal already held is a separate
way to settle a need. No claim about that case is made by the product.
The independent draws are conditional chances of passing once the needs
count. The present approval and refusal branches stay as they are.
-/
namespace DarkTower.WarMachine.SituatedNeedsForecast
open SituatedHandOver (weight)
open scoped Classical
noncomputable section

section Products
variable {K V : Type} [Fintype K] [DecidableEq K] [DecidableEq V]
  (needs : K → Finset K) (q : K → ℝ)

/-- The part itself and every part reached by following its needs. -/
def required (i : K) : Finset K :=
  Finset.univ.filter (Relation.ReflTransGen (fun a b => b ∈ needs a) i)

/-- Keep precisely the passes that can count. A shared need counts once. -/
def credit (u : Finset K) := u.filter fun i => required needs i ⊆ u

theorem creditRule (u : Finset K) (i : K) :
    i ∈ credit needs u ↔ i ∈ u ∧ ∀ j ∈ needs i, j ∈ credit needs u := by
  simp only [credit, Finset.mem_filter]
  constructor
  · rintro ⟨hit, all⟩
    refine ⟨hit, fun j h => ⟨all (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.single h⟩), fun k hk => ?_⟩⟩
    exact all (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Relation.ReflTransGen.head h (Finset.mem_filter.mp hk).2⟩)
  · rintro ⟨hit, all⟩
    refine ⟨hit, fun j hj => ?_⟩
    rcases (Finset.mem_filter.mp hj).2.cases_head with rfl | ⟨k, h, path⟩
    · exact hit
    exact (all k h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, path⟩)

/-- Probability of exactly the credited set v. -/
def law (v : Finset K) :=
  ∑ u ∈ Finset.univ.powerset, if v = credit needs u then weight q Finset.univ u else 0

/-- As in SituatedHandOver.mass, report facts, merging equal unions. -/
def mass (y : K → Finset V) (s z : Finset V) :=
  ∑ u ∈ Finset.univ.powerset,
    if z = s ∪ (credit needs u).biUnion y then weight q Finset.univ u else 0

theorem nonnegative (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (v : Finset K) :
    0 ≤ law needs q v := by
  apply Finset.sum_nonneg
  intro u _
  split
  · exact SituatedHandOver.nonnegative q _ h u
  · exact le_rfl

theorem total : ∑ v, law needs q v = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact SituatedHandOver.total q _

theorem missing (v : Finset K) (i : K) (hi : i ∈ v) (j : K)
    (hj : j ∈ needs i) (out : j ∉ v) : law needs q v = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  apply if_neg
  intro eq
  subst v
  exact out ((creditRule needs u i |>.mp hi).2 j hj)

theorem free (h : ∀ i, needs i = ∅) (u : Finset K) : credit needs u = u := by
  ext i
  rw [creditRule, h i]
  simp

theorem noNeeds (h : ∀ i, needs i = ∅) (y : K → Finset V) (s : Finset V) :
    mass needs q y s = SituatedHandOver.mass y q Finset.univ s := by
  funext z
  simp only [mass, SituatedHandOver.mass, free needs h]

theorem freeLaw (h : ∀ i, needs i = ∅) (v : Finset K) :
    law needs q v = SituatedHandOver.mass (fun i => {i}) q Finset.univ ∅ v := by
  simp [law, SituatedHandOver.mass, free needs h]

theorem whole : law needs q Finset.univ = ∏ i, q i := by
  unfold law
  rw [Finset.sum_eq_single Finset.univ]
  · have eq : credit needs Finset.univ = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ => Finset.subset_univ _
    simp [eq, weight]
  · intro u _ ne
    apply if_neg
    intro eq
    exact ne (Finset.eq_univ_of_forall fun i => (Finset.mem_filter.mp
      (eq ▸ Finset.mem_univ i : i ∈ credit needs u)).1)
  · simp

private theorem contain (r : Finset K) :
    ∑ u ∈ Finset.univ.powerset, (if r ⊆ u then weight q Finset.univ u else 0) =
      ∏ i ∈ r, q i := by
  rw [← Finset.sum_filter]
  let d := (Finset.univ : Finset K)
  calc
    _ = (∑ t ∈ (d \ r).powerset, (∏ i ∈ r, q i) * weight q (d \ r) t) := by
      apply Eq.symm
      refine Finset.sum_bij (fun t _ => r ∪ t) ?_ ?_ ?_ ?_
      · intro t _
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          Finset.subset_union_left⟩
      · intro t ht w hw eq
        have dis (s : Finset K) (hs : s ∈ (d \ r).powerset) : Disjoint r s :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hs)
        exact (Finset.union_sdiff_cancel_left (dis t ht)).symm.trans
          ((congrArg (· \ r) eq).trans (Finset.union_sdiff_cancel_left (dis w hw)))
      · intro u hu
        exact ⟨u \ r, Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.subset_univ u) (Finset.Subset.refl r)),
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hu).2⟩
      · intro t ht
        have dis : Disjoint r t := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht)
        have eq : d \ (r ∪ t) = (d \ r) \ t := by
          ext x
          simp
          tauto
        rw [weight, weight, Finset.prod_union dis, eq, mul_assoc]
    _ = _ := by rw [← Finset.mul_sum, SituatedHandOver.total, mul_one]

theorem marginal (i : K) :
    ∑ v ∈ Finset.univ.filter (fun v => i ∈ v), law needs q v = ∏ j ∈ required needs i, q j := by
  unfold law
  rw [Finset.sum_comm, ← contain q]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_ite_eq']
  have eq : i ∈ credit needs u ↔ required needs i ⊆ u := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
  simp [eq]
end Products

section Proposal
open LifecycleSplit (Proposal)
open LifecycleClick (ViewOn SavedOn)
open SituatedSplitRow (approval fillChance refused)
variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (s : SavedOn V) (p : Proposal V)

/-- Resolve the names in Part.needs against this proposal's part list.
LifecycleSplit.needsParts supplies earlier names for valid splits. -/
def needsOf (i : Fin p.parts.length) : Finset (Fin p.parts.length) :=
  Finset.univ.filter fun j => (p.parts.get j).id ∈ (p.parts.get i).needs

def accepted := mass (needsOf p) (fun i => fillChance (p.parts.get i))
  (fun i => (p.parts.get i).goal) ∅

def forecast (z : Finset V) :=
  approval p * accepted p z + (1 - approval p) * refused c s p z

theorem acceptedFree (h : ∀ a ∈ p.parts, a.needs = []) :
    accepted p = SituatedSplitRow.accepted p := by
  have empty (i : Fin p.parts.length) : needsOf p i = ∅ := by
    unfold needsOf
    rw [h _ (List.get_mem _ i)]
    simp
  exact noNeeds _ _ empty _ _

theorem forecastFree (h : ∀ a ∈ p.parts, a.needs = []) :
    forecast c s p = SituatedSplitRow.forecast c s p := by
  funext z
  simp only [forecast, SituatedSplitRow.forecast, acceptedFree p h]

theorem forecastNonnegative (z : Finset V) : 0 ≤ forecast c s p z := by
  have h (i : Fin p.parts.length) : 0 ≤ fillChance (p.parts.get i) ∧ fillChance (p.parts.get i) ≤ 1 := by
    unfold fillChance
    split
    · exact SituatedSplitRow.bounds _
    · simp
  have good : 0 ≤ accepted p z := by
    unfold accepted mass
    apply Finset.sum_nonneg
    intro u _
    split
    · exact SituatedHandOver.nonnegative _ _ h u
    · exact le_rfl
  have back : 0 ≤ refused c s p z := by
    apply Finset.sum_nonneg
    intro u _
    split
    · exact SituatedHandOver.nonnegative _ _ (SituatedHandOver.rateBounds s) u
    · exact le_rfl
  exact add_nonneg (mul_nonneg (SituatedSplitRow.approvalBounds p).1 good)
    (mul_nonneg (sub_nonneg.mpr (SituatedSplitRow.approvalBounds p).2) back)

theorem forecastTotal : ∑ z, forecast c s p z = 1 := by
  have good : ∑ z, accepted p z = 1 := by
    unfold accepted mass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact SituatedHandOver.total _ _
  have back : ∑ z, refused c s p z = 1 := by
    unfold refused SituatedHandOver.mass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact SituatedHandOver.total _ _
  simp only [forecast, Finset.sum_add_distrib, ← Finset.mul_sum, good, back]
  ring
end Proposal

namespace Example
open SituatedSplitRow (fillChance post prob wins)
open SituatedSplitRow.Example (named twoPasses startSave)
open LifecycleSplit.Example (a b)

/-- The parent owes just false. The spare fact true is available for a lemma. -/
def lemmaSave : LifecycleClick.SavedOn Bool :=
  { startSave with mission := { startSave.mission with
      wantOf := fun i => if i = named.parent.hole.id then {false} else ∅ } }

/-- A supplies a lemma for B. B owes the single parent fact false. -/
abbrev lemmaPlan : LifecycleSplit.Proposal Bool :=
  { named with parts :=
    [{a with share := 3/4, vote := none, feasibility := none},
     {b with share := 2/3, vote := none, feasibility := none, needs := ["A"]}] }

theorem assembly :
    ∑ v ∈ Finset.univ.filter (fun v => (1 : Fin lemmaPlan.parts.length) ∈ v),
      law (needsOf lemmaPlan) (fun i => fillChance (lemmaPlan.parts.get i)) v =
        9943/13300 := by
  rw [marginal]
  have all : required (needsOf lemmaPlan) 1 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have yes : wins (post (lemmaPlan.parts.get 0)) ∧ wins (post (lemmaPlan.parts.get 1)) :=
    twoPasses
  rw [all, show (Finset.univ : Finset (Fin lemmaPlan.parts.length)) = {0,1} by decide +kernel,
      Finset.prod_pair (by decide +kernel)]
  simp only [fillChance, if_pos yes.1, if_pos yes.2]
  norm_num [prob, SituatedTypingChoice.Forecast.passing, SituatedHandOver.bound, post,
    LifecycleClick.update, LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument, lemmaPlan, a, b]

theorem noAssemblyAlone : accepted lemmaPlan {false} = 0 := by
  unfold accepted mass
  apply Finset.sum_eq_zero
  intro u _
  apply if_neg
  intro eq
  rw [Finset.empty_union] at eq
  have hit : false ∈ (credit (needsOf lemmaPlan) u).biUnion
      (fun i => (lemmaPlan.parts.get i).goal) := by rw [← eq]; simp
  obtain ⟨i, hi, goal⟩ := Finset.mem_biUnion.mp hit
  have j : i = 1 := by
    fin_cases i
    · exact (show false ∉ (lemmaPlan.parts.get 0).goal by decide +kernel) goal |>.elim
    · rfl
  have needed : (0 : Fin lemmaPlan.parts.length) ∈ needsOf lemmaPlan i := by
    rw [j]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have earlier := (creditRule _ _ _ |>.mp hi).2 0 needed
  have both : true ∈ (credit (needsOf lemmaPlan) u).biUnion
      (fun i => (lemmaPlan.parts.get i).goal) := Finset.mem_biUnion.mpr ⟨0, earlier, by decide +kernel⟩
  rw [← eq] at both
  simp at both

/-- The shares are the three cuts of a parent prior of 1/4. -/
abbrev chain : LifecycleSplit.Proposal (Fin 3) where
  parent := named.parent
  proposer := named.proposer
  assembly := named.assembly
  review := none
  text := named.text
  fit := none
  parts := [⟨"A", "A", .agent "agent", {0}, 3/4, none, none, none, []⟩,
    ⟨"B", "B", .agent "agent", {1}, 2/3, none, none, none, ["A"]⟩,
    ⟨"C", "C", .agent "agent", {2}, 1/2, none, none, none, ["B"]⟩]

theorem chainAssembly :
    ∑ v ∈ Finset.univ.filter (fun v => (2 : Fin chain.parts.length) ∈ v),
      law (needsOf chain) (fun i => fillChance (chain.parts.get i)) v =
        407663/665000 := by
  rw [marginal]
  have first : (0 : Fin chain.parts.length) ∈ needsOf chain 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have second : (1 : Fin chain.parts.length) ∈ needsOf chain 2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have all : required (needsOf chain) 2 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    fin_cases i
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head second
        (Relation.ReflTransGen.single first)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.single second⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have yes (i : Fin chain.parts.length) : wins (post (chain.parts.get i)) := by
    apply SituatedSplitRow.monotoneWin _ LifecycleClick.winsHalf
    fin_cases i <;> decide +kernel
  rw [all, show (Finset.univ : Finset (Fin chain.parts.length)) = {0,1,2} by decide +kernel,
      Finset.prod_insert (by decide +kernel), Finset.prod_pair (by decide +kernel)]
  simp only [fillChance, if_pos (yes 0), if_pos (yes 1), if_pos (yes 2)]
  norm_num [prob, SituatedTypingChoice.Forecast.passing, SituatedHandOver.bound, post,
    LifecycleClick.update, LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument, chain]
end Example

end
end DarkTower.WarMachine.SituatedNeedsForecast
