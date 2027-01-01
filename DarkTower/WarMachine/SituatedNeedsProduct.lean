import DarkTower.WarMachine.SituatedHandOver

/-! The product over part positions for fresh parts with no other way of settling a need.
This is not the live credit rule in general: a goal held elsewhere or an
outside row waiting on these parts changes the table calculation.
The full forecast reads credit from the actual table. Item 78(a) models
passes as independent conditional on the needs being done. A common cause
of two passes is therefore counted twice. -/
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

end
end DarkTower.WarMachine.SituatedNeedsForecast
