import DarkTower.WarMachine.SituatedSplitRow
import DarkTower.WarMachine.SituatedNeedsProduct

/-!
# Entry 5b: credit in the split forecast

Carry SituatedHandOver.weight through the fill branch of
LifecyclePlanBoundary.creditRule. The parts are fresh, and a need is
settled here by crediting its part. A goal already held is a separate
way to settle a need. No claim about that case is made by the product.
The independent draws are conditional chances of passing once the needs
count. This restricted calculation describes the fresh case; the plan uses the saved table.
-/
namespace DarkTower.WarMachine.SituatedNeedsForecast
open SituatedHandOver (weight)
open scoped Classical
noncomputable section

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

def accepted := mass (needsOf p) (fun i => fillChance (p.parts.get i) s.current)
  (fun i => (p.parts.get i).goal) ∅

def forecast (z : Finset V) :=
  approval p * accepted s p z + (1 - approval p) * refused c s p z

theorem acceptedFree (h : SituatedSplitRow.flatPart p) :
    accepted s p = SituatedSplitRow.accepted s p := by
  have empty (i : Fin p.parts.length) : needsOf p i = ∅ := by
    unfold needsOf
    rw [(h.2 _ (List.get_mem _ i)).1]
    simp
  rw [SituatedSplitRow.accepted,if_pos h]
  exact noNeeds _ _ empty _ _

theorem forecastFree (h : SituatedSplitRow.flatPart p) :
    forecast c s p = SituatedSplitRow.forecast c s p := by
  funext z
  simp only [forecast, SituatedSplitRow.forecast, acceptedFree s p h]

theorem forecastNonnegative (z : Finset V) : 0 ≤ forecast c s p z := by
  have h (i : Fin p.parts.length) : 0 ≤ fillChance (p.parts.get i) s.current ∧ fillChance (p.parts.get i) s.current ≤ 1 := by
    unfold fillChance
    split
    · exact SituatedSplitRow.bounds _
    · simp
  have good : 0 ≤ accepted s p z := by
    unfold accepted mass
    apply Finset.sum_nonneg
    intro u _
    split
    · exact SituatedHandOver.nonnegative _ _ h u
    · exact le_rfl
  have back : 0 ≤ refused c s p z := by
    unfold refused
    split
    · exact SituatedHandOver.massByPositive _ _ _ (SituatedHandOver.rateBounds s) z
    · exact SituatedHandOver.massByPositive _ _ _ (SituatedHandOver.rateBounds s) z
  exact add_nonneg (mul_nonneg (SituatedSplitRow.approvalBounds p).1 good)
    (mul_nonneg (sub_nonneg.mpr (SituatedSplitRow.approvalBounds p).2) back)

theorem forecastTotal : ∑ z, forecast c s p z = 1 := by
  have good : ∑ z, accepted s p z = 1 := by
    unfold accepted mass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact SituatedHandOver.total _ _
  have back : ∑ z, refused c s p z = 1 := by
    unfold refused
    split
    · exact SituatedHandOver.massByTotal _ _ _
    · exact SituatedHandOver.massByTotal _ _ _
  simp only [forecast, Finset.sum_add_distrib, ← Finset.mul_sum, good, back]
  ring
open DarkTower.AIF.CascadeBuild
open SituatedSplitRow (Candidate Entry)

theorem unchangedMass (fits : LifecycleFirstFit.Catalogue V) (rs : Finset String)
    (ps : Finset (Candidate V)) (d : Partial (Entry fits rs ps) Empty) (x z : Finset V)
    (freeRows : ∀ r ∈ s.mission.rows, r.needs.getD [] = [])
    (plans : ∀ k ∈ ps, match k with | .inl _ => True | .inr p => SituatedSplitRow.flatPart p) :
    (SituatedSplitRow.prediction c s fits rs ps).mass d x z =
    let a := SituatedSplitRow.active fits rs ps d
    let m := SituatedHandOver.predict (SituatedSplitRow.remaining c s fits rs ps d)
      s.mission.wantOf (SituatedHandOver.rate s) (SituatedFitRow.yields fits s rs)
      (SituatedSplitRow.q s fits rs) (SituatedHandOver.rateBounds s) (SituatedSplitRow.qBounds s fits rs)
    let b := SituatedSplitRow.project fits rs ps d
    if a = ∅ ∨ d.phase ≠ .justHanded then m.mass b x z else
      ∑ y : ↥a → Finset V, (∏ i, SituatedSplitRow.chanceFor c s i.val.val (y i)) *
        m.mass b (x ∪ Finset.univ.biUnion y) z := by
  have free := SituatedHandOver.noNeeds s freeRows
  have simple : SituatedSplitRow.simple s (SituatedSplitRow.choices fits rs ps d) := by
    refine ⟨free,?_⟩
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact plans _ i.property
  simp only [SituatedSplitRow.prediction,SituatedSplitRow.retain,if_neg (not_not.mpr simple),SituatedSplitRow.ordinary,
    SituatedHandOver.contextFree _ _ free]

theorem unchangedTrial (fits : LifecycleFirstFit.Catalogue V) (rs : Finset String)
    (ps : Finset (Candidate V)) (old : EndPrediction V (Entry fits rs ps) Empty)
    (same : ∀ d x z, (SituatedSplitRow.prediction c s fits rs ps).mass d x z = old.mass d x z)
    {T : ℕ} (ht : 2 ≤ T) :
    SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs ps)
      (SituatedSplitRow.allowed c s fits rs ps) ht =
    SituatedFitRow.buildTrial s old (SituatedSplitRow.allowed c s fits rs ps) ht := by
  have eq : SituatedSplitRow.prediction c s fits rs ps = old := by
    cases old
    unfold SituatedSplitRow.prediction
    congr 1
    exact funext fun d => funext fun x => funext (same d x)
  rw [eq]

end Proposal

/-- A pair of parts cannot each demand the other. The reason is the
strict earlier-position test on the draft, before any forecast. -/
theorem noCycle {V : Type} [Fintype V] [DecidableEq V] {l : LifecycleSplit.Ledger V}
    {p : LifecycleSplit.Proposal V} {a b : LifecycleSplit.Part V} (ha : a ∈ p.parts) (hb : b ∈ p.parts)
    (one : a.id ∈ b.needs) (two : b.id ∈ a.needs) : ¬ LifecycleSplit.Valid l p :=
  fun ok => (ok.earlier b hb _ one).2.not_ge (ok.earlier a ha _ two).2.le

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
  simp only [fillChance,LifecycleClick.liveWins, if_pos yes.1, if_pos yes.2]
  norm_num [prob, SituatedTypingChoice.Forecast.passing, SituatedHandOver.bound, post,
    LifecycleClick.update, LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument, lemmaPlan, a, b]

theorem noAssemblyAlone : accepted lemmaSave lemmaPlan {false} = 0 := by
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
  simp only [fillChance,LifecycleClick.fixedWins, if_pos (yes 0), if_pos (yes 1), if_pos (yes 2)]
  norm_num [prob, SituatedTypingChoice.Forecast.passing, SituatedHandOver.bound, post,
    LifecycleClick.update, LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument, chain]
end Example

end
end DarkTower.WarMachine.SituatedNeedsForecast
