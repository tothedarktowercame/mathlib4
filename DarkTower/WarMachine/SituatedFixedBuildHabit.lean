import DarkTower.WarMachine.SituatedFixedSlice

/-!
# Independently built plan habits

With fixed context, the full and reduced squares admit the same cascades.
Their independently built habits agree for a common base habit, so the two
situated trials are paired. The final file will evaluate the normalizers
1152 and 576 and the shifts 2 log 2, log 2 and 0 in SituatedFixedScores.onExample.
-/

namespace DarkTower.WarMachine.SituatedFixedBuildHabit
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.CascadeBuild.FixedSupport
open DarkTower.WarMachine.CascadeBuild DarkTower.AIF.PolicyPrecision SituatedFixedSlice
open scoped Classical
noncomputable section

variable {C V I J X O E : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
  [Fintype O] [DecidableEq O] [Fintype E] {T H : ℕ}
  (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
include h

omit [Fintype I] in
theorem cascadeAgreement (s : Finset V) (k : Finset I) :
    IsCascade sq (lift c s) k ↔ IsCascade (reduce ∘ sq) s k := by
  have makers (a b : I) : Disjoint (sq a).thenYields (sq b).thenYields ↔
      Disjoint (reduce (sq a)).thenYields (reduce (sq b)).thenYields := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro d x hx hy
      exact d (show Sum.inr x ∈ (sq a).thenYields by simpa [reduce] using hx)
        (by simpa [reduce] using hy)
    · rintro d (x|x) hx hy
      · exact (h a).2.1 x hx
      · exact d (show x ∈ (reduce (sq a)).thenYields by simpa [reduce] using hx)
          (by simpa [reduce] using hy)
  have supply (a : I) :
      (sq a).needs ⊆ lift c s ∪ (k.erase a).biUnion (fun b => (sq b).thenYields) ↔
      (reduce (sq a)).needs ⊆ s ∪ (k.erase a).biUnion (fun b => (reduce (sq b)).thenYields) := by
    constructor
    · intro d x hx
      have need : Sum.inr x ∈ (sq a).needs := by simpa [DoubleSquare.needs, reduce] using hx
      simpa [lift, reduce, Finset.mem_biUnion] using d need
    · rintro d (x|x) hx
      · exact Finset.mem_union_left _ (by simpa [lift] using (h a).2.2 x hx)
      · have need : x ∈ (reduce (sq a)).needs := by simpa [DoubleSquare.needs, reduce] using hx
        simpa [lift, reduce, Finset.mem_biUnion] using d need
  have links : Linked sq k = Linked (reduce ∘ sq) k := by
    funext a b
    apply propext
    by_cases ha : a ∈ k
    · by_cases hb : b ∈ k
      · simp only [Linked, ha, hb, true_and, exists_or, ← cascadeOrder_iff_meets sq k ha hb,
          ← cascadeOrder_iff_meets sq k hb ha, orderAgreement sq c h,
          cascadeOrder_iff_meets (reduce ∘ sq) k ha hb, cascadeOrder_iff_meets (reduce ∘ sq) k hb ha]
      · simp [Linked, hb]
    · simp [Linked, ha]
  constructor
  · intro g
    exact ⟨fun a ha b hb ne => (makers a b).mp (g.oneMaker a ha b hb ne),
      by rw [← orderAgreement sq c h]; exact g.acyclic,
      fun a ha => (supply a).mp (g.supplied a ha), by rw [← links]; exact g.connected⟩
  · intro g
    exact ⟨fun a ha b hb ne => (makers a b).mpr (g.oneMaker a ha b hb ne),
      by rw [orderAgreement sq c h]; exact g.acyclic,
      fun a ha => (supply a).mpr (g.supplied a ha), by rw [links]; exact g.connected⟩

omit h

def good (q : I → DoubleSquare V) (s : Finset V) (k : Finset I) (j : Finset J) :=
  IsCascade q s k ∧ j = ∅

include h

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem goodAgreement (s : Finset V) :
    good (J := J) sq (lift c s) = good (reduce ∘ sq) s := by
  funext k j
  exact propext (and_congr (cascadeAgreement sq c h s k) Iff.rfl)

omit [Fintype I] [Fintype J] in
theorem habitAgreement (s : Finset V) (E₀ : Habit (Policy (Move I J) H)) :
    buildHabit (good sq (lift c s)) E₀ = buildHabit (good (reduce ∘ sq) s) E₀ := by
  rw [goodAgreement sq c h]

theorem ownPair (M : Finset (C ⊕ V) → PolicyRollout.ForwardModel (Finset (C ⊕ V)) O (Finset I))
    (N : Finset V → PolicyRollout.ForwardModel (Finset V) O (Finset I))
    (hm : Exact sq M) (hn : Exact (reduce ∘ sq) N) (ht : 0 < T)
    (Rd : Readers I J E X) (s : Finset V) (d : Hidden I X → ℝ)
    (hd : ∀ a, 0 ≤ d a) (hs : ∑ a, d a = 1)
    (A : Preference (SituatedOpenOutcome (C ⊕ V) I J)) (B : Preference (SituatedOpenOutcome V I J))
    (E₀ : Habit (Policy (Move I J) H)) (β : PolicyTemperature) (hh : 0 < H) :
    Paired c (situatedOpenBuildTrial Rd (habitEnd sq ht M) (lift c s) d hd hs A
      (buildHabit (good sq (lift c s)) E₀) β hh)
      (situatedOpenBuildTrial Rd (habitEnd (reduce ∘ sq) ht N) s d hd hs B
        (buildHabit (good (reduce ∘ sq) s) E₀) β hh) := by
  rw [habitAgreement sq c h]
  exact habitPaired sq c h M N hm hn ht Rd s d hd hs A B _ β hh

omit h

namespace Example
open SituatedPlanSeparation (π ρ P allowed)

def base : Habit P := Habit.uniform _
def withLeft := buildHabit (good FixedSupport.Example.sq (lift {()} ∅)) base
def withoutLeft := buildHabit (good FixedSupport.Example.sq ∅) base
def reducedHabit := buildHabit (good (reduce ∘ FixedSupport.Example.sq) ∅) base

theorem equal : withLeft = reducedHabit :=
  habitAgreement _ _ FixedSupport.Example.fixed ∅ base

theorem weights :
    withLeft.weight π = 1 ∧ reducedHabit.weight π = 1 ∧
    withLeft.weight ρ = 1 ∧ reducedHabit.weight ρ = 1 := by
  rw [equal, reducedHabit, FixedSupport.Example.reduced]
  have a := buildHabit_of_allowable _ base _ allowed.1
  have b := buildHabit_of_allowable _ base _ allowed.2
  exact ⟨a, a, b, b⟩

theorem missingCascade : ¬ Fixed ∅ FixedSupport.Example.sq ∧ ¬ IsCascade FixedSupport.Example.sq ∅ {()} ∧
    IsCascade (reduce ∘ FixedSupport.Example.sq) ∅ {()} := by
  refine ⟨FixedSupport.Example.missing.1, ?_, ?_⟩
  · intro g
    have need := g.supplied () (Finset.mem_singleton_self ())
    simp [FixedSupport.Example.sq, DoubleSquare.needs] at need
  · rw [FixedSupport.Example.reduced]
    exact CertainSquare.cascade

theorem missingWeights : withoutLeft.weight π = 0 ∧ reducedHabit.weight π = 1 := by
  have bad : ¬ Allowable (good FixedSupport.Example.sq ∅) π :=
    fun h => missingCascade.2.1 h.2.2.1
  exact ⟨by simp [withoutLeft, buildHabit, bad], weights.2.1⟩

theorem different : withoutLeft ≠ reducedHabit := by
  intro eq
  exact zero_ne_one (missingWeights.1.symm.trans ((congrArg (fun e => e.weight π) eq).trans missingWeights.2))

theorem ownInstance :
    Paired {()} (full.withHabit withLeft) (SituatedPlanSeparation.trial.withHabit reducedHabit) := by
  rw [equal]
  unfold reducedHabit
  rw [FixedSupport.Example.reduced]
  exact instancePair

end Example
end
end DarkTower.WarMachine.SituatedFixedBuildHabit
