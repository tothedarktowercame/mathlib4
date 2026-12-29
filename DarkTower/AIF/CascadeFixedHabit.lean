import DarkTower.AIF.CascadeFixedFrontier

/-!
# Generated policies and predicted finishes with fixed context

Removing held left facts preserves the generated policies and their normalized
weights. With point starts and exact cascade transitions, the rollout and the
habit mixture give the same probabilities on corresponding states.
The situated trial and its F and G comparisons are later units.
-/

namespace DarkTower.AIF.CascadeBuild.FixedSupport
open PolicyRollout
open scoped Classical
set_option autoImplicit false

variable {C V I J O : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {T : ℕ}

private theorem supplied (q : I → DoubleSquare V) (u : Finset I) (s : Finset V)
    (enabled : actionsNow q u s = u) : unitNeed q u ⊆ s := by
  intro x hx
  obtain ⟨i, hi, need⟩ := Finset.mem_biUnion.mp hx
  rw [← enabled] at hi
  exact ((DoubleSquare.guard_applied_iff _ _).mp (guard_of_mem_actionsNow q u s hi)).1 need

variable (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
include h

omit [Fintype I] [DecidableEq I] in
theorem available (s : Finset V) (π : Policy (Finset I) T) (k : ℕ) :
    unitAvailable sq (lift c s) π k = lift c (unitAvailable (reduce ∘ sq) s π k) := by
  ext (x|x)
  · have noLeft (i : I) := (h i).2.1 x
    simp [unitAvailable, unitYield, lift, Finset.mem_biUnion, noLeft]
  · simp [unitAvailable, unitYield, lift, Finset.mem_biUnion, reduce]

theorem generated (u : Finset I) (s : Finset V) (π : Policy (Finset I) T) :
    GeneratesUnits sq (lift c s) u π ↔ GeneratesUnits (reduce ∘ sq) s u π := by
  have eq (k : Fin T) : actionsNow sq (π k) (unitAvailable sq (lift c s) π k.val) =
      actionsNow (reduce ∘ sq) (π k) (unitAvailable (reduce ∘ sq) s π k.val) := by
    rw [available sq c h, frontier sq c h]
  constructor
  · intro g
    have e (k : Fin T) := (eq k).symm.trans (g.enabled k)
    exact ⟨g.member, g.once, fun k => supplied _ _ _ (e k), e⟩
  · intro g
    have e (k : Fin T) := (eq k).trans (g.enabled k)
    exact ⟨g.member, g.once, fun k => supplied _ _ _ (e k), e⟩

theorem weights (p : Partial I J) (s : Finset V) (π : Policy (Finset I) T) :
    generatedWeights sq p (lift c s) π = generatedWeights (reduce ∘ sq) p s π := by
  simp only [generatedWeights, generatedUnitHabit, generated sq c h]

omit h [Fintype C] [Fintype V] in
theorem liftInjective : Function.Injective (lift c : Finset V → Finset (C ⊕ V)) := by
  intro s f eq
  ext x
  simpa [lift] using Finset.ext_iff.mp eq (Sum.inr x)

variable (M : Finset (C ⊕ V) → ForwardModel (Finset (C ⊕ V)) O (Finset I))
  (N : Finset V → ForwardModel (Finset V) O (Finset I))
  (hm : Exact sq M) (hn : Exact (reduce ∘ sq) N)
include hm hn

theorem liftedRollout (s : Finset V) (π : ℕ → Finset I) (n : ℕ) (f : Finset V) :
    rolloutState (M (lift c s)) π n (lift c f) = rolloutState (N s) π n f := by
  induction n generalizing f with
  | zero =>
    rw [rolloutState_zero, rolloutState_zero, hm.1, hn.1]
    simp [(liftInjective c).eq_iff]
  | succ n ih =>
    rw [rolloutState_succ, rolloutState_succ]
    let a := Finset.univ.image (lift c : Finset V → Finset (C ⊕ V))
    have off (r : Finset (C ⊕ V)) (hr : r ∉ a) : rolloutState (M (lift c s)) π n r = 0 := by
      apply le_antisymm _ (rolloutState_nonneg _ _ _ _)
      by_contra! pos
      apply hr
      refine Finset.mem_image.mpr ⟨r.preimage Sum.inr Sum.inr_injective.injOn, Finset.mem_univ _, ?_⟩
      ext (x|x)
      · simpa [lift] using (rolloutFrozen sq c h _ (hm.2 _) _ (hm.1 _) π n r pos x).symm
      · simp [lift]
    rw [← Finset.sum_subset (Finset.subset_univ a) (fun r _ hr => mul_eq_zero_of_right _ (off r hr))]
    unfold a
    rw [Finset.sum_image (liftInjective c).injOn]
    exact Finset.sum_congr rfl fun r _ => by rw [hm.2, hn.2, stepRow sq c h, ih]

theorem endRow (ht : 0 < T) (p : Partial I J) (s f : Finset V) :
    (habitEnd sq ht M).mass p (lift c s) (lift c f) =
      (habitEnd (reduce ∘ sq) ht N).mass p s f := by
  simp only [habitEnd, mixEnd, weights sq c h, liftedRollout sq c h M N hm hn]

omit h hm hn

namespace Example

theorem exactReduced : Exact (reduce ∘ Example.sq) CertainSquare.model := by
  rw [reduced]
  exact ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem builtWeights :
    generatedWeights Example.sq CertainSquare.built (lift {()} ∅) CertainSquare.noop = 1 / 2 ∧
    generatedWeights Example.sq CertainSquare.built (lift {()} ∅) CertainSquare.fire = 1 / 2 := by
  rw [weights _ _ fixed, weights _ _ fixed, reduced]
  exact ⟨CertainSquare.weights.1, CertainSquare.weights.2.1⟩

theorem builtRow (f : Finset Unit) :
    Example.Q.mass CertainSquare.built (lift {()} ∅) (lift {()} f) = 1 / 2 := by
  rw [Example.Q, endRow _ _ fixed model CertainSquare.model exactModel exactReduced]
  rw [reduced]
  exact (CertainSquare.rows f).2

theorem masses :
    Example.Q.mass CertainSquare.built {.inl ()} {.inl ()} = 1 / 2 ∧
    Example.Q.mass CertainSquare.built {.inl ()} {.inl (), .inr ()} = 1 / 2 := by
  constructor
  · simpa [lift] using builtRow ∅
  · simpa [lift] using builtRow {()}

end Example
end DarkTower.AIF.CascadeBuild.FixedSupport
