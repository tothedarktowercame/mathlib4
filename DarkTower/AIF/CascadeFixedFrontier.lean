import DarkTower.AIF.CascadeFixedSupport

/-!
# Removing held context from one cascade step

With all left needs held and all yields on the right, the guards, order,
enabled frontier and one-step probabilities agree on corresponding states.
Rollout, habit and trial equality are later units.
-/

namespace DarkTower.AIF.CascadeBuild.FixedSupport
open Cascade.CascadeTransition Cascade.CoApplicationKernel
open scoped Classical
set_option autoImplicit false

variable {C V I : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C)
  (h : Fixed c sq)

omit [Fintype C] [Fintype V] in
private theorem subsetLift (a : Finset (C ⊕ V)) (b s : Finset V)
    (left : ∀ x, Sum.inl x ∈ a → x ∈ c) (right : ∀ x, Sum.inr x ∈ a ↔ x ∈ b) :
    a ⊆ lift c s ↔ b ⊆ s := by
  constructor
  · intro hs x hx
    simpa [lift] using hs ((right x).mpr hx)
  · rintro hs (x|x) hx
    · simpa [lift] using left x hx
    · simpa [lift] using hs ((right x).mp hx)

include h

omit [Fintype I] [DecidableEq I] in
theorem guardAgreement (i : I) (s : Finset V) :
    guard (sq i).applied (lift c s) ↔ guard (reduce (sq i)).applied s := by
  rw [DoubleSquare.guard_applied_iff, DoubleSquare.guard_applied_iff, (h i).1]
  have needs := subsetLift c (sq i).needs (reduce (sq i)).needs s (h i).2.2
    (by intro x; simp [DoubleSquare.needs, reduce])
  have yields := subsetLift c (sq i).thenYields (reduce (sq i)).thenYields s
    (fun x hx => ((h i).2.1 x hx).elim) (by intro x; simp [reduce])
  simp [needs, yields, show (reduce (sq i)).spoiledBy = ∅ from rfl]

omit [Fintype I] in
theorem orderAgreement (u : Finset I) :
    cascadeOrder sq u = cascadeOrder (reduce ∘ sq) u := by
  funext a b
  apply propext
  unfold cascadeOrder Cascade.ContainmentOrder.containmentOrder
  by_cases ha : a ∈ u
  · by_cases hb : b ∈ u
    · simp only [memberPattern, ha, hb, if_true, Function.comp_apply, DoubleSquare.applied]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨x|x, hx⟩
        · exact ((h a).2.1 x (Finset.mem_inter.mp hx).1).elim
        · exact ⟨x, by simpa [reduce, DoubleSquare.needs] using hx⟩
      · rintro ⟨x, hx⟩
        exact ⟨Sum.inr x, by simpa [reduce, DoubleSquare.needs] using hx⟩
    · simp [memberPattern, hb, inert]
  · simp [memberPattern, ha, inert]

omit [Fintype I] in
theorem reachAgreement (u : Finset I) :
    Reach (cascadeOrder sq u) = Reach (cascadeOrder (reduce ∘ sq) u) := by
  rw [orderAgreement sq c h]

theorem frontier (u : Finset I) (s : Finset V) :
    actionsNow sq u (lift c s) = actionsNow (reduce ∘ sq) u s := by
  have g (i : I) : guard (memberPattern sq u i) (lift c s) ↔
      guard (memberPattern (reduce ∘ sq) u i) s := by
    by_cases hi : i ∈ u
    · simpa [memberPattern, hi] using guardAgreement sq c h i s
    · simp [memberPattern, hi, not_guard_inert]
  simp only [actionsNow, enabledFrontier, g, reachAgreement sq c h]

theorem stepRow (u : Finset I) (s f : Finset V) :
    cascadeStep sq u (lift c s) (lift c f) = cascadeStep (reduce ∘ sq) u s f := by
  have dest (a : Finset I) :
      lift c f = lift c s ∪ a.biUnion (fun i => (memberPattern sq u i).produces) ↔
      f = s ∪ a.biUnion (fun i => (memberPattern (reduce ∘ sq) u i).produces) := by
    have right (x : V) (i : I) : Sum.inr x ∈ (memberPattern sq u i).produces ↔
        x ∈ (memberPattern (reduce ∘ sq) u i).produces := by
      by_cases hi : i ∈ u <;> simp [memberPattern, hi, DoubleSquare.applied, reduce, inert]
    have left (x : C) (i : I) : Sum.inl x ∉ (memberPattern sq u i).produces := by
      by_cases hi : i ∈ u
      · simpa [memberPattern, hi, DoubleSquare.applied] using (h i).2.1 x
      · simp [memberPattern, hi, inert]
    constructor
    · intro eq
      ext x
      simpa [lift, Finset.mem_biUnion, right] using Finset.ext_iff.mp eq (Sum.inr x)
    · intro eq
      ext (x|x)
      · simp [lift, Finset.mem_biUnion, left]
      · simpa [lift, Finset.mem_biUnion, right] using Finset.ext_iff.mp eq x
  have theta (i : I) : (memberPattern sq u i).theta =
      (memberPattern (reduce ∘ sq) u i).theta := by
    by_cases hi : i ∈ u <;> simp [memberPattern, hi, DoubleSquare.applied, reduce, inert]
  unfold cascadeStep coApplyKernel
  have front := frontier sq c h u s
  unfold actionsNow at front
  simp only [front, theta, dest]

omit h

namespace Example

theorem reduced : reduce ∘ Example.sq = CertainSquare.sq := by
  funext i
  simp [reduce, Example.sq, CertainSquare.sq]
  constructor <;> ext x <;> cases x <;> simp

theorem enabled : actionsNow Example.sq {()} (lift {()} ∅) = {()} := by
  rw [frontier _ _ fixed, reduced]
  exact CertainSquare.enabled

theorem certain :
    cascadeStep Example.sq {()} (lift {()} ∅) (lift {()} {()}) = 1 ∧
    cascadeStep (reduce ∘ Example.sq) {()} ∅ {()} = 1 := by
  have full : cascadeStep Example.sq {()} (lift {()} ∅) (lift {()} {()}) = 1 := by
    rw [cascadeStep_of_single _ _ enabled]
    simp [patternKernel, Example.sq, DoubleSquare.applied, lift]
  exact ⟨full, (stepRow _ _ fixed _ _ _).symm.trans full⟩

theorem missing : ¬ Fixed ∅ Example.sq ∧ actionsNow Example.sq {()} ∅ = ∅ ∧
    actionsNow (reduce ∘ Example.sq) {()} ∅ = {()} := by
  refine ⟨by simp [Fixed, Example.sq, DoubleSquare.needs], ?_, by rw [reduced]; exact CertainSquare.enabled⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hg := (DoubleSquare.guard_applied_iff _ _).mp (guard_of_mem_actionsNow Example.sq {()} ∅ hi)
  simp [Example.sq, DoubleSquare.needs] at hg

end Example
end DarkTower.AIF.CascadeBuild.FixedSupport
