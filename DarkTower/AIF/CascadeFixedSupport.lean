import DarkTower.AIF.CascadeBuildGeneratedEndCompare

/-!
# Fixed context in a cascade

Every finish with positive mass has exactly the same left facts as the start.
This holds for one cascade step, for an entire rollout from a point start, and
for the mixture under the generated habit. These are support statements only.
Equality of probabilities with the reduced model is not proved here.
-/

namespace DarkTower.AIF.CascadeBuild.FixedSupport
open PolicyRollout
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {C V I J O : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] {T : ℕ}

def lift (c : Finset C) (s : Finset V) : Finset (C ⊕ V) :=
  c.image Sum.inl ∪ s.image Sum.inr

def reduce (q : DoubleSquare (C ⊕ V)) : DoubleSquare V :=
  ⟨q.ifHolds.preimage Sum.inr Sum.inr_injective.injOn,
   q.howeverHolds.preimage Sum.inr Sum.inr_injective.injOn,
   q.becauseHolds.preimage Sum.inr Sum.inr_injective.injOn,
   q.thenYields.preimage Sum.inr Sum.inr_injective.injOn,
   ∅, q.inEffect, q.inEffect_nonneg, q.inEffect_le_one⟩

def Fixed (c : Finset C) (sq : I → DoubleSquare (C ⊕ V)) : Prop :=
  ∀ i, (sq i).spoiledBy = ∅ ∧ (∀ x, Sum.inl x ∉ (sq i).thenYields) ∧
    ∀ x, Sum.inl x ∈ (sq i).needs → x ∈ c

theorem frozen (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
    (u : Finset I) (s f : Finset (C ⊕ V)) (pos : 0 < cascadeStep sq u s f) (x : C) :
    Sum.inl x ∈ f ↔ Sum.inl x ∈ s := by
  unfold cascadeStep Cascade.CoApplicationKernel.coApplyKernel at pos
  have some_pos {A : Type} (t : Finset A) (g : A → ℝ) (hp : 0 < ∑ a ∈ t, g a) :
      ∃ a ∈ t, 0 < g a := by
    by_contra! h0
    exact hp.not_ge (Finset.sum_nonpos h0)
  obtain ⟨a, _, ha⟩ := some_pos _ _ pos
  split_ifs at ha with eq
  · rw [eq, Finset.mem_union, Finset.mem_biUnion]
    refine or_iff_left ?_
    rintro ⟨i, _, hi⟩
    by_cases b : i ∈ u
    · exact (h i).2.1 x (by simpa [memberPattern, b, DoubleSquare.applied] using hi)
    · simp [memberPattern, b, inert] at hi
  · simp at ha

theorem rolloutFrozen (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
    (M : ForwardModel (Finset (C ⊕ V)) O (Finset I)) (hb : M.B = cascadeStep sq)
    (σ : Finset (C ⊕ V)) (hσ : ∀ s, M.q₀ s = if s = σ then 1 else 0)
    (π : ℕ → Finset I) (n : ℕ) (f : Finset (C ⊕ V)) (pos : 0 < rolloutState M π n f)
    (x : C) : Sum.inl x ∈ f ↔ Sum.inl x ∈ σ := by
  induction n generalizing f with
  | zero =>
    rw [rolloutState_zero, hσ] at pos
    split_ifs at pos with eq
    · rw [eq]
    · simp at pos
  | succ n ih =>
    rw [rolloutState_succ] at pos
    by_contra no
    apply pos.not_ge
    apply Finset.sum_nonpos
    intro s _
    by_contra! hp
    have hs : 0 < rolloutState M π n s := by
      by_contra! h0
      rw [le_antisymm h0 (rolloutState_nonneg M π n s), mul_zero] at hp
      exact lt_irrefl _ hp
    have hk : 0 < M.B (π n) s f := by
      by_contra! h0
      rw [le_antisymm h0 (M.B_nonneg (π n) s f), zero_mul] at hp
      exact lt_irrefl _ hp
    rw [hb] at hk
    exact no ((frozen sq c h _ _ _ hk x).trans (ih _ hs))

def Exact (sq : I → DoubleSquare V) (M : Finset V → ForwardModel (Finset V) O (Finset I)) :=
  (∀ s f, (M s).q₀ f = if f = s then 1 else 0) ∧ ∀ s, (M s).B = cascadeStep sq

theorem endFrozen (sq : I → DoubleSquare (C ⊕ V)) (c : Finset C) (h : Fixed c sq)
    (M : Finset (C ⊕ V) → ForwardModel (Finset (C ⊕ V)) O (Finset I))
    (hm : Exact sq M) (ht : 0 < T) (p : Partial I J) (s f : Finset (C ⊕ V))
    (pos : 0 < (habitEnd sq ht M).mass p s f) (x : C) :
    Sum.inl x ∈ f ↔ Sum.inl x ∈ s := by
  by_contra no
  apply pos.not_ge
  change (∑ π : Policy (Finset I) T, generatedWeights sq p s π *
    rolloutState (M s) (policySeq ht π) T f) ≤ 0
  apply Finset.sum_nonpos
  intro π _
  have hz : rolloutState (M s) (policySeq ht π) T f = 0 := by
    apply le_antisymm _ (rolloutState_nonneg _ _ _ _)
    by_contra! hp
    exact no (rolloutFrozen sq c h _ (hm.2 s) s (hm.1 s) _ _ _ hp x)
  rw [hz, mul_zero]

namespace Example

abbrev F := Unit ⊕ Unit

def sq (_ : Unit) : DoubleSquare F :=
  ⟨{.inl ()}, ∅, ∅, {.inr ()}, ∅, 1, zero_le_one, le_rfl⟩

theorem fixed : Fixed {()} sq := by simp [Fixed, sq, DoubleSquare.needs]

def model (s : Finset F) : ForwardModel (Finset F) Unit (Finset Unit) :=
  squareModel sq (fun _ _ => 1) (fun _ _ => zero_le_one) (by simp)
    (fun t => if t = s then 1 else 0) (by intro t; split_ifs <;> norm_num) (by simp)

theorem exactModel : Exact sq model := ⟨fun _ _ => rfl, fun _ => rfl⟩

def Q : EndPrediction F Unit Unit := habitEnd sq (by decide : 0 < 1) model

theorem held (p : Partial Unit Unit) (f : Finset F)
    (pos : 0 < Q.mass p {.inl ()} f) : Sum.inl () ∈ f :=
  (endFrozen sq {()} fixed model exactModel (by decide : 0 < 1) p _ _ pos ()).mpr
    (Finset.mem_singleton_self _)

theorem absent (p : Partial Unit Unit) (f : Finset F)
    (pos : 0 < Q.mass p ∅ f) : Sum.inl () ∉ f :=
  fun hf => Finset.notMem_empty _ ((endFrozen sq {()} fixed model exactModel
    (by decide : 0 < 1) p _ _ pos ()).mp hf)

/-- Both starts have a positive-mass finish, even with the square installed. -/
theorem witnesses (s : Finset F) : ∃ f, 0 < Q.mass CertainSquare.built s f := by
  by_contra! h
  have bound : ∑ f, Q.mass CertainSquare.built s f ≤ 0 := Finset.sum_nonpos fun f _ => h f
  rw [Q.rowsum] at bound
  exact one_pos.not_ge bound

end Example
end
end DarkTower.AIF.CascadeBuild.FixedSupport
