import DarkTower.AIF.CascadeOfSquares

/-!
# Following a cascade of squares

Diagram queue DQ7, criterion 3 (`futon2 wm-defproject.clj`; shortfall O7).
`CascadeOfSquares` defines when a square can be applied (`canFire`) and the
squares that have yielded after `k` rounds when everything that can be
applied is applied together (`rounds`). `Construction` has two readings of
following a cascade, for its own form: apply together what is offered, or take
one generated sequence. This module restates both for `CascadeOfSquares` and
relates them.

* `canFire_iff`, `canFire_mono`: a square can be applied when every element of
  its three receiving corners comes from the situation or from a joining whose
  source has yielded; yielding more never takes that away.
* `rounds_mono`, `rounds_subset_range`.
* `IsCascade.exists_canFire`: **in a cascade, while some square has not
  yielded, some square that has not yielded can be applied.**
* `IsCascade.rounds_eq_range`: **every cascade fills**: applying together
  what can be applied, all `n` squares have yielded after at most `n` rounds.
* `FiresInOrder`: a list of squares applied one at a time, each of them able
  to be applied given the earlier ones, none twice.
* `FiresInOrder.subset_rounds`: after `k` single applications the squares
  applied are among those that have yielded after `k` rounds.
* `IsCascade.firesInOrder_extend`, `IsCascade.exists_firesInOrder`: a
  one-at-a-time list that has not applied every square can be continued, and
  there is one that applies all `n`.

So in this form the two readings apply the same squares and end with the same
set; they differ in the order and in how many steps it takes.

## Declared

* This form has no chances: a square that can be applied yields. In
  `Construction`, where each square yields with a chance, the two readings
  can give different distributions (`CoApplicationKernel.coApply_both` against
  `list_pq_zero`); that is not restated here and nothing here contradicts it.
* The cascade is given as a list of joinings, since `canFire` takes a list;
  `IsCascade` is asked of the set of its members.
-/

namespace DarkTower.AIF.CascadeOfSquares

open DarkTower.WarMachine
open DarkTower.WarMachine.ThreeHalvesBlend
open DarkTower.AIF

variable {V : Type*} [DecidableEq V]

theorem canFire_iff (occ : Nat → Occurrence V) (joins : List Joining) (sit : FromSituation)
    (done : Finset Nat) (i : Nat) :
    canFire occ joins sit done i = true ↔
      ∀ c : Corner, ∀ y ∈ ((occ i).square.object (cornerRole c)).elems,
        y ∈ sit i c ∨ ∃ j ∈ joins, j.tgt = i ∧ j.corner = c ∧ j.src ∈ done ∧
          ∃ p ∈ j.map.rel, p.2 = y := by
  unfold canFire
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩ c
    cases c
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h .condition, h .however, h .because⟩

/-- Yielding more never stops a square from being applicable. -/
theorem canFire_mono (occ : Nat → Occurrence V) (joins : List Joining) (sit : FromSituation)
    {done done' : Finset Nat} (hsub : done ⊆ done') {i : Nat}
    (h : canFire occ joins sit done i = true) : canFire occ joins sit done' i = true := by
  rw [canFire_iff] at h ⊢
  intro c y hy
  rcases h c y hy with h0 | ⟨j, hj, ht, hc, hs, hp⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj, ht, hc, hsub hs, hp⟩

theorem rounds_succ (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining)
    (sit : FromSituation) (k : Nat) :
    rounds n occ joins sit (k + 1) = rounds n occ joins sit k ∪
      (Finset.range n).filter fun i => canFire occ joins sit (rounds n occ joins sit k) i := rfl

theorem rounds_subset_succ (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining)
    (sit : FromSituation) (k : Nat) :
    rounds n occ joins sit k ⊆ rounds n occ joins sit (k + 1) := by
  rw [rounds_succ]; exact Finset.subset_union_left

theorem rounds_mono (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining)
    (sit : FromSituation) {k l : Nat} (h : k ≤ l) :
    rounds n occ joins sit k ⊆ rounds n occ joins sit l := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (rounds_subset_succ n occ joins sit _)

theorem rounds_subset_range (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining)
    (sit : FromSituation) (k : Nat) : rounds n occ joins sit k ⊆ Finset.range n := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    rw [rounds_succ]
    exact Finset.union_subset ih (Finset.filter_subset _ _)

open scoped Classical in
/-- The squares below `n` from which a chain of arrows leads to `i`. -/
private noncomputable def ancestors (n : Nat) (js : Finset Joining) (i : Nat) : Finset Nat :=
  (Finset.range n).filter fun a => Reach (arrow js) a i

open scoped Classical in
private theorem card_ancestors_lt {n : Nat} {js : Finset Joining}
    (hac : acyclicDescent (arrow js)) {a b : Nat} (ha : a < n) (hab : arrow js a b) :
    (ancestors n js a).card < (ancestors n js b).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, Reach.single hab⟩
    · intro h
      exact hac a (Finset.mem_filter.mp h).2
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx1, Reach.tail hx2 hab⟩

/-- **In a cascade, while some square has not yielded, one that has not
yielded can be applied.** -/
theorem IsCascade.exists_canFire {n : Nat} {occ : Nat → Occurrence V} {R : V → V → Prop}
    {joins : List Joining} {sit : FromSituation} (h : IsCascade n occ R joins.toFinset sit)
    (done : Finset Nat) {i₀ : Nat} (hi₀ : i₀ < n) (hnot : i₀ ∉ done) :
    ∃ i, i < n ∧ i ∉ done ∧ canFire occ joins sit done i = true := by
  classical
  have hne : ((Finset.range n).filter fun i => i ∉ done).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, hnot⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _
    (fun i => (ancestors n joins.toFinset i).card) hne
  obtain ⟨hin, hid⟩ := Finset.mem_filter.mp hi
  have hin' : i < n := Finset.mem_range.mp hin
  refine ⟨i, hin', hid, ?_⟩
  rw [canFire_iff]
  intro c y hy
  rcases h.covered i hin' c y hy with h0 | ⟨j, hj, ht, hc, hp⟩
  · exact Or.inl h0
  · refine Or.inr ⟨j, List.mem_toFinset.mp hj, ht, hc, ?_, hp⟩
    by_contra hsrc
    have hsn : j.src < n := (h.inRange j hj).1
    have harrow : arrow joins.toFinset j.src i := ⟨j, hj, rfl, ht⟩
    have hlt := card_ancestors_lt h.acyclic hsn harrow
    have hle := hmin j.src (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsn, hsrc⟩)
    omega

/-- **Every cascade fills.** Applying together what can be applied, all `n`
squares have yielded after at most `n` rounds. -/
theorem IsCascade.rounds_eq_range {n : Nat} {occ : Nat → Occurrence V} {R : V → V → Prop}
    {joins : List Joining} {sit : FromSituation} (h : IsCascade n occ R joins.toFinset sit) :
    rounds n occ joins sit n = Finset.range n := by
  have key : ∀ k, k ≤ (rounds n occ joins sit k).card ∨
      rounds n occ joins sit k = Finset.range n := by
    intro k
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k ih =>
      by_cases hfull : rounds n occ joins sit k = Finset.range n
      · right
        exact Finset.Subset.antisymm (rounds_subset_range n occ joins sit _)
          (hfull ▸ rounds_subset_succ n occ joins sit k)
      · left
        have hk : k ≤ (rounds n occ joins sit k).card := ih.resolve_right hfull
        have hss : rounds n occ joins sit k ⊂ Finset.range n :=
          lt_of_le_of_ne (rounds_subset_range n occ joins sit k) hfull
        obtain ⟨i₀, hi₀, hnot⟩ := Finset.exists_of_ssubset hss
        obtain ⟨i, hin, hid, hfire⟩ :=
          h.exists_canFire (rounds n occ joins sit k) (Finset.mem_range.mp hi₀) hnot
        have hlt : (rounds n occ joins sit k).card < (rounds n occ joins sit (k + 1)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (rounds_subset_succ n occ joins sit k)]
          refine ⟨i, ?_, hid⟩
          rw [rounds_succ]
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, hfire⟩)
        omega
  rcases key n with hcard | hfull
  · apply Finset.eq_of_subset_of_card_le (rounds_subset_range n occ joins sit n)
    rw [Finset.card_range]; exact hcard
  · exact hfull

/-! ## One square at a time -/

/-- A list of squares applied one at a time: each is below `n`, has not been
applied before, and can be applied given the ones before it. -/
inductive FiresInOrder (n : Nat) (occ : Nat → Occurrence V) (joins : List Joining)
    (sit : FromSituation) : List Nat → Prop
  | nil : FiresInOrder n occ joins sit []
  | snoc {l : List Nat} {i : Nat} : FiresInOrder n occ joins sit l → i < n → i ∉ l →
      canFire occ joins sit l.toFinset i = true → FiresInOrder n occ joins sit (l ++ [i])

namespace FiresInOrder

variable {n : Nat} {occ : Nat → Occurrence V} {joins : List Joining} {sit : FromSituation}

theorem nodup {l : List Nat} (h : FiresInOrder n occ joins sit l) : l.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | snoc _ _ hnot _ ih =>
    rw [List.nodup_append]
    exact ⟨ih, List.nodup_singleton _, by
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rintro rfl
      exact hnot (hb ▸ ha)⟩

theorem subset_range {l : List Nat} (h : FiresInOrder n occ joins sit l) :
    l.toFinset ⊆ Finset.range n := by
  induction h with
  | nil => simp
  | snoc _ hi _ _ ih =>
    intro x hx
    rw [List.toFinset_append, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih hx
    · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hx
      rw [hx]; exact Finset.mem_range.mpr hi

/-- **After `k` single applications, the squares applied are among those that
have yielded after `k` rounds of applying together.** -/
theorem subset_rounds {l : List Nat} (h : FiresInOrder n occ joins sit l) :
    l.toFinset ⊆ rounds n occ joins sit l.length := by
  induction h with
  | nil => simp
  | @snoc l i _ hi _ hfire ih =>
    intro x hx
    rw [List.toFinset_append, Finset.mem_union] at hx
    rw [List.length_append, List.length_singleton, rounds_succ]
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (ih hx)
    · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi, canFire_mono occ joins sit ih hfire⟩)

end FiresInOrder

/-- A one-at-a-time list that has not applied every square can be continued. -/
theorem IsCascade.firesInOrder_extend {n : Nat} {occ : Nat → Occurrence V} {R : V → V → Prop}
    {joins : List Joining} {sit : FromSituation} (h : IsCascade n occ R joins.toFinset sit)
    {l : List Nat} (hl : FiresInOrder n occ joins sit l) (hne : l.toFinset ≠ Finset.range n) :
    ∃ i, FiresInOrder n occ joins sit (l ++ [i]) := by
  have hss : l.toFinset ⊂ Finset.range n := lt_of_le_of_ne hl.subset_range hne
  obtain ⟨i₀, hi₀, hnot⟩ := Finset.exists_of_ssubset hss
  obtain ⟨i, hin, hid, hfire⟩ := h.exists_canFire l.toFinset (Finset.mem_range.mp hi₀) hnot
  exact ⟨i, FiresInOrder.snoc hl hin (fun hmem => hid (List.mem_toFinset.mpr hmem)) hfire⟩

/-- **There is a one-at-a-time list that applies every square of a cascade.**
By `FiresInOrder.subset_rounds` and `IsCascade.rounds_eq_range` it ends with
the same set as applying together. -/
theorem IsCascade.exists_firesInOrder {n : Nat} {occ : Nat → Occurrence V} {R : V → V → Prop}
    {joins : List Joining} {sit : FromSituation} (h : IsCascade n occ R joins.toFinset sit) :
    ∃ l, FiresInOrder n occ joins sit l ∧ l.toFinset = Finset.range n := by
  have key : ∀ m, ∀ l, FiresInOrder n occ joins sit l → l.length + m = n →
      ∃ l', FiresInOrder n occ joins sit l' ∧ l'.toFinset = Finset.range n := by
    intro m
    induction m with
    | zero =>
      intro l hl hlen
      refine ⟨l, hl, ?_⟩
      apply Finset.eq_of_subset_of_card_le hl.subset_range
      rw [Finset.card_range, List.toFinset_card_of_nodup hl.nodup]
      omega
    | succ m ih =>
      intro l hl hlen
      by_cases hfull : l.toFinset = Finset.range n
      · exact ⟨l, hl, hfull⟩
      · obtain ⟨i, hi⟩ := h.firesInOrder_extend hl hfull
        exact ih (l ++ [i]) hi (by rw [List.length_append, List.length_singleton]; omega)
  exact key n [] FiresInOrder.nil (by simp)

end DarkTower.AIF.CascadeOfSquares
