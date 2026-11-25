import DarkTower.WarMachine.CascadeTransition

/-!
# A token no pattern touches rides through the cascade unchanged

`SelectionR1` adds a token (`benefitBelow`) that no task-selection pattern consumes, forbids
or produces, and puts R1's mass on states with and without it. That module proved the
predicted ending at a state; it left open whether the cascade's steps keep the two branches
apart. This module proves they do, for any token type: if `t` is inert for every pattern in
the precedence list, then from `insert t s` the cascade kernel moves exactly as from `s`,
with `t` added to every successor, and never puts mass on a successor without `t`; from `s`
(without `t`) it never puts mass on a successor with `t`.
-/

namespace DarkTower.WarMachine.CascadeInertToken

open DarkTower.WarMachine CascadeTransition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `t` is inert for `p`: `p` neither reads, forbids nor produces it. -/
def Inert (t : V) (p : InterpretedPattern V) : Prop :=
  t ∉ p.consumes ∧ t ∉ p.forbids ∧ t ∉ p.produces

theorem guard_insert_iff {t : V} {p : InterpretedPattern V} (h : Inert t p) (s : Finset V) :
    CascadeTransition.guard p (insert t s) ↔ CascadeTransition.guard p s := by
  obtain ⟨hc, hf, hp⟩ := h
  unfold CascadeTransition.guard
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a ha => ?_, ?_, fun hsub => h3 (hsub.trans (Finset.subset_insert t s))⟩
    · have := h1 ha
      rcases Finset.mem_insert.mp this with rfl | h'
      · exact absurd ha hc
      · exact h'
    · exact Finset.disjoint_of_subset_right (Finset.subset_insert t s) h2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.trans (Finset.subset_insert t s), ?_, fun hsub => h3 ?_⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨hf, h2⟩
    · intro a ha
      have := hsub ha
      rcases Finset.mem_insert.mp this with rfl | h'
      · exact absurd ha hp
      · exact h'

theorem firstEnabled_insert {t : V} (ps : List (InterpretedPattern V))
    (h : ∀ p ∈ ps, Inert t p) (s : Finset V) :
    firstEnabled ps (insert t s) = firstEnabled ps s := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, Inert t q := fun q hq => h q (List.mem_cons_of_mem _ hq)
      simp only [firstEnabled, guard_insert_iff hp s, ih hps]

theorem firstEnabled_mem {ps : List (InterpretedPattern V)} {s : Finset V}
    {p : InterpretedPattern V} (h : firstEnabled ps s = some p) : p ∈ ps := by
  induction ps with
  | nil => simp [firstEnabled] at h
  | cons q qs ih =>
      simp only [firstEnabled] at h
      split_ifs at h with hg
      · cases h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

omit [Fintype V] in
private theorem insert_inj_of_not_mem {t : V} {a b : Finset V} (ha : t ∉ a) (hb : t ∉ b) :
    insert t a = insert t b ↔ a = b := by
  constructor
  · intro h
    rw [← Finset.erase_insert ha, ← Finset.erase_insert hb, h]
  · intro h; rw [h]

/-- From `insert t s` to `insert t s'`, the cascade moves exactly as from `s` to `s'`. -/
theorem cascadeKernel_insert_insert {t : V} (ps : List (InterpretedPattern V))
    (h : ∀ p ∈ ps, Inert t p) (s s' : Finset V) (hs : t ∉ s) (hs' : t ∉ s') :
    cascadeKernel ps (insert t s) (insert t s') = cascadeKernel ps s s' := by
  unfold cascadeKernel
  rw [firstEnabled_insert ps h s]
  cases he : firstEnabled ps s with
  | none =>
      simp only
      simp only [insert_inj_of_not_mem hs' hs]
  | some p =>
      simp only
      have hp := (h p (firstEnabled_mem he)).2.2
      have hsp : t ∉ s ∪ p.produces := by simp [hs, hp]
      unfold patternKernel
      have hu : insert t s ∪ p.produces = insert t (s ∪ p.produces) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      simp only [hu, insert_inj_of_not_mem hs' hsp, insert_inj_of_not_mem hs' hs]

/-- From a state with `t`, no mass reaches a state without it (no pattern removes a token). -/
theorem cascadeKernel_insert_lost {t : V} (ps : List (InterpretedPattern V))
    (s s' : Finset V) (hs' : t ∉ s') :
    cascadeKernel ps (insert t s) s' = 0 := by
  unfold cascadeKernel
  have hne : s' ≠ insert t s := fun e => hs' (e ▸ Finset.mem_insert_self t s)
  cases he : firstEnabled ps (insert t s) with
  | none => simp [hne]
  | some p =>
      simp only
      unfold patternKernel
      have hne2 : s' ≠ insert t s ∪ p.produces := fun e =>
        hs' (e ▸ Finset.mem_union_left _ (Finset.mem_insert_self t s))
      rw [if_neg hne2, if_neg hne]
      norm_num

/-- From a state without `t`, no mass reaches a state with it. -/
theorem cascadeKernel_gain {t : V} (ps : List (InterpretedPattern V))
    (h : ∀ p ∈ ps, Inert t p) (s s' : Finset V) (hs : t ∉ s) (hs' : t ∈ s') :
    cascadeKernel ps s s' = 0 := by
  unfold cascadeKernel
  have hne : s' ≠ s := fun e => hs (e ▸ hs')
  cases he : firstEnabled ps s with
  | none => simp [hne]
  | some p =>
      simp only
      have hp := (h p (firstEnabled_mem he)).2.2
      have hne2 : s' ≠ s ∪ p.produces := fun e => by
        rw [e] at hs'
        rcases Finset.mem_union.mp hs' with h1 | h1
        · exact hs h1
        · exact hp h1
      unfold patternKernel
      simp [hne, hne2]

end DarkTower.WarMachine.CascadeInertToken
