import DarkTower.AIF.CascadeBuildSituatedOutcome

namespace DarkTower.AIF.CascadeBuild

variable {V I J : Type} [DecidableEq V]

/-- A visible start containing all wanted particulars gets the higher weight. -/
noncomputable def planPreferenceWith (wanted : Finset V) (high low : ℝ)
    (hlo : 0 < low) (hhi : low < high) : Preference (SituatedOpenOutcome V I J) where
  mass _ o := if wanted ⊆ o.1.1 then high else low
  nonneg _ _ := by split_ifs; exact (hlo.trans hhi).le; exact hlo.le

/-- Provisional. There is no source for 3 itself. Any base above 2 makes each
further wanted fact worth more than log 2, the most one yes/no reading can
tell. claude-67 adopted this order on 2026-12-31. Joe may change it. -/
noncomputable def factBase : ℝ := 3

theorem factBase_log : Real.log 2 < Real.log factBase :=
  Real.log_lt_log (by norm_num) (by norm_num [factBase])

noncomputable def factWeight (wanted visible : Finset V) : ℝ :=
  factBase ^ (wanted ∩ visible).card

theorem weight_pos (w s : Finset V) : 0 < factWeight w s :=
  pow_pos (by norm_num [factBase]) _

theorem weight_lt (w s t : Finset V) (h : (w ∩ s).card < (w ∩ t).card) :
    factWeight w s < factWeight w t :=
  pow_lt_pow_right₀ (by norm_num [factBase]) h

theorem complete_max (w s t : Finset V) (h : ¬ w ⊆ s) (full : w ⊆ t) :
    factWeight w s < factWeight w t := by
  apply weight_lt
  rw [Finset.inter_eq_left.mpr full]
  exact Finset.card_lt_card ⟨Finset.inter_subset_left, fun e => h (e.trans Finset.inter_subset_right)⟩

theorem irrelevant (w s u : Finset V) (h : Disjoint w u) :
    factWeight w (s ∪ u) = factWeight w s := by
  simp [factWeight, Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp h]

theorem further (w s t : Finset V) (h : (w ∩ t).card = (w ∩ s).card + 1) :
    factWeight w t = factWeight w s * factBase := by
  rw [factWeight, h, pow_succ]
  rfl

theorem single_order (v : V) (s t : Finset V) :
    factWeight {v} s < factWeight {v} t ↔ ¬ v ∈ s ∧ v ∈ t := by
  by_cases a : v ∈ s <;> by_cases b : v ∈ t <;> simp [factWeight, factBase, a, b]

noncomputable def PlanPreference (wanted : Finset V) : Preference (SituatedOpenOutcome V I J) where
  mass _ o := factWeight wanted o.1.1
  nonneg _ _ := (weight_pos _ _).le

variable [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Normalize over all outcomes, including the build and both verdict coordinates. -/
noncomputable def normalizePlan (C : Preference (SituatedOpenOutcome V I J)) :
    Preference (SituatedOpenOutcome V I J) where
  mass t o := C.mass t o / ∑ x, C.mass t x
  nonneg t o := div_nonneg (C.nonneg t o) (Finset.sum_nonneg fun x _ => C.nonneg t x)

omit [DecidableEq V] [DecidableEq I] [DecidableEq J] in
theorem normalizePlan_sum (C : Preference (SituatedOpenOutcome V I J))
    (h : ∀ t o, 0 < C.mass t o) : (normalizePlan C).IsCanonical := by
  intro t
  have pos : 0 < ∑ o, C.mass t o := by
    refine Finset.sum_pos' (fun o _ => C.nonneg t o) ⟨((∅, start), none, none), Finset.mem_univ _, ?_⟩
    exact h _ _
  change ∑ o, C.mass t o / (∑ x, C.mass t x) = 1
  rw [← Finset.sum_div, div_self pos.ne']

omit [DecidableEq I] [DecidableEq J] in
theorem planPreferenceWith_sum (wanted : Finset V) (high low : ℝ)
    (hlo : 0 < low) (hhi : low < high) :
    (normalizePlan (planPreferenceWith (I := I) (J := J) wanted high low hlo hhi)).IsCanonical := by
  apply normalizePlan_sum
  intro t o
  simp only [planPreferenceWith]
  split_ifs
  · exact hlo.trans hhi
  · exact hlo

noncomputable def canonicalPlan (wanted : Finset V) : Preference (SituatedOpenOutcome V I J) :=
  normalizePlan (PlanPreference wanted)

omit [DecidableEq I] [DecidableEq J] in
theorem canonicalPlan_sum (wanted : Finset V) :
    (canonicalPlan (I := I) (J := J) wanted).IsCanonical :=
  normalizePlan_sum _ fun _ _ => weight_pos _ _

omit [DecidableEq I] [DecidableEq J] in
theorem canonicalPlan_pos (w : Finset V) (n : ℕ) (o : SituatedOpenOutcome V I J) :
    0 < (canonicalPlan w).mass n o :=
  div_pos (weight_pos _ _) (Finset.sum_pos' (fun _ _ => (weight_pos _ _).le)
    ⟨((∅, start), none, none), Finset.mem_univ _, weight_pos _ _⟩)

namespace WantedFact

def absent : SituatedOpenOutcome Unit Unit Unit := ((∅, start), none, none)
def present : SituatedOpenOutcome Unit Unit Unit := (({()}, start), none, none)

theorem total (t : ℕ) :
    ∑ o, (PlanPreference (I := Unit) (J := Unit) {()}).mass t o = 1536 := by
  have hp : Fintype.card (Partial Unit Unit) = 24 := by decide
  have hv : Fintype.card (Option Verdict) = 4 := by decide
  have hu : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : () ∈ s
    · right; ext x; cases x; simpa using h
    · left; ext x; cases x; simpa using h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [PlanPreference, factWeight, factBase, Finset.sum_const, hp, hv, hu]
  norm_num

theorem values (t : ℕ) :
    (canonicalPlan {()}).mass t absent = 1 / 1536 ∧
    (canonicalPlan {()}).mass t present = 1 / 512 := by
  simp only [canonicalPlan, normalizePlan, total]
  norm_num [PlanPreference, factWeight, factBase, absent, present]

theorem strictly_preferred (t : ℕ) :
    (canonicalPlan {()}).mass t absent < (canonicalPlan {()}).mass t present := by
  rw [(values t).1, (values t).2]
  norm_num

theorem canonical : (canonicalPlan (I := Unit) (J := Unit) {()}).IsCanonical :=
  canonicalPlan_sum {()}

/-- The visible snapshot and verdicts omit the latent finish. Without a following
scored start, changing the final finish alone cannot affect this preference. -/
theorem final_finish_invisible (t : ℕ) (s f g : Finset Unit) (p : Partial Unit Unit)
    (fit review : Option Verdict) :
    let a : SituatedBuildState Unit Unit Unit Unit := (s, f, (p, fun _ => false, ()))
    let b : SituatedBuildState Unit Unit Unit Unit := (s, g, (p, fun _ => false, ()))
    (canonicalPlan {()}).mass t ((a.start, a.build.1), fit, review) =
      (canonicalPlan {()}).mass t ((b.start, b.build.1), fit, review) := by
  rfl

theorem distinct_finishes (t : ℕ) :
    let a : SituatedBuildState Unit Unit Unit Unit := (∅, ∅, (start, fun _ => false, ()))
    let b : SituatedBuildState Unit Unit Unit Unit := (∅, {()}, (start, fun _ => false, ()))
    a.finish ≠ b.finish ∧
      (canonicalPlan {()}).mass t ((a.start, a.build.1), none, none) = 1 / 1536 ∧
      (canonicalPlan {()}).mass t ((b.start, b.build.1), none, none) = 1 / 1536 := by
  exact ⟨by simp [SituatedBuildState.finish], (values t).1, (values t).1⟩

end WantedFact
end DarkTower.AIF.CascadeBuild
