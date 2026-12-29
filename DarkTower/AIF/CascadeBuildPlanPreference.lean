import DarkTower.AIF.CascadeBuildSituatedOutcome

namespace DarkTower.AIF.CascadeBuild

variable {V I J : Type} [DecidableEq V]

/-- A visible start containing all wanted particulars gets the higher weight. -/
noncomputable def planPreferenceWith (wanted : Finset V) (high low : ℝ)
    (hlo : 0 < low) (hhi : low < high) : Preference (SituatedOpenOutcome V I J) where
  mass _ o := if wanted ⊆ o.1.1 then high else low
  nonneg _ _ := by split_ifs; exact (hlo.trans hhi).le; exact hlo.le

/-- The weights 2 and 1 are example values, not mission values. -/
noncomputable def PlanPreference (wanted : Finset V) : Preference (SituatedOpenOutcome V I J) :=
  planPreferenceWith wanted 2 1 (by norm_num) (by norm_num)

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
  planPreferenceWith_sum wanted 2 1 (by norm_num) (by norm_num)

namespace WantedFact

def absent : SituatedOpenOutcome Unit Unit Unit := ((∅, start), none, none)
def present : SituatedOpenOutcome Unit Unit Unit := (({()}, start), none, none)

theorem total (t : ℕ) :
    ∑ o, (PlanPreference (I := Unit) (J := Unit) {()}).mass t o = 1152 := by
  have hp : Fintype.card (Partial Unit Unit) = 24 := by decide
  have hv : Fintype.card (Option Verdict) = 4 := by decide
  have hu : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : () ∈ s
    · right; ext x; cases x; simpa using h
    · left; ext x; cases x; simpa using h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [PlanPreference, planPreferenceWith, Finset.sum_const, hp, hv, hu]
  norm_num

theorem values (t : ℕ) :
    (canonicalPlan {()}).mass t absent = 1 / 1152 ∧
    (canonicalPlan {()}).mass t present = 1 / 576 := by
  simp only [canonicalPlan, normalizePlan, total]
  norm_num [PlanPreference, planPreferenceWith, absent, present]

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
      (canonicalPlan {()}).mass t ((a.start, a.build.1), none, none) = 1 / 1152 ∧
      (canonicalPlan {()}).mass t ((b.start, b.build.1), none, none) = 1 / 1152 := by
  exact ⟨by simp [SituatedBuildState.finish], (values t).1, (values t).1⟩

end WantedFact
end DarkTower.AIF.CascadeBuild
