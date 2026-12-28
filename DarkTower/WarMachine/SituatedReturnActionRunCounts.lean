import DarkTower.WarMachine.SituatedReturnActionRun
import DarkTower.WarMachine.SituatedReturnBuildRun

/-!
# Empty-return action runs over admissible learned counts

The empty return remains dominant when the action likelihood counts are
state-independent.  This is the exact count property used to make likelihood
and novelty policy-independent; positivity of likelihood and preference is
already carried by `Concentrations`.
-/

namespace DarkTower.WarMachine.SituatedReturnActionRunCounts

set_option maxRecDepth 10000

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.PrecisionExists
open DarkTower.WarMachine.ActiveInferenceProfileDeepExample
open DarkTower.WarMachine.SituatedReturnEmptyUnit

abbrev Counts := Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1
abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev ActionPolicy := Policy (Finset (Fin 2)) 1

/-- Exactly the count symmetry needed by the empty-return score argument. -/
def ReturnAdmissible (c : Counts) : Prop :=
  ∀ o s s', c.a.conc o s = c.a.conc o s'

theorem actionCounts_admissible : ReturnAdmissible actionCounts := by
  intro o s s'
  simp [actionCounts, constantA]

private theorem modelA_uniform (c : Counts) (hc : ReturnAdmissible c)
    (s : Finset Bool) (o : Fin 3) : c.model.A s o = c.model.A ∅ o := by
  unfold Concentrations.model
  change c.a.conc o s / ∑ o', c.a.conc o' s =
    c.a.conc o ∅ / ∑ o', c.a.conc o' ∅
  rw [hc o s ∅]
  congr 1
  apply Finset.sum_congr rfl
  intro o' _
  exact hc o' s ∅

private theorem modelA_pos (c : Counts) (s : Finset Bool) (o : Fin 3) :
    0 < c.model.A s o := by
  unfold Concentrations.model
  exact div_pos (c.a.pos o s)
    (Finset.sum_pos (fun o' _ => c.a.pos o' s) Finset.univ_nonempty)

private theorem novelty_uniform (c : Counts) (hc : ReturnAdmissible c)
    (o : Fin 3) (s : Finset Bool) :
    (c.trial ⟨1, by norm_num⟩ (by norm_num)).novelty o s =
      (c.trial ⟨1, by norm_num⟩ (by norm_num)).novelty o ∅ := by
  unfold Concentrations.trial
  change (1 / c.a.conc o s - 1 / ∑ o', c.a.conc o' s) / 2 =
    (1 / c.a.conc o ∅ - 1 / ∑ o', c.a.conc o' ∅) / 2
  have hs : (∑ o', c.a.conc o' s) = ∑ o', c.a.conc o' ∅ := by
    apply Finset.sum_congr rfl
    intro o' _
    exact hc o' s ∅
  rw [hc o s ∅]
  rw [hs]

section Scores

variable (c : Counts) (hc : ReturnAdmissible c)
  (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
  (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)

noncomputable abbrev x := lowerTrial c β₁ P hP hsum

theorem softFreeEnergy_zero_eq (π π' : ActionPolicy) :
    (x c P hP hsum β₁).softFreeEnergy
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 =
    (x c P hP hsum β₁).softFreeEnergy
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π' 0 := rfl

include hc in
theorem gFrom_zero_eq (π π' : ActionPolicy) :
    (x c P hP hsum β₁).gFrom
      ((x c P hP hsum β₁).softBeliefUnder
        (x c P hP hsum β₁).gen.model.A
        (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 =
    (x c P hP hsum β₁).gFrom
      ((x c P hP hsum β₁).softBeliefUnder
        (x c P hP hsum β₁).gen.model.A
        (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π' 0 := by
  apply SituatedReturnEqualEFE.gFrom_zero_eq_of_uniform
    (x c P hP hsum β₁) _ _ _
    (fun o => c.model.A ∅ o)
    (fun o => (c.trial ⟨1, by norm_num⟩ (by norm_num)).novelty o ∅)
  · exact modelA_uniform c hc
  · intro o s
    exact novelty_uniform c hc o s

private theorem belief_exists (π : ActionPolicy) (t : ℕ) :
    ∃ b, (x c P hP hsum β₁).softBeliefUnder
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) π t = some b := by
  apply Option.isSome_iff_exists.mp
  apply (x c P hP hsum β₁).softBeliefUnder_isSome_of_pos
  intro s o
  exact modelA_pos c s o

private theorem F_ne_top (π : ActionPolicy) :
    (x c P hP hsum β₁).softFreeEnergy
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_exists c P hP hsum β₁ obs π 0
  exact (x c P hP hsum β₁).softFreeEnergy_ne_top_of_some _ _ _ _ _ hb

include hc in
private theorem G_ne_top (π : ActionPolicy) :
    (x c P hP hsum β₁).gFrom
      ((x c P hP hsum β₁).softBeliefUnder
        (x c P hP hsum β₁).gen.model.A
        (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊤ := by
  rw [gFrom_zero_eq c hc P hP hsum β₁ obs π emptyPolicy]
  obtain ⟨b, hb⟩ := belief_exists c P hP hsum β₁ obs emptyPolicy 0
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel (x c P hP hsum β₁).gen.model b) (by norm_num)
    (restOfPolicy emptyPolicy 0) ((x c P hP hsum β₁).gen.C.shift 0)
    (by intro τ o; change 0 < c.c o / ∑ o', c.c o';
        exact div_pos (c.c_pos o)
          (Finset.sum_pos (fun o' _ => c.c_pos o') Finset.univ_nonempty))
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

private theorem weight_dominates (π : ActionPolicy) (πne : π ≠ emptyPolicy) :
    (x c P hP hsum β₁).gen.E.weight π <
      (x c P hP hsum β₁).gen.E.weight emptyPolicy := by
  change (handedHabit P hP).weight π < (handedHabit P hP).weight emptyPolicy
  rw [handedHabit_empty_weight P hP hsum]
  exact lt_of_le_of_lt (handedHabit_other_le_one P hP hsum π πne) (by norm_num)

include hc in
theorem softYields_action_empty (r : TurnOutput (Finset (Fin 2)))
    (hr : (x c P hP hsum β₁).SoftYields
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) 0 (by norm_num) r) : r.action = ∅ := by
  apply SelectsOfEqualScores.softYields_action_eq
    (S := Finset Bool) (O := Fin 3) (U := Finset (Fin 2)) (Ω := Fin 3)
    (x c P hP hsum β₁) _ _ _ ∅
  · exact softFreeEnergy_zero_eq c P hP hsum β₁ obs
  · exact F_ne_top c P hP hsum β₁ obs emptyPolicy
  · exact (x c P hP hsum β₁).softFreeEnergy_ne_bot _ _ _ _ _
  · exact gFrom_zero_eq c hc P hP hsum β₁ obs
  · exact G_ne_top c hc P hP hsum β₁ obs emptyPolicy
  · exact (x c P hP hsum β₁).gFrom_ne_bot _ _ _
  · intro π hπ
    apply weight_dominates c P hP hsum β₁ π
    change π ≠ emptyPolicy at hπ
    exact hπ
  · exact hr

include hc in
theorem softYields_exists : ∃ r : TurnOutput (Finset (Fin 2)),
    (x c P hP hsum β₁).SoftYields
      (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) 0 (by norm_num) r := by
  apply SelectsOfEqualScores.softYields_exists
    (S := Finset Bool) (O := Fin 3) (U := Finset (Fin 2)) (Ω := Fin 3)
    (x c P hP hsum β₁) _ _ _ ∅
  · exact softFreeEnergy_zero_eq c P hP hsum β₁ obs
  · exact F_ne_top c P hP hsum β₁ obs emptyPolicy
  · exact (x c P hP hsum β₁).softFreeEnergy_ne_bot _ _ _ _ _
  · exact gFrom_zero_eq c hc P hP hsum β₁ obs
  · exact G_ne_top c hc P hP hsum β₁ obs emptyPolicy
  · exact (x c P hP hsum β₁).gFrom_ne_bot _ _ _
  · intro π hπ
    apply weight_dominates c P hP hsum β₁ π
    change π ≠ emptyPolicy at hπ
    exact hπ

end Scores

section Run

variable (c : Counts) (hc : ReturnAdmissible c)
  (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
  (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)

local instance : DecidablePred isReturn := fun _ => by
  unfold isReturn
  infer_instance

noncomputable def turn : TurnOutput (Finset (Fin 2)) :=
  Classical.choose (softYields_exists c hc P hP hsum β₁ obs)

theorem turn_spec :
    (x c P hP hsum β₁).SoftYields (x c P hP hsum β₁).gen.model.A
      (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs) 0
      (by norm_num) (turn c hc P hP hsum β₁ obs) :=
  Classical.choose_spec (softYields_exists c hc P hP hsum β₁ obs)

theorem turn_action : (turn c hc P hP hsum β₁ obs).action = ∅ :=
  softYields_action_empty c hc P hP hsum β₁ obs _
    (turn_spec c hc P hP hsum β₁ obs)

noncomputable def run : ReturnStoppedReadingRun (x c P hP hsum β₁) id
    (fun _ => False) isReturn where
  obs := obs
  halt :=
    { stop := 1
      stop_le := le_rfl
      turn := fun t ht => by
        have : t = 0 := by omega
        subst t
        exact turn c hc P hP hsum β₁ obs
      stopTemperature := (x c P hP hsum β₁).betaPrior
      yields := by
        intro t ht
        have : t = 0 := by omega
        subst t
        exact turn_spec c hc P hP hsum β₁ obs
      settled := ((x c P hP hsum β₁).settledFrom_last_iff _ _ _).mpr rfl
      not_before := by simp
      ended := by omega
      no_turn_after_return := by intros; omega }

@[simp] theorem run_stop : (run c hc P hP hsum β₁ obs).halt.stop = 1 := rfl

theorem run_returned : (run c hc P hP hsum β₁ obs).halt.Returned := by
  refine ⟨0, by norm_num [run_stop], rfl, ?_⟩
  exact turn_action c hc P hP hsum β₁ obs

theorem run_ending : ReturnStoppedReading.ending (run c hc P hP hsum β₁ obs) =
    ActiveInferenceProfileDeep.DeepActionEnding.returned :=
  (ReturnStoppedReading.ending_returned_iff _).2
    (run_returned c hc P hP hsum β₁ obs)

/-- The completed return run as an ordinary stopped record, solely for the
last-estimate normalization theorem. -/
noncomputable def stoppedRun :
    StoppedReadingRun (x c P hP hsum β₁) id (fun _ => False) where
  obs := obs
  halt :=
    { stop := 1
      stop_le := le_rfl
      turn := (run c hc P hP hsum β₁ obs).halt.turn
      stopTemperature := (run c hc P hP hsum β₁ obs).halt.stopTemperature
      yields := (run c hc P hP hsum β₁ obs).halt.yields
      settled := (run c hc P hP hsum β₁ obs).halt.settled
      not_before := by simp
      met := by simp }

private theorem posterior_sum :
    ∑ π, ((x c P hP hsum β₁).posteriorFrom
      ((x c P hP hsum β₁).softBeliefUnder
        (x c P hP hsum β₁).gen.model.A
        (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      ((x c P hP hsum β₁).softFreeEnergy
        (x c P hP hsum β₁).gen.model.A
        (x c P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      (stoppedRun c hc P hP hsum β₁ obs).halt.stopTemperature 1 π).toReal = 1 := by
  unfold Trial.posteriorFrom
  apply sum_toReal_posterior
  · exact fun π => (x c P hP hsum β₁).softFreeEnergy_ne_bot _ _ _ π 1
  · exact fun π => (x c P hP hsum β₁).gFrom_ne_bot _ π 1
  · refine ⟨emptyPolicy, (weightOf_ne_zero_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · change (handedHabit P hP).weight emptyPolicy ≠ 0
      rw [handedHabit_empty_weight P hP hsum]
      norm_num
    · obtain ⟨b, hb⟩ := belief_exists c P hP hsum β₁ obs emptyPolicy 1
      exact (x c P hP hsum β₁).softFreeEnergy_ne_top_of_some _ _ _ _ _ hb
    · obtain ⟨b, hb⟩ := belief_exists c P hP hsum β₁ obs emptyPolicy 1
      unfold Trial.gFrom
      rw [hb]
      simp

theorem run_lastEstimate_sum :
    ∑ s, (run c hc P hP hsum β₁ obs).halt.lastEstimate s = 1 := by
  change ∑ s, (stoppedRun c hc P hP hsum β₁ obs).halt.lastEstimate s = 1
  apply (stoppedRun c hc P hP hsum β₁ obs).halt
    |>.sum_lastEstimate_of_posterior_normalized
      (posterior_sum c hc P hP hsum β₁ obs)
  intro π _
  exact belief_exists c P hP hsum β₁ obs π 1

end Run

theorem admissible_learn_zero (c : Counts) (hc : ReturnAdmissible c)
    {P : PlanOutcome → ℝ} {hP : ∀ o, 0 ≤ P o} {hsum : ∑ o, P o = 1}
    {β₁ : PolicyTemperature} (r : ReturnStoppedReadingRun
      (lowerTrial c β₁ P hP hsum) id (fun _ => False) isReturn) :
    ReturnAdmissible (c.learnFromReturnStoppedReading 0 (by norm_num) r) := by
  intro o s s'
  unfold Concentrations.learnFromReturnStoppedReading Concentrations.learnSoftUpTo
  simp only [DirichletLearning.accumulate_conc]
  have hz (q : Finset Bool) :
      (List.map (fun p => p.1 o * p.2 q)
        ((lowerTrial c β₁ P hP hsum).softPairsUpTo
          (lowerTrial c β₁ P hP hsum).gen.model.A
          (lowerTrial c β₁ P hP hsum).gen.model.A_nonneg
          (pointStream r.obs) (pointStream r.obs) r.halt.stopTemperature
          r.halt.stop 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    simp
  rw [hz s, hz s', add_zero, add_zero]
  exact hc o s s'

#print axioms actionCounts_admissible
#print axioms softYields_action_empty
#print axioms softYields_exists
#print axioms run_returned
#print axioms run_ending
#print axioms run_lastEstimate_sum
#print axioms admissible_learn_zero

end DarkTower.WarMachine.SituatedReturnActionRunCounts
