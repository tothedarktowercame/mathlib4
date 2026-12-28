import DarkTower.WarMachine.SituatedReturnEmptyUnit
import DarkTower.WarMachine.ReturnStoppedReading
import DarkTower.AIF.LastEstimateDistribution

/-!
# The situated action run ends by returning

The stopping test is constantly false, so this run ends because its enacted
action is the return (the empty unit), not because a test was met.  At horizon
one the return also coincides with the planned length.  `ReturnStoppedReading`
classifies the ending as `returned` first, before considering settlement or
length exhaustion.
-/

namespace DarkTower.WarMachine.SituatedReturnActionRun

set_option maxRecDepth 10000

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.PrecisionExists
open DarkTower.WarMachine.SituatedReturnEmptyUnit
open DarkTower.WarMachine.ActiveInferenceProfileDeepExample

local instance : DecidablePred isReturn := fun _ => by
  unfold isReturn
  infer_instance

variable (P : SituatedReturnActionFixture.PlanOutcome → ℝ)
  (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
  (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)

private noncomputable def x := fixtureTrial P hP hsum β₁

/-- The chosen, proven step-zero return turn. -/
noncomputable def turn : TurnOutput (Finset (Fin 2)) :=
  Classical.choose (softYields_exists P hP hsum β₁ obs)

theorem turn_spec :
    (x P hP hsum β₁).SoftYields (x P hP hsum β₁).gen.model.A
      (x P hP hsum β₁).gen.model.A_nonneg (pointStream obs) 0
      (by norm_num) (turn P hP hsum β₁ obs) :=
  Classical.choose_spec (softYields_exists P hP hsum β₁ obs)

theorem turn_action : (turn P hP hsum β₁ obs).action = ∅ :=
  softYields_action_empty P hP hsum β₁ obs _
    (turn_spec P hP hsum β₁ obs)

/-- The one-step action run, stopped by its enacted empty return. -/
noncomputable def run : ReturnStoppedReadingRun (x P hP hsum β₁) id
    (fun _ => False) isReturn where
  obs := obs
  halt :=
    { stop := 1
      stop_le := le_rfl
      turn := fun t ht => by
        have ht0 : t = 0 := by omega
        subst t
        exact turn P hP hsum β₁ obs
      stopTemperature := (x P hP hsum β₁).betaPrior
      yields := by
        intro t ht
        have ht0 : t = 0 := by omega
        subst t
        exact turn_spec P hP hsum β₁ obs
      settled := ((x P hP hsum β₁).settledFrom_last_iff _ _ _).mpr rfl
      not_before := by simp
      ended := by omega
      no_turn_after_return := by
        intro t ht _
        omega }

@[simp] theorem run_stop : (run P hP hsum β₁ obs).halt.stop = 1 := rfl

theorem run_returned : (run P hP hsum β₁ obs).halt.Returned := by
  refine ⟨0, by norm_num [run_stop], rfl, ?_⟩
  exact turn_action P hP hsum β₁ obs

theorem run_ending : ReturnStoppedReading.ending (run P hP hsum β₁ obs) =
    ActiveInferenceProfileDeep.DeepActionEnding.returned := by
  classical
  exact (ReturnStoppedReading.ending_returned_iff _).2
    (run_returned P hP hsum β₁ obs)

theorem run_ending_ne_settled :
    ReturnStoppedReading.ending (run P hP hsum β₁ obs) ≠
      ActiveInferenceProfileDeep.DeepActionEnding.settled := by
  classical
  rw [run_ending]
  exact ReturnStoppedReading.ending_pairwise_disjoint.1

theorem run_ending_ne_lengthReached :
    ReturnStoppedReading.ending (run P hP hsum β₁ obs) ≠
      ActiveInferenceProfileDeep.DeepActionEnding.lengthReached := by
  classical
  rw [run_ending]
  exact ReturnStoppedReading.ending_pairwise_disjoint.2.1

theorem run_lastEstimate_nonneg (s : Finset Bool) :
    0 ≤ (run P hP hsum β₁ obs).halt.lastEstimate s :=
  (run P hP hsum β₁ obs).halt.lastEstimate_nonneg s

/-- Forgetting the return classification at the completed horizon gives the
ordinary stopped-reading record used by the normalization theorem. -/
noncomputable def stoppedRun :
    StoppedReadingRun (x P hP hsum β₁) id (fun _ => False) where
  obs := obs
  halt :=
    { stop := (run P hP hsum β₁ obs).halt.stop
      stop_le := (run P hP hsum β₁ obs).halt.stop_le
      turn := (run P hP hsum β₁ obs).halt.turn
      stopTemperature := (run P hP hsum β₁ obs).halt.stopTemperature
      yields := (run P hP hsum β₁ obs).halt.yields
      settled := (run P hP hsum β₁ obs).halt.settled
      not_before := by simp
      met := by simp [run_stop] }

@[simp] theorem stoppedRun_lastEstimate :
    (stoppedRun P hP hsum β₁ obs).halt.lastEstimate =
      (run P hP hsum β₁ obs).halt.lastEstimate := rfl

private theorem modelA_pos (s : Finset Bool) (o : Fin 3) :
    0 < (x P hP hsum β₁).gen.model.A s o := by
  unfold x fixtureTrial lowerTrial lowerTrialWithHandedHabit
  change 0 < actionCounts.model.A s o
  simp [actionCounts, Concentrations.model, constantA]

private theorem belief_exists (π : Policy (Finset (Fin 2)) 1) :
    ∃ b, (x P hP hsum β₁).softBeliefUnder
      (x P hP hsum β₁).gen.model.A
      (x P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) π (stoppedRun P hP hsum β₁ obs).halt.stop = some b := by
  apply Option.isSome_iff_exists.mp
  apply (x P hP hsum β₁).softBeliefUnder_isSome_of_pos
  exact modelA_pos P hP hsum β₁

private theorem posterior_sum :
    ∑ π, ((x P hP hsum β₁).posteriorFrom
      ((x P hP hsum β₁).softBeliefUnder
        (x P hP hsum β₁).gen.model.A
        (x P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      ((x P hP hsum β₁).softFreeEnergy
        (x P hP hsum β₁).gen.model.A
        (x P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      (stoppedRun P hP hsum β₁ obs).halt.stopTemperature
      (stoppedRun P hP hsum β₁ obs).halt.stop π).toReal = 1 := by
  unfold Trial.posteriorFrom
  apply sum_toReal_posterior
  · exact fun π => (x P hP hsum β₁).softFreeEnergy_ne_bot _ _ _ π _
  · exact fun π => (x P hP hsum β₁).gFrom_ne_bot _ π _
  · refine ⟨emptyPolicy, (weightOf_ne_zero_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · change (handedHabit P hP).weight emptyPolicy ≠ 0
      rw [handedHabit_empty_weight P hP hsum]
      norm_num
    · obtain ⟨b, hb⟩ := belief_exists P hP hsum β₁ obs emptyPolicy
      exact (x P hP hsum β₁).softFreeEnergy_ne_top_of_some _ _ _ _ _ hb
    · obtain ⟨b, hb⟩ := belief_exists P hP hsum β₁ obs emptyPolicy
      unfold Trial.gFrom
      rw [hb]
      simp [stoppedRun, run_stop]

private theorem posterior_belief
    (π : Policy (Finset (Fin 2)) 1) (_ : 0 < ((x P hP hsum β₁).posteriorFrom
      ((x P hP hsum β₁).softBeliefUnder
        (x P hP hsum β₁).gen.model.A
        (x P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      ((x P hP hsum β₁).softFreeEnergy
        (x P hP hsum β₁).gen.model.A
        (x P hP hsum β₁).gen.model.A_nonneg (pointStream obs))
      (stoppedRun P hP hsum β₁ obs).halt.stopTemperature
      (stoppedRun P hP hsum β₁ obs).halt.stop π).toReal) :
    ∃ b, (x P hP hsum β₁).softBeliefUnder
      (x P hP hsum β₁).gen.model.A
      (x P hP hsum β₁).gen.model.A_nonneg
      (pointStream obs) π (stoppedRun P hP hsum β₁ obs).halt.stop = some b :=
  belief_exists P hP hsum β₁ obs π

theorem run_lastEstimate_sum :
    ∑ s, (run P hP hsum β₁ obs).halt.lastEstimate s = 1 := by
  rw [← stoppedRun_lastEstimate]
  exact (stoppedRun P hP hsum β₁ obs).halt
    |>.sum_lastEstimate_of_posterior_normalized
      (posterior_sum P hP hsum β₁ obs)
      (posterior_belief P hP hsum β₁ obs)

#print axioms run_returned
#print axioms run_ending
#print axioms run_ending_ne_settled
#print axioms run_ending_ne_lengthReached
#print axioms run_lastEstimate_nonneg
#print axioms run_lastEstimate_sum

end DarkTower.WarMachine.SituatedReturnActionRun
