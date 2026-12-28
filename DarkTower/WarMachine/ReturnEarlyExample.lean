import DarkTower.AIF.HabitSupport
import DarkTower.AIF.SoftTurnRecord

/-!
# A standalone early-return trial

This is a standalone two-state, two-observation trial, not the War Machine
profile.  Through the profile's cascade habit link the all-empty policy always
has support (`DarkTower/AIF/Construction.lean:450-460`), so that profile cannot
have return-only support.  This file shows only that the stopping record can be
met by a run whose supported first action is return.
-/

namespace DarkTower.WarMachine.ReturnEarlyExample

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.PolicyRollout
open DarkTower.AIF.ExactBeliefTrajectory

abbrev Two := Fin 2

/-- Action one is the distinguished return. -/
def returnAction : Two := 1

/-- The one supported policy returns at both turns; only its first action is
used by the early-return record. -/
def returnPolicy : Policy Two 2 := fun _ => returnAction

/-- A point habit on the return policy. -/
def returnHabit : Habit (Policy Two 2) where
  weight := fun π => if π = returnPolicy then 1 else 0
  nonneg := by intro π; split_ifs <;> norm_num

theorem returnHabit_positive : 0 < returnHabit.weight returnPolicy := by
  simp [returnHabit]

theorem returnHabit_support {π : Policy Two 2}
    (hπ : 0 < returnHabit.weight π) : π = returnPolicy := by
  by_contra h
  simp [returnHabit, h] at hπ

/-- Every state can emit every observation, and every action can reach every
state, each with probability one half. -/
noncomputable def model : ForwardModel Two Two Two where
  A := fun _ _ => 1 / 2
  A_nonneg := by intros; norm_num
  A_colsum := by intro; norm_num [Fin.sum_univ_succ]
  B := fun _ _ _ => 1 / 2
  B_nonneg := by intros; norm_num
  B_rowsum := by intros; norm_num [Fin.sum_univ_succ]
  q₀ := fun _ => 1 / 2
  q₀_nonneg := by intros; norm_num
  q₀_sum := by norm_num [Fin.sum_univ_succ]

noncomputable def trial : Trial Two Two Two 2 where
  gen := ⟨model, Preference.constant (fun _ => 1 / 2) (by intros; norm_num), returnHabit⟩
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by norm_num

/-- The hard observation stream constantly reports observation zero. -/
def obs : ℕ → Two := fun _ => 0

noncomputable abbrev K : Two → Two → ℝ := trial.gen.model.A
theorem hK (s o) : 0 ≤ K s o := trial.gen.model.A_nonneg s o
def ξ : ℕ → Two → ℝ := pointStream obs

private theorem hard_belief_zero_exists :
    ∃ b, trial.beliefUnder obs returnPolicy 0 = some b := by
  cases h : trial.beliefUnder obs returnPolicy 0 with
  | some b => exact ⟨b, rfl⟩
  | none =>
      have h0 := (bayesUpdate_eq_none_iff _ _ _ _ _).mp h
      simp [observationProbability, predictedState_noTransition,
        initialBeliefAsBelief, trial, model, obs] at h0

private theorem hard_belief_one_exists :
    ∃ b, trial.beliefUnder obs returnPolicy 1 = some b := by
  obtain ⟨b, hb⟩ := hard_belief_zero_exists
  cases h : trial.beliefUnder obs returnPolicy 1 with
  | some b' => exact ⟨b', rfl⟩
  | none =>
      rw [trial.beliefUnder_succ obs returnPolicy 0 hb,
        bayesUpdate_eq_none_iff] at h
      have hsum := b.sum_one
      simp [observationProbability, predictedState, trial, model, obs] at h hsum
      linarith

theorem belief_zero_exists :
    ∃ b, trial.softBeliefUnder K hK ξ returnPolicy 0 = some b := by
  change ∃ b, trial.softBeliefUnder trial.gen.model.A trial.gen.model.A_nonneg
    (pointStream obs) returnPolicy 0 = some b
  rw [trial.softBeliefUnder_point obs returnPolicy 0]
  exact hard_belief_zero_exists

theorem belief_one_exists :
    ∃ b, trial.softBeliefUnder K hK ξ returnPolicy 1 = some b := by
  change ∃ b, trial.softBeliefUnder trial.gen.model.A trial.gen.model.A_nonneg
    (pointStream obs) returnPolicy 1 = some b
  rw [trial.softBeliefUnder_point obs returnPolicy 1]
  exact hard_belief_one_exists

theorem freeEnergy_zero_ne_top :
    trial.softFreeEnergy K hK ξ returnPolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_zero_exists
  exact trial.softFreeEnergy_ne_top_of_some K hK ξ returnPolicy 0 hb

theorem freeEnergy_one_ne_top :
    trial.softFreeEnergy K hK ξ returnPolicy 1 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_one_exists
  exact trial.softFreeEnergy_ne_top_of_some K hK ξ returnPolicy 1 hb

private noncomputable def policyEquiv : Fin 4 ≃ Policy Two 2 :=
  (Fintype.equivFin (Policy Two 2)).symm

private theorem preference_pos (τ : ℕ) (hτ : τ ≤ 2) (o : Two) :
    0 < trial.gen.C.mass τ o := by
  norm_num [trial, Preference.constant]

theorem g_zero_ne_top :
    trial.gFrom (trial.softBeliefUnder K hK ξ) returnPolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_zero_exists
  obtain ⟨g, hg⟩ := trial.soft_expectedFreeEnergy_coe_of_some policyEquiv
    K hK ξ 0 ⟨0, by norm_num⟩ preference_pos returnPolicy hb
  rw [hg]
  exact EReal.coe_ne_top g

theorem g_one_ne_top :
    trial.gFrom (trial.softBeliefUnder K hK ξ) returnPolicy 1 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_one_exists
  obtain ⟨g, hg⟩ := trial.soft_expectedFreeEnergy_coe_of_some policyEquiv
    K hK ξ 0 ⟨1, by norm_num⟩ preference_pos returnPolicy hb
  rw [hg]
  exact EReal.coe_ne_top g

theorem softYields_zero_exists :
    ∃ r, trial.SoftYields K hK ξ 0 (by norm_num) r := by
  apply trial.exists_softYields K hK ξ 0 (by norm_num)
    (fun π => trial.softFreeEnergy_ne_bot K hK ξ π 0)
  exact ⟨returnPolicy, returnHabit_positive, freeEnergy_zero_ne_top, g_zero_ne_top⟩

theorem settled_one_exists :
    ∃ β, trial.SettledFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) β 1 := by
  apply trial.exists_settledFrom (trial.softBeliefUnder K hK ξ)
    (trial.softFreeEnergy K hK ξ) 1
    (fun π => trial.softFreeEnergy_ne_bot K hK ξ π 1)
  exact ⟨returnPolicy, returnHabit_positive, freeEnergy_one_ne_top, g_one_ne_top⟩

end DarkTower.WarMachine.ReturnEarlyExample
