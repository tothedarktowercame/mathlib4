import DarkTower.AIF.HabitSupport
import DarkTower.AIF.SoftTurnRecord
import DarkTower.WarMachine.ActiveInferenceProfileDeepReturn

/-!
# A standalone early-return trial

This is a standalone two-state, two-observation trial, not the War Machine
profile.  Through the profile's cascade habit link the all-empty policy always
has support (`DarkTower/AIF/Construction.lean:450-460`), so that profile cannot
have return-only support.  This file shows only that the stopping record can be
met by a run whose supported first action is return.  Its likelihood and
transition are uniform, so it says nothing about what return is expected to
cost or gain.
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

private theorem preference_pos (τ : ℕ) (_hτ : τ ≤ 2) (o : Two) :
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

private theorem posterior_return_eq_one (β : PolicyTemperature) :
    trial.posteriorFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) β 0 returnPolicy = 1 := by
  let bel := trial.softBeliefUnder K hK ξ
  let F := trial.softFreeEnergy K hK ξ
  let G := trial.gFrom bel
  have hzero (π : Policy Two 2) (hne : π ≠ returnPolicy) :
      trial.posteriorFrom bel F β 0 π = 0 := by
    apply trial.posteriorFrom_eq_zero_of_habit_zero bel F β 0
    simp [trial, returnHabit, hne]
  have hsum : ∑ π, (trial.posteriorFrom bel F β 0 π).toReal = 1 := by
    apply DarkTower.AIF.PrecisionExists.sum_toReal_posterior β trial.gen.E
      (fun π => F π 0) (fun π => G π 0)
      (fun π => trial.softFreeEnergy_ne_bot K hK ξ π 0)
      (fun π => trial.gFrom_ne_bot bel π 0)
    refine ⟨returnPolicy, (DarkTower.AIF.PrecisionExists.weightOf_ne_zero_iff
      _ _ _).2 ⟨?_, freeEnergy_zero_ne_top, g_zero_ne_top⟩⟩
    exact ne_of_gt returnHabit_positive
  rw [Fintype.sum_eq_single returnPolicy (fun π hne => by
    rw [hzero π hne]
    simp)] at hsum
  exact (ENNReal.toReal_eq_one_iff _).1 hsum

theorem returnActionMass_pos (β : PolicyTemperature) :
    0 < trial.actionMassFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) β 0 (by norm_num) returnAction := by
  let bel := trial.softBeliefUnder K hK ξ
  let F := trial.softFreeEnergy K hK ξ
  have hzero (π : Policy Two 2) (hne : π ≠ returnPolicy) :
      trial.posteriorFrom bel F β 0 π = 0 := by
    apply trial.posteriorFrom_eq_zero_of_habit_zero bel F β 0
    simp [trial, returnHabit, hne]
  unfold Trial.actionMassFrom
  rw [Fintype.sum_eq_single returnPolicy]
  · rw [posterior_return_eq_one β]
    simp [returnPolicy, returnAction]
  · intro π hne
    change (if π ⟨0, by norm_num⟩ = returnAction then
      trial.posteriorFrom bel F β 0 π else 0) = 0
    rw [hzero π hne]
    simp

theorem softYields_zero_action (r : TurnOutput Two)
    (h : trial.SoftYields K hK ξ 0 (by norm_num) r) :
    r.action = returnAction := by
  exact trial.selectsFrom_eq_of_unique_support
    (trial.softBeliefUnder K hK ξ) (trial.softFreeEnergy K hK ξ)
    r.temperature 0 (by norm_num) returnAction r.action
    (fun π hπ => by rw [returnHabit_support hπ]; rfl)
    (returnActionMass_pos r.temperature) h.2

noncomputable def turnZero : TurnOutput Two :=
  Classical.choose softYields_zero_exists

theorem turnZero_yields :
    trial.SoftYields K hK ξ 0 (by norm_num) turnZero :=
  Classical.choose_spec softYields_zero_exists

theorem turnZero_action : turnZero.action = returnAction :=
  softYields_zero_action turnZero turnZero_yields

noncomputable def settledOne : PolicyTemperature :=
  Classical.choose settled_one_exists

theorem settledOne_settled :
    trial.SettledFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) settledOne 1 :=
  Classical.choose_spec settled_one_exists

noncomputable def earlyTurn (_t : ℕ) (_h : _t < 1) : TurnOutput Two := turnZero

/-- The trial stops at step one because its only preceding turn enacted the
distinguished return.  The uncertainty test is constantly false. -/
noncomputable def earlyReturn :
    trial.ReturnStopped K hK ξ (fun _ => False) (fun u => u = returnAction) where
  stop := 1
  stop_le := by norm_num
  turn := earlyTurn
  stopTemperature := settledOne
  yields := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    simpa [earlyTurn] using turnZero_yields
  settled := settledOne_settled
  not_before := by simp
  ended := by
    intro _
    exact Or.inr ⟨0, by norm_num, rfl, by simpa [earlyTurn] using turnZero_action⟩
  no_turn_after_return := by
    intro t ht _
    omega

theorem earlyReturn_stop_lt : earlyReturn.stop < 2 := by norm_num [earlyReturn]

theorem earlyReturn_returned : earlyReturn.Returned := by
  exact ⟨0, by norm_num [earlyReturn], rfl, by
    simpa [earlyReturn, earlyTurn] using turnZero_action⟩

noncomputable def earlyReturnRun :
    ReturnStoppedRun trial (fun _ => False) (fun u => u = returnAction) where
  obs := obs
  halt := earlyReturn

theorem earlyReturnRun_stop_lt : earlyReturnRun.halt.stop < 2 :=
  earlyReturn_stop_lt

theorem earlyReturnRun_returned :
    ActiveInferenceProfileDeep.Returned
      (fun u : Two => u = returnAction) earlyReturnRun :=
  earlyReturn_returned

theorem earlyReturnRun_ending :
    ActiveInferenceProfileDeep.deepActionEnding
      (fun u : Two => u = returnAction) earlyReturnRun =
      ActiveInferenceProfileDeep.DeepActionEnding.returned :=
  (ActiveInferenceProfileDeep.deepActionEnding_returned_iff _ _).2
    earlyReturnRun_returned

example : ¬ (fun u : Two => u = returnAction) 0 := by decide

end DarkTower.WarMachine.ReturnEarlyExample
