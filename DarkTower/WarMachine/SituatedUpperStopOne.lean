import DarkTower.WarMachine.SituatedFixtureSettlesUpper

/-!
# The situated plan fixture reaches its one-step horizon

For every passed-state stream, the fixture has one yielded construction turn
and then stops at index one.  The test is constantly false: this run ends
because it reached its declared length, not because a stopping test held.
-/

namespace DarkTower.WarMachine.SituatedUpperStopOne

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.SituatedFixtureSettlesUpper

local instance : Nonempty (Move (Fin 2) (Fin 2)) := ⟨.handOver⟩

/-- A soft construction turn exists at the fixture's only action index. -/
theorem turn_exists (ξ : ℕ → Finset Bool → ℝ) :
    ∃ r : TurnOutput (CascadeBuild.Move (Fin 2) (Fin 2)),
      x.SoftYields K hK ξ 0 (by norm_num) r := by
  apply x.exists_softYields K hK ξ 0 (by norm_num)
  · intro π
    exact x.softFreeEnergy_ne_bot K hK ξ π 0
  · exact ⟨policy, policy_habit_pos, freeEnergy_zero_ne_top ξ,
      g_zero_ne_top ξ⟩

noncomputable def turn (ξ : ℕ → Finset Bool → ℝ) :
    TurnOutput (CascadeBuild.Move (Fin 2) (Fin 2)) :=
  Classical.choose (turn_exists ξ)

theorem turn_spec (ξ : ℕ → Finset Bool → ℝ) :
    x.SoftYields K hK ξ 0 (by norm_num) (turn ξ) :=
  Classical.choose_spec (turn_exists ξ)

/-- The plan-level stopped record with its one construction turn. -/
noncomputable def halt (ξ : ℕ → Finset Bool → ℝ) :
    x.Stopped K hK ξ (fun _ => False) where
  stop := 1
  stop_le := le_rfl
  turn := fun t ht => by
    have ht0 : t = 0 := by omega
    subst t
    exact turn ξ
  stopTemperature := x.betaPrior
  yields := by
    intro t ht
    have ht0 : t = 0 := by omega
    subst t
    exact turn_spec ξ
  settled := (x.settledFrom_last_iff _ _ _).mpr rfl
  not_before := by simp
  met := by simp

@[simp] theorem halt_stop (ξ : ℕ → Finset Bool → ℝ) :
    (halt ξ).stop = 1 := rfl

theorem halt_yields_zero (ξ : ℕ → Finset Bool → ℝ) :
    x.SoftYields K hK ξ 0 (by norm_num) ((halt ξ).turn 0 (by norm_num)) :=
  (halt ξ).yields 0 (by norm_num)

/-- The run did not stop because its test held. -/
theorem halt_test_never :
    ∀ b, ¬ (fun _ : (SituatedBuildState Bool (Fin 2) (Fin 2) Bool → ℝ) => False) b :=
  fun _ h => h

end DarkTower.WarMachine.SituatedUpperStopOne
