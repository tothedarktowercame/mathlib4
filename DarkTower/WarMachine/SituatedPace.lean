import DarkTower.WarMachine.SituatedBuildRunExists
import DarkTower.WarMachine.SituatedReturnBuildRunReturned

/-!
# Pace of situated plan turns

The plan turns are indexed by `t < stop`, the ended action runs by `t ≤ stop`.
The last report is read at the stopping index, where there is no plan move.
These indices specify no wall-clock schedule and require no positive number
of action steps in a lower run.
-/

namespace DarkTower.WarMachine.SituatedPace

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

section
universe u
variable {S₂ O₂ U₂ S₁ O₁ U₁ Ω : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Fintype Ω] [Nonempty S₁] [Nonempty O₁]
  {L : Join O₂ S₁ S₂ Ω} {H : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁}
  {lowerTest : (S₁ → ℝ) → Prop} {upperTest : (S₂ → ℝ) → Prop}
  {η : ℝ} {hη : 0 ≤ η}

/-- Each plan turn reads the stream that includes the corresponding last estimate. -/
theorem pace (R : StoppedReadingDeepRunWithHabit L H x₂ c₁ β₁ hT₁
    lowerTest upperTest η hη) (t : ℕ) (ht : t < R.halt.stop) :
    R.passedState t = (R.run t ht.le).halt.lastEstimate ∧
    x₂.SoftYields (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) (fun τ => L.up (R.passedState τ))
      t (lt_of_lt_of_le ht R.halt.stop_le) (R.halt.turn t ht) :=
  ⟨R.ascended t ht.le, R.halt.yields t ht⟩

/-- Count the indices of `halt.turn` and `run`, including the final report.
`actionStepCount` instead sums the stops within the reached action runs. -/
theorem pace_counts (R : StoppedReadingDeepRunWithHabit L H x₂ c₁ β₁ hT₁
    lowerTest upperTest η hη) (n : ℕ) (hn : R.halt.stop = n) :
    Fintype.card (Fin R.halt.stop) = n ∧
    Fintype.card (Fin (R.halt.stop + 1)) = n + 1 ∧
    ∀ i : Fin (R.halt.stop + 1),
      R.passedState i.val = (R.run i.val (Nat.le_of_lt_succ i.isLt)).halt.lastEstimate :=
  ⟨by simp [hn], by simp [hn], fun i => R.ascended i.val (Nat.le_of_lt_succ i.isLt)⟩
end

section
open SituatedBuildRunExists

/-- The sole action run reports even though it takes zero steps. -/
theorem zero_stop :
    Fintype.card (Fin run.halt.stop) = 0 ∧
    Fintype.card (Fin (run.halt.stop + 1)) = 1 ∧
    run.passedState 0 = (run.run 0 (Nat.zero_le _)).halt.lastEstimate ∧
    run.actionStepCount = 0 := by
  obtain ⟨turns, runs, reports⟩ := pace_counts run 0 run_halt_stop
  exact ⟨turns, runs, reports ⟨0, Nat.zero_lt_succ _⟩, run_actionStepCount⟩
end

section
open SituatedReturnBuildRunReturned

local instance : DecidablePred SituatedReturnEmptyUnit.isReturn := fun _ => by
  unfold SituatedReturnEmptyUnit.isReturn
  infer_instance

/-- The return-aware record has the same index bounds. Both runs return,
and only the first report has a corresponding plan turn. -/
theorem one_turn_two_returns :
    Fintype.card (Fin run.halt.stop) = 1 ∧
    Fintype.card (Fin (run.halt.stop + 1)) = 2 ∧
    run.passedState 0 = reachedRunZero.halt.lastEstimate ∧
    run.passedState 1 = reachedRunOne.halt.lastEstimate ∧
    run.halt.turn 0 (by rw [run_halt_stop]; exact Nat.zero_lt_one) = planTurn ∧
    SituatedReturnPlanFixture.x.SoftYields
      SituatedReturnPlanFixture.K SituatedReturnPlanFixture.hK upperInput
      0 (by norm_num) planTurn ∧
    ReturnStoppedReading.ending reachedRunZero =
      ActiveInferenceProfileDeep.DeepActionEnding.returned ∧
    ReturnStoppedReading.ending reachedRunOne =
      ActiveInferenceProfileDeep.DeepActionEnding.returned ∧
    run.actionStepCount = 2 :=
  ⟨by rw [Fintype.card_fin, run_halt_stop], by rw [Fintype.card_fin, run_halt_stop],
    run.ascended 0 (Nat.zero_le _),
    run.ascended 1 (by rw [run_halt_stop]), rfl, planTurn_final_spec,
    reachedRunZero_ending, reachedRunOne_ending, run_actionStepCount⟩
end

end DarkTower.WarMachine.SituatedPace
