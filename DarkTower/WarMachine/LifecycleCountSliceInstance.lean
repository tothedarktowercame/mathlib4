import DarkTower.AIF.PrecisionExists
import DarkTower.WarMachine.LifecycleCountSliceEFE

/-! # Run record for the count-derived lifecycle slice

## Departures and assumptions

D is handed down; positive leak counts replace structural zeros; the
not-probed row is shared; there is one residual and horizon one. Preferences
and novelty come from counts, fuel remains an adapter cap, and policy
temperature is free.

## Not yet proved

Adapter correspondence, `RecordRepresentsTrial`, and a full
`LifecycleTurnInstance` remain open because the adapter's scalar claim belief
does not specify how to marginalize the count model's leaking probe state.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceInstance

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice
open DarkTower.WarMachine.LifecycleCountSliceEFE

abbrev PolicyN := Fintype.card (Policy (Fin ActionN) 1)

noncomputable def policyEquiv : Fin PolicyN ≃ Policy (Fin ActionN) 1 :=
  (Fintype.equivFin (Policy (Fin ActionN) 1)).symm

noncomputable def observations (initialCost : CostBucket)
    (value : ObservationValue) (cost : CostBucket) : ℕ → Fin ObservationN
  | 0 => observationEquiv (none, initialCost)
  | _ => observationEquiv (some value, cost)

/-- Full-support A and C make F and G finite, so `exists_yields` supplies the
one turn. The resulting stopped run is passed to the stock `runRecord`; its
validity hypotheses are: output agreement (definitionally the same output),
positive habit (`Habit.uniform`), nonnegative learning rate (`0`), and valid
forgetting rates (`ForgetRates.one`). -/
theorem exists_valid_runRecord (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (initialCost : CostBucket) (value : ObservationValue) (cost : CostBucket) :
    ∃ (r : StoppedRun (trial counts β b hb0 hb1) (fun _ => (1 : ℝ) ≤ 0))
      (out : Fin 1 → TurnOutput (Fin ActionN)),
      ((concentrations counts).runRecord (hd := some (handedPrior b hb0 hb1))
        β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) r out
        ForgetRates.one 0 (by norm_num)).Valid 0 := by
  let x := trial counts β b hb0 hb1
  let obs := observations initialCost value cost
  have hbelief := initial_belief_exists counts β b hb0 hb1 initialCost attemptPolicy
  obtain ⟨q, hq⟩ := hbelief
  have hF : x.freeEnergy obs attemptPolicy 0 ≠ ⊤ := by
    exact x.freeEnergy_ne_top_of_beliefUnder_some obs attemptPolicy 0 hq
  have hG : x.expectedFreeEnergy obs attemptPolicy 0 ≠ ⊤ := by
    exact expectedFreeEnergy_ne_top counts β b hb0 hb1 initialCost attemptPolicy
  have hhabit : 0 < x.gen.E.weight attemptPolicy := by
    change 0 < (Habit.uniform (Policy (Fin ActionN) 1)).weight attemptPolicy
    norm_num [Habit.uniform]
  obtain ⟨turn, hturn⟩ := x.exists_yields obs 0 (by norm_num)
    ⟨attemptPolicy, hhabit, hF, hG⟩
  let stopped : StoppedRun x (fun _ => (1 : ℝ) ≤ 0) :=
    { obs := obs
      halt :=
        { stop := 1
          stop_le := le_rfl
          turn := fun _ _ => turn
          stopTemperature := x.betaPrior
          yields := by
            intro t ht
            have ht0 : t = 0 := by omega
            subst t
            exact (x.softYields_point obs 0 (by norm_num) turn).mpr hturn
          settled := (x.settledFrom_last_iff _ _ _).mpr rfl
          not_before := by intros; norm_num
          met := by intros; omega } }
  let out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => turn
  have hagree : stopped.halt.Agrees out := by
    intro t ht
    rfl
  have hE : ∃ π, 0 < (concentrations counts).e.weight π := by
    refine ⟨attemptPolicy, ?_⟩
    norm_num [concentrations, Habit.uniform]
  refine ⟨stopped, out, ?_⟩
  exact (concentrations counts).runRecord_valid (hd := some (handedPrior b hb0 hb1))
    β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) stopped out
    ForgetRates.one 0 (by norm_num) hagree hE

end DarkTower.WarMachine.LifecycleCountSliceInstance
