import DarkTower.AIF.PrecisionExists
import DarkTower.WarMachine.LifecycleCountSliceEFE
import DarkTower.WarMachine.LifecycleClickModel

/-! # Run record for the count-derived lifecycle slice

## Departures and assumptions

D is handed down; positive leak counts replace structural zeros; the
not-probed row is shared; there is one residual and horizon one. Preferences
and novelty come from counts, fuel remains an adapter cap, and policy
temperature is free.

## Not yet proved

Adapter correspondence, `RecordRepresentsTrial`, and a full
`ModelLifecycleTurnInstance` remain open. The count model and its A/B
correspondence are proved, but the unchanged `AdapterConsistent` field still
requires the legacy reliability-number `ClaimBeliefTransition`, which an
arbitrary count posterior need not satisfy.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceInstance

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice
open DarkTower.WarMachine.LifecycleCountSliceEFE
open DarkTower.WarMachine.LifecycleClickModel

abbrev PolicyN := Fintype.card (Policy (Fin ActionN) 1)

noncomputable def policyEquiv : Fin PolicyN ≃ Policy (Fin ActionN) 1 :=
  (Fintype.equivFin (Policy (Fin ActionN) 1)).symm

noncomputable def observations (initialCost : CostBucket)
    (value : ObservationValue) (cost : CostBucket) : ℕ → Fin ObservationN
  | 0 => observationEquiv (none, initialCost)
  | _ => observationEquiv (some value, cost)

/-- The full-support normalized A/B tables of the count trial, transported
back to the adapter's named state, observation, and action types. -/
noncomputable def countClickModel (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ClickModel where
  A := fun s o => (trial counts β b hb0 hb1).gen.model.A (stateEquiv s) (observationEquiv o)
  A_nonneg := fun s o => (trial counts β b hb0 hb1).gen.model.A_nonneg _ _
  A_rowsum := by
    intro s
    rw [observationEquiv.sum_comp]
    exact (trial counts β b hb0 hb1).gen.model.A_colsum _
  B := fun u s s' => (trial counts β b hb0 hb1).gen.model.B
    (actionEquiv u) (stateEquiv s) (stateEquiv s')
  B_nonneg := fun u s s' => (trial counts β b hb0 hb1).gen.model.B_nonneg _ _ _
  B_rowsum := by
    intro u s
    rw [stateEquiv.sum_comp]
    exact (trial counts β b hb0 hb1).gen.model.B_rowsum _ _

def uniformCostMass (_ : CostBucket) : ℚ := 1/4
theorem uniformCostMass_nonneg : ∀ k, 0 ≤ uniformCostMass k := by
  intro; norm_num [uniformCostMass]
theorem uniformCostMass_sum : ∑ k, uniformCostMass k = 1 := by
  have hu : (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} := by decide
  rw [hu]
  have hc : ({.low, .medium, .high, .overBudget} : Finset CostBucket).card = 4 := by decide
  simp [uniformCostMass, hc]

noncomputable def countCarriers (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    LifecycleTurnCarriers (Fin StateN) (Fin ActionN) (Fin ObservationN) 1 where
  truthState := fun t p => stateEquiv (t, p)
  truthState_injective := by
    intro a b h
    exact stateEquiv.injective h
  actionOf := fun a => match a with
    | .attemptFill _ => actionEquiv .attempt
    | .returnToOperator _ _ => actionEquiv .returnToOperator
  observedOf := fun v k => observationEquiv (v, k)
  observedOf_injective := by
    intro a b h
    exact observationEquiv.injective h
  attemptCostMass := uniformCostMass
  attemptCostMass_nonneg := uniformCostMass_nonneg
  attemptCostMass_sum := uniformCostMass_sum
  returnCostMass := uniformCostMass
  returnCostMass_nonneg := uniformCostMass_nonneg
  returnCostMass_sum := uniformCostMass_sum
  trial := trial counts β b hb0 hb1

theorem countClickModel_correspondence (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ModelCorrespondence (countCarriers counts β b hb0 hb1) actionEquiv
      (countClickModel counts β b hb0 hb1) := by
  constructor <;> intros <;> rfl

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
