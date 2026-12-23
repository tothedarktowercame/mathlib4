import DarkTower.WarMachine.LifecycleCountSlice
import DarkTower.WarMachine.LifecycleClickModel

/-! # Count-slice policy indices and seed references

The policy enumeration serves the receipt-aware records downstream. The model,
correspondence, and contrast theorems here describe the seed tables only. The
learned-table adapter and click instances are in `LifecycleCountSliceClick`.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceInstance

open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice
open DarkTower.WarMachine.LifecycleClickModel

abbrev PolicyN := Fintype.card (Policy (Fin ActionN) 1)

noncomputable def policyEquiv : Fin PolicyN ≃ Policy (Fin ActionN) 1 :=
  (Fintype.equivFin (Policy (Fin ActionN) 1)).symm

/-- Seed tables only: the normalised A and B transported to the adapter's
named state, observation, and action types. -/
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

/-- Seed tables only: correspondence with the seed count trial. -/
theorem countClickModel_correspondence (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ModelCorrespondence (trial counts β b hb0 hb1) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (countClickModel counts β b hb0 hb1) := by
  constructor <;> intros <;> rfl

/-- Seed tables only: the exact-zero tables do not correspond to the seed
count trial. They put 0 on "probed and no reading"; the count trial puts positive
mass there. -/
theorem exact_model_refused_by_count (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha0 : ∀ k, 0 ≤ attemptCostMass k) (ha1 : ∑ k, attemptCostMass k = 1)
    (hr0 : ∀ k, 0 ≤ returnCostMass k) (hr1 : ∑ k, returnCostMass k = 1) :
    ¬ ModelCorrespondence (trial counts β b hb0 hb1) (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv
      (.exact instrument attemptCostMass returnCostMass ha0 ha1 hr0 hr1) := by
  intro h
  have h0 := h.1 .holds .probed none .low
  have hpos := trial_A_pos counts β b hb0 hb1 (stateEquiv (.holds, .probed))
    (observationEquiv (none, .low))
  rw [← h0] at hpos
  simp [ClickModel.exact, LifecycleTurnModel.likelihood, adapterLikelihood] at hpos

/-- Seed tables only: the two not-probed states share a normalised likelihood row. -/
theorem trial_A_notProbed_shared (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (o : Fin ObservationN) :
    (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.fails, .notProbed)) o =
      (trial counts β b hb0 hb1).gen.model.A (stateEquiv (.holds, .notProbed)) o := by
  have h := fun ob => congrFun (aCount_notProbed_shared counts) ob
  change (concentrations counts).model.A _ _ = (concentrations counts).model.A _ _
  simp only [Concentrations.model_A, concentrations, Equiv.symm_apply_apply]
  simp_rw [h]

end DarkTower.WarMachine.LifecycleCountSliceInstance
