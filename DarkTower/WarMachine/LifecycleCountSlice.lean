import DarkTower.AIF.TrialRecordOfRun
import DarkTower.WarMachine.LifecycleTurnModel

/-! # Count-derived first lifecycle slice

## Departures and assumptions

The initial distribution is handed down. Every likelihood, transition and
preference count is positive; `leak` is the pseudo-count in cells idealised as
impossible by `LifecycleTurnModel`. The not-probed likelihood row is shared
between claim truths. There is one residual and a horizon of one. Preferences
come from counts declared in this slice, while the hard fuel cap remains in
the lifecycle adapter. Generic count novelty is retained and policy
temperature is free.

## Not yet proved

Perception formulae, EFE decomposition and information, policy choice, a
generic run record, and a full lifecycle instance.
-/

namespace DarkTower.WarMachine.LifecycleCountSlice

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel

/-- Positive seeds for the count-derived slice. The instrument table is the
learned truth/reading relation; action-specific costs factor from it. -/
structure SliceCounts where
  instrument : ClaimTruth → ObservationValue → ℝ
  instrument_pos : ∀ truth value, 0 < instrument truth value
  attemptCost : CostBucket → ℝ
  attemptCost_pos : ∀ cost, 0 < attemptCost cost
  returnCost : CostBucket → ℝ
  returnCost_pos : ∀ cost, 0 < returnCost cost
  leak : ℝ
  leak_pos : 0 < leak
  preference : SliceObservation → ℝ
  preference_pos : ∀ observation, 0 < preference observation

/-- Likelihood counts. Probed reading cells factor as instrument×cost; the
three families idealised as impossible receive `leak`. Both not-probed truth
states use this same expression. -/
def aCount (counts : SliceCounts) : SliceObservation → SliceState → ℝ
  | (some value, cost), (truth, .probed) =>
      counts.instrument truth value * counts.attemptCost cost
  | (none, _), (_, .probed) => counts.leak
  | (none, cost), (_, .notProbed) => counts.returnCost cost
  | (some _, _), (_, .notProbed) => counts.leak

theorem aCount_pos (counts : SliceCounts) (observation : SliceObservation)
    (state : SliceState) : 0 < aCount counts observation state := by
  rcases observation with ⟨value, cost⟩
  rcases state with ⟨truth, probe⟩
  cases value with
  | none =>
      cases probe with
      | probed => exact counts.leak_pos
      | notProbed => exact counts.returnCost_pos cost
  | some value =>
      cases probe with
      | probed => exact mul_pos (counts.instrument_pos truth value) (counts.attemptCost_pos cost)
      | notProbed => exact counts.leak_pos

/-- The two not-probed columns are definitionally the same shared return row. -/
theorem aCount_notProbed_shared (counts : SliceCounts) :
    (fun observation => aCount counts observation (.holds, .notProbed)) =
      fun observation => aCount counts observation (.fails, .notProbed) := by
  funext observation
  rcases observation with ⟨value, cost⟩
  cases value <;> rfl

/-- Transition counts put unit count on the intended successor and `leak` on
every wrong successor. -/
def bCount (counts : SliceCounts) (action : SliceAction)
    (state next : SliceState) : ℝ :=
  if next = (state.1, match action with
      | .attempt => .probed
      | .returnToOperator => .notProbed)
  then 1 else counts.leak

theorem bCount_pos (counts : SliceCounts) (action : SliceAction)
    (state next : SliceState) : 0 < bCount counts action state next := by
  cases action
  · simp only [bCount]
    split
    · norm_num
    · exact counts.leak_pos
  · simp only [bCount]
    split
    · norm_num
    · exact counts.leak_pos

def aParams (counts : SliceCounts) :
    DirichletLearning.DirichletParams SliceObservation SliceState :=
  ⟨aCount counts, aCount_pos counts⟩

theorem preferenceCount_pos (counts : SliceCounts) (observation : SliceObservation) :
    0 < counts.preference observation := counts.preference_pos observation

abbrev StateN := Fintype.card SliceState
abbrev ObservationN := Fintype.card SliceObservation
abbrev ActionN := Fintype.card SliceAction

instance : NeZero StateN := ⟨by decide⟩
instance : NeZero ObservationN := ⟨by decide⟩

noncomputable def stateEquiv : SliceState ≃ Fin StateN := Fintype.equivFin SliceState
noncomputable def observationEquiv : SliceObservation ≃ Fin ObservationN :=
  Fintype.equivFin SliceObservation
noncomputable def actionEquiv : SliceAction ≃ Fin ActionN := Fintype.equivFin SliceAction

/-- The stock indexed concentrations used by `runRecord_valid`. -/
noncomputable def concentrations (counts : SliceCounts) :
    Concentrations (Fin StateN) (Fin ObservationN) (Fin ActionN) 1 where
  a := ⟨fun o s => aCount counts (observationEquiv.symm o) (stateEquiv.symm s),
    fun o s => aCount_pos counts _ _⟩
  b := fun u s s' => bCount counts (actionEquiv.symm u) (stateEquiv.symm s) (stateEquiv.symm s')
  b_pos := fun u s s' => bCount_pos counts _ _ _
  c := fun o => counts.preference (observationEquiv.symm o)
  c_pos := fun o => counts.preference_pos _
  d := fun _ => 1
  d_pos := fun _ => by norm_num
  e := Habit.uniform _

/-- The handed prior has mass `b` on holds/not-probed and `1-b` on
fails/not-probed, with zero mass on probed states. -/
noncomputable def handedPrior (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    HandedDown (Fin StateN) where
  first :=
    { p := fun s => LifecycleTurnModel.initial b (stateEquiv.symm s)
      nonneg := fun s => LifecycleTurnModel.initial_nonneg b hb0 hb1 _
      sum_one := by
        rw [← stateEquiv.sum_comp]
        simpa using LifecycleTurnModel.initial_sum b }

/-- The one-step count trial is literally the stock count trial with D handed
down; no model field is assembled locally. -/
noncomputable def trial (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1 :=
  (concentrations counts).trialOf β (by norm_num) (some (handedPrior b hb0 hb1))

noncomputable def attemptPolicy : Policy (Fin ActionN) 1 := fun _ => actionEquiv .attempt
noncomputable def returnPolicy : Policy (Fin ActionN) 1 := fun _ => actionEquiv .returnToOperator

theorem trial_A_pos (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (s : Fin StateN) (o : Fin ObservationN) :
    0 < (trial counts β b hb0 hb1).gen.model.A s o := by
  exact (concentrations counts).trial_A_pos β (by norm_num) s o

theorem trial_B_pos (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (u : Fin ActionN)
    (s s' : Fin StateN) : 0 < (trial counts β b hb0 hb1).gen.model.B u s s' := by
  change 0 < (concentrations counts).model.B u s s'
  rw [Concentrations.model_B]
  exact div_pos ((concentrations counts).b_pos u s s')
    (Finset.sum_pos (fun z _ => (concentrations counts).b_pos u s z) Finset.univ_nonempty)

theorem trial_C_pos (counts : SliceCounts) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℕ) (o : Fin ObservationN) :
    0 < (trial counts β b hb0 hb1).gen.C.mass t o := by
  change 0 < (concentrations counts).preference.mass t o
  exact (concentrations counts).preference_pos t o

end DarkTower.WarMachine.LifecycleCountSlice
