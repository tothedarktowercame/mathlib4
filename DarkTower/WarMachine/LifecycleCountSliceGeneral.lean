import DarkTower.WarMachine.LifecycleCountSlice

/-! # The count slice with learned tables, and the operator as a second instrument

The first clicks run with learning on. This file defines the table type and
trial used for both seed and learned inputs, and the operator-instrument seed.
The receipt-aware run and click instances are in `LifecycleCountSliceClick`.

## 1. Learned tables as input

After one click the generic learning step (`Concentrations.learnFrom`) has
moved the a, b, d and e counts. The result is a `Concentrations` and is not a
`SliceCounts`: the learned likelihood is no longer instrument × cost, the two
not-probed columns can differ, and the habit is no longer uniform. So the
slice's input is any `Concentrations` on the slice's numbered types
(`SliceTables`), and `SliceCounts` is the declared value of the first one.

* `generalTrial`: the count trial of any `SliceTables`, first-state belief
  handed down. `trial_eq_generalTrial`: the seed's trial is this trial.
* G1 `GeneralStartInstance` is proved downstream by `generalStartInstance`:
  a valid receipt-aware record exists for any real step-1 cell and one positive
  habit weight, with the supplied learning and forgetting rates.
* The seed's shared not-probed likelihood is not a fact about learned tables.

## 2. The operator as the instrument of a return

The slice already has two actions and one hidden claim truth. Under
`attempt` the reading comes from the replay instrument. Under
`returnToOperator` the seed gives every reading the count `leak`: a return
observes nothing about the claim. The second source of evidence is the
operator's answer to the request a return carries. It needs no new
observation type and no second record kind:

* a reading received in a **not-probed** state is the operator's answer
  (`passingWitness`: the operator says the claim holds; `recordedMismatch`:
  the operator says it does not), and `none` is "no answer yet";
* the seed `aCountOperator` gives those cells
  `operator truth value * returnCost cost * answered` and the no-answer cell
  `returnCost cost * unanswered`, in place of `leak` and `returnCost cost`.

Each action then has its own instrument, and both bear on the same claim
truth. A click still takes one action, so within one click there is one
source. The sources meet through the claim belief carried between clicks:
the prior of a return click on a residual contains what replay clicks on it
showed, and the learning step credits the operator's column with a posterior
formed from that prior, and conversely.

The several-kinds record (`KindsRecordOfRun.record_kindsValid`) was
considered (LR-b2). It brings a separate record type, per-kind precision and
receipt masks. The form here stays inside the ordinary record, at the cost
that the operator's answer and the replay reading are never received in the
same step.

## Declared

* **The names `passingWitness` and `recordedMismatch` are reused** for the
  operator's two answers. `ResidualObservation.evidence = .externalJudgment`
  says which source a reading came from. A rename of `ObservationValue` to
  source-neutral names is owed if this form is accepted.
* **An unanswered return** is the observation `(none, cost)`, as today.
* **B and D are learned by the generic step** like A and E; the slice does
  not hold them fixed. The record's learning clause covers a, c, d and e.

## Operator returns

`LifecycleClickModel` admits external judgment at an answered return and
requires the generic posterior marginal on both answered and unanswered
returns. `LifecycleCountSliceClick` proves the corresponding instances (G3/G4)
for any positive `SliceTables`, conditional on the trial selecting the action.

## Owed, not yet stated formally

* G2. **The next click reads what this click learned.** For a valid record of
  `generalTrial c`, the next click's `SliceTables` is
  `c.learnFrom η hη r` after forgetting at `ρ`, and its `aBefore`, `cBefore`,
  `dBefore`, `eBefore` equal the previous record's `aAfter`, `cAfter`,
  `dAfter`, `eAfter` (`TrialRecord.Carries`).
* G5. **A return is informative under the operator seed**: with
  `answered > 0` and an operator table that separates the two truths, the
  information gain of `returnToOperator` is strictly positive for a prior
  strictly between 0 and 1. Under the old seed it is zero up to leak.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceGeneral

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice

/-- The slice's input: any count tables on the slice's numbered types. -/
abbrev SliceTables := Concentrations (Fin StateN) (Fin ObservationN) (Fin ActionN) 1

/-- The one-step trial of any slice tables, first-state belief handed down. -/
noncomputable def generalTrial (c : SliceTables) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1 :=
  c.trialOf β (by norm_num) (some (handedPrior b hb0 hb1))

/-- **The seed's trial is the general trial of the seed's tables.** -/
theorem trial_eq_generalTrial (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    trial counts β b hb0 hb1 = generalTrial (concentrations counts) β b hb0 hb1 := rfl

/-! ## The operator seed -/

/-- Positive seeds for the operator's answers to a return. -/
structure OperatorCounts where
  /-- The operator's answer given the claim's truth. -/
  operator : ClaimTruth → ObservationValue → ℝ
  operator_pos : ∀ truth value, 0 < operator truth value
  /-- Count for a return that is answered. -/
  answered : ℝ
  answered_pos : 0 < answered
  /-- Count for a return with no answer yet. -/
  unanswered : ℝ
  unanswered_pos : 0 < unanswered

/-- Likelihood counts with the operator as the instrument of a return. The
probed cells are those of `aCount`. -/
def aCountOperator (counts : SliceCounts) (op : OperatorCounts) :
    SliceObservation → SliceState → ℝ
  | (some value, cost), (truth, .notProbed) =>
      op.operator truth value * counts.returnCost cost * op.answered
  | (none, cost), (_, .notProbed) => counts.returnCost cost * op.unanswered
  | observation, (truth, .probed) => aCount counts observation (truth, .probed)

/-- **The probed cells are unchanged**: the operator seed differs from
`aCount` only in the not-probed columns. -/
theorem aCountOperator_probed (counts : SliceCounts) (op : OperatorCounts)
    (observation : SliceObservation) (truth : ClaimTruth) :
    aCountOperator counts op observation (truth, .probed) =
      aCount counts observation (truth, .probed) := by
  rcases observation with ⟨value, cost⟩
  cases value <;> rfl

theorem aCountOperator_pos (counts : SliceCounts) (op : OperatorCounts)
    (observation : SliceObservation) (state : SliceState) :
    0 < aCountOperator counts op observation state := by
  rcases observation with ⟨value, cost⟩
  rcases state with ⟨truth, probe⟩
  cases probe with
  | probed =>
      rw [aCountOperator_probed]
      exact aCount_pos counts _ _
  | notProbed =>
      cases value with
      | none => exact mul_pos (counts.returnCost_pos cost) op.unanswered_pos
      | some value =>
          exact mul_pos (mul_pos (op.operator_pos truth value) (counts.returnCost_pos cost))
            op.answered_pos

/-- **The not-probed columns now differ between the two truths** wherever the
operator's table does: an answered return is evidence about the claim. -/
theorem aCountOperator_notProbed_ratio (counts : SliceCounts) (op : OperatorCounts)
    (value : ObservationValue) (cost : CostBucket) :
    aCountOperator counts op (some value, cost) (.holds, .notProbed) *
        op.operator .fails value =
      aCountOperator counts op (some value, cost) (.fails, .notProbed) *
        op.operator .holds value := by
  simp only [aCountOperator]
  ring

/-- The seed tables with the operator as the return instrument: `concentrations`
with the likelihood counts replaced. -/
noncomputable def operatorConcentrations (counts : SliceCounts) (op : OperatorCounts) :
    SliceTables :=
  { concentrations counts with
    a := ⟨fun o s => aCountOperator counts op (observationEquiv.symm o) (stateEquiv.symm s),
      fun _ _ => aCountOperator_pos counts op _ _⟩ }

end DarkTower.WarMachine.LifecycleCountSliceGeneral
