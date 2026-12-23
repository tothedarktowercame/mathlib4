import DarkTower.WarMachine.LifecycleCountSlice

/-! # The count slice with learned tables

The first clicks run with learning on. This file defines the table type and
trial used for both seed and learned inputs.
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

## Return cell and the lower seed

`LifecycleCountSlice.concentrations` supplies the lower seed from `aCount`.
The return's no-reading cell is `(none, cost)`. Its posterior is the generic
trial update for that cell, not an unchanged copy of the prior. An operator's
answer is an outside observation at the upper level, not a lower likelihood
seed. This file does not define the receipt admission rule.

The generic step learns B and D as well as A and E; the slice does not hold
them fixed. The record's learning clause covers a, c, d and e.

## Owed, not yet stated formally

* G2. **The next click reads what this click learned.** For a valid record of
  `generalTrial c`, the next click's `SliceTables` is
  `c.learnFrom η hη r` after forgetting at `ρ`, and its `aBefore`, `cBefore`,
  `dBefore`, `eBefore` equal the previous record's `aAfter`, `cAfter`,
  `dAfter`, `eAfter` (`TrialRecord.Carries`).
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

end DarkTower.WarMachine.LifecycleCountSliceGeneral
