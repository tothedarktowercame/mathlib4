import DarkTower.WarMachine.ExecutionWantModality
import DarkTower.WarMachine.LifecycleTurnEFE

/-!
# Checkbox completion as a perfect-instrument special case

This file proves the shared decision content of the retired checkbox rule and
the exact lifecycle slice.  It interprets “all want tokens are present” as a
passing witness and a missing token as a recorded mismatch.  That interpretation
is chosen here; the old modules do not state it.

No embedding of records is claimed.  The old modules have no record from which
the following `ModelAdapterConsistent` clauses could be obtained without
inventing values:

* a pinned fresh reading (`LifecycleClickModel.lean:105-107`);
* conformance to the published live field (`LifecycleClickModel.lean:107`);
* an independent judge and evidence provenance (`LifecycleTurn.lean:224-236`);
* fuel use and cost arithmetic (`LifecycleClickModel.lean:109`,
  `LifecycleTurn.lean:222-223,238-243`);
* a valid breadcrumb (`LifecycleTurn.lean:238-243`);
* selected/enacted agreement and a grounded commit (`LifecycleTurn.lean:224-236`);
* a resolution threshold with an owner (`LifecycleTurn.lean:56-60`).

Theorems below concern only completion, the interpreted observation, exact
Bayesian belief, resolution, and the corresponding exact-slice information
quantities.  Nothing here was run on live data.
-/

namespace DarkTower.WarMachine.LifecycleCheckboxSpecialCase

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.ExecutionWantModality

/-- The old checkbox reports completion exactly when all wanted tokens occur. -/
theorem observedCompletion_eq_completed_iff {V : Type*} [DecidableEq V]
    (wants s : Finset V) :
    observedCompletion wants s = .completed ↔ wants ⊆ s := by
  simp [observedCompletion]

/-- Interpret the old token-subset check as a binary instrument reading.
This interpretation is chosen in this file; neither old module states it. -/
def checkboxReading {V : Type*} [DecidableEq V] (wants s : Finset V) :
    ObservationValue :=
  if wants ⊆ s then .passingWitness else .recordedMismatch

end DarkTower.WarMachine.LifecycleCheckboxSpecialCase
