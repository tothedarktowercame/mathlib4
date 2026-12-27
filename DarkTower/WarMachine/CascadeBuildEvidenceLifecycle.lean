import DarkTower.AIF.CascadeBuildEvidence
import DarkTower.WarMachine.LifecycleTurn

/-!
# Lifecycle typing evidence as cascade-build fit evidence

This module keeps the dependency from the War Machine toward the generic AIF
construction layer. It identifies a lifecycle instrument's binary claim
likelihood with the fit/does-not-fit likelihood used when adding a pattern.
-/

namespace DarkTower.WarMachine.CascadeBuildEvidenceLifecycle

open DarkTower.AIF.CascadeBuild
open DarkTower.WarMachine.LifecycleTurn

/-- Translate the lifecycle's binary observation to the corresponding build
fit verdict. -/
def verdictOfObservation : ObservationValue → Verdict
  | .passingWitness => .fits
  | .recordedMismatch => .doesNot

/-- When a build reader's two relevant rows are exactly the lifecycle
instrument rows, the construction-level Bayes posterior is `bayesClaim`.
This is the formal link between a typing click and adding a fitted pattern. -/
theorem fitPosterior_eq_bayesClaim {ι J E X : Type} [Fintype E]
    (R : Readers ι J E X) (i : ι) (instrument : Instrument)
    (v : ObservationValue) (prior : ℚ)
    (hholds : R.reader i true (verdictOfObservation v) =
      instrumentLikelihood instrument .holds v)
    (hfails : R.reader i false (verdictOfObservation v) =
      instrumentLikelihood instrument .fails v) :
    fitPosterior R i (verdictOfObservation v) (prior : ℝ) =
      bayesClaim instrument v prior := by
  rw [fitPosterior, hholds, hfails]
  rfl

end DarkTower.WarMachine.CascadeBuildEvidenceLifecycle
