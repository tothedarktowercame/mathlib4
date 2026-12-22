import DarkTower.WarMachine.SensoryPredictionError
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.CascadeSpec

/-!
## Chosen among several candidates

* **Sensory prediction error**: Buckley et al. 2017 eq. (46), order-0 reduction,
  `ε = o − g(μ)` (`refs/buckley2017.txt:1128–1134`, as cited by the carrier's
  own header). Carrier: `SensoryPredictionError.sensoryPredictionError`.
* **Channel precision** `Π`: a nonnegative weight per observation channel.
  Carrier: `Holes.PrecisionMap`. It is a different quantity from the policy
  precision `γ` (`PolicyPrecision.policyPrecision`) and from the likelihood
  precision `ζ` (`temperedLikelihood` in `Terms`).

The cascade-grain policy
  (`CascadeEFE.Policy`) is identified separately; no theorem here relates the
  two grains.

* **Pattern** and **cascade**: the War Machine's units of action and their
  arrangement. Carriers: `Holes.Pattern`, `CascadeSpec.Cascade`. These are the
  machine's own structures; the literature gives the policy, not the pattern.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes

/-- Sensory prediction error (Buckley et al. 2017 eq. 46, order 0), identified. -/
def sensoryPredictionError {M : Type*} (g : M → Channel → ℝ)
    (o : ObservationVector) (μ : M) : Channel → ℝ :=
  SensoryPredictionError.sensoryPredictionError g o μ

theorem sensoryPredictionError_def {M : Type*} (g : M → Channel → ℝ)
    (o : ObservationVector) (μ : M) :
    sensoryPredictionError g o μ =
      SensoryPredictionError.sensoryPredictionError g o μ := rfl

/-- Channel precision `Π`, identified. -/
abbrev ChannelPrecision := Holes.PrecisionMap

/-- The cascade-grain policy, identified. -/
abbrev CascadePolicy (P : Type*) := CascadeEFE.Policy P

/-- A pattern, identified. -/
abbrev Pattern (State Action : Type*) := Holes.Pattern State Action

/-- A cascade over a pattern library, identified. -/
abbrev Cascade (L : CascadeSpec.Library) := CascadeSpec.Cascade L

end DarkTower.AIF
