import DarkTower.AIF.StepRecord
import DarkTower.WarMachine.PolicyPrecision

/-! # Precision error recomputed from a step record

This is the precision error ê recomputed from the record's own E, F and G
(Friston et al. 2017, eq. 2.8). Only `StepRecord.Live` policies enter either
normalizer. Non-Live policies receive zero posterior and prior mass, so their
unconstrained G values disappear from ê. If there is no Live policy, each
normalizer is zero and Lean's division makes every mass zero.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Finset
open DarkTower.WarMachine

namespace StepRecord

variable {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H)

/-- The unnormalised posterior score of a policy at temperature `b`. -/
noncomputable def postWeightAt (b : PolicyPrecision.PolicyTemperature) (p : Fin nP) : ℝ :=
  match (r.F p).value with
  | some f =>
      if 0 < (r.E p).value then
        Real.exp (Real.log (r.E p).value - f - r.G p / b.beta)
      else 0
  | none => 0

/-- The posterior normalizer over precisely the Live policies. -/
noncomputable def postZAt (b : PolicyPrecision.PolicyTemperature) : ℝ :=
  ∑ p, r.postWeightAt b p

/-- The posterior reconstructed from the record's own E, F and G. -/
noncomputable def postAt (b : PolicyPrecision.PolicyTemperature) (p : Fin nP) : ℝ :=
  r.postWeightAt b p / r.postZAt b

/-- The unnormalised prior score, on the same Live support as `postAt`. -/
noncomputable def priorWeightAt (b : PolicyPrecision.PolicyTemperature) (p : Fin nP) : ℝ :=
  by
    classical
    exact if r.Live p then
      Real.exp (Real.log (r.E p).value - r.G p / b.beta)
    else 0

/-- The prior normalizer over precisely the Live policies. -/
noncomputable def priorZAt (b : PolicyPrecision.PolicyTemperature) : ℝ :=
  ∑ p, r.priorWeightAt b p

/-- The policy prior reconstructed from E and G on the posterior's Live support. -/
noncomputable def priorAt (b : PolicyPrecision.PolicyTemperature) (p : Fin nP) : ℝ :=
  r.priorWeightAt b p / r.priorZAt b

/-- **ê from the record**: `β₀ - β + (π - π₀)·G`. -/
noncomputable def precisionErrorAt (b : PolicyPrecision.PolicyTemperature) : ℝ :=
  r.beta0 - b.beta + ∑ p, (r.postAt b p - r.priorAt b p) * r.G p

end StepRecord

namespace StepRecordPrecisionFixtures

def one : StepRecord 2 1 1 1 1 where
  step := 0
  A := ![![1]]
  B := ![![![1]]]
  D := ![1]
  W := ![![0]]
  C := ![![1], ![1]]
  E := fun _ => ⟨1, .computed⟩
  beta0 := 1
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some ![1]
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some ![1]
  F := ![⟨some 0, .computed⟩, ⟨none, .computed⟩]
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := ![0, 7]
  logPosterior := ![some 0, none]
  posterior := ![1, 0]
  logPrior := ![some 0, none]
  policyPrior := ![1, 0]
  beta := 1
  stateEstimate := ![1]
  action := some 0
  handedDown := some ![1]
  handedFirst := some ![1]

def changedNonLiveG : StepRecord 2 1 1 1 1 :=
  { one with G := ![0, 99] }

def unitTemperature : PolicyPrecision.PolicyTemperature := ⟨1, one_pos⟩

/-- Changing only a non-Live policy's G leaves ê unchanged. -/
theorem nonLive_G_irrelevant :
    one.precisionErrorAt unitTemperature =
      changedNonLiveG.precisionErrorAt unitTemperature := by
  norm_num [StepRecord.precisionErrorAt, StepRecord.postAt, StepRecord.postZAt,
    StepRecord.postWeightAt, StepRecord.priorAt, StepRecord.priorZAt,
    StepRecord.priorWeightAt, StepRecord.Live, one, changedNonLiveG, unitTemperature,
    Fin.sum_univ_two]

/-- In the fixture, the reconstructed precision error is exactly zero. -/
theorem precisionErrorAt_eq_zero : one.precisionErrorAt unitTemperature = 0 := by
  norm_num [StepRecord.precisionErrorAt, StepRecord.postAt, StepRecord.postZAt,
    StepRecord.postWeightAt, StepRecord.priorAt, StepRecord.priorZAt,
    StepRecord.priorWeightAt, StepRecord.Live, one, unitTemperature, Fin.sum_univ_two]

end StepRecordPrecisionFixtures

end DarkTower.AIF
