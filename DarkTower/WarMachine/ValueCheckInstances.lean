import DarkTower.WarMachine.PatternThetaNovelty
import DarkTower.WarMachine.MachinePredictionError
import DarkTower.WarMachine.MachineTemperature
import DarkTower.WarMachine.R15HabitPrior
import DarkTower.WarMachine.MachineBeliefUpdate
import DarkTower.WarMachine.Proof2.CoApplicationAtMachine
import DarkTower.WarMachine.PatternTheta
import DarkTower.WarMachine.OutcomeRiskKL
import Mathlib.Tactic

/-!
# Value-check instances

These are instances of existing definitions at the inputs used by futon2
`scripts/wm_alignment_*.clj`. They add no definitions and no literature claim.
-/

namespace DarkTower.WarMachine.ValueCheckInstances

open DarkTower.WarMachine

/-! ## `wm_alignment_novelty.clj` -/

/-- `wm_alignment_novelty.clj`, case `(1/2,1/2)`. -/
theorem novelty_half_half : PatternThetaNovelty.novelty (1/2) (1/2) = 1/2 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(3/2,1/2)`. -/
theorem novelty_three_halves_half : PatternThetaNovelty.novelty (3/2) (1/2) = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(1/2,3/2)`. -/
theorem novelty_half_three_halves : PatternThetaNovelty.novelty (1/2) (3/2) = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(5/2,7/2)`. -/
theorem novelty_five_halves_seven_halves :
    PatternThetaNovelty.novelty (5/2) (7/2) = 1/12 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(1,1)`. -/
theorem novelty_one_one : PatternThetaNovelty.novelty 1 1 = 1/4 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(5,7)`. -/
theorem novelty_five_seven : PatternThetaNovelty.novelty 5 7 = 1/24 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(21/2,1/2)`. -/
theorem novelty_twenty_one_halves_half :
    PatternThetaNovelty.novelty (21/2) (1/2) = 1/22 := by
  norm_num [PatternThetaNovelty.novelty]

/-- `wm_alignment_novelty.clj`, case `(100,1)`. -/
theorem novelty_hundred_one : PatternThetaNovelty.novelty 100 1 = 1/202 := by
  norm_num [PatternThetaNovelty.novelty]

/-! ## `wm_alignment_r8.clj` -/

/-- `wm_alignment_r8.clj`, case `:error`; the script uses float `2.0`. -/
theorem prediction_error_error :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).error = 2 := by
  norm_num [MachinePredictionError.presentRecord]

/-- `wm_alignment_r8.clj`, case `:precision`; the script uses float `4.0`. -/
theorem prediction_error_precision :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).perCallPrecision = 4 := by
  norm_num [MachinePredictionError.presentRecord, max_eq_left]

/-- `wm_alignment_r8.clj`, case `:weighted-error`; the script uses float `8.0`. -/
theorem prediction_error_weighted :
    (MachinePredictionError.presentRecord (1/100) 3 1 (1/4)).weightedError = 8 := by
  norm_num [MachinePredictionError.presentRecord, max_eq_left]

/-! ## `wm_alignment_r14.clj` -/

/-- `wm_alignment_r14.clj`, case `beta=0.5`; the script uses float `4.0`.
This is the log-weight gap between G=0 and G=2 at habit log-mass zero. -/
theorem temperature_gap_half :
    MachineTemperature.selectionScore 0 0 (1/2) -
      MachineTemperature.selectionScore 0 2 (1/2) = 4 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-- `wm_alignment_r14.clj`, case `beta=1.0`; the script uses float `2.0`. -/
theorem temperature_gap_one :
    MachineTemperature.selectionScore 0 0 1 -
      MachineTemperature.selectionScore 0 2 1 = 2 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-- `wm_alignment_r14.clj`, case `beta=8.0`; the script uses float `0.25`. -/
theorem temperature_gap_eight :
    MachineTemperature.selectionScore 0 0 8 -
      MachineTemperature.selectionScore 0 2 8 = 1/4 := by
  norm_num [MachineTemperature.selectionScore, MachineTemperature.temperatureScore]

/-! ## `wm_alignment_r15.clj` -/

open DarkTower.WarMachine.R15TemporalHierarchy
open DarkTower.WarMachine.R15HabitPrior

private inductive Policy | p1 | p2 | p3 deriving DecidableEq

private def stateTwo : SlowState Policy := [(.p1, ⟨3, 1⟩), (.p2, ⟨2, 1⟩)]
private def menuTwo : List Policy := [.p1, .p2]
private def menuTwoReversed : List Policy := [.p2, .p1]
private def stateThree : SlowState Policy :=
  [(.p1, ⟨1, 1⟩), (.p2, ⟨1, 1⟩), (.p3, ⟨4, 1⟩)]
private def menuThree : List Policy := [.p1, .p2, .p3]

/-- `wm_alignment_r15.clj`, case `counts 2,1`. -/
theorem habit_counts_two_one :
    policyHabitPrior stateTwo menuTwo .p1 = 3/5 ∧
      policyHabitPrior stateTwo menuTwo .p2 = 2/5 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateTwo, menuTwo, countsFor]
  norm_num

/-- `wm_alignment_r15.clj`, case `counts 2,1 reversed`. -/
theorem habit_counts_two_one_reversed :
    policyHabitPrior stateTwo menuTwoReversed .p2 = 2/5 ∧
      policyHabitPrior stateTwo menuTwoReversed .p1 = 3/5 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateTwo, menuTwoReversed, countsFor]
  norm_num

/-- `wm_alignment_r15.clj`, case `counts 0,0,3`. -/
theorem habit_counts_zero_zero_three :
    policyHabitPrior stateThree menuThree .p1 = 1/6 ∧
      policyHabitPrior stateThree menuThree .p2 = 1/6 ∧
      policyHabitPrior stateThree menuThree .p3 = 2/3 := by
  simp [policyHabitPrior, totalAlpha, policyAlpha, stateThree, menuThree, countsFor]
  norm_num

/-! ## `wm_alignment_r3.clj` -/

/-- The production `:addressed` likelihood row, in the script's sorted
seven-state order. -/
private noncomputable def r3Likelihood : Fin 7 → ℝ :=
  fun i => match i.val with
    | 0 => 1/4
    | 1 => 10/77
    | 2 => 1/11
    | 3 => 13/86
    | 4 => 10/83
    | 5 => 10/83
    | _ => 10/77

/-- The script's prior: weights one through seven, normalised by 28. -/
private noncomputable def r3Prior : Fin 7 → ℝ :=
  fun i => match i.val with
    | 0 => 1/28
    | 1 => 1/14
    | 2 => 3/28
    | 3 => 1/7
    | 4 => 5/28
    | 5 => 3/14
    | _ => 1/4

/-- `wm_alignment_r3.clj`, the seven `weight 1 (definition)` cases, in
sorted state order: addressed, falsified, foreclosed, refined, reopened,
spawned, strengthened. The script prints their decimal approximations. -/
theorem categorical_weight_one_seven_states :
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior 0 = 274813/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior 1 = 285520/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior ⟨2, by omega⟩ = 299796/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior ⟨3, by omega⟩ = 664664/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior ⟨4, by omega⟩ = 662200/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior ⟨5, by omega⟩ = 794640/3980953 ∧
    MachineBeliefUpdate.categoricalUpdate 1 r3Likelihood r3Prior ⟨6, by omega⟩ = 999320/3980953 := by
  simp [MachineBeliefUpdate.categoricalUpdate, MachineBeliefUpdate.normalise,
    MachineBeliefUpdate.temperedLikelihood, r3Likelihood, r3Prior, Fin.sum_univ_succ]
  norm_num

/-! ## `wm_alignment_r4.clj` -/

open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.CoApplicationKernel
open DarkTower.WarMachine.Proof2.CoApplicationKernel.ConflictFixture

/-- `wm_alignment_r4.clj`, case `{a}`. -/
theorem coapplication_fixture_a :
    machineCoApplyKernel fixturePat ∅ {Tok.a} = (4/5 : ℝ) * (1/5) := by
  rw [machineKernel_fixture, coApplyKernel, frontier_eq]
  have hpow : ({Idx.p, Idx.q} : Finset Idx).powerset =
      {∅, {Idx.p}, {Idx.q}, {Idx.p, Idx.q}} := by decide
  have h1 : ({Tok.a} : Finset Tok) ≠ ∅ := by decide
  have h3 : ({Tok.a} : Finset Tok) ≠ {Tok.b} := by decide
  have h4 : ({Tok.a} : Finset Tok) ≠ {Tok.a} ∪ {Tok.b} := by decide
  have h4' : ({Tok.a} : Finset Tok) ≠ {Tok.a, Tok.b} := by decide
  have d1 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.p} = {Idx.q} := by decide
  have d2 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.q} = {Idx.p} := by decide
  have hpq : Idx.p ∉ ({Idx.q} : Finset Idx) := by decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.prod_singleton,
    Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty,
    Finset.singleton_biUnion, Finset.empty_union, Finset.biUnion_insert,
    Finset.prod_insert hpq, d1, d2, fixturePat, pat, one_mul, mul_one]
  simp [h1, h3, h4']
  norm_num

/-- `wm_alignment_r4.clj`, case `{b}`. -/
theorem coapplication_fixture_b :
    machineCoApplyKernel fixturePat ∅ {Tok.b} = (1/5 : ℝ) * (4/5) := by
  rw [machineKernel_fixture, coApplyKernel, frontier_eq]
  have hpow : ({Idx.p, Idx.q} : Finset Idx).powerset =
      {∅, {Idx.p}, {Idx.q}, {Idx.p, Idx.q}} := by decide
  have h1 : ({Tok.b} : Finset Tok) ≠ ∅ := by decide
  have h2 : ({Tok.b} : Finset Tok) ≠ {Tok.a} := by decide
  have h4 : ({Tok.b} : Finset Tok) ≠ {Tok.a} ∪ {Tok.b} := by decide
  have h4' : ({Tok.b} : Finset Tok) ≠ {Tok.a, Tok.b} := by decide
  have d1 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.p} = {Idx.q} := by decide
  have d2 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.q} = {Idx.p} := by decide
  have hpq : Idx.p ∉ ({Idx.q} : Finset Idx) := by decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.prod_singleton,
    Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty,
    Finset.singleton_biUnion, Finset.empty_union, Finset.biUnion_insert,
    Finset.prod_insert hpq, d1, d2, fixturePat, pat, one_mul, mul_one]
  simp [h1, h2, h4']
  norm_num

/-- `wm_alignment_r4.clj`, case `{}`. -/
theorem coapplication_fixture_empty :
    machineCoApplyKernel fixturePat ∅ ∅ = (1/5 : ℝ) * (1/5) := by
  rw [machineKernel_fixture, coApplyKernel, frontier_eq]
  have hpow : ({Idx.p, Idx.q} : Finset Idx).powerset =
      {∅, {Idx.p}, {Idx.q}, {Idx.p, Idx.q}} := by decide
  have h2 : (∅ : Finset Tok) ≠ {Tok.a} := by decide
  have h3 : (∅ : Finset Tok) ≠ {Tok.b} := by decide
  have h4 : (∅ : Finset Tok) ≠ {Tok.a} ∪ {Tok.b} := by decide
  have h4' : (∅ : Finset Tok) ≠ {Tok.a, Tok.b} := by decide
  have d1 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.p} = {Idx.q} := by decide
  have d2 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.q} = {Idx.p} := by decide
  have hpq : Idx.p ∉ ({Idx.q} : Finset Idx) := by decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.prod_singleton,
    Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty,
    Finset.singleton_biUnion, Finset.empty_union, Finset.biUnion_insert,
    Finset.prod_insert hpq, d1, d2, fixturePat, pat, one_mul, mul_one]
  simp [h2, h3, h4']
  norm_num

/-! ## `wm_alignment_r16.clj` -/

/-- `wm_alignment_r16.clj`, case `[false,false]`. -/
theorem click_reading_two_failures :
    PatternTheta.thetaOf PatternTheta.clickReading [false, false] = 1/6 := by
  norm_num [PatternTheta.thetaOf, PatternTheta.clickReading, PatternTheta.successes,
    PatternTheta.failures]

/-! ## `wm_alignment_r19.clj` -/

open DarkTower.WarMachine.OutcomeRiskKL
open DarkTower.WarMachine.Holes

/-- The script's preference distribution, with masses 11/20 on `a` and
9/20 on `b`. -/
private noncomputable def cElevenTwenty : PreferenceDistribution FixtureObs where
  support := fun _ => [outcomeA, outcomeB]
  mass := fun _ o => match o with
    | ⟨.organization, .a⟩ => 11/20
    | ⟨.organization, .b⟩ => 9/20
    | _ => 0
  nonnegative := by intro _ o; rcases o with ⟨v, o⟩; cases v <;> cases o <;> norm_num
  support_nodup := by intro; simp [outcomeA, outcomeB]
  mass_eq_zero_of_not_mem := by
    intro _ o h
    rcases o with ⟨v, o⟩; cases v <;> cases o <;> simp_all [outcomeA, outcomeB]
  normalised := by intro; norm_num [outcomeA, outcomeB]

/-- `wm_alignment_r19.clj`, case `11/20 (definition)`; the script uses the
floating value `Math/log(20/11)`. -/
theorem outcome_risk_eleven_twentieths :
    outcomeRisk qDeltaA cElevenTwenty () = Real.log (20/11) := by
  simp [outcomeRisk, finiteOutcomeRisk, qDeltaA, cElevenTwenty, outcomeA, outcomeB]

end DarkTower.WarMachine.ValueCheckInstances
