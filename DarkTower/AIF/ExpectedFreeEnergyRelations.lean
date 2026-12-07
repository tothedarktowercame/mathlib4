import DarkTower.AIF.RiskRelations
import DarkTower.AIF.AmbiguityRelations
import DarkTower.WarMachine.MachineQ
import DarkTower.WarMachine.WantFreeEnergy
import DarkTower.WarMachine.PreferenceSurpriseUncertain

/-!
# Expected free energy G: the census entry and the other definitions

Da Costa et al. 2020, eq. (42) (`refs/dacosta2020.txt:1400-1410`) defines
expected free energy as

> `G(π) = E_{Q(s_τ|π)} [H[P(o_τ|s_τ)]] + D_KL[Q(s_τ|π)||P(s_τ)]`
> `− E_{P(o_τ|s_τ)Q(s_τ|π)} [D_KL[Q(A|o_τ,s_τ)||Q(A)]]`,

labelled there as ambiguity, risk (states), and novelty.  For preferences over
outcomes, eq. (44) (`refs/dacosta2020.txt:1420-1424`) gives the risk term
`(A s_πτ) · (log(A s_πτ) − log C)`.

The census entry is `AIF.expectedFreeEnergy`, a positive-horizon sum of
`PolicyHorizon.stepRisk + PolicyHorizon.stepAmbiguity`.  The relations below
use `RiskRelations` and `AmbiguityRelations` for those summands.

The want variant has a different literature source and a different pragmatic
term.  Tull, Kleiner & St Clere Smithe 2023, Prop. 37 and Cor. 38
(`refs/tull2023.txt:1880-1894`) relate expected free energy to surprise of
preferences.  `WantFreeEnergy` uses exactly `−log Σ_o q(o)c(o)` as that
surprise, while recording that neither planning paper derives this exact form.
Millidge, Tschantz & Buckley 2021 (`refs/millidge2021.txt:540-546`) describes
the alternative objective as the divergence between “the agent’s veridicial
generative model of what is likely to happen, and a biased generative model of
what it desires to happen”.

`Holes.expectedFreeEnergy` is not directly an instance of the census entry: it
has a dependent observation family `Obs : Vertex → Type`, an arbitrary policy
index, and one supplied ambiguity value, but no `ForwardModel`, action
sequence, horizon, or flattening of dependent observations to the census's
single finite `O`.  `MachineQ.machineExpectedFreeEnergy` constructs the Holes
inputs, so it is exactly that definition; it inherits the same missing bridge.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.PreferenceSurpriseUncertain

/-! ## The vertex-indexed definitions -/

/-- The strongest carrier-independent statement about `Holes.expectedFreeEnergy`:
its stored value is exactly its kernel-derived risk plus its supplied ambiguity.
A relation to the census additionally requires a flattening of `Obs`, a
`ForwardModel`, a policy-to-action-sequence map, and a horizon. -/
theorem holes_expectedFreeEnergy_value_eq {PolicyIndex : Type*} {Obs : Vertex → Type*}
    (Q : PredictiveOutcomeKernel PolicyIndex Obs) (C : PreferenceDistribution Obs)
    (positive : ∀ π o, o ∈ Q.support π → 0 < C.mass () o)
    (ambiguity : PolicyIndex → ℝ) (π : PolicyIndex) :
    (Holes.expectedFreeEnergy Q C positive ambiguity π).value =
      predictiveOutcomeRisk Q C positive π + ambiguity π := rfl

/-- `MachineQ` does not introduce another G formula: it supplies constructed
kernels and the canonical kernel ambiguity to `Holes.expectedFreeEnergy`. -/
theorem machineQ_expectedFreeEnergy_eq_holes
    {Obs : Vertex → Type*} {State Action PolicyIndex : Type*}
    (model : GenerativeModel Obs State Action PolicyIndex)
    (reading : MachineQ.QReading model) (belief : BeliefState)
    (C : PreferenceDistribution Obs)
    (positive : ∀ π o,
      o ∈ (MachineQ.machinePredictiveOutcomeKernel model reading belief).support π →
        0 < C.mass () o) :
    MachineQ.machineExpectedFreeEnergy model reading belief C positive =
      Holes.expectedFreeEnergy
        (MachineQ.machinePredictiveOutcomeKernel model reading belief) C positive
        (MachineQ.machineAmbiguity model reading belief) := rfl

/-! ## The want variant -/

/-- Equality at every step lifts to equality of the horizon sums.  Taking
`ordinary t` to be `CascadeEFE.stepG ...` and discharging `stepwise` with
`WantFreeEnergy.stepG'_eq_stepG_of_point` gives the point-mass bridge to
ordinary G without forcing the admissibility proof into this theorem's type. -/
theorem want_totalG_eq_sum_of_stepwise
    {X O : Type} [Fintype X] [Fintype O]
    (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : ProbabilityKernel X O) (T : ℕ)
    (w : Fin T → WantEffect O) (ordinary : Fin T → ℝ)
    (stepwise : ∀ t, stepG' (prediction q b (t.val + 1)) a (w t) = ordinary t) :
    totalG' q b a T w = ∑ t, ordinary t := by
  unfold totalG'
  apply Finset.sum_congr rfl
  intro t _
  exact stepwise t

/-- A non-vacuous instance of the horizon theorem: the one-state, one-outcome
model with unit want and unit preference satisfies every hypothesis. -/
theorem want_totalG_unit_example :
    totalG' (point ()) (point ()) (point ()) 1
        (fun _ => ⟨fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩) =
      ∑ _t : Fin 1, (0 : ℝ) := by
  apply want_totalG_eq_sum_of_stepwise
  intro t
  simp [stepG', wantTerm, chance, push, prediction, point, finiteKernel,
    CascadeEFE.ambiguity, CascadeEFE.entropy]

/-- The Boolean example gives different concrete pragmatic numbers: ordinary
risk is `0`, while the want term is `-log(41/50)`, which is positive. -/
noncomputable def booleanWant : WantEffect Bool where
  c := prefE
  nonneg := by intro o; cases o <;> norm_num [prefE]
  le_one := by intro o; cases o <;> norm_num [prefE]

theorem want_and_risk_concrete_difference :
    OutcomeModalities.riskSum (bern (9 / 10) (by norm_num) (by norm_num)) pref = 0 ∧
    wantTerm (bern (9 / 10) (by norm_num) (by norm_num)) booleanWant =
      -Real.log (41 / 50) ∧
    (0 : ℝ) < -Real.log (41 / 50) := by
  refine ⟨risk_nine_in_ten, ?_, ?_⟩
  · rw [wantTerm_eq_prefSurprise]
    exact surprise_nine_in_ten
  · have h := Real.log_neg (by norm_num : (0 : ℝ) < 41 / 50) (by norm_num)
    linarith

#print axioms holes_expectedFreeEnergy_value_eq
#print axioms machineQ_expectedFreeEnergy_eq_holes
#print axioms want_totalG_eq_sum_of_stepwise
#print axioms want_totalG_unit_example
#print axioms want_and_risk_concrete_difference

end DarkTower.AIF
