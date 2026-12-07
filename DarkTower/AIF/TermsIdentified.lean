import DarkTower.AIF.TermsCascade
import DarkTower.WarMachine.Proof2.StatePredictionErrorAtCandidate
import DarkTower.WarMachine.ExactBeliefTrajectory
import DarkTower.WarMachine.Proof2.ClosedLoopAtMachine
import DarkTower.WarMachine.Proof2.CoApplicationAtMachine
import DarkTower.WarMachine.Proof2.MissionPreference
import DarkTower.WarMachine.Proof2.CostAtMission

/-!
# AIF term census: terms identified with existing carriers

This module continues `DarkTower.AIF.Terms` and `DarkTower.AIF.TermsCascade`.
It introduces no new mathematics: every census entry below is definitionally
equal to the declaration that already carries the concept.

The literature passages checked for these identifications are:

* **State prediction error.** Parr, Pezzulo & Friston 2022, equation (4.13)
  (`refs/parr2022.txt:3813`):
  `v πτ = ε πτ ! − ∇s Fπτ`.
* **Exact belief update.** Parr, Pezzulo & Friston 2022, Appendix B, equation
  (B.4) (`refs/parr2022.txt:12557`):
  `Fπ = sπ 1 i (ln sπ 1 − ln A i o1 − lnD) + ...`.
  `ExactBeliefTrajectory.exactUpdate` is the exact categorical minimiser used
  by this implementation; its module records the reductions from B.2/B.4.
* **Expected information gain.** Parr, Pezzulo & Friston 2022, equation (7.11)
  (`refs/parr2022.txt:7315`): `Parameter information gain`.
* **Model-uncertainty bonus.** This is an engineering term, not expected
  information gain. Parr, Pezzulo & Friston 2022, Chapter 10
  (`refs/parr2022.txt:10539`) says epistemic objectives are sometimes added to
  classical rewards `for example, as a “novelty bonus”`; the carrier here is a
  sum of posterior standard deviations, and `Holes.modelUncertaintyAndEIG`
  proves it can differ from canonical expected information gain.
* **Closed action--perception loop.** Friston et al. 2017, section 2.5
  (`refs/friston2017.txt:920-921`): `Once an action has been selected, it
  generates a new observation, and the cycle begins again.`
* **Co-application transition.** Da Costa et al. 2020, notation table
  (`refs/dacosta2020.txt:319`): `B Matrix of transition probabilities from one
  state to the next state given action πτ −1.` The co-application/frontier rule
  is the machine's cascade-token instance of B, not a rule stated by the paper.
* **Mission preference.** Parr, Pezzulo & Friston 2022, section 2.3
  (`refs/parr2022.txt:1880-1881`): `choose policies whose probabilistic outcomes
  match, in the sense of a KL-Divergence, one’s prior preferences.` Reading the
  preference content from a mission is the stack's construction.
* **Target-grain local score ΔG_t.** Da Costa et al. 2020, equation (42)
  (`refs/dacosta2020.txt:1403-1405`) decomposes `G(π)` into `Ambiguity`, `Risk
  (states)`, and `Novelty`. Localisation to a recorded target universe is the
  machine's proved specialization, not a target-local equation in that paper.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout

/-! ## State prediction error -/

open DarkTower.WarMachine.Proof2.StatePredictionErrorAtCandidate in
/-- State prediction error at counted observations and the candidate-indexed
transition model, identified with its existing carrier. -/
noncomputable def statePredictionError {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]
    [DecidableEq PolicyIndex]
    (records : List (Proof2.AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → Proof2.AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → CascadeTransition.InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) →
      Proof2.ObservationAtMachine.PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (τ : ℕ) :=
  machineStatePredictionErrorAtCandidate records classOf kindOf M patternsOf
    inputsAt world obs t T π plan τ

open DarkTower.WarMachine.Proof2.StatePredictionErrorAtCandidate in
theorem statePredictionError_def {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]
    [DecidableEq PolicyIndex]
    (records : List (Proof2.AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → Proof2.AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → CascadeTransition.InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) →
      Proof2.ObservationAtMachine.PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t T : ℕ) (π : PolicyIndex)
    (plan : PolicyIndex → ℕ → U) (τ : ℕ) :
    statePredictionError records classOf kindOf M patternsOf inputsAt world obs
      t T π plan τ =
      machineStatePredictionErrorAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t T π plan τ := rfl

/-! ## Exact categorical belief update -/

/-- Exact categorical belief update, identified with its existing carrier. -/
noncomputable def exactBeliefUpdate {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    Option (S → ℝ) :=
  ExactBeliefTrajectory.exactUpdate A B o sPrev

theorem exactBeliefUpdate_def {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    exactBeliefUpdate A B o sPrev =
      ExactBeliefTrajectory.exactUpdate A B o sPrev := rfl

/-! ## Expected information gain and the distinct engineering bonus -/

/-- Canonical expected parameter information gain, identified with its
existing carrier. -/
noncomputable def expectedInformationGain {PolicyIndex Parameter : Type*}
    {Obs : Vertex → Type*}
    (Q : PredictiveOutcomeKernel PolicyIndex Obs)
    (prior : ParameterPriorKernel PolicyIndex Parameter)
    (posterior : ParameterPosteriorKernel PolicyIndex Obs Parameter)
    (positivePrior : ∀ π o θ, θ ∈ posterior.support (π, o) → 0 < prior.mass π θ)
    (π : PolicyIndex) : ExpectedInformationGainValue :=
  Holes.expectedInformationGain Q prior posterior positivePrior π

theorem expectedInformationGain_def {PolicyIndex Parameter : Type*}
    {Obs : Vertex → Type*} (Q : PredictiveOutcomeKernel PolicyIndex Obs)
    (prior : ParameterPriorKernel PolicyIndex Parameter)
    (posterior : ParameterPosteriorKernel PolicyIndex Obs Parameter)
    (positivePrior : ∀ π o θ, θ ∈ posterior.support (π, o) → 0 < prior.mass π θ)
    (π : PolicyIndex) :
    expectedInformationGain Q prior posterior positivePrior π =
      Holes.expectedInformationGain Q prior posterior positivePrior π := rfl

/-- The live engineering model-uncertainty bonus: a sum of posterior standard
deviations. It is not expected information gain; see
`Holes.modelUncertaintyAndEIG`. -/
def modelUncertaintyBonus (posteriorStddevs : List NonnegativeReal) :
    NonnegativeReal :=
  Holes.modelUncertaintyBonus posteriorStddevs

theorem modelUncertaintyBonus_def (posteriorStddevs : List NonnegativeReal) :
    modelUncertaintyBonus posteriorStddevs =
      Holes.modelUncertaintyBonus posteriorStddevs := rfl

/-! ## Closed action--perception loop -/

open DarkTower.WarMachine.Proof2.ClosedLoopAtMachine in
/-- One select--act--observe--update epoch, identified with its existing
carrier. `PolicyEpoch` is the evidence carrier for each menu policy. -/
noncomputable def closedActionPerceptionLoop {M P S O U PolicyIndex : Type*}
    [DecidableEq M] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [LinearOrder U]
    (FM : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) →
      Proof2.ObservationAtMachine.PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O)
    (key : PolicyIndex → Proof2.CascadePolicySet.PolicyKey M P)
    (plan : PolicyIndex → ℕ → U) (occurrence : ℕ → String × String)
    (supply : PolicyIndex → ℕ → Proof2.AdjudicationCounts.Supply)
    (t : ℕ) (μ : S → ℝ) (pb : PolicyIndex → S → ℝ) :=
  epoch FM inputsAt world obs key plan occurrence supply t μ pb

open DarkTower.WarMachine.Proof2.ClosedLoopAtMachine in
theorem closedActionPerceptionLoop_def {M P S O U PolicyIndex : Type*}
    [DecidableEq M] [DecidableEq P] [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [LinearOrder U]
    (FM : ForwardModel S O U)
    (inputsAt : ℕ → (S → ℝ) →
      Proof2.ObservationAtMachine.PolicyInputs PolicyIndex U)
    (world : ℕ → S) (obs : ℕ → O)
    (key : PolicyIndex → Proof2.CascadePolicySet.PolicyKey M P)
    (plan : PolicyIndex → ℕ → U) (occurrence : ℕ → String × String)
    (supply : PolicyIndex → ℕ → Proof2.AdjudicationCounts.Supply)
    (t : ℕ) (μ : S → ℝ) (pb : PolicyIndex → S → ℝ) :
    closedActionPerceptionLoop FM inputsAt world obs key plan occurrence supply
      t μ pb = epoch FM inputsAt world obs key plan occurrence supply t μ pb := rfl

/-- The per-policy evidence carried by a closed-loop epoch. -/
abbrev policyEpochEvidence (M P S O : Type*) [Fintype S] [DecidableEq S] :=
  Proof2.ClosedLoopAtMachine.PolicyEpoch M P S O

theorem policyEpochEvidence_def (M P S O : Type*) [Fintype S] [DecidableEq S] :
    policyEpochEvidence M P S O =
      Proof2.ClosedLoopAtMachine.PolicyEpoch M P S O := rfl

/-! ## Co-application transition -/

/-- The cascade-token co-application transition at the machine containment
order, identified with its existing carrier. -/
noncomputable def coApplicationTransition {ι V : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V]
    (pat : ι → CascadeTransition.InterpretedPattern V)
    (s s' : Finset V) : ℝ :=
  Proof2.CoApplicationAtMachine.machineCoApplyKernel pat s s'

theorem coApplicationTransition_def {ι V : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype V] [DecidableEq V]
    (pat : ι → CascadeTransition.InterpretedPattern V) (s s' : Finset V) :
    coApplicationTransition pat s s' =
      Proof2.CoApplicationAtMachine.machineCoApplyKernel pat s s' := rfl

/-! ## Mission preference -/

/-- Preference distribution read from a mission, or its typed absence,
identified with its existing carrier. -/
def missionPreference {Obs : Vertex → Type*}
    (r : Proof2.MissionPreference.Reading Obs) :
    Except Proof2.MissionPreference.ReadAbsence (PreferenceDistribution Obs) :=
  Proof2.MissionPreference.missionPreference r

theorem missionPreference_def {Obs : Vertex → Type*}
    (r : Proof2.MissionPreference.Reading Obs) :
    missionPreference r = Proof2.MissionPreference.missionPreference r := rfl

/-! ## Target-grain local score -/

/-- Target-grain local score `ΔG_t`, identified with its existing carrier. -/
noncomputable def targetLocalDeltaG {V : Type*} [Fintype V] [DecidableEq V]
    (t : Proof2.TargetUniverse.Target V) (q₁ q₂ : Finset V → ℝ)
    (cIn cOut : V → ℝ) : Except Proof2.TargetUniverse.UniverseAbsence ℝ :=
  Proof2.CostAtMission.machineLocalDelta t q₁ q₂ cIn cOut

theorem targetLocalDeltaG_def {V : Type*} [Fintype V] [DecidableEq V]
    (t : Proof2.TargetUniverse.Target V) (q₁ q₂ : Finset V → ℝ)
    (cIn cOut : V → ℝ) :
    targetLocalDeltaG t q₁ q₂ cIn cOut =
      Proof2.CostAtMission.machineLocalDelta t q₁ q₂ cIn cOut := rfl

end DarkTower.AIF
