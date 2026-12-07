import DarkTower.AIF.TermsIdentified
import DarkTower.WarMachine.MachineDepth
import DarkTower.WarMachine.RankedCostBySelection
import DarkTower.WarMachine.Proof2.AdjudicationCounts
import DarkTower.WarMachine.Proof2.PolicyInputsFromHistory
import DarkTower.WarMachine.ScanLearning
import DarkTower.WarMachine.ScanModelReduction

/-!
# AIF term census: machine quantities with existing carriers

This module continues the AIF term census.  It introduces no new mathematics:
each entry is definitionally equal to the existing declaration that carries
the concept.  Several are explicitly machine instances of a more general
quantity in the cited literature.

The literature passages checked for these identifications are:

* **Temporal depth of the machine.** Friston et al. 2017, equation (2.5)
  (`refs/friston2017.txt:479-488`) introduces expected free energy over future
  times: `The expected free energy of a policy follows from equation 2.4` and
  displays `G(π) = Στ G(π, τ)`.  The four-depth record is the machine's
  implementation-specific account of which temporal depth each term uses.
* **Ranked cost.** The same passage (`refs/friston2017.txt:479-488`) displays
  `G(π) = Στ G(π, τ)`.  Selecting between per-problem and joint EFE is the
  machine's construction, not a distinction stated in the paper.
* **Adjudication rates.** Da Costa et al. 2020, notation table
  (`refs/dacosta2020.txt:315`) states: `A Likelihood matrix. The probability of
  the state-outcome pair oτ,sτ is given by oτ · A sτ.`  The two counted error
  rates are the machine's binary observation-likelihood parameterisation.
* **Policy inputs from history.** Parr, Pezzulo & Friston 2022, Appendix B.2.1
  (`refs/parr2022.txt:12477-12483`) says: `our aim is to select the appropriate
  course of action, or policy` and that posterior policy inference needs `the
  prior probability of policies ... and the likelihood of observations given
  a policy.`  Supplying those inputs from the recorded ledger is the machine's
  construction.
* **Scan posterior.** Parr, Pezzulo & Friston 2022, equation (B.3)
  (`refs/parr2022.txt:12528-12540`) states: `Each time-point is associated with
  a belief about what the state would be on pursuing a policy`.  The scan
  posterior is the machine's exact categorical filtering instance.
* **Scan accumulation.** Da Costa et al. 2020, equation (21)
  (`refs/dacosta2020.txt:943-955`) says these are `dynamics for evidence
  accumulation of Dirichlet parameters` and gives the update `a = a + Στ oτ ⊗
  sτ`.  The q-weighted scan count is the machine's instance.
* **Scan model-reduction choice.** Friston, Parr & Zeidman 2018, summary
  (`refs/friston2018bmr.txt:20-24`) says: `Bayesian model reduction is a method
  for rapidly computing the evidence and parameters of probabilistic models
  that differ only in their priors.`  Its discrete-model section
  (`refs/friston2018bmr.txt:352-356`) identifies the change in free energy as
  the log Bayes factor.  The three-way threshold choice is the machine's rule.

`ObservedInterpretation.observedInterpretation` and
`ChannelIdentity.currentPopulation` are deliberately absent: the checked
reference corpus supplies no published quantity, even at the general level,
to which either stack-specific bookkeeping operation can honestly be tied.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open DarkTower.WarMachine.TokenObservation

/-! ## Temporal depth and ranked cost -/

/-- Temporal depth of the machine, identified with its existing carrier. -/
abbrev temporalDepthOfMachine := MachineDepth.machineDepth

theorem temporalDepthOfMachine_def :
    temporalDepthOfMachine = MachineDepth.machineDepth := rfl

/-- Expected-free-energy cost at the selection grain being ranked. -/
noncomputable def rankedCost {S V U : Type*} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (M : ForwardModel S (Finset V) U) {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) :
    RankedCostBySelection.Selection → EReal :=
  RankedCostBySelection.rankedCost M hT π K classPreference spec placement

theorem rankedCost_def {S V U : Type*} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V]
    (M : ForwardModel S (Finset V) U) {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) :
    rankedCost M hT π K classPreference spec placement =
      RankedCostBySelection.rankedCost M hT π K classPreference spec placement := rfl

/-! ## Counted observation rates -/

/-- Adjudication-derived observation rates, identified with their carrier. -/
noncomputable def adjudicationRates {κ V : Type*} [DecidableEq κ]
    (records : List (Proof2.AdjudicationCounts.Record κ V)) (classOf : V → κ)
    (h : Proof2.AdjudicationCounts.FullyMeasured records classOf) :
    AdjudicationRates V :=
  Proof2.AdjudicationCounts.adjudicationRatesOf records classOf h

theorem adjudicationRates_def {κ V : Type*} [DecidableEq κ]
    (records : List (Proof2.AdjudicationCounts.Record κ V)) (classOf : V → κ)
    (h : Proof2.AdjudicationCounts.FullyMeasured records classOf) :
    adjudicationRates records classOf h =
      Proof2.AdjudicationCounts.adjudicationRatesOf records classOf h := rfl

/-! ## Policy inputs supplied by history -/

open Proof2.PolicyInputsFromHistory in
/-- Certified policy inputs and candidate prefix data reconstructed from the
recorded history ledger. -/
noncomputable def policyInputsFromHistory {κ ι M P V U : Type*} [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [DecidableEq M] [DecidableEq P] [LinearOrder U]
    (countRecords : List (Proof2.AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → Proof2.AdjudicationCounts.ClassKind)
    (patternsOf : U → ι → CascadeTransition.InterpretedPattern V)
    (history : List (Proof2.CascadePolicySet.PolicyKey M P → U ×
      Proof2.ClosedLoopAtMachine.PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (Proof2.EnactmentHabit.Record M P))
    (concentration : Proof2.EnactmentHabit.Concentration)
    (grade : Proof2.CascadePolicySet.PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts)
    (policies : List (Proof2.CascadePolicySet.PolicyKey M P))
    (head : Proof2.CascadePolicySet.PolicyKey M P → U) :=
  Proof2.PolicyInputsFromHistory.policyInputsFromHistory countRecords classOf kindOf
    patternsOf history habitRecords concentration grade opts policies head

open Proof2.PolicyInputsFromHistory in
theorem policyInputsFromHistory_def {κ ι M P V U : Type*} [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [DecidableEq M] [DecidableEq P] [LinearOrder U]
    (countRecords : List (Proof2.AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → Proof2.AdjudicationCounts.ClassKind)
    (patternsOf : U → ι → CascadeTransition.InterpretedPattern V)
    (history : List (Proof2.CascadePolicySet.PolicyKey M P → U ×
      Proof2.ClosedLoopAtMachine.PolicyEpoch M P (Finset V) (Finset V)))
    (habitRecords : List (Proof2.EnactmentHabit.Record M P))
    (concentration : Proof2.EnactmentHabit.Concentration)
    (grade : Proof2.CascadePolicySet.PolicyKey M P → Holes.ExpectedFreeEnergyValue)
    (opts : MachineTemperature.TemperatureOpts)
    (policies : List (Proof2.CascadePolicySet.PolicyKey M P))
    (head : Proof2.CascadePolicySet.PolicyKey M P → U) :
    policyInputsFromHistory countRecords classOf kindOf patternsOf history habitRecords
      concentration grade opts policies head =
      Proof2.PolicyInputsFromHistory.policyInputsFromHistory countRecords classOf
        kindOf patternsOf history habitRecords concentration grade opts policies head := rfl

/-! ## Learned scan quantities -/

/-- Exact scan-state posterior, identified with its existing carrier. -/
noncomputable def scanPosterior {S : Type*} [Fintype S] [DecidableEq S]
    (rho : ℝ) (ll : S → ℝ) (qPrevious : S → ℝ) : Option (S → ℝ) :=
  ScanLearning.scanPosterior rho ll qPrevious

theorem scanPosterior_def {S : Type*} [Fintype S] [DecidableEq S]
    (rho : ℝ) (ll : S → ℝ) (qPrevious : S → ℝ) :
    scanPosterior rho ll qPrevious = ScanLearning.scanPosterior rho ll qPrevious := rfl

/-- Q-weighted accumulation into the scan observation-model concentrations. -/
noncomputable def scanAccumulation {O S : Type*}
    (prior : DirichletLearning.DirichletParams O S) (counts : O → ℕ)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) : DirichletLearning.DirichletParams O S :=
  ScanLearning.scanAccumulate prior counts q hq

theorem scanAccumulation_def {O S : Type*}
    (prior : DirichletLearning.DirichletParams O S) (counts : O → ℕ)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) :
    scanAccumulation prior counts q hq =
      ScanLearning.scanAccumulate prior counts q hq := rfl

/-- Three-way scan model-reduction choice, identified with its carrier. -/
noncomputable def scanModelReductionChoice (deltaTied : ℝ)
    (hand : ScanModelReduction.HandSetResult) : ScanModelReduction.ScanBmrChoice :=
  ScanModelReduction.scanBmrChoice deltaTied hand

theorem scanModelReductionChoice_def (deltaTied : ℝ)
    (hand : ScanModelReduction.HandSetResult) :
    scanModelReductionChoice deltaTied hand =
      ScanModelReduction.scanBmrChoice deltaTied hand := rfl

end DarkTower.AIF
