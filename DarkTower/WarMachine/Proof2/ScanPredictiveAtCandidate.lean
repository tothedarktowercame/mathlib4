import DarkTower.WarMachine.ScanLearning
import DarkTower.WarMachine.Proof2.TrialAtCandidate

/-!
# The scan's predictive at the machine's learned Dirichlet counts

Scope: **one scan key; outcomes and states both `Finset V`** (`O = S = Finset V`
in the common-outcome-carrier version of `ScanLearning.scanStatusLogLikelihood`).

`machineAccumulateAtCandidate` accumulates Da Costa et al. 2020, equation (21),
`a = a + Σ_{τ=1}^{T} o_τ ⊗ s_τ` (`refs/dacosta2020.txt:943-951`), at the
machine's own trial, and Da Costa's text immediately says the posterior `Q(A)`
updates the prior `P(A)` "for the subsequent trial"
(`refs/dacosta2020.txt:953-955`).  This module is that consumption: the
integrated Dirichlet-multinomial scan predictive evaluated at the accumulated
counts, with `alpha o = b.conc o status` and positivity from `b.pos`.  The
approximate posterior belief about `A` after a state-outcome pair that Da Costa
calls `Q(A|o_τ,s_τ)` (`refs/dacosta2020.txt:1403-1408`) is here the exact
conjugate posterior `accumulate` produces; the exact multinomial-count batching
and the one-key/common-`O` reduction are stack-defined specializations, stated
as such, following the same paper lines `ScanLearning.lean` works under.

## Refusal

The predictive and the status likelihood are refused exactly when the
accumulation is refused, carrying the trial's `TrialAtCandidateAbsence` cause
unchanged; no default counts are substituted.
-/

namespace DarkTower.WarMachine.Proof2.ScanPredictiveAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.ScanLearning
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.TrialAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- **The scan's integrated predictive at the learned counts.** On the
successful arm of `machineAccumulateAtCandidate`, the one-key scan predictive
with outcome carrier `Finset V` evaluated at the accumulated concentration
column of `status`, for the current exposure count vector `n`.  Refused with
the accumulation's absence. -/
def machineScanPredictiveAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (status : Finset V) (n : Finset V → ℕ) :
    Except (TrialAtCandidateAbsence V PolicyIndex) ℝ :=
  match machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T with
  | .error ab => .error ab
  | .ok b => .ok (dirichletMultinomialLogPredictive
      (fun o => b.conc o status) (fun o => b.pos o status) n)

/-- On the successful arm the predictive is
`dirichletMultinomialLogPredictive` at the accumulated counts. -/
theorem machineScanPredictiveAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (status : Finset V) (n : Finset V → ℕ)
    (b : DirichletParams (Finset V) (Finset V))
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b) :
    machineScanPredictiveAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T status n =
      .ok (dirichletMultinomialLogPredictive
        (fun o => b.conc o status) (fun o => b.pos o status) n) := by
  unfold machineScanPredictiveAtCandidate
  rw [hb]

/-- A refused accumulation refuses the predictive with the accumulation's
absence, cause unchanged. -/
theorem machineScanPredictiveAtCandidate_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (status : Finset V) (n : Finset V → ℕ)
    (ab : TrialAtCandidateAbsence V PolicyIndex)
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .error ab) :
    machineScanPredictiveAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T status n = .error ab := by
  unfold machineScanPredictiveAtCandidate
  rw [hb]

/-- **Categorical arm at the learned counts**: at a one-hot exposure the
predictive is the posterior-predictive categorical log probability
`log (b.conc observed status / Σ o, b.conc o status)`, by
`dirichletCategoricalLogPredictive_eq`. -/
theorem machineScanPredictiveAtCandidate_oneHot
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (status observed : Finset V)
    (b : DirichletParams (Finset V) (Finset V))
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b) :
    machineScanPredictiveAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T status (ScanLearning.oneHot observed) =
      .ok (Real.log (b.conc observed status / ∑ o, b.conc o status)) := by
  rw [machineScanPredictiveAtCandidate_eq records classOf kindOf M patternsOf
    inputsAt world obs a T status (ScanLearning.oneHot observed) b hb,
    dirichletCategoricalLogPredictive_eq]

/-- **The learned counts are used**: the one-hot predictive written in the
prior `a` plus the machine's observations and candidate-model beliefs —
equation (21)'s accumulation made explicit inside the scan predictive.  This
is an equation, not an existence statement. -/
theorem machineScanPredictiveAtCandidate_conc
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (status observed : Finset V)
    (t : Trial (Finset V) (Finset V)) (b : DirichletParams (Finset V) (Finset V))
    (ht : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t)
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b)
    (beliefs : ℕ → Finset V → ℝ)
    (hbeliefs : ∀ tau : Fin T, machineTrajectoryAtCandidate records classOf
      kindOf M patternsOf inputsAt world obs (tau.val + 1) = .ok (beliefs tau.val)) :
    machineScanPredictiveAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T status (ScanLearning.oneHot observed) =
      .ok (Real.log
        ((a.conc observed status +
          ((List.finRange T).map fun tau =>
            (if observed = obs (tau.val + 1) then (1 : ℝ) else 0) *
              beliefs tau.val status).sum) /
          ∑ o, (a.conc o status +
            ((List.finRange T).map fun tau =>
              (if o = obs (tau.val + 1) then (1 : ℝ) else 0) *
                beliefs tau.val status).sum))) := by
  rw [machineScanPredictiveAtCandidate_oneHot records classOf kindOf M patternsOf
    inputsAt world obs a T status observed b hb]
  have hc : ∀ o, b.conc o status = a.conc o status +
      ((List.finRange T).map fun tau =>
        (if o = obs (tau.val + 1) then (1 : ℝ) else 0) *
          beliefs tau.val status).sum :=
    fun o => machineAccumulateAtCandidate_conc records classOf kindOf M patternsOf
      inputsAt world obs a T t b ht hb beliefs hbeliefs o status
  simp only [hc]

/-- **The one-key status likelihood at the learned counts**: the complete
status-observation model with the single scan key `()`, whose alphas are the
accumulated `b` and whose counts are the exposure `n`.  Refused with the
accumulation's absence. -/
def machineScanStatusLikelihoodAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (n : Finset V → ℕ) :
    Except (TrialAtCandidateAbsence V PolicyIndex) (Finset V → ℝ) :=
  match machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T with
  | .error ab => .error ab
  | .ok b => .ok (fun status => scanStatusLogLikelihood
      ({()} : Finset Unit) (fun _ => b) (fun _ => n) status)

/-- On the successful arm the status likelihood is `scanStatusLogLikelihood`
over the single key `()` at the accumulated counts. -/
theorem machineScanStatusLikelihoodAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (n : Finset V → ℕ)
    (b : DirichletParams (Finset V) (Finset V))
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b) :
    machineScanStatusLikelihoodAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T n =
      .ok (fun status => scanStatusLogLikelihood
        ({()} : Finset Unit) (fun _ => b) (fun _ => n) status) := by
  unfold machineScanStatusLikelihoodAtCandidate
  rw [hb]

/-- **Reduction to the atomic predictive**: the one-key status likelihood is
`machineScanPredictiveAtCandidate`'s value at each status — the single-key sum
collapses to the one predictive, so no mathematics is duplicated. -/
theorem machineScanStatusLikelihoodAtCandidate_predictive
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (n : Finset V → ℕ)
    (b : DirichletParams (Finset V) (Finset V))
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b) :
    machineScanStatusLikelihoodAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T n =
      .ok (fun status => dirichletMultinomialLogPredictive
        (fun o => b.conc o status) (fun o => b.pos o status) n) := by
  rw [machineScanStatusLikelihoodAtCandidate_eq records classOf kindOf M patternsOf
    inputsAt world obs a T n b hb]
  apply congrArg Except.ok
  funext status
  simp [scanStatusLogLikelihood, Finset.sum_singleton]

end

#print axioms machineScanPredictiveAtCandidate
#print axioms machineScanPredictiveAtCandidate_eq
#print axioms machineScanPredictiveAtCandidate_refused
#print axioms machineScanPredictiveAtCandidate_oneHot
#print axioms machineScanPredictiveAtCandidate_conc
#print axioms machineScanStatusLikelihoodAtCandidate
#print axioms machineScanStatusLikelihoodAtCandidate_eq
#print axioms machineScanStatusLikelihoodAtCandidate_predictive

end DarkTower.WarMachine.Proof2.ScanPredictiveAtCandidate
