import DarkTower.WarMachine.Proof2.ScanPredictiveAtCandidate

/-!
# Several scan keys at the candidate model

Parr et al. describe separated outcome modalities as having “a separate A
tensor for each modality” (`refs/parr2022.txt:6532-6543`).  The present packet
uses the common carrier `O = S = Finset V`: each used key has its own prior,
observation stream, accumulated likelihood parameters, and exposure counts.

The combination rule is stack-defined, not derived from the paper.  The
registry stipulates that the status log likelihood is the sum of the used
keys' log predictives—equivalently, their conditional product
(`futon2/holes/labs/wm-contract/aif-equations.edn:1074-1078`).  Accordingly,
this module reuses `ScanLearning.scanStatusLogLikelihood`.  A failed used key
refuses the whole scan, naming that key and preserving its candidate-trial
absence; no partial likelihood is returned.
-/

namespace DarkTower.WarMachine.Proof2.ScanKeysAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.ScanLearning
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.TrialAtCandidate
open DarkTower.WarMachine.Proof2.ScanPredictiveAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex K : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex] [Fintype K] [DecidableEq K]

/-- A keyed scan refusal names the failed key and preserves its trial cause. -/
inductive KeyedScanAbsence (K V PolicyIndex : Type*) where
  | key (scanKey : K) (cause : TrialAtCandidateAbsence V PolicyIndex)

/-- Run key computations in the given order, updating the corresponding
family member after each success and stopping at the first refusal. -/
def collectKeyAccumulations
    (run : K → Except (TrialAtCandidateAbsence V PolicyIndex) B) (base : K → B) :
    List K → Except (KeyedScanAbsence K V PolicyIndex) (K → B)
  | [] => .ok base
  | key :: keys =>
      match run key with
      | .error cause => .error (.key key cause)
      | .ok value =>
          collectKeyAccumulations run (fun other => if other = key then value else base other) keys

/-- The candidate scan likelihood over every used key.  Each key is learned
from its own prior and observation stream.  Success returns exactly the
common-carrier multi-key likelihood; any failed key refuses the whole scan. -/
def machineScanStatusLikelihoodsAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (obs : K → ℕ → Finset V)
    (prior : K → DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : K → Finset V → ℕ) :
    Except (KeyedScanAbsence K V PolicyIndex) (Finset V → ℝ) :=
  match collectKeyAccumulations
      (fun key => machineAccumulateAtCandidate records classOf kindOf M patternsOf
        inputsAt world (obs key) (prior key) T)
      prior used.toList with
  | .error absence => .error absence
  | .ok accumulated =>
      .ok (fun status => scanStatusLogLikelihood used accumulated counts status)

/-- On the all-successful arm, the result is the existing multi-key status
likelihood at the accumulated parameter family. -/
theorem machineScanStatusLikelihoodsAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (obs : K → ℕ → Finset V)
    (prior : K → DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : K → Finset V → ℕ)
    (accumulated : K → DirichletParams (Finset V) (Finset V))
    (hacc : collectKeyAccumulations
      (fun key => machineAccumulateAtCandidate records classOf kindOf M patternsOf
        inputsAt world (obs key) (prior key) T)
      prior used.toList = .ok accumulated) :
    machineScanStatusLikelihoodsAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs prior T used counts =
      .ok (fun status => scanStatusLogLikelihood used accumulated counts status) := by
  unfold machineScanStatusLikelihoodsAtCandidate
  simp only [hacc]

/-- A singleton keyed scan is exactly the existing one-key candidate scan,
with its refusal injected into the keyed absence carrier. -/
theorem machineScanStatusLikelihoodsAtCandidate_singleton
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (prior : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (counts : Finset V → ℕ) :
    machineScanStatusLikelihoodsAtCandidate (K := Unit) records classOf kindOf M
      patternsOf inputsAt world (fun _ => obs) (fun _ => prior) T {()} (fun _ => counts) =
      (machineScanStatusLikelihoodAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs prior T counts).mapError (KeyedScanAbsence.key ()) := by
  unfold machineScanStatusLikelihoodsAtCandidate machineScanStatusLikelihoodAtCandidate
  cases h : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs prior T <;>
    simp [collectKeyAccumulations, scanStatusLogLikelihood, Except.mapError, h]

/-- If the first used key is refused, the whole keyed scan refuses immediately,
naming that key and carrying the cause unchanged. -/
theorem machineScanStatusLikelihoodsAtCandidate_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (obs : K → ℕ → Finset V)
    (prior : K → DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (used : Finset K) (key : K) (keys : List K) (counts : K → Finset V → ℕ)
    (cause : TrialAtCandidateAbsence V PolicyIndex)
    (hused : used.toList = key :: keys)
    (hrefused : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world (obs key) (prior key) T = .error cause) :
    machineScanStatusLikelihoodsAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs prior T used counts = .error (.key key cause) := by
  unfold machineScanStatusLikelihoodsAtCandidate
  rw [hused]
  simp [collectKeyAccumulations, hrefused]

/-- **Two-key bad case.**  One observation under a uniform Boolean predictive
has probability `1/2`, while the conditionally independent product for two
used keys has probability `1/4`.  Thus the one-key wrapper is not the
probability of a two-key scan. -/
theorem twoUniformKeys_probability :
    let alpha : Bool → ℝ := fun _ => 1
    let positive : ∀ o, 0 < alpha o := by intro o; cases o <;> norm_num
    let params : DirichletParams Bool Unit := ⟨fun o _ => alpha o, fun o _ => positive o⟩
    let counts : Bool → Bool → ℕ := fun _ => oneHot false
    let one := dirichletMultinomialLogPredictive alpha positive (oneHot false)
    Real.exp one = 1 / 2 ∧
      Real.exp (scanStatusLogLikelihood Finset.univ (fun _ => params) counts ()) = 1 / 4 := by
  dsimp
  rw [dirichletCategoricalLogPredictive_eq]
  simp [scanStatusLogLikelihood, dirichletCategoricalLogPredictive_eq]
  norm_num
  constructor
  · rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [Real.exp_neg, two_mul, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end

#print axioms KeyedScanAbsence
#print axioms collectKeyAccumulations
#print axioms machineScanStatusLikelihoodsAtCandidate
#print axioms machineScanStatusLikelihoodsAtCandidate_eq
#print axioms machineScanStatusLikelihoodsAtCandidate_singleton
#print axioms machineScanStatusLikelihoodsAtCandidate_refused
#print axioms twoUniformKeys_probability

end DarkTower.WarMachine.Proof2.ScanKeysAtCandidate
