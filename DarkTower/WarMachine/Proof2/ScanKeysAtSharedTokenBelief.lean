import DarkTower.WarMachine.Proof2.ScanKeysHeterogeneousAtCandidate

/-!
# Scan keys at the shared token belief

The operator decision of 2026-12-01 is that every scan key's outcome is
paired with the belief inferred from the token observations alone; scan
readings do not drive that belief. The alternatives and the reversible point
of this choice are recorded in
`futon2/holes/labs/wm-contract/TN-wm-belief-tokens-and-readings.md`.

Parr et al. give a separate likelihood tensor for every modality
(`refs/parr2022.txt:6539-6543`) and pair an observed outcome with the posterior
belief about its state in the Dirichlet update
(`refs/parr2022.txt:7223-7255`). Those lines determine the form of the update,
but do not determine which observations drive the shared belief. The choice
made here is therefore the operator's, not a consequence of the literature.
-/

namespace DarkTower.WarMachine.Proof2.ScanKeysAtSharedTokenBelief

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.TrialAtCandidate
open DarkTower.WarMachine.Proof2.ScanKeysAtCandidate
open DarkTower.WarMachine.Proof2.ScanKeysHeterogeneousAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex K : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex] [Fintype K] [DecidableEq K]

/-- The heterogeneous candidate scan specialised to the one token-driven
belief trajectory shared by every key. -/
def machineScanStatusLikelihoodsAtSharedTokenBelief (O : K → Type*)
    [(key : K) → Fintype (O key)] [(key : K) → Nonempty (O key)]
    [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world tokenObs : ℕ → Finset V)
    (keyObs : (key : K) → ℕ → O key)
    (prior : (key : K) → DirichletParams (O key) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : (key : K) → O key → ℕ) :
    Except (KeyedScanAbsence K V PolicyIndex) (Finset V → ℝ) :=
  machineScanStatusLikelihoodsHetAtCandidate O records classOf kindOf M
    patternsOf inputsAt world (fun _ => tokenObs) keyObs prior T used counts

/-- The shared-token scan is exactly the heterogeneous scan whose belief
stream family is constantly `tokenObs`. -/
theorem machineScanStatusLikelihoodsAtSharedTokenBelief_eq_het (O : K → Type*)
    [(key : K) → Fintype (O key)] [(key : K) → Nonempty (O key)]
    [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world tokenObs : ℕ → Finset V)
    (keyObs : (key : K) → ℕ → O key)
    (prior : (key : K) → DirichletParams (O key) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : (key : K) → O key → ℕ) :
    machineScanStatusLikelihoodsAtSharedTokenBelief O records classOf kindOf M
      patternsOf inputsAt world tokenObs keyObs prior T used counts =
    machineScanStatusLikelihoodsHetAtCandidate O records classOf kindOf M
      patternsOf inputsAt world (fun _ => tokenObs) keyObs prior T used counts := rfl

/-- Successful trials for any two keys carry the same token-driven belief at
each common tick. -/
theorem machineScanStatusLikelihoodsAtSharedTokenBelief_shared_belief
    (O : K → Type*) [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world tokenObs : ℕ → Finset V) (keyObs : (key : K) → ℕ → O key)
    (k₁ k₂ : K) (T : ℕ)
    (t₁ : Trial (O k₁) (Finset V)) (t₂ : Trial (O k₂) (Finset V))
    (h₁ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world tokenObs (keyObs k₁) T = .ok t₁)
    (h₂ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world tokenObs (keyObs k₂) T = .ok t₂)
    (i : ℕ) (hi₁ : i < t₁.length) (hi₂ : i < t₂.length) :
    ∃ μ, machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world tokenObs (i + 1) = .ok μ ∧
      (t₁[i]'hi₁).2 = μ ∧ (t₂[i]'hi₂).2 = μ := by
  obtain ⟨μ₁, hμ₁, hget₁⟩ :=
    machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world tokenObs (keyObs k₁) T t₁ h₁ i hi₁
  obtain ⟨μ₂, hμ₂, hget₂⟩ :=
    machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world tokenObs (keyObs k₂) T t₂ h₂ i hi₂
  have hμ : μ₂ = μ₁ := by
    rw [hμ₁] at hμ₂
    exact Except.ok.inj hμ₂.symm
  subst μ₂
  exact ⟨μ₁, hμ₁, congrArg Prod.snd hget₁, congrArg Prod.snd hget₂⟩

/-- Changing a key's scan outcomes cannot change the belief component paired
with them when the token observation stream is fixed. -/
theorem machineScanStatusLikelihoodsAtSharedTokenBelief_keyObs_irrelevant_to_belief
    {O : Type*} [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world tokenObs : ℕ → Finset V) (keyObs₁ keyObs₂ : ℕ → O) (T : ℕ)
    (t₁ t₂ : Trial O (Finset V))
    (h₁ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world tokenObs keyObs₁ T = .ok t₁)
    (h₂ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world tokenObs keyObs₂ T = .ok t₂)
    (i : ℕ) (hi₁ : i < t₁.length) (hi₂ : i < t₂.length) :
    (t₁[i]'hi₁).2 = (t₂[i]'hi₂).2 := by
  obtain ⟨μ₁, hμ₁, hget₁⟩ :=
    machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world tokenObs keyObs₁ T t₁ h₁ i hi₁
  obtain ⟨μ₂, hμ₂, hget₂⟩ :=
    machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world tokenObs keyObs₂ T t₂ h₂ i hi₂
  have hμ : μ₁ = μ₂ := by
    rw [hμ₁] at hμ₂
    exact Except.ok.inj hμ₂
  rw [congrArg Prod.snd hget₁, congrArg Prod.snd hget₂, hμ]

/-- Two concrete scan outcomes have different one-hot vectors, so changing
`keyObs` in the preceding theorem need not leave the learned outcome fixed. -/
theorem oneHotObs_true_ne_oneHotObs_false :
    oneHotObs true ≠ oneHotObs false := by
  intro h
  have ht := congrFun h true
  simp [oneHotObs] at ht

end

#print axioms machineScanStatusLikelihoodsAtSharedTokenBelief
#print axioms machineScanStatusLikelihoodsAtSharedTokenBelief_eq_het
#print axioms machineScanStatusLikelihoodsAtSharedTokenBelief_shared_belief
#print axioms machineScanStatusLikelihoodsAtSharedTokenBelief_keyObs_irrelevant_to_belief
#print axioms oneHotObs_true_ne_oneHotObs_false

end DarkTower.WarMachine.Proof2.ScanKeysAtSharedTokenBelief
