import DarkTower.WarMachine.Proof2.ScanKeysAtCandidate
import DarkTower.WarMachine.ScanKeysHeterogeneous

/-!
# Heterogeneous scan keys at the candidate model

Parr et al. give “a separate A tensor for each modality”
(`refs/parr2022.txt:6539-6543`). Their Dirichlet update pairs an observed
outcome with the posterior belief about the state that caused it
(`refs/parr2022.txt:7223-7235,7246-7255`); Da Costa et al. give the same
outer-product update as equation (21) (`refs/dacosta2020.txt:943-955`).

This module leaves one stack-specific choice explicit: `beliefObs` determines
the candidate belief paired with a key's outcome, while `keyObs` supplies that
outcome. The literature does not choose which observations drive that belief.
Summing the keys' log predictives is the registry's stipulation, not a result
derived by those papers. Alignment of the two streams in time is the caller's
obligation.
-/

namespace DarkTower.WarMachine.Proof2.ScanKeysHeterogeneousAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.ScanKeysHeterogeneous
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.TrialAtCandidate
open DarkTower.WarMachine.Proof2.ScanKeysAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex K O S : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex] [Fintype K] [DecidableEq K]

/-- A candidate trial whose candidate belief and learned outcome are supplied
by separate streams. -/
def machineTrialAtCandidateForOutcome [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O) : ℕ →
    Except (TrialAtCandidateAbsence V PolicyIndex) (Trial O (Finset V))
  | 0 => .ok []
  | T + 1 =>
    match machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T with
    | .error a => .error a
    | .ok rest =>
      match machineTrajectoryAtCandidate records classOf kindOf M patternsOf
          inputsAt world beliefObs (T + 1) with
      | .error a => .error (.step (T + 1) a)
      | .ok μ => .ok (rest ++ [(oneHotObs (outcomeObs (T + 1)), μ)])

private theorem machineTrialAtCandidateForOutcome_succ_ok [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O) (T : ℕ)
    (t : Trial O (Finset V))
    (h : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs (T + 1) = .ok t) :
    ∃ rest μ, machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T = .ok rest ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world beliefObs (T + 1) = .ok μ ∧
      t = rest ++ [(oneHotObs (outcomeObs (T + 1)), μ)] := by
  unfold machineTrialAtCandidateForOutcome at h
  split at h
  · cases h
  · rename_i rest hrest
    split at h
    · cases h
    · rename_i μ hμ
      simp only [Except.ok.injEq] at h
      exact ⟨rest, μ, hrest, hμ, h.symm⟩

/-- Every successful split-stream trial has nonnegative outcome and belief
vectors. -/
theorem machineTrialAtCandidateForOutcome_nonneg [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O) (T : ℕ)
    (t : Trial O (Finset V))
    (h : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs T = .ok t) : TrialNonneg t := by
  induction T generalizing t with
  | zero =>
    simp only [machineTrialAtCandidateForOutcome, Except.ok.injEq] at h
    subst t
    intro p hp
    cases hp
  | succ T ih =>
    obtain ⟨rest, μ, hrest, hμ, rfl⟩ :=
      machineTrialAtCandidateForOutcome_succ_ok records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T t h
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih rest hrest p hp
    · simp only [List.mem_singleton] at hp
      subst p
      exact ⟨fun o => oneHotObs_nonneg _ o,
        machineTrajectoryAtCandidate_nonneg records classOf kindOf M patternsOf
          inputsAt world beliefObs (T + 1) μ hμ⟩

private theorem machineTrialAtCandidateForOutcome_length [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O) (T : ℕ)
    (t : Trial O (Finset V))
    (h : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs T = .ok t) : t.length = T := by
  induction T generalizing t with
  | zero =>
    simp only [machineTrialAtCandidateForOutcome, Except.ok.injEq] at h
    subst t
    rfl
  | succ T ih =>
    obtain ⟨rest, μ, hrest, -, rfl⟩ :=
      machineTrialAtCandidateForOutcome_succ_ok records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T t h
    simp [List.length_append, ih rest hrest]

/-- Tick `i` names both streams: its belief is inferred using `beliefObs`, and
its outcome vector is the one-hot of `outcomeObs (i+1)`. -/
theorem machineTrialAtCandidateForOutcome_get [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O) (T : ℕ)
    (t : Trial O (Finset V))
    (h : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs T = .ok t)
    (i : ℕ) (hi : i < t.length) :
    ∃ μ, machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world beliefObs (i + 1) = .ok μ ∧
      t[i] = (oneHotObs (outcomeObs (i + 1)), μ) := by
  induction T generalizing t with
  | zero =>
    simp only [machineTrialAtCandidateForOutcome, Except.ok.injEq] at h
    subst t
    simp at hi
  | succ T ih =>
    obtain ⟨rest, μT, hrest, hμT, rfl⟩ :=
      machineTrialAtCandidateForOutcome_succ_ok records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T t h
    have hlen := machineTrialAtCandidateForOutcome_length records classOf kindOf M
      patternsOf inputsAt world beliefObs outcomeObs T rest hrest
    by_cases hiT : i < T
    · have hi' : i < rest.length := by simpa [hlen] using hiT
      obtain ⟨μ, hμ, hget⟩ := ih rest hrest hi'
      exact ⟨μ, hμ, by rw [List.getElem_append_left hi']; exact hget⟩
    · have hieq : i = T := by
        have : i < T + 1 := by simpa [hlen] using hi
        omega
      subst i
      refine ⟨μT, hμT, ?_⟩
      rw [List.getElem_append_right hlen.le]
      simp

/-- Accumulate a key's outcomes against candidate beliefs driven by a separate
observation stream. -/
def machineAccumulateAtCandidateForOutcome [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O)
    (prior : DirichletParams O (Finset V)) (T : ℕ) :
    Except (TrialAtCandidateAbsence V PolicyIndex) (DirichletParams O (Finset V)) :=
  match h : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs T with
  | .error a => .error a
  | .ok t => .ok (accumulate prior t
      (machineTrialAtCandidateForOutcome_nonneg records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T t h))

/-- The successful split-stream accumulation is `accumulate` of exactly its
successful trial. -/
theorem machineAccumulateAtCandidateForOutcome_eq [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (outcomeObs : ℕ → O)
    (prior : DirichletParams O (Finset V)) (T : ℕ) (t : Trial O (Finset V))
    (posterior : DirichletParams O (Finset V))
    (ht : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs T = .ok t)
    (hp : machineAccumulateAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs outcomeObs prior T = .ok posterior) :
    posterior = accumulate prior t
      (machineTrialAtCandidateForOutcome_nonneg records classOf kindOf M patternsOf
        inputsAt world beliefObs outcomeObs T t ht) := by
  unfold machineAccumulateAtCandidateForOutcome at hp
  split at hp
  · rename_i a ht'
    rw [ht] at ht'
    cases ht'
  · rename_i t' ht'
    rw [ht] at ht'
    simp only [Except.ok.injEq] at ht' hp
    subst t'
    exact hp.symm

/-- Collect a family whose successful result type depends on its key. -/
def collectKeyAccumulationsDependent {O : K → Type*}
    (run : (key : K) → Except (TrialAtCandidateAbsence V PolicyIndex)
      (DirichletParams (O key) S))
    (base : (key : K) → DirichletParams (O key) S) : List K →
    Except (KeyedScanAbsence K V PolicyIndex)
      ((key : K) → DirichletParams (O key) S)
  | [] => .ok base
  | key :: keys =>
      match run key with
      | .error cause => .error (.key key cause)
      | .ok value => collectKeyAccumulationsDependent run (Function.update base key value) keys

private theorem collectKeyAccumulationsDependent_refused_at {O : K → Type*}
    (run : (key : K) → Except (TrialAtCandidateAbsence V PolicyIndex)
      (DirichletParams (O key) S))
    (base : (key : K) → DirichletParams (O key) S)
    (before after : List K) (key : K)
    (accumulatedBefore : (key : K) → DirichletParams (O key) S)
    (cause : TrialAtCandidateAbsence V PolicyIndex)
    (hbefore : collectKeyAccumulationsDependent run base before = .ok accumulatedBefore)
    (hrefused : run key = .error cause) :
    collectKeyAccumulationsDependent run base (before ++ key :: after) =
      .error (.key key cause) := by
  induction before generalizing base accumulatedBefore with
  | nil =>
    simp only [collectKeyAccumulationsDependent, Except.ok.injEq] at hbefore
    subst accumulatedBefore
    simp [collectKeyAccumulationsDependent, hrefused]
  | cons first rest ih =>
    simp only [collectKeyAccumulationsDependent, List.cons_append] at hbefore ⊢
    split at hbefore
    · cases hbefore
    · rename_i value hvalue
      exact ih (Function.update base first value) accumulatedBefore hbefore

/-- The heterogeneous candidate scan. Each used key has its own outcome type,
outcome stream, prior, and count vector. -/
def machineScanStatusLikelihoodsHetAtCandidate (O : K → Type*)
    [(key : K) → Fintype (O key)] [(key : K) → Nonempty (O key)]
    [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (beliefObs : K → ℕ → Finset V)
    (keyObs : (key : K) → ℕ → O key)
    (prior : (key : K) → DirichletParams (O key) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : (key : K) → O key → ℕ) :
    Except (KeyedScanAbsence K V PolicyIndex) (Finset V → ℝ) :=
  match collectKeyAccumulationsDependent
      (fun key => machineAccumulateAtCandidateForOutcome records classOf kindOf M
        patternsOf inputsAt world (beliefObs key) (keyObs key) (prior key) T)
      prior used.toList with
  | .error a => .error a
  | .ok accumulated =>
      .ok (fun status => scanStatusLogLikelihoodHet used accumulated counts status)

/-- On the all-successful arm, the returned likelihood is the heterogeneous
literature-level likelihood at the accumulated family. -/
theorem machineScanStatusLikelihoodsHetAtCandidate_eq (O : K → Type*)
    [(key : K) → Fintype (O key)] [(key : K) → Nonempty (O key)]
    [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (beliefObs : K → ℕ → Finset V)
    (keyObs : (key : K) → ℕ → O key)
    (prior : (key : K) → DirichletParams (O key) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : (key : K) → O key → ℕ)
    (accumulated : (key : K) → DirichletParams (O key) (Finset V))
    (hacc : collectKeyAccumulationsDependent
      (fun key => machineAccumulateAtCandidateForOutcome records classOf kindOf M
        patternsOf inputsAt world (beliefObs key) (keyObs key) (prior key) T)
      prior used.toList = .ok accumulated) :
    machineScanStatusLikelihoodsHetAtCandidate O records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs prior T used counts =
      .ok (fun status => scanStatusLogLikelihoodHet used accumulated counts status) := by
  unfold machineScanStatusLikelihoodsHetAtCandidate
  simp only [hacc]

/-- A refusal at any used key is returned with that key and unchanged cause,
provided every preceding used key succeeded. -/
theorem machineScanStatusLikelihoodsHetAtCandidate_refused_at (O : K → Type*)
    [(key : K) → Fintype (O key)] [(key : K) → Nonempty (O key)]
    [(key : K) → DecidableEq (O key)]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (beliefObs : K → ℕ → Finset V)
    (keyObs : (key : K) → ℕ → O key)
    (prior : (key : K) → DirichletParams (O key) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : (key : K) → O key → ℕ)
    (before after : List K) (key : K)
    (accumulatedBefore : (key : K) → DirichletParams (O key) (Finset V))
    (cause : TrialAtCandidateAbsence V PolicyIndex)
    (horder : used.toList = before ++ key :: after)
    (hbefore : collectKeyAccumulationsDependent
      (fun key => machineAccumulateAtCandidateForOutcome records classOf kindOf M
        patternsOf inputsAt world (beliefObs key) (keyObs key) (prior key) T)
      prior before = .ok accumulatedBefore)
    (hrefused : machineAccumulateAtCandidateForOutcome records classOf kindOf M
      patternsOf inputsAt world (beliefObs key) (keyObs key) (prior key) T = .error cause) :
    machineScanStatusLikelihoodsHetAtCandidate O records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs prior T used counts = .error (.key key cause) := by
  unfold machineScanStatusLikelihoodsHetAtCandidate
  rw [horder]
  have hc := collectKeyAccumulationsDependent_refused_at
    (fun key => machineAccumulateAtCandidateForOutcome records classOf kindOf M
      patternsOf inputsAt world (beliefObs key) (keyObs key) (prior key) T)
    prior before after key accumulatedBefore cause hbefore hrefused
  rw [hc]

private theorem collectKeyAccumulationsDependent_const
    (run : K → Except (TrialAtCandidateAbsence V PolicyIndex) (DirichletParams O S))
    (base : K → DirichletParams O S)
    (keys : List K) :
    collectKeyAccumulationsDependent (O := fun _ => O) (S := S)
      run base keys =
      collectKeyAccumulations run base keys := by
  induction keys generalizing base with
  | nil => rfl
  | cons key keys ih =>
    simp only [collectKeyAccumulationsDependent, collectKeyAccumulations]
    cases h : run key with
    | error cause => simp [h]
    | ok value =>
      simp only [h]
      rw [ih (Function.update base key value)]
      congr 2
      funext other
      simp [Function.update]

private theorem machineTrialAtCandidateForOutcome_const
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) :
    machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf inputsAt
      world obs obs T =
    machineTrialAtCandidate records classOf kindOf M patternsOf inputsAt world obs T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    unfold machineTrialAtCandidateForOutcome machineTrialAtCandidate
    rw [ih]
    cases machineTrialAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs T with
    | error cause => rfl
    | ok rest =>
      cases machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world obs (T + 1) <;> rfl

private theorem machineAccumulateAtCandidateForOutcome_const
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (prior : DirichletParams (Finset V) (Finset V)) (T : ℕ) :
    machineAccumulateAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world obs obs prior T =
    machineAccumulateAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs prior T := by
  unfold machineAccumulateAtCandidateForOutcome machineAccumulateAtCandidate
  split
  · rename_i cause hs
    split
    · rename_i cause' ho
      have hsame := machineTrialAtCandidateForOutcome_const records classOf kindOf M
        patternsOf inputsAt world obs T
      rw [hs, ho] at hsame
      simp only [Except.error.injEq] at hsame
      subst cause'
      rfl
    · rename_i trial ho
      have hsame := machineTrialAtCandidateForOutcome_const records classOf kindOf M
        patternsOf inputsAt world obs T
      rw [hs, ho] at hsame
      cases hsame
  · rename_i trial hs
    split
    · rename_i cause ho
      have hsame := machineTrialAtCandidateForOutcome_const records classOf kindOf M
        patternsOf inputsAt world obs T
      rw [hs, ho] at hsame
      cases hsame
    · rename_i trial' ho
      have hsame := machineTrialAtCandidateForOutcome_const records classOf kindOf M
        patternsOf inputsAt world obs T
      rw [hs, ho] at hsame
      simp only [Except.ok.injEq] at hsame
      subst trial'
      rfl

/-- When every key's outcome carrier is `Finset V` and the same observation
stream drives the belief and supplies the outcome, the heterogeneous scan is
the existing common-carrier candidate scan. -/
theorem machineScanStatusLikelihoodsHetAtCandidate_const
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world : ℕ → Finset V) (obs : K → ℕ → Finset V)
    (prior : K → DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (used : Finset K) (counts : K → Finset V → ℕ) :
    machineScanStatusLikelihoodsHetAtCandidate (fun _ : K => Finset V)
      records classOf kindOf M patternsOf inputsAt world obs obs prior T used counts =
    machineScanStatusLikelihoodsAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs prior T used counts := by
  have hacc : ∀ key,
      machineAccumulateAtCandidateForOutcome records classOf kindOf M patternsOf
        inputsAt world (obs key) (obs key) (prior key) T =
      machineAccumulateAtCandidate records classOf kindOf M patternsOf inputsAt
        world (obs key) (prior key) T := by
    intro key
    exact machineAccumulateAtCandidateForOutcome_const records classOf kindOf M
      patternsOf inputsAt world (obs key) (prior key) T
  unfold machineScanStatusLikelihoodsHetAtCandidate
    machineScanStatusLikelihoodsAtCandidate
  have hruns : (fun key => machineAccumulateAtCandidateForOutcome records classOf kindOf M
        patternsOf inputsAt world (obs key) (obs key) (prior key) T) =
      (fun key => machineAccumulateAtCandidate records classOf kindOf M patternsOf
        inputsAt world (obs key) (prior key) T) := by
    funext key
    exact hacc key
  rw [hruns, collectKeyAccumulationsDependent_const]
  cases hcollect : collectKeyAccumulations
      (fun key => machineAccumulateAtCandidate records classOf kindOf M patternsOf
        inputsAt world (obs key) (prior key) T) prior used.toList with
  | error cause => simp [hcollect]
  | ok accumulated =>
    simp [hcollect, scanStatusLogLikelihoodHet_const]

/-- **Separate-stream witness.** At the first tick, changing only `keyObs`
changes the named one-hot outcome while the candidate belief equation continues
to use the same `beliefObs`. -/
theorem machineTrialAtCandidateForOutcome_separates_streams [DecidableEq O]
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world beliefObs : ℕ → Finset V) (keyObs₁ keyObs₂ : ℕ → O)
    (t₁ t₂ : Trial O (Finset V))
    (h₁ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs₁ 1 = .ok t₁)
    (h₂ : machineTrialAtCandidateForOutcome records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs₂ 1 = .ok t₂) :
    (∃ hlen : 0 < t₁.length, ∃ μ,
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world beliefObs 1 = .ok μ ∧ t₁[0]'hlen = (oneHotObs (keyObs₁ 1), μ)) ∧
    (∃ hlen : 0 < t₂.length, ∃ μ,
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt
        world beliefObs 1 = .ok μ ∧ t₂[0]'hlen = (oneHotObs (keyObs₂ 1), μ)) := by
  constructor
  · have hlen : 0 < t₁.length := by
      rw [machineTrialAtCandidateForOutcome_length records classOf kindOf M patternsOf
        inputsAt world beliefObs keyObs₁ 1 t₁ h₁]
      omega
    exact ⟨hlen, machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs₁ 1 t₁ h₁ 0 hlen⟩
  · have hlen : 0 < t₂.length := by
      rw [machineTrialAtCandidateForOutcome_length records classOf kindOf M patternsOf
        inputsAt world beliefObs keyObs₂ 1 t₂ h₂]
      omega
    exact ⟨hlen, machineTrialAtCandidateForOutcome_get records classOf kindOf M patternsOf
      inputsAt world beliefObs keyObs₂ 1 t₂ h₂ 0 hlen⟩

end

#print axioms machineTrialAtCandidateForOutcome
#print axioms machineTrialAtCandidateForOutcome_nonneg
#print axioms machineTrialAtCandidateForOutcome_get
#print axioms machineAccumulateAtCandidateForOutcome
#print axioms machineAccumulateAtCandidateForOutcome_eq
#print axioms collectKeyAccumulationsDependent
#print axioms machineScanStatusLikelihoodsHetAtCandidate
#print axioms machineScanStatusLikelihoodsHetAtCandidate_eq
#print axioms machineScanStatusLikelihoodsHetAtCandidate_refused_at
#print axioms machineScanStatusLikelihoodsHetAtCandidate_const
#print axioms machineTrialAtCandidateForOutcome_separates_streams

end DarkTower.WarMachine.Proof2.ScanKeysHeterogeneousAtCandidate
