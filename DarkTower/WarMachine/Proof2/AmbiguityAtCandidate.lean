import DarkTower.WarMachine.Proof2.LikelihoodAtCounts
import DarkTower.WarMachine.Proof2.StateRolloutAtCandidate

/-!
# Ambiguity over the candidate hidden-state rollout

Da Costa et al. 2020 define ambiguity as
`E_Q(s_tau|pi)[H[P(o_tau|s_tau)]]` (eq. 45,
`refs/dacosta2020.txt:1428-1434`) and reduce it to the entropy vector dotted
with the policy-conditioned state belief (eq. 48,
`refs/dacosta2020.txt:1468-1476`).  Thus both the likelihood inside each
entropy and the predicted hidden-state row are inputs to ambiguity.

Here the likelihood is counted from adjudication records, while the predicted
state is row `tau` of the rollout at the candidate-indexed transition.  The
row is made into a probability kernel only after its nonnegativity and unit
sum have been proved from `PolicyRollout.rolloutState`.
-/

namespace DarkTower.WarMachine.Proof2.AmbiguityAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.LikelihoodAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.RolloutAtMachine
open DarkTower.WarMachine.Proof2.RolloutAtCounts
open DarkTower.WarMachine.Proof2.StateRolloutAtCandidate

noncomputable section

variable {kappa iota V U PolicyIndex : Type*} [DecidableEq kappa]
  [Fintype iota] [DecidableEq iota] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- Every row returned by the candidate hidden-state rollout is a probability
distribution. -/
theorem machineStateRolloutAtCandidate_isDistribution
    (records : List (Record kappa V))
    (classOf : V -> kappa) (kindOf : kappa -> ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U -> iota -> InterpretedPattern V)
    (inputsAt : Nat -> (Finset V -> Real) -> PolicyInputs PolicyIndex U)
    (world obs : Nat -> Finset V) (t T : Nat) (pi : PolicyIndex)
    (plan : PolicyIndex -> Nat -> U)
    (f : Fin (T + 1) -> Finset V -> Real)
    (h : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T pi plan = .ok f) (tau : Fin (T + 1)) :
    (forall s, 0 <= f tau s) /\ (∑ s, f tau s) = 1 := by
  obtain ⟨k, mu, hd, hk, hmu, hf⟩ :=
    machineStateRolloutAtCandidate_fromTrajectory records classOf kindOf M
      patternsOf inputsAt world obs t T pi plan f h
  constructor
  · intro s
    rw [hf]
    exact rolloutState_nonneg _ _ _ _
  · simp_rw [hf]
    exact rolloutState_sum _ _ _

/-- A selected, proved-normalised state-rollout row as a probability kernel. -/
def rolloutRowKernel {T : Nat} (f : Fin (T + 1) -> Finset V -> Real)
    (tau : Fin (T + 1)) (hn : forall s, 0 <= f tau s)
    (hs : (∑ s, f tau s) = 1) : ProbabilityKernel Unit (Finset V) :=
  finiteKernel (fun _ => f tau) (fun _ => hn) (fun _ => hs)

/-- Ambiguity can refuse either because no counted kernel exists or because
the candidate hidden-state rollout refuses. -/
inductive AmbiguityAtCandidateAbsence (V PolicyIndex : Type*) where
  | kernel : KernelAbsence V -> AmbiguityAtCandidateAbsence V PolicyIndex
  | rollout : RolloutAtCountsAbsence V PolicyIndex ->
      AmbiguityAtCandidateAbsence V PolicyIndex

/-- Ambiguity of the counted likelihood, averaged under row `tau` of the
candidate hidden-state rollout. -/
def machineAmbiguityAtCandidate
    (records : List (Record kappa V))
    (classOf : V -> kappa) (kindOf : kappa -> ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U -> iota -> InterpretedPattern V)
    (inputsAt : Nat -> (Finset V -> Real) -> PolicyInputs PolicyIndex U)
    (world obs : Nat -> Finset V) (t T : Nat) (pi : PolicyIndex)
    (plan : PolicyIndex -> Nat -> U) (tau : Fin (T + 1)) :
    Except (AmbiguityAtCandidateAbsence V PolicyIndex) Real :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match hroll : machineStateRolloutAtCandidate records classOf kindOf M
        patternsOf inputsAt world obs t T pi plan with
    | .error a => .error (.rollout a)
    | .ok f =>
      let hd := machineStateRolloutAtCandidate_isDistribution records classOf
        kindOf M patternsOf inputsAt world obs t T pi plan f hroll tau
      .ok (ambiguity (rolloutRowKernel f tau hd.1 hd.2)
        (countedObservationKernel k) ())

/-- On successful kernel and rollout arms, ambiguity is exactly ambiguity at
the selected rollout-row kernel and counted observation kernel. -/
theorem machineAmbiguityAtCandidate_eq
    (records : List (Record kappa V))
    (classOf : V -> kappa) (kindOf : kappa -> ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U -> iota -> InterpretedPattern V)
    (inputsAt : Nat -> (Finset V -> Real) -> PolicyInputs PolicyIndex U)
    (world obs : Nat -> Finset V) (t T : Nat) (pi : PolicyIndex)
    (plan : PolicyIndex -> Nat -> U) (tau : Fin (T + 1))
    (k : CountedKernel V) (f : Fin (T + 1) -> Finset V -> Real)
    (hk : machineKernel records classOf kindOf = .ok k)
    (hroll : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T pi plan = .ok f) :
    machineAmbiguityAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs t T pi plan tau =
      .ok (ambiguity
        (rolloutRowKernel f tau
          (machineStateRolloutAtCandidate_isDistribution records classOf kindOf
            M patternsOf inputsAt world obs t T pi plan f hroll tau).1
          (machineStateRolloutAtCandidate_isDistribution records classOf kindOf
            M patternsOf inputsAt world obs t T pi plan f hroll tau).2)
        (countedObservationKernel k) ()) := by
  unfold machineAmbiguityAtCandidate
  rw [hk]
  dsimp only
  split
  · rename_i a ha
    rw [hroll] at ha
    cases ha
  · rename_i f' hf
    rw [hroll] at hf
    cases hf
    rfl

/-- A refused counted kernel is preserved by name. -/
theorem machineAmbiguityAtCandidate_absentKernel
    (records : List (Record kappa V))
    (classOf : V -> kappa) (kindOf : kappa -> ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U -> iota -> InterpretedPattern V)
    (inputsAt : Nat -> (Finset V -> Real) -> PolicyInputs PolicyIndex U)
    (world obs : Nat -> Finset V) (t T : Nat) (pi : PolicyIndex)
    (plan : PolicyIndex -> Nat -> U) (tau : Fin (T + 1))
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineAmbiguityAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs t T pi plan tau = .error (.kernel a) := by
  unfold machineAmbiguityAtCandidate
  rw [h]

/-- A refused hidden-state rollout is preserved by name; no state row is
defaulted. -/
theorem machineAmbiguityAtCandidate_refusedRollout
    (records : List (Record kappa V))
    (classOf : V -> kappa) (kindOf : kappa -> ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U -> iota -> InterpretedPattern V)
    (inputsAt : Nat -> (Finset V -> Real) -> PolicyInputs PolicyIndex U)
    (world obs : Nat -> Finset V) (t T : Nat) (pi : PolicyIndex)
    (plan : PolicyIndex -> Nat -> U) (tau : Fin (T + 1))
    (k : CountedKernel V) (a : RolloutAtCountsAbsence V PolicyIndex)
    (hk : machineKernel records classOf kindOf = .ok k)
    (h : machineStateRolloutAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t T pi plan = .error a) :
    machineAmbiguityAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs t T pi plan tau = .error (.rollout a) := by
  unfold machineAmbiguityAtCandidate
  rw [hk]
  dsimp only
  split
  · rename_i a' ha
    rw [h] at ha
    cases ha
    rfl
  · rename_i f hf
    rw [h] at hf
    cases hf

/-- A point mass at state `s` has ambiguity equal to the counted likelihood's
observation entropy at `s`. -/
theorem ambiguity_pointMass (k : CountedKernel V) (s : Finset V) :
    ambiguity (point s) (countedObservationKernel k) () =
      observationEntropy (countedObservationKernel k) s := by
  change (Finset.univ.toList.map (fun x : Finset V =>
    (if x = s then 1 else 0) *
      observationEntropy (countedObservationKernel k) x)).sum = _
  simp

/-- Consequently, point masses at states with different counted-likelihood
entropies have different ambiguities. -/
theorem ambiguity_pointMass_ne (k : CountedKernel V) (s1 s2 : Finset V)
    (h : observationEntropy (countedObservationKernel k) s1 !=
      observationEntropy (countedObservationKernel k) s2) :
    ambiguity (point s1) (countedObservationKernel k) () !=
      ambiguity (point s2) (countedObservationKernel k) () := by
  simpa [ambiguity_pointMass] using h

#print axioms machineStateRolloutAtCandidate_isDistribution
#print axioms rolloutRowKernel
#print axioms AmbiguityAtCandidateAbsence
#print axioms machineAmbiguityAtCandidate
#print axioms machineAmbiguityAtCandidate_eq
#print axioms machineAmbiguityAtCandidate_absentKernel
#print axioms machineAmbiguityAtCandidate_refusedRollout
#print axioms ambiguity_pointMass
#print axioms ambiguity_pointMass_ne

end

end DarkTower.WarMachine.Proof2.AmbiguityAtCandidate
