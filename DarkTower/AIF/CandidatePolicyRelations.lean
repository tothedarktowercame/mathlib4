import DarkTower.AIF.PolicyRelations
import DarkTower.WarMachine.CascadeCoApplyGBridge

/-!
# A scored candidate projected to the older cascade-policy carrier

This file records the small structural relation left open by
`PolicyRelations`: a successfully interpreted, acyclic
`CascadeCoApplyG.Candidate` determines an older `AIF.CascadePolicy`.  It does
not identify that policy with the literature action-sequence policy.

The projection takes precedence explicitly.  `Candidate` has no authored
precedence field, so choosing an enumeration silently would assert data that
the source does not carry.
-/

namespace DarkTower.AIF.CandidatePolicyRelations

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.Proof2.ContainmentOrder

noncomputable section

/-- A lossy projection from the object scored by the co-application scorer to
the older cascade-policy carrier.  All indices are nodes, nothing is marked as
added by organise, the edges are the interpreted patterns' containment order,
and `precedence` is the caller-supplied enumeration.

This does not state the click's compiler
`futon2.aif.cascade-shape-g/arranged->candidate`.  It also does not relate the
candidate to `AIF.Cascade`, whose stable ids, library, occurrence records,
overlap and rank are not carried by `Candidate`.  The candidate's initial and
observation kernels are deliberately forgotten. -/
def candidateToCascadePolicy?
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (precedence : List ι) (candidate : Candidate ι V O) :
    Option (AIF.CascadePolicy ι) := by
  classical
  exact match candidate.patterns with
    | none => none
    | some pat =>
        if h : acyclicDescent (containmentOrder pat) then
          some
            { cascade :=
                { nodes := Set.univ
                  addedByOrganise := ∅
                  edges := containmentOrder pat
                  acyclic := h
                  precedence := precedence }
              nodeDecidable := fun _ => isTrue (Set.mem_univ _) }
        else none

theorem candidateToCascadePolicy_nodes
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (precedence : List ι) (candidate : Candidate ι V O)
    (policy : AIF.CascadePolicy ι)
    (h : candidateToCascadePolicy? precedence candidate = some policy) :
    policy.cascade.nodes = Set.univ := by
  unfold candidateToCascadePolicy? at h
  split at h <;> try contradiction
  next pat hp =>
    split at h <;> try contradiction
    next hacyclic =>
      cases h
      rfl

theorem candidateToCascadePolicy_edges
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (precedence : List ι) (candidate : Candidate ι V O)
    (policy : AIF.CascadePolicy ι) (pat : ι → InterpretedPattern V)
    (hp : candidate.patterns = some pat)
    (h : candidateToCascadePolicy? precedence candidate = some policy) :
    policy.cascade.edges = containmentOrder pat := by
  simp only [candidateToCascadePolicy?, hp] at h
  split at h <;> try contradiction
  next hacyclic =>
    cases h
    rfl

/-- The projection returns a policy exactly when the candidate supplies an
interpretation whose derived containment order is acyclic. -/
theorem candidateToCascadePolicy_eq_some_iff
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (precedence : List ι) (candidate : Candidate ι V O) :
    (∃ policy, candidateToCascadePolicy? precedence candidate = some policy) ↔
      ∃ pat, candidate.patterns = some pat ∧
        acyclicDescent (containmentOrder pat) := by
  constructor
  · rintro ⟨policy, hpolicy⟩
    unfold candidateToCascadePolicy? at hpolicy
    split at hpolicy <;> try contradiction
    next pat hp =>
      split at hpolicy <;> try contradiction
      next hacyclic => exact ⟨pat, hp, hacyclic⟩
  · rintro ⟨pat, hp, hacyclic⟩
    simp only [candidateToCascadePolicy?, hp, dif_pos hacyclic]
    exact ⟨_, rfl⟩

/-! ## Closed two-pattern instances -/

def chainObservation : ProbabilityKernel (Finset (Fin 3)) Bool :=
  finiteKernel (fun _ outcome => if outcome then 1 else 0)
    (by intro _ outcome; split <;> norm_num)
    (by intro _; simp)

def chainCandidateEmpty : Candidate Bool (Fin 3) Bool where
  patterns := some chainPat
  initial := point ∅
  observation := chainObservation

def chainCandidateToken : Candidate Bool (Fin 3) Bool where
  patterns := some chainPat
  initial := point {0}
  observation := chainObservation

def chainCascadePolicy (precedence : List Bool) : AIF.CascadePolicy Bool where
  cascade :=
    { nodes := Set.univ
      addedByOrganise := ∅
      edges := containmentOrder chainPat
      acyclic := chainIsAcyclic
      precedence := precedence }
  nodeDecidable := fun _ => isTrue (Set.mem_univ _)

theorem candidateToCascadePolicy_cyclic_instance :
    candidateToCascadePolicy? [true, false]
      CascadeCoApplyG.cyclicCandidate = none := by
  simp [candidateToCascadePolicy?, CascadeCoApplyG.cyclicCandidate,
    twoPatternCycleIsNotAcyclic]

theorem candidateToCascadePolicy_two_pattern_instance :
    candidateToCascadePolicy? [true, false] chainCandidateEmpty =
      some (chainCascadePolicy [true, false]) := by
  simp [candidateToCascadePolicy?, chainCandidateEmpty, chainCascadePolicy,
    chainIsAcyclic]

/-- The projection forgets kernels: these candidates differ only in their
initial law and have the same projected policy. -/
theorem candidateToCascadePolicy_forgets_kernels :
    chainCandidateEmpty ≠ chainCandidateToken ∧
      candidateToCascadePolicy? [true, false] chainCandidateEmpty =
        candidateToCascadePolicy? [true, false] chainCandidateToken := by
  constructor
  · intro h
    have hm := congrArg (fun candidate => candidate.initial.mass () ∅) h
    simp [chainCandidateEmpty, chainCandidateToken, point, finiteKernel] at hm
  · simp [candidateToCascadePolicy?, chainCandidateEmpty, chainCandidateToken,
      chainIsAcyclic]

end
end DarkTower.AIF.CandidatePolicyRelations

#print axioms DarkTower.AIF.CandidatePolicyRelations.candidateToCascadePolicy_nodes
#print axioms DarkTower.AIF.CandidatePolicyRelations.candidateToCascadePolicy_edges
#print axioms DarkTower.AIF.CandidatePolicyRelations.candidateToCascadePolicy_eq_some_iff
#print axioms DarkTower.AIF.CandidatePolicyRelations.candidateToCascadePolicy_forgets_kernels
