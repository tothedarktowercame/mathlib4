import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.TermsRemainingMachine
import DarkTower.WarMachine.GOverCascades
import DarkTower.WarMachine.PeripheralCascadePolicies
import DarkTower.WarMachine.CascadeCoApplyG

/-!
# Policies, patterns, and cascades: census relations

The census choices are in `AIF.TermsRemaining`:

* `AIF.Policy U T := Fin T → U`, a length-`T` action sequence;
* `AIF.CascadePolicy P := CascadeEFE.Policy P`;
* `AIF.Pattern State Action := Holes.Pattern State Action`;
* `AIF.Cascade L := CascadeSpec.Cascade L`.

Thus `CascadeEFE.Policy`, `GOverCascades.CascadePolicy`, `Holes.Pattern`, and
`CascadeSpec.Cascade` are the census carriers, not competing definitions.

Friston et al. 2017 describes policy exactly at
`refs/friston2017.txt:225-232`:

> A generative modelP(õ, s̃, π, η) with parameters η, over outcomes, states,
> and policies π ∈ T, where π ∈ {0, . . . , K } returns a sequence of actions
> ut = π(t)

Da Costa et al. 2020 Table 2 likewise says (`refs/dacosta2020.txt:289-294`):

> Π        Set of all allowable policies; i.e., sequences of actions.
> π                                 Policy.

The census header says explicitly (`DarkTower/AIF/TermsRemaining.lean`,
“Chosen among several candidates”) that pattern and cascade are War Machine
structures rather than literature terms: “Pattern and cascade: the War
Machine's units of action and their arrangement. Carriers: `Holes.Pattern`,
`CascadeSpec.Cascade`. These are the machine's own structures; the literature
gives the policy, not the pattern.”  `GOverCascades` records Joe's ruling that
the scored policy is a cascade and the glossary's semilattice reading; the
canonical `CascadeSpec.Cascade` is a finite set of occurrences with directed
precedence and overlap, certified by an increasing rank.

`Holes.Cascade` is an older, broader carrier. The projection below retains
nodes and precedence but drops overlap and the rank certificate; a concrete
collision proves that loss. `PeripheralCascadePolicies.Cascade` has support
and meet relations absent from that older carrier; another concrete collision
shows those are real extra data. It still lacks the census cascade's library,
citation provenance, and overlap representation, so no forced census adapter
is claimed.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes

noncomputable section

/-! ## The identified carriers -/

/-- `CascadeEFE.Policy` is the census cascade-policy carrier. -/
theorem cascadeEFEPolicy_is_census {P : Type*} (π : CascadeEFE.Policy P) :
    (π : CascadePolicy P) = π := rfl

/-- `GOverCascades.CascadePolicy` is the same census carrier. -/
theorem gOverCascadesPolicy_is_census {P : Type*}
    (π : GOverCascades.CascadePolicy P) : (π : CascadePolicy P) = π := rfl

/-- `Holes.Pattern` is the census pattern carrier. -/
theorem holesPattern_is_census {S U : Type*} (p : Holes.Pattern S U) :
    (p : Pattern S U) = p := rfl

/-- `CascadeSpec.Cascade` is the census cascade carrier. -/
theorem cascadeSpec_is_census {L : CascadeSpec.Library} (c : CascadeSpec.Cascade L) :
    (c : Cascade L) = c := rfl

/-! ## The older `Holes.Cascade` projection -/

/-- Forget a census cascade's overlap and rank certificate while retaining its
occurrence nodes and directed precedence. -/
def cascadeToHoles {L : CascadeSpec.Library} (c : Cascade L) :
    Holes.Cascade (CascadeSpec.Unit L) where
  nodes := {u | u ∈ c.units}
  addedByOrganise := ∅
  edges := c.precedesRel
  acyclic := c.acyclic
  precedence := c.units.toList

/-- The projection retains node membership exactly. -/
theorem cascadeToHoles_nodes {L : CascadeSpec.Library} (c : Cascade L)
    (u : CascadeSpec.Unit L) :
    u ∈ (cascadeToHoles c).nodes ↔ u ∈ c.units := Iff.rfl

/-- The projection retains the directed precedence relation exactly. -/
theorem cascadeToHoles_edges {L : CascadeSpec.Library} (c : Cascade L)
    (a b : CascadeSpec.Unit L) :
    (cascadeToHoles c).edges a b ↔ (a, b) ∈ c.precedes := Iff.rfl

def rankWitnessLibrary : CascadeSpec.Library := {0}

def rankWitnessUnit : CascadeSpec.Unit rankWitnessLibrary where
  id := 0
  pattern := 0
  inLibrary := by simp [rankWitnessLibrary]
  readingProvenance := none

def rankZeroCascade : Cascade rankWitnessLibrary where
  units := {rankWitnessUnit}
  nonempty := by simp
  precedes := ∅
  overlap := ∅
  labelsInLibrary := by intro u hu; simpa [rankWitnessLibrary] using u.inLibrary
  precedesEndpoints := by simp
  overlapEndpoints := by simp
  rank := fun _ => 0
  precedesForward := by simp

def rankOneCascade : Cascade rankWitnessLibrary where
  units := {rankWitnessUnit}
  nonempty := by simp
  precedes := ∅
  overlap := ∅
  labelsInLibrary := by intro u hu; simpa [rankWitnessLibrary] using u.inLibrary
  precedesEndpoints := by simp
  overlapEndpoints := by simp
  rank := fun _ => 1
  precedesForward := by simp

/-- Two distinct census cascades differing in rank certificate have the same
older-cascade image: the projection is genuinely lossy. -/
theorem cascadeToHoles_rank_collision :
    rankZeroCascade ≠ rankOneCascade ∧
      cascadeToHoles rankZeroCascade = cascadeToHoles rankOneCascade := by
  constructor
  · intro h
    have hr := congrArg (fun c => c.rank rankWitnessUnit) h
    norm_num [rankZeroCascade, rankOneCascade] at hr
  · rfl

/-! ## Peripheral cascades -/

/-- The old-cascade projection of a well-formed peripheral cascade. It keeps
units and precedence, but not support or meets. -/
def peripheralToHoles (c : PeripheralCascadePolicies.Cascade)
    (h : c.WellFormed) : Holes.Cascade PeripheralCascadePolicies.Occurrence where
  nodes := {u | u ∈ c.units}
  addedByOrganise := ∅
  edges := fun a b => (a, b) ∈ c.precedes
  acyclic := by
    apply acyclic_of_increasing_rank (fun a b => (a, b) ∈ c.precedes)
      PeripheralCascadePolicies.Occurrence.id
    intro a b hab
    exact (h.2.2.2 (a, b) hab).2.2
  precedence := c.units.toList

def peripheralBare : PeripheralCascadePolicies.Cascade where
  units := {PeripheralCascadePolicies.seam}
  support := ∅
  meets := ∅
  precedes := ∅

def peripheralSupported : PeripheralCascadePolicies.Cascade where
  units := {PeripheralCascadePolicies.seam}
  support := {(PeripheralCascadePolicies.seam, PeripheralCascadePolicies.seam)}
  meets := ∅
  precedes := ∅

theorem peripheralBare_wellFormed : peripheralBare.WellFormed := by
  simp [PeripheralCascadePolicies.Cascade.WellFormed, peripheralBare]
theorem peripheralSupported_wellFormed : peripheralSupported.WellFormed := by
  simp [PeripheralCascadePolicies.Cascade.WellFormed, peripheralSupported]

/-- Support is real information lost by the old-cascade projection. -/
theorem peripheralToHoles_support_collision :
    peripheralBare ≠ peripheralSupported ∧
      peripheralToHoles peripheralBare peripheralBare_wellFormed =
        peripheralToHoles peripheralSupported peripheralSupported_wellFormed := by
  constructor
  · intro h
    have hs := congrArg PeripheralCascadePolicies.Cascade.support h
    simp [peripheralBare, peripheralSupported] at hs
  · rfl

/-! ## What a click candidate carries -/

/-- When present, a candidate's pattern family determines its containment
order; the candidate stores neither a separate list order nor a census
`CascadeSpec.Cascade`. -/
theorem candidate_patterns_determine_containment
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (candidate : CascadeCoApplyG.Candidate ι V O)
    (pat : ι → CascadeTransition.InterpretedPattern V)
    (h : candidate.patterns = some pat) :
    candidate.patterns.map Proof2.ContainmentOrder.containmentOrder =
      some (Proof2.ContainmentOrder.containmentOrder pat) := by
  rw [h]
  rfl

#print axioms cascadeEFEPolicy_is_census
#print axioms gOverCascadesPolicy_is_census
#print axioms holesPattern_is_census
#print axioms cascadeSpec_is_census
#print axioms cascadeToHoles_nodes
#print axioms cascadeToHoles_edges
#print axioms cascadeToHoles_rank_collision
#print axioms peripheralToHoles_support_collision
#print axioms candidate_patterns_determine_containment

end
end DarkTower.AIF
