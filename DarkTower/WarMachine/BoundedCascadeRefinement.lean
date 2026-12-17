import DarkTower.WarMachine.WantChoice

/-!
# Bounded cascade refinement after an unresolved choice

This is a **War Machine adapter contract**, not active inference per se.
`WantChoice` correctly proves that equal minimum expected free energy gives no
strictly most-likely policy.  It does not follow that the machine should stop.
The WM constructs policies as pattern cascades, so an unresolved posterior is
an observation for the construction process: while construction budget remains,
the next operation is refinement of the candidate family, followed by another
ordinary AIF evaluation.

A refinement may extend, replace, split, or reconnect a cascade, but a lower G
is not itself authority to change topology.  The operation must carry its
structural ground.  The runtime receipt must pin its predecessor family,
operation, ground, successor family and G decomposition; this module
deliberately does not prescribe a search heuristic.
The finite budget is an application resource bound, not a claim that the global
minimum of G has been found.
-/

namespace DarkTower.WarMachine.BoundedCascadeRefinement

open DarkTower.WarMachine.WantChoice

/-- WM-specific structural operations which may construct a more discerning
candidate family. -/
inductive RefinementKind
  | extend | replace | split | reconnect
  deriving DecidableEq, Repr

/-- Evidence that connects a structural edit to the structure it changes. -/
inductive StructuralGround
  | sameRowSubstitution
  | sharedRow
  | sharedPattern
  | atomicFamilyPartition
  deriving DecidableEq, Repr

/-- The WM adapter's jurisdiction rule for structural changes.  In particular,
two unrelated cascades may not be reconnected merely because their combined
novelty credit lowers G. -/
def Grounds : RefinementKind → StructuralGround → Prop
  | .extend, .sharedRow | .extend, .sharedPattern => True
  | .replace, .sameRowSubstitution => True
  | .split, .atomicFamilyPartition => True
  | .reconnect, .sharedRow | .reconnect, .sharedPattern => True
  | _, _ => False

/-- The replay-visible shape of one WM refinement.  The identifiers are
content digests in the runtime adapter; Lean keeps them abstract because their
hash algorithm is substrate-specific.  Keeping both G decompositions prevents
the receipt from degenerating into an unexplained winner label. -/
structure RefinementReceipt (ι γ : Type*) where
  predecessor : ι
  predecessorG : γ
  operation : RefinementKind
  ground : StructuralGround
  candidate : ι
  candidateG : γ
  successor : ι
  deriving DecidableEq, Repr

/-- A discriminating observation is a separate, checked structure-learning
act.  Its producer receipt is abstract here and content-bound by the runtime
adapter. -/
structure ObservationReceipt (ι ρ : Type*) where
  pattern : ι
  outcomeStood : Bool
  producerReceipt : ρ
  deriving DecidableEq, Repr

/-- The state visible at one construction/evaluation boundary. -/
structure State (ι : Type*) where
  candidates : Finset ι
  budgetRemaining : Nat
  observationBudgetRemaining : Nat := 0

/-- What the adapter may do after evaluating the current candidate family. -/
inductive Next (ι : Type*)
  | select (policy : ι)
  | refine (kind : RefinementKind) (ground : StructuralGround)
  | observe (pattern : ι)
  | exhausted
  | noLegalRefinement
  deriving DecidableEq, Repr

/-- A legal WM controller decision. A strict winner is selected. A tied menu
with budget remaining must be refined; it cannot be reported as exhausted.
With no budget, the honest result is exhaustion rather than an arbitrary
winner. `noLegalRefinement` is permitted only when the construction layer has
separately witnessed that no admitted structural rewrite applies. -/
def LegalNext {ι : Type*} (G : ι → ℝ) (s : State ι) (next : Next ι) : Prop :=
  match next with
  | .select p => IsChosen G s.candidates p
  | .refine kind ground =>
      IsTie G s.candidates ∧ 0 < s.budgetRemaining ∧ Grounds kind ground
  | .observe _ => IsTie G s.candidates ∧ 0 < s.observationBudgetRemaining
  | .exhausted => IsTie G s.candidates ∧ s.budgetRemaining = 0
  | .noLegalRefinement => IsTie G s.candidates

/-- A tie with construction budget cannot legally terminate as exhausted. -/
theorem tie_with_budget_not_exhausted {ι : Type*} {G : ι → ℝ} {s : State ι}
    (_ht : IsTie G s.candidates) (hb : 0 < s.budgetRemaining) :
    ¬ LegalNext G s (.exhausted : Next ι) := by
  intro h
  exact Nat.ne_of_gt hb h.2

/-- A tie with budget admits a refinement step, independently of which
evidence-backed structural operator the WM construction policy chooses. -/
theorem tie_with_budget_refines_when_grounded {ι : Type*} {G : ι → ℝ} {s : State ι}
    (ht : IsTie G s.candidates) (hb : 0 < s.budgetRemaining)
    (kind : RefinementKind) (ground : StructuralGround) (hg : Grounds kind ground) :
    LegalNext G s (.refine kind ground) :=
  ⟨ht, hb, hg⟩

/-- The novelty-gaming move exposed by the retained 0.404 tie is forbidden:
an unrelated reconnect has no typed structural ground. -/
theorem reconnect_without_shared_structure_is_not_grounded :
    ¬ Grounds .reconnect .sameRowSubstitution := by
  simp [Grounds]

/-- Asking for evidence is legal on a tie only under its own declared budget;
it is not a structural refinement and does not consume refinement budget. -/
theorem tie_with_observation_budget_observes {ι : Type*} {G : ι → ℝ} {s : State ι}
    (ht : IsTie G s.candidates) (hb : 0 < s.observationBudgetRemaining)
    (pattern : ι) : LegalNext G s (.observe pattern) :=
  ⟨ht, hb⟩

/-- Refinement consumes one unit of the declared construction budget. -/
def consume {ι : Type*} (s : State ι) (successor : Finset ι) : State ι :=
  { candidates := successor
    budgetRemaining := s.budgetRemaining - 1
    observationBudgetRemaining := s.observationBudgetRemaining }

theorem consume_decreases {ι : Type*} (s : State ι) (successor : Finset ι)
    (hb : 0 < s.budgetRemaining) :
    (consume s successor).budgetRemaining < s.budgetRemaining := by
  simp [consume]
  omega

/-- The adapter's four live construction moves exhaust the declared operation
vocabulary.  This says nothing about which move is best: that remains an
ordinary rescore under G. -/
theorem refinementKind_complete (k : RefinementKind) :
    k = .extend ∨ k = .replace ∨ k = .split ∨ k = .reconnect := by
  cases k <;> simp

end DarkTower.WarMachine.BoundedCascadeRefinement
