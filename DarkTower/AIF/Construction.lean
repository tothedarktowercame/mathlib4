import DarkTower.AIF.SelectThenAct
import DarkTower.AIF.Cascade.FittedSquarePattern
import DarkTower.AIF.Cascade.CoApplicationKernel
import DarkTower.AIF.Cascade.ContainmentOrder

/-!
# Construction: the allowable policies are the cascades

The three modules before this one follow the literature in taking a policy to
be a sequence of actions. The literature also says the policies considered are
a chosen subset: "Π: Set of all allowable policies; i.e., sequences of
actions. Finite subset of U^T" (Da Costa et al. 2020, notation table,
`refs/dacosta2020.txt:292`), and that a policy is "a hypothesis about a way of
behaving" (Parr, Pezzulo & Friston 2022, `refs/parr2022.txt:1674–1677`). It
does not say how the subset is chosen or what the hypothesis says.

This module fills that slot with the pattern-and-cascade formalism (Joe,
2026-10-05, 2026-10-16, 2026-12-05, 2026-12-12, 2026-12-13). It builds on
three existing modules and adds no second formalism beside them:
`WarMachine.FittedSquarePattern` (a pattern fitted to the work; the sources
for a pattern as a blend and for joins as output-to-input identification),
`WarMachine.CascadeOrder` and `Proof2.CoApplicationKernel` (a cascade as an
order, applied by its enabled frontier; PROOF-2a, Clause 0).

* A **double square** (`DoubleSquare`) is a design pattern fitted to the
  work: each of its four parts paired with the particulars it is fitted to.
  IF and HOWEVER are two conditions that both hold; BECAUSE is the ground;
  THEN is what the pattern yields.
  The ground's particulars are needed like the others (Joe, 2026-12-13:
  BECAUSE "is the 'common ground' in a pattern ... we may have an abstract
  rationale for a given blend, but the causal factors that inform that
  rationale may or may not exist in any given concrete situation").
* A **meeting** (`Meets`) is the THEN of one square supplying a particular to
  the IF, the HOWEVER or the BECAUSE of another. There is no meeting of one
  ground with another: the type `Corner` has no case for it.
* A **cascade** from a situation (`IsCascade`) is a *set* of squares in which
  no particular has two makers, the meetings have no cycle, every
  particular a square needs is supplied by the situation or by another
  square's THEN, and any two squares are joined by a chain of meetings
  (Joe, 2026-12-13: cascades should be connected). The empty set counts,
  as the "do nothing" construction (Joe, 2026-12-13: "it is fine and
  appropriate to retain it"); the October module excludes it.
  **A cascade is not a sequence of actions** (Joe, 2026-10-05:
  a cascade is a semilattice, not a list; 2026-12-13: "a cascade should be
  capable of giving us many *coherent* actions and it doesn't strictly
  specify the order of their application").
* **Getting actions out.** At each moment a cascade offers the squares that
  can be applied now and are not waiting on another (`actionsNow`, the
  existing `enabledFrontier`). They are several, they cohere, and the cascade
  does not order them (`actionsNow_unordered`). They are applied together,
  each yielding with the chance that its ground is in effect (`cascadeStep`,
  the existing `coApplyKernel`).
* **The theory's policy** is recovered as "follow this cascade": at every
  step, apply what it enables then (`follow`). That is a sequence of actions
  in the literature's sense, so the turn, `F`, `G`, the posterior and learning
  of the earlier modules apply to it unchanged (`squareModel`).
* **The allowable policies are the cascades**: the habit gives weight 0 to a
  policy that does not follow a cascade from the situation (`cascadeHabit`),
  so its posterior mass is 0 (`policyPosterior_of_not_allowable`). The list of
  candidates is not written down anywhere: it is whatever joins, from this
  situation, with these squares.

## What is proved

* Where a square's ground needs nothing, its applied pattern is the one
  `FittedSquarePattern` already defines (`applied_eq_fitted`).
* Between squares of a cascade, the order the existing kernel uses is exactly
  "meets at some corner" (`cascadeOrder_iff_meets`).
* **Every corner is filled from the situation or from a meeting**
  (`corner_source`).
* What a cascade offers at a moment are squares of the cascade, each can be
  applied, and none is reached from another in the cascade's order
  (`actionsNow_subset`, `guard_of_mem_actionsNow`, `actionsNow_unordered`).
* When it offers exactly one square the step is that square's own transition;
  when it offers none, nothing changes (`cascadeStep_of_single`,
  `cascadeStep_of_none`).
* The empty set of squares is a cascade, so there is always an allowable
  policy (`isCascade_empty`, `exists_allowable`).
* A policy that does not follow a cascade has posterior mass 0
  (`policyPosterior_of_not_allowable`).
* **The third layer.** A trial that enacts a cascade takes single squares as
  its actions and admits only the sequences the cascade generates
  (`IsEnactmentOf`); a sequence the cascade does not generate has posterior
  mass 0 there (`policyPosterior_of_not_generated`). This is Moran's
  operating procedure with the choice made by the turn.
* A cascade generates sequences of single actions (`Generates`); in each, every
  corner is filled from the situation or an earlier square
  (`generated_corner_source`).
* A worked case at the end: two squares that need nothing are offered
  together (`ConstructionExample.offered_together`), and the cascade made of
  them generates two different sequences
  (`ConstructionExample.two_generated_sequences`).
* The same definitions serve any library and any situation: nothing in this
  module mentions task selection or task execution.

## What this module does not claim

* Nothing here is about the War Machine's code or records.
* No theorem here says that the sequences a cascade generates agree in their
  result, and none is sought (Joe, 2026-12-13). Choosing among them is the
  third layer (`IsEnactmentOf`). The join of that layer to the one that
  builds the cascade is `SelectThenAct`; the two are not yet put together in
  one definition here.
* Two readings of "what following a cascade does" are both present and not
  reconciled: applying together what it offers (`cascadeStep`, PROOF-2a
  Clause 0, September) and taking one generated sequence (`Generates`). The
  existing Lean shows they agree on a chain and can differ otherwise
  (`CoApplicationKernel.coApplyKernel_eq_cascadeKernel_of_chain`,
  `coApply_both` against `list_pq_zero`).
* The condition that overlapping squares have a meet
  (`CoApplicationKernel.hasRestrictedMeets`) is not part of `IsCascade` here.
* Sameness of particulars is identity: two corners meet on *the same*
  particular. A meeting of two particulars *judged to correspond*, with the
  judgement recorded, is not stated.
* How a pattern from a library is fitted to particulars is not stated: a
  `DoubleSquare` is already fitted.
* Where a tension comes from, and a pattern's free parameters, are not stated.
* A policy here follows one cascade for the whole trial. Changing cascade
  part-way is not allowable under `cascadeHabit`; whether it should be is not
  settled.
* How the search over cascades is carried out, and when it stops, are not
  stated. The posterior is defined over all candidates; a bounded search
  approximates it.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.AIF.PolicyRollout
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.Cascade.CascadeTransition
open DarkTower.AIF.Cascade.FittedSquarePattern
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The double square -/

/-- A design pattern fitted to the work: each of its four parts paired with
the particulars it is fitted to. -/
structure DoubleSquare (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The particulars the fitted IF says hold. -/
  ifHolds : Finset V
  /-- The particulars the fitted HOWEVER says hold. -/
  howeverHolds : Finset V
  /-- The particulars the fitted BECAUSE, the ground, rests on. -/
  becauseHolds : Finset V
  /-- The particulars the fitted THEN yields. -/
  thenYields : Finset V
  /-- Particulars whose presence spoils what the square yields. -/
  spoiledBy : Finset V
  /-- The chance that the ground's regularity is in effect on this work. -/
  inEffect : ℝ
  inEffect_nonneg : 0 ≤ inEffect
  inEffect_le_one : inEffect ≤ 1

/-- The three corners at which a square can receive from another square's
THEN. There is no case for THEN, and a ground is never met by a ground. -/
inductive Corner
  | condition
  | however
  | because
  deriving DecidableEq, Repr

namespace DoubleSquare

/-- The particulars at a receiving corner. -/
def corner (q : DoubleSquare V) : Corner → Finset V
  | .condition => q.ifHolds
  | .however => q.howeverHolds
  | .because => q.becauseHolds

/-- Everything the square needs present: its IF, its HOWEVER and its ground. -/
def needs (q : DoubleSquare V) : Finset V :=
  q.ifHolds ∪ q.howeverHolds ∪ q.becauseHolds

theorem corner_subset_needs (q : DoubleSquare V) (c : Corner) : q.corner c ⊆ q.needs := by
  intro t ht
  cases c <;> simp_all [corner, needs]

theorem mem_needs_iff (q : DoubleSquare V) (t : V) :
    t ∈ q.needs ↔ ∃ c : Corner, t ∈ q.corner c := by
  constructor
  · intro h
    simp only [needs, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact ⟨.condition, h⟩
    · exact ⟨.however, h⟩
    · exact ⟨.because, h⟩
  · rintro ⟨c, hc⟩
    exact q.corner_subset_needs c hc

/-- The square as the unit the existing transition consumes. -/
def applied (q : DoubleSquare V) : InterpretedPattern V where
  consumes := q.needs
  produces := q.thenYields
  forbids := q.spoiledBy
  theta := q.inEffect
  theta_nonneg := q.inEffect_nonneg
  theta_le_one := q.inEffect_le_one

/-- The square without its ground's particulars, as `FittedSquarePattern` has it. -/
def fitted (q : DoubleSquare V) : FittedSquare V where
  ifHolds := q.ifHolds
  howeverHolds := q.howeverHolds
  yields := q.thenYields
  spoiledBy := q.spoiledBy
  inEffect := q.inEffect
  inEffect_nonneg := q.inEffect_nonneg
  inEffect_le_one := q.inEffect_le_one

/-- Where the ground needs nothing, the applied pattern is the one
`FittedSquarePattern` already defines. -/
theorem applied_eq_fitted (q : DoubleSquare V) (h : q.becauseHolds = ∅) :
    q.applied = Cascade.FittedSquarePattern.applied q.fitted := by
  simp [applied, Cascade.FittedSquarePattern.applied, fitted, needs, h]

/-- A square can be applied exactly when its IF, HOWEVER and ground are
present, nothing that spoils it is present, and its THEN is not already
achieved. -/
theorem guard_applied_iff (q : DoubleSquare V) (s : Finset V) :
    Cascade.CascadeTransition.guard q.applied s ↔
      q.needs ⊆ s ∧ Disjoint q.spoiledBy s ∧ ¬ q.thenYields ⊆ s := Iff.rfl

end DoubleSquare

/-! ## Meetings and cascades -/

section Cascade

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (sq : ι → DoubleSquare V)

/-- Square `a` meets square `b` at corner `c`: the THEN of `a` yields a
particular that `c` of `b` needs. -/
def Meets (a b : ι) (c : Corner) : Prop :=
  a ≠ b ∧ ((sq a).thenYields ∩ (sq b).corner c).Nonempty

/-- A pattern that can never be applied. Squares outside a cascade are read as
this, so that a cascade is a set of squares of the library. -/
def inert : InterpretedPattern V where
  consumes := ∅
  produces := ∅
  forbids := ∅
  theta := 0
  theta_nonneg := le_rfl
  theta_le_one := zero_le_one

theorem not_guard_inert (s : Finset V) : ¬ Cascade.CascadeTransition.guard (inert : InterpretedPattern V) s := by
  simp [Cascade.CascadeTransition.guard, inert]

/-- The squares of the cascade `c`, as the existing transition reads them. -/
def memberPattern (c : Finset ι) (i : ι) : InterpretedPattern V :=
  if i ∈ c then (sq i).applied else inert

/-- The order among the squares of `c`: the containment order the existing
co-application kernel uses. -/
def cascadeOrder (c : Finset ι) : ι → ι → Prop :=
  Cascade.ContainmentOrder.containmentOrder (memberPattern sq c)

omit [Fintype ι] in
/-- Between two squares of the cascade, the order is exactly "meets at some
corner". -/
theorem cascadeOrder_iff_meets (c : Finset ι) {a b : ι} (ha : a ∈ c) (hb : b ∈ c) :
    cascadeOrder sq c a b ↔ ∃ k : Corner, Meets sq a b k := by
  unfold cascadeOrder Cascade.ContainmentOrder.containmentOrder Meets
  simp only [memberPattern, ha, hb, if_true, DoubleSquare.applied]
  constructor
  · rintro ⟨hne, t, ht⟩
    rw [Finset.mem_inter] at ht
    obtain ⟨k, hk⟩ := ((sq b).mem_needs_iff t).mp ht.2
    exact ⟨k, hne, t, Finset.mem_inter.mpr ⟨ht.1, hk⟩⟩
  · rintro ⟨k, hne, t, ht⟩
    rw [Finset.mem_inter] at ht
    exact ⟨hne, t, Finset.mem_inter.mpr ⟨ht.1, (sq b).corner_subset_needs k ht.2⟩⟩

/-- Two squares of the set are joined by a meeting, in either direction. -/
def Linked (c : Finset ι) (a b : ι) : Prop :=
  a ∈ c ∧ b ∈ c ∧ ∃ k, Meets sq a b k ∨ Meets sq b a k

/-- **A cascade from the situation `s₀`**: a set of squares of the library
such that no particular has two makers, the meetings have no cycle, every
particular a square needs is supplied by the situation or by the THEN of
another square of the set, and any two squares of the set are joined by a
chain of meetings (Joe, 2026-12-13: "I think cascades should be connected";
`ThreeHalvesBlend.Policy.verdict` calls an unconnected set a bag). A cascade
is a set with an order on it. It is not a sequence. -/
structure IsCascade (s₀ : Finset V) (c : Finset ι) : Prop where
  oneMaker : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → Disjoint (sq a).thenYields (sq b).thenYields
  acyclic : acyclicDescent (cascadeOrder sq c)
  supplied : ∀ i ∈ c, (sq i).needs ⊆ s₀ ∪ (c.erase i).biUnion fun j => (sq j).thenYields
  connected : ∀ a ∈ c, ∀ b ∈ c, Relation.ReflTransGen (Linked sq c) a b

omit [Fintype ι] in
/-- **Every corner is filled from the situation or from a meeting.** In a
cascade, each particular at each receiving corner of each square is in the
situation, or is yielded by the THEN of another square that meets it there. -/
theorem corner_source (s₀ : Finset V) (c : Finset ι) (h : IsCascade sq s₀ c)
    {i : ι} (hi : i ∈ c) (k : Corner) {t : V} (ht : t ∈ (sq i).corner k) :
    t ∈ s₀ ∨ ∃ j ∈ c, Meets sq j i k ∧ t ∈ (sq j).thenYields := by
  have hmem := h.supplied i hi ((sq i).corner_subset_needs k ht)
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase] at hmem
  rcases hmem with h0 | ⟨j, ⟨hne, hj⟩, hy⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj, ⟨hne, t, Finset.mem_inter.mpr ⟨hy, ht⟩⟩, hy⟩

omit [Fintype ι] in
/-- The empty set of squares is a cascade from any situation. -/
theorem isCascade_empty (s₀ : Finset V) : IsCascade sq s₀ (∅ : Finset ι) where
  oneMaker := fun a ha => absurd ha (Finset.notMem_empty a)
  connected := fun a ha => absurd ha (Finset.notMem_empty a)
  acyclic := by
    have key : ∀ a b, ¬ cascadeOrder sq (∅ : Finset ι) a b := by
      intro a b hab
      obtain ⟨_, t, ht⟩ := hab
      simp [memberPattern, inert] at ht
    have all : ∀ x y, ¬ Reach (cascadeOrder sq (∅ : Finset ι)) x y := by
      intro x y hxy
      induction hxy with
      | single h => exact key _ _ h
      | tail _ h _ => exact key _ _ h
    exact fun x => all x x
  supplied := fun i hi => absurd hi (Finset.notMem_empty i)

/-! ## Getting actions out of a cascade

A cascade does not say in what order its squares are applied. What it gives,
at each moment, is the set of its squares that can be applied now and are not
waiting on another: the existing `enabledFrontier`. Those are applied
together, each yielding with its own chance: the existing `coApplyKernel`
(PROOF-2a, Clause 0). So the theory's "action at each step" is recovered as:
*at this step, apply what the cascade enables now*. -/

/-- The squares of the cascade that can be applied at `s`: several coherent
actions, with no order among them. -/
noncomputable def actionsNow (c : Finset ι) (s : Finset V) : Finset ι :=
  Cascade.CoApplicationKernel.enabledFrontier (memberPattern sq c) (cascadeOrder sq c) s

/-- What the cascade offers now are squares of the cascade. -/
theorem actionsNow_subset (c : Finset ι) (s : Finset V) : actionsNow sq c s ⊆ c := by
  intro i hi
  simp only [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  by_contra hc
  have := hi.1
  simp only [memberPattern, hc, if_false] at this
  exact not_guard_inert s this

/-- Each of them can be applied: its IF, HOWEVER and ground are present,
nothing spoils it, and its THEN is not already achieved. -/
theorem guard_of_mem_actionsNow (c : Finset ι) (s : Finset V) {i : ι}
    (hi : i ∈ actionsNow sq c s) : Cascade.CascadeTransition.guard (sq i).applied s := by
  have hc := actionsNow_subset sq c s hi
  simp only [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  have := hi.1
  simpa only [memberPattern, hc, if_true] using this

/-- **The cascade does not order them**: of two squares it offers at the same
moment, neither is reached from the other in the cascade's order. -/
theorem actionsNow_unordered (c : Finset ι) (s : Finset V) {i j : ι}
    (hi : i ∈ actionsNow sq c s) (hj : j ∈ actionsNow sq c s) :
    ¬ Reach (cascadeOrder sq c) i j := by
  simp only [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi hj
  exact hi.2 j hj.1

/-- One step of following a cascade: what it enables now is applied together
(the existing co-application kernel). -/
noncomputable def cascadeStep (c : Finset ι) : Finset V → Finset V → ℝ :=
  Cascade.CoApplicationKernel.coApplyKernel (memberPattern sq c) (cascadeOrder sq c)

/-- When the cascade offers exactly one square, the step is that square's own
transition. -/
theorem cascadeStep_of_single (c : Finset ι) {s : Finset V} {i : ι}
    (h : actionsNow sq c s = {i}) (s' : Finset V) :
    cascadeStep sq c s s' = patternKernel (sq i).applied s s' := by
  have hi : i ∈ c := actionsNow_subset sq c s (by rw [h]; exact Finset.mem_singleton_self i)
  unfold cascadeStep
  rw [Cascade.CoApplicationKernel.coApplyKernel_of_singletonFrontier h]
  simp [memberPattern, hi]

/-- When the cascade offers nothing, nothing changes. -/
theorem cascadeStep_of_none (c : Finset ι) {s : Finset V}
    (h : actionsNow sq c s = ∅) (s' : Finset V) :
    cascadeStep sq c s s' = if s' = s then 1 else 0 :=
  Cascade.CoApplicationKernel.coApplyKernel_of_emptyFrontier h s'

/-! ## The action sequences a cascade generates

A cascade is a pattern language (Joe, 2026-12-13; the term is Alexander's). It
generates sequences of single actions, and they are not unique: wherever it
offers several squares at once, any of them may come next. Which sequence is
taken is a further choice, not something the cascade settles. -/

/-- What an action yields: a square's THEN, or nothing for "do nothing". -/
def yieldOf : Option ι → Finset V
  | some i => (sq i).thenYields
  | none => ∅

/-- What an action needs: a square's needs, or nothing for "do nothing". -/
def needOf : Option ι → Finset V
  | some i => (sq i).needs
  | none => ∅

/-- The particulars available before step `k` of a sequence: the situation,
and the THEN of every earlier square in it. -/
def available {T : ℕ} (s₀ : Finset V) (π : Policy (Option ι) T) (k : ℕ) : Finset V :=
  s₀ ∪ (Finset.univ.filter fun j : Fin T => j.val < k).biUnion fun j => yieldOf sq (π j)

/-- **The cascade `c` generates the sequence `π` from `s₀`**: every square in
the sequence is a square of the cascade, none is used twice, and at each step
everything the square needs is supplied by the situation or by an earlier
square's THEN. -/
structure Generates {T : ℕ} (s₀ : Finset V) (c : Finset ι) (π : Policy (Option ι) T) :
    Prop where
  member : ∀ k i, π k = some i → i ∈ c
  once : ∀ k k' i, π k = some i → π k' = some i → k = k'
  supplied : ∀ k : Fin T, needOf sq (π k) ⊆ available sq s₀ π k.val

/-! ## Generated coherent units

The single-square reading above is retained as the serial special case.  A
War Machine action can also be a coherent unit: a finite subset of the
selected cascade which is enacted together.  This is the grain at which the
co-application kernel already operates.  A policy is then a sequence of such
units; the empty unit is the no-op.
-/

/-- What a coherent unit yields together. -/
def unitYield (u : Finset ι) : Finset V := u.biUnion fun i => (sq i).thenYields

/-- What a coherent unit needs before it is enacted. -/
def unitNeed (u : Finset ι) : Finset V := u.biUnion fun i => (sq i).needs

/-- Particulars available before step `k` of a coherent-unit policy. -/
def unitAvailable {T : ℕ} (s₀ : Finset V) (π : Policy (Finset ι) T) (k : ℕ) : Finset V :=
  s₀ ∪ (Finset.univ.filter fun j : Fin T => j.val < k).biUnion fun j => unitYield sq (π j)

/-- The selected cascade generates a policy of coherent action units when
every unit comes from that cascade, no occurrence is enacted twice, and each
unit's needs are available before the whole unit is enacted.  A unit can be a
singleton, a genuine co-application, or empty (the no-op). -/
structure GeneratesUnits {T : ℕ} (s₀ : Finset V) (c : Finset ι)
    (π : Policy (Finset ι) T) : Prop where
  member : ∀ k, π k ⊆ c
  once : ∀ k k', Disjoint (π k) (π k') ∨ k = k'
  supplied : ∀ k : Fin T, unitNeed sq (π k) ⊆ unitAvailable sq s₀ π k.val
  enabled : ∀ k : Fin T, actionsNow sq (π k) (unitAvailable sq s₀ π k.val) = π k

/-- The all-no-op policy is generated by every cascade. -/
theorem generatesUnits_empty {T : ℕ} (s₀ : Finset V) (c : Finset ι) :
    GeneratesUnits sq s₀ c (fun _ : Fin T => (∅ : Finset ι)) where
  member := fun _ => Finset.empty_subset _
  once := fun _ _ => Or.inl (by simp)
  supplied := fun _ => by simp [unitNeed]
  enabled := fun k => by
    apply Finset.Subset.antisymm
    · exact actionsNow_subset sq (∅ : Finset ι)
        (unitAvailable sq s₀ (fun _ : Fin T => (∅ : Finset ι)) k.val)
    · exact Finset.empty_subset _

/-- Falsifier: a purported action unit containing an occurrence outside the
selected cascade is not generated by that cascade. -/
theorem not_generatesUnits_of_outside {T : ℕ} (s₀ : Finset V) (c : Finset ι)
    (π : Policy (Finset ι) T) (k : Fin T) (i : ι)
    (hi : i ∈ π k) (hc : i ∉ c) : ¬ GeneratesUnits sq s₀ c π := by
  intro h
  exact hc (h.member k hi)

omit [Fintype ι] [DecidableEq ι] in
/-- Every cascade generates the sequence that does nothing. -/
theorem generates_none {T : ℕ} (s₀ : Finset V) (c : Finset ι) :
    Generates sq s₀ c (fun _ : Fin T => (none : Option ι)) where
  member := fun k i h => by simp at h
  once := fun k k' i h => by simp at h
  supplied := fun k => by simp [needOf]

omit [Fintype ι] [DecidableEq ι] in
/-- In a generated sequence, each particular at each receiving corner of each
square is in the situation or was yielded by an earlier square of the
sequence. -/
theorem generated_corner_source {T : ℕ} (s₀ : Finset V) (c : Finset ι)
    (π : Policy (Option ι) T) (h : Generates sq s₀ c π) (k : Fin T) (i : ι)
    (hi : π k = some i) (corner : Corner) (t : V) (ht : t ∈ (sq i).corner corner) :
    t ∈ s₀ ∨ ∃ j : Fin T, j.val < k.val ∧ ∃ i', π j = some i' ∧ t ∈ (sq i').thenYields := by
  have hk := h.supplied k
  rw [hi] at hk
  have hmem := hk ((sq i).corner_subset_needs corner ht)
  simp only [available, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with h0 | ⟨j, hj, hy⟩
  · exact Or.inl h0
  · right
    refine ⟨j, hj, ?_⟩
    cases hπ : π j with
    | none => rw [hπ] at hy; simp [yieldOf] at hy
    | some i' => rw [hπ] at hy; exact ⟨i', rfl, hy⟩

/-! ## The model the squares give, and the habit that admits only cascades -/

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- The forward model whose hidden state is the set of particulars present,
and whose action at a step is "follow this set of squares for one step": the
"actions and transitions" slot of the abstract model, filled by the pattern
formalism. The observation model and the starting belief are supplied. -/
noncomputable def squareModel
    (A : Finset V → O → ℝ) (A_nonneg : ∀ s o, 0 ≤ A s o) (A_colsum : ∀ s, ∑ o, A s o = 1)
    (q₀ : Finset V → ℝ) (q₀_nonneg : ∀ s, 0 ≤ q₀ s) (q₀_sum : ∑ s, q₀ s = 1) :
    ForwardModel (Finset V) O (Finset ι) where
  B := cascadeStep sq
  B_nonneg := fun _ s s' =>
    Cascade.CoApplicationKernel.coApplyKernel_nonneg _ _ s s'
  B_rowsum := fun _ s =>
    Cascade.CoApplicationKernel.coApplyKernel_rowsum _ _ s
  A := A
  A_nonneg := A_nonneg
  A_colsum := A_colsum
  q₀ := q₀
  q₀_nonneg := q₀_nonneg
  q₀_sum := q₀_sum

variable {T : ℕ}

/-- The policy "follow the cascade `c`": at every step, apply what `c`
enables then. This is how a cascade is read as the theory's policy. -/
def follow (c : Finset ι) : Policy (Finset ι) T := fun _ => c

/-- A policy is allowable from `s₀` when it follows one cascade from `s₀`. -/
def Allowable (s₀ : Finset V) (π : Policy (Finset ι) T) : Prop :=
  ∃ c : Finset ι, IsCascade sq s₀ c ∧ π = follow c

omit [Fintype ι] in
/-- Following a cascade is allowable. -/
theorem allowable_follow (s₀ : Finset V) (c : Finset ι) (h : IsCascade sq s₀ c) :
    Allowable sq s₀ (follow c : Policy (Finset ι) T) := ⟨c, h, rfl⟩

omit [Fintype ι] in
/-- There is always an allowable policy. -/
theorem exists_allowable (s₀ : Finset V) : ∃ π : Policy (Finset ι) T, Allowable sq s₀ π :=
  ⟨follow ∅, allowable_follow sq s₀ ∅ (isCascade_empty sq s₀)⟩

/-- The habit that admits only cascades: a policy that does not follow a
cascade from `s₀` has weight 0. What the record shows about how work was done
before stays in `E`. -/
noncomputable def cascadeHabit (E : Habit (Policy (Finset ι) T)) (s₀ : Finset V) :
    Habit (Policy (Finset ι) T) where
  weight := fun π => if Allowable sq s₀ π then E.weight π else 0
  nonneg := fun π => by
    split_ifs
    · exact E.nonneg π
    · exact le_rfl

omit [Fintype ι] in
theorem cascadeHabit_of_allowable (E : Habit (Policy (Finset ι) T)) (s₀ : Finset V)
    (π : Policy (Finset ι) T) (h : Allowable sq s₀ π) :
    (cascadeHabit sq E s₀).weight π = E.weight π := by
  simp [cascadeHabit, h]

omit [Fintype ι] in
/-- A policy that is not allowable has weight 0 in the posterior, whatever its
`F` and `G`. -/
theorem extendedPolicyWeight_of_not_allowable (E : Habit (Policy (Finset ι) T))
    (s₀ : Finset V) (β : PolicyTemperature) (F G : Policy (Finset ι) T → EReal)
    (π : Policy (Finset ι) T) (h : ¬ Allowable sq s₀ π) :
    extendedPolicyWeight β (cascadeHabit sq E s₀) F G π = 0 := by
  simp [extendedPolicyWeight, cascadeHabit, h]

/-- **The allowable policies are the cascades.** In a trial whose habit is a
`cascadeHabit`, a policy that does not follow a cascade has posterior mass 0
at every step and every temperature. -/
theorem policyPosterior_of_not_allowable (x : Trial (Finset V) O (Finset ι) T)
    (E : Habit (Policy (Finset ι) T)) (s₀ : Finset V)
    (hE : x.gen.E = cascadeHabit sq E s₀) (o : ℕ → O) (β : PolicyTemperature) (t : ℕ)
    (π : Policy (Finset ι) T) (h : ¬ Allowable sq s₀ π) :
    x.policyPosterior o β t π = 0 := by
  unfold Trial.policyPosterior extendedPolicyPosterior
  rw [hE, extendedPolicyWeight_of_not_allowable sq E s₀ β _ _ π h, ENNReal.zero_div]

/-! ## The third layer: choosing among what the cascade generates

Moran 1971 (Architectural Record, March 1971, pp. 132–133) writes the pattern
system as an operating procedure: match the conditions against the current
object, "if one or more condition parts match ... choose one of them", apply
its action, and go back. He notes that the system "is non-deterministic" and
that the designer "can decide which pattern to apply next". Here that choice
is one more trial of the same kind: its actions are single squares, its
allowable policies are the sequences the cascade generates, and the turn
chooses among them. -/

/-- The transition of one square taken alone: the existing kernel of the
applied square, and no change for "do nothing". -/
noncomputable def squareKernel : Option ι → Finset V → Finset V → ℝ
  | some i => cascadeKernel [(sq i).applied]
  | none => cascadeKernel []

/-- The forward model for taking squares one at a time. -/
noncomputable def enactModel
    (A : Finset V → O → ℝ) (A_nonneg : ∀ s o, 0 ≤ A s o) (A_colsum : ∀ s, ∑ o, A s o = 1)
    (q₀ : Finset V → ℝ) (q₀_nonneg : ∀ s, 0 ≤ q₀ s) (q₀_sum : ∑ s, q₀ s = 1) :
    ForwardModel (Finset V) O (Option ι) where
  B := squareKernel sq
  B_nonneg := fun u s s' => by
    cases u with
    | none => exact cascadeKernel_nonneg [] s s'
    | some i => exact cascadeKernel_nonneg [(sq i).applied] s s'
  B_rowsum := fun u s => by
    cases u with
    | none => exact cascadeKernel_rowsum [] s
    | some i => exact cascadeKernel_rowsum [(sq i).applied] s
  A := A
  A_nonneg := A_nonneg
  A_colsum := A_colsum
  q₀ := q₀
  q₀_nonneg := q₀_nonneg
  q₀_sum := q₀_sum

/-- The habit that admits only the sequences the cascade `c` generates. -/
noncomputable def generatedHabit (E : Habit (Policy (Option ι) T)) (s₀ : Finset V)
    (c : Finset ι) : Habit (Policy (Option ι) T) where
  weight := fun π => if Generates sq s₀ c π then E.weight π else 0
  nonneg := fun π => by
    split_ifs
    · exact E.nonneg π
    · exact le_rfl

/-- A trial enacts the cascade `c` from `s₀` when its actions are single
squares with their own transitions and its habit admits only the sequences
`c` generates. -/
def IsEnactmentOf (x : Trial (Finset V) O (Option ι) T) (s₀ : Finset V) (c : Finset ι) :
    Prop :=
  x.gen.model.B = squareKernel sq ∧
    ∃ E : Habit (Policy (Option ι) T), x.gen.E = generatedHabit sq E s₀ c

/-- The habit that admits only coherent-unit policies generated by `c`. -/
noncomputable def generatedUnitHabit (E : Habit (Policy (Finset ι) T))
    (s₀ : Finset V) (c : Finset ι) : Habit (Policy (Finset ι) T) where
  weight := fun π => if GeneratesUnits sq s₀ c π then E.weight π else 0
  nonneg := fun π => by
    split_ifs
    · exact E.nonneg π
    · exact le_rfl

/-- A trial enacts the selected cascade at coherent-unit grain when its
transition is the existing co-application transition and its habit admits
only coherent-unit policies generated by that cascade. -/
def IsUnitEnactmentOf (x : Trial (Finset V) O (Finset ι) T)
    (s₀ : Finset V) (c : Finset ι) : Prop :=
  x.gen.model.B = cascadeStep sq ∧
    ∃ E : Habit (Policy (Finset ι) T), x.gen.E = generatedUnitHabit sq E s₀ c

omit [DecidableEq ι] in
/-- **The third layer's candidates are what the cascade generates.** In a
trial that enacts `c`, a sequence `c` does not generate has posterior mass 0
at every step and every temperature. -/
theorem policyPosterior_of_not_generated (x : Trial (Finset V) O (Option ι) T)
    (s₀ : Finset V) (c : Finset ι) (hx : IsEnactmentOf sq x s₀ c) (o : ℕ → O)
    (β : PolicyTemperature) (t : ℕ) (π : Policy (Option ι) T)
    (h : ¬ Generates sq s₀ c π) : x.policyPosterior o β t π = 0 := by
  obtain ⟨_, E, hE⟩ := hx
  unfold Trial.policyPosterior extendedPolicyPosterior
  have hw : extendedPolicyWeight β (generatedHabit sq E s₀ c)
      (fun p => x.freeEnergy o p t) (fun p => x.expectedFreeEnergy o p t) π = 0 := by
    simp [extendedPolicyWeight, generatedHabit, h]
  rw [hE, hw, ENNReal.zero_div]

end Cascade

/-! ## A worked case: two squares offered together

Two particulars and two squares, each needing nothing: one yields particular
0 and the other particular 1. From the empty situation the cascade made of
both offers both at once, and does not say which comes first. -/

namespace ConstructionExample

/-- Square `false` yields particular 0; square `true` yields particular 1.
Neither needs anything. -/
def squares (b : Bool) : DoubleSquare (Fin 2) where
  ifHolds := ∅
  howeverHolds := ∅
  becauseHolds := ∅
  thenYields := if b then {1} else {0}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := zero_le_one
  inEffect_le_one := le_rfl

theorem no_order (a b : Bool) : ¬ cascadeOrder squares Finset.univ a b := by
  rintro ⟨_, t, ht⟩
  simp [memberPattern, DoubleSquare.applied, DoubleSquare.needs, squares] at ht

theorem no_reach (a b : Bool) : ¬ Reach (cascadeOrder squares Finset.univ) a b := by
  intro h
  induction h with
  | single h => exact no_order _ _ h
  | tail _ h _ => exact no_order _ _ h

/-- Both squares are offered at the empty situation. -/
theorem offered_together (b : Bool) : b ∈ actionsNow squares Finset.univ (∅ : Finset (Fin 2)) := by
  simp only [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨?_, fun q _ => no_reach b q⟩
  cases b <;>
    simp [Cascade.CascadeTransition.guard, memberPattern, DoubleSquare.applied, DoubleSquare.needs,
      squares]

/-- "First square `false`, then square `true`." -/
def falseFirst : Policy (Option Bool) 2 := fun k => if k = 0 then some false else some true

/-- "First square `true`, then square `false`." -/
def trueFirst : Policy (Option Bool) 2 := fun k => if k = 0 then some true else some false

theorem generates_falseFirst : Generates squares (∅ : Finset (Fin 2)) Finset.univ falseFirst where
  member := fun _ _ _ => Finset.mem_univ _
  once := fun k k' i h h' => by
    fin_cases k <;> fin_cases k' <;> simp_all [falseFirst]
  supplied := fun k => by
    fin_cases k <;> simp [needOf, falseFirst, squares, DoubleSquare.needs]

theorem generates_trueFirst : Generates squares (∅ : Finset (Fin 2)) Finset.univ trueFirst where
  member := fun _ _ _ => Finset.mem_univ _
  once := fun k k' i h h' => by
    fin_cases k <;> fin_cases k' <;> simp_all [trueFirst]
  supplied := fun k => by
    fin_cases k <;> simp [needOf, trueFirst, squares, DoubleSquare.needs]

/-- **The sequences a cascade generates are not unique**: this cascade
generates two different ones. -/
theorem two_generated_sequences :
    ∃ π π' : Policy (Option Bool) 2,
      Generates squares (∅ : Finset (Fin 2)) Finset.univ π ∧
      Generates squares (∅ : Finset (Fin 2)) Finset.univ π' ∧ π ≠ π' := by
  refine ⟨falseFirst, trueFirst, generates_falseFirst, generates_trueFirst, ?_⟩
  intro h
  have := congrFun h 0
  simp [falseFirst, trueFirst] at this

end ConstructionExample

end DarkTower.AIF
