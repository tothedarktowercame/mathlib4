import DarkTower.AIF.SelectThenAct
import DarkTower.WarMachine.FittedSquarePattern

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
2026-10-16, 2026-12-05, 2026-12-12; `WarMachine.FittedSquarePattern`, which
gives the sources for a pattern as a blend and for joins as output-to-input
identification):

* an **action** is a design pattern fitted to the work, a **double square**
  (`DoubleSquare`): each of the pattern's four parts paired with the
  particulars it is fitted to. IF and HOWEVER are two conditions that both
  hold; BECAUSE is the ground; THEN is what the pattern yields;
* a square can be applied when the particulars of its IF, HOWEVER and BECAUSE
  are present (`DoubleSquare.applied`, through the existing
  `CascadeTransition.guard`); applying it adds its THEN's particulars with the
  chance that its ground is in effect. This is the transition `B` of the
  action (`squareModel`), built from the existing `CascadeTransition` kernel;
* a **meeting** (`Meets`) is the THEN of one square supplying a particular to
  the IF, the HOWEVER or the BECAUSE of another. There is no meeting of one
  ground with another: the type `Corner` has no case for it;
* a sequence of squares is a **cascade** from a situation (`IsCascade`) when,
  at each step, every particular the square needs is supplied by the
  situation or by the THEN of an earlier square in the sequence;
* **the allowable policies are the cascades**: the habit gives weight 0 to a
  sequence that is not a cascade (`cascadeHabit`), so its posterior mass is 0
  (`policyPosterior_of_not_cascade`). The list of candidates is not written
  down anywhere: it is whatever joins, from this situation, with these
  squares.

"Do nothing" (`none`) is an action, so a cascade may stop before the trial
ends.

## What is proved

* Where a square's ground needs nothing, its applied pattern is the one
  `FittedSquarePattern` already defines (`applied_eq_fitted`).
* **Every corner is filled from the situation or from a meeting**
  (`corner_source`): in a cascade, each particular a square needs is in the
  situation or is yielded by an earlier square.
* Cascades are built one step at a time: a sequence is a cascade exactly when
  each of its steps is supplied by what came before (`isCascade_iff_steps`,
  by definition), and what is available never shrinks (`available_mono`).
* Doing nothing throughout is a cascade (`isCascade_none`), so the set of
  candidates is never empty.
* A sequence that is not a cascade has posterior mass 0
  (`policyPosterior_of_not_cascade`).
* A worked case at the end: of two orders of two squares, one is a cascade
  and the other is not, and the difference follows from the squares
  (`ConstructionExample`).
* The same definitions serve any library and any situation: nothing in this
  module mentions task selection or task execution.

## What this module does not claim

* Nothing here is about the War Machine's code or records.
* **The ground's particulars are treated as needed, like those of IF and
  HOWEVER** (a square whose BECAUSE names an absent particular cannot be
  applied). `FittedSquarePattern` left open what a ground contributes beyond
  its chance; this is a choice made here (claude-15, 2026-12-13) and awaits
  Joe's reading.
* Sameness of particulars is identity: two corners meet on *the same*
  particular. A meeting of two particulars *judged to correspond*, with the
  judgement recorded, is not stated.
* How a pattern from a library is fitted to particulars (which particulars,
  and who judges the fit) is not stated: a `DoubleSquare` is already fitted.
* Where a tension comes from (another square or the situation) and a
  pattern's free parameters are not stated.
* How the search over cascades is carried out, and when it stops, are not
  stated. The posterior is defined over all sequences of the trial's length;
  a bounded search approximates it.
* `IsCascade` reads availability as if every earlier square had yielded. The
  chance that it did not is carried by the transition, not by `IsCascade`.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.FittedSquarePattern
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
    q.applied = FittedSquarePattern.applied q.fitted := by
  simp [applied, FittedSquarePattern.applied, fitted, needs, h]

/-- A square can be applied exactly when its IF, HOWEVER and ground are
present, nothing that spoils it is present, and its THEN is not already
achieved. -/
theorem guard_applied_iff (q : DoubleSquare V) (s : Finset V) :
    CascadeTransition.guard q.applied s ↔
      q.needs ⊆ s ∧ Disjoint q.spoiledBy s ∧ ¬ q.thenYields ⊆ s := Iff.rfl

end DoubleSquare

/-! ## Meetings and cascades -/

section Cascade

variable {ι : Type*} (sq : ι → DoubleSquare V)

/-- Square `a` meets square `b` at corner `c`: the THEN of `a` yields a
particular that `c` of `b` needs. -/
def Meets (a b : ι) (c : Corner) : Prop :=
  a ≠ b ∧ ((sq a).thenYields ∩ (sq b).corner c).Nonempty

/-- What an action yields: a square's THEN, or nothing for "do nothing". -/
def yieldOf : Option ι → Finset V
  | some i => (sq i).thenYields
  | none => ∅

/-- What an action needs: a square's needs, or nothing for "do nothing". -/
def needOf : Option ι → Finset V
  | some i => (sq i).needs
  | none => ∅

variable {T : ℕ}

/-- The particulars available before step `k`: the situation, and the THEN
of every earlier square in the sequence. -/
def available (s₀ : Finset V) (π : Policy (Option ι) T) (k : ℕ) : Finset V :=
  s₀ ∪ (Finset.univ.filter fun j : Fin T => j.val < k).biUnion fun j => yieldOf sq (π j)

/-- **A cascade from the situation `s₀`**: at each step, everything the
square needs is supplied by the situation or by an earlier square's THEN. -/
def IsCascade (s₀ : Finset V) (π : Policy (Option ι) T) : Prop :=
  ∀ k : Fin T, needOf sq (π k) ⊆ available sq s₀ π k.val

/-- A sequence is a cascade exactly when each step is supplied by what came
before: cascades are built one step at a time. -/
theorem isCascade_iff_steps (s₀ : Finset V) (π : Policy (Option ι) T) :
    IsCascade sq s₀ π ↔ ∀ k : Fin T, needOf sq (π k) ⊆ available sq s₀ π k.val := Iff.rfl

/-- What is available never shrinks as the cascade grows. -/
theorem available_mono (s₀ : Finset V) (π : Policy (Option ι) T) {k k' : ℕ}
    (h : k ≤ k') : available sq s₀ π k ⊆ available sq s₀ π k' := by
  unfold available
  apply Finset.union_subset_union_right
  apply Finset.biUnion_subset_biUnion_of_subset_left
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

/-- Doing nothing throughout is a cascade. -/
theorem isCascade_none (s₀ : Finset V) : IsCascade sq s₀ (fun _ : Fin T => (none : Option ι)) := by
  intro k
  simp [needOf]

/-- **Every corner is filled from the situation or from a meeting.** In a
cascade, each particular at each receiving corner of each square is in the
situation, or is yielded by the THEN of an earlier square in the sequence. -/
theorem corner_source (s₀ : Finset V) (π : Policy (Option ι) T)
    (h : IsCascade sq s₀ π) (k : Fin T) (i : ι) (hi : π k = some i) (c : Corner)
    (t : V) (ht : t ∈ (sq i).corner c) :
    t ∈ s₀ ∨ ∃ j : Fin T, j.val < k.val ∧ ∃ i', π j = some i' ∧ t ∈ (sq i').thenYields := by
  have hk := h k
  rw [hi] at hk
  have hmem := hk ((sq i).corner_subset_needs c ht)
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

/-- The transition of one action: the existing kernel of the applied square
(it yields with the chance its ground is in effect, when it can be applied;
otherwise nothing changes), and no change for "do nothing". -/
noncomputable def squareKernel : Option ι → Finset V → Finset V → ℝ
  | some i => cascadeKernel [(sq i).applied]
  | none => cascadeKernel []

variable {O : Type*} [Fintype O] [DecidableEq O]

/-- The forward model whose hidden state is the set of particulars present
and whose actions are the squares: the "actions and transitions" slot of the
abstract model, filled by the pattern formalism. The observation model and
the starting belief are supplied. -/
noncomputable def squareModel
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

/-- The habit that admits only cascades: a sequence that is not a cascade
from `s₀` has weight 0. What the record shows about how work was done before
stays in `E`. -/
noncomputable def cascadeHabit (E : Habit (Policy (Option ι) T)) (s₀ : Finset V) :
    Habit (Policy (Option ι) T) where
  weight := fun π => if IsCascade sq s₀ π then E.weight π else 0
  nonneg := fun π => by
    split_ifs
    · exact E.nonneg π
    · exact le_rfl

theorem cascadeHabit_of_cascade (E : Habit (Policy (Option ι) T)) (s₀ : Finset V)
    (π : Policy (Option ι) T) (h : IsCascade sq s₀ π) :
    (cascadeHabit sq E s₀).weight π = E.weight π := by
  simp [cascadeHabit, h]

/-- A sequence that is not a cascade has weight 0 in the posterior, whatever
its `F` and `G`. -/
theorem extendedPolicyWeight_of_not_cascade (E : Habit (Policy (Option ι) T))
    (s₀ : Finset V) (β : PolicyTemperature) (F G : Policy (Option ι) T → EReal)
    (π : Policy (Option ι) T) (h : ¬ IsCascade sq s₀ π) :
    extendedPolicyWeight β (cascadeHabit sq E s₀) F G π = 0 := by
  simp [extendedPolicyWeight, cascadeHabit, h]

end Cascade

/-! ## In a trial: only cascades carry posterior mass -/

section InTrial

variable {ι O : Type*} [Fintype O] [DecidableEq O] [Fintype ι] {T : ℕ}
  (sq : ι → DoubleSquare V)

/-- **The allowable policies are the cascades.** In a trial whose habit is a
`cascadeHabit`, a sequence that is not a cascade has posterior mass 0 at every
step and every temperature. -/
theorem policyPosterior_of_not_cascade (x : Trial (Finset V) O (Option ι) T)
    (E : Habit (Policy (Option ι) T)) (s₀ : Finset V)
    (hE : x.gen.E = cascadeHabit sq E s₀) (o : ℕ → O) (β : PolicyTemperature) (t : ℕ)
    (π : Policy (Option ι) T) (h : ¬ IsCascade sq s₀ π) :
    x.policyPosterior o β t π = 0 := by
  unfold Trial.policyPosterior extendedPolicyPosterior
  rw [hE, extendedPolicyWeight_of_not_cascade sq E s₀ β _ _ π h, ENNReal.zero_div]

end InTrial

/-! ## A worked case: order follows from what each square needs

Two particulars and two squares. The first square needs nothing and yields
particular 0. The second has particular 0 in its IF and yields particular 1.
From the empty situation, "first, then second" is a cascade and the first
meets the second at its IF; "second, then first" is not a cascade. Nobody
listed which order is allowed. -/

namespace ConstructionExample

/-- Needs nothing; yields particular 0. -/
def first : DoubleSquare (Fin 2) where
  ifHolds := ∅
  howeverHolds := ∅
  becauseHolds := ∅
  thenYields := {0}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := zero_le_one
  inEffect_le_one := le_rfl

/-- Has particular 0 in its IF; yields particular 1. -/
def second : DoubleSquare (Fin 2) where
  ifHolds := {0}
  howeverHolds := ∅
  becauseHolds := ∅
  thenYields := {1}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := zero_le_one
  inEffect_le_one := le_rfl

/-- The library: `false` is the first square, `true` the second. -/
def squares : Bool → DoubleSquare (Fin 2)
  | false => first
  | true => second

theorem first_meets_second : Meets squares false true .condition := by
  refine ⟨by decide, ⟨0, ?_⟩⟩
  simp [squares, first, second, DoubleSquare.corner]

/-- First, then second: a cascade from the empty situation. -/
theorem forward_isCascade :
    IsCascade squares ∅ (fun k : Fin 2 => if k = 0 then some false else some true) := by
  intro k
  fin_cases k
  · simp [needOf, squares, first, DoubleSquare.needs]
  · intro t ht
    simp only [needOf, squares, second, DoubleSquare.needs] at ht
    simp only [available, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    right
    refine ⟨0, by simp, ?_⟩
    simpa [yieldOf, squares, first] using ht

/-- Second, then first: not a cascade from the empty situation. -/
theorem backward_not_isCascade :
    ¬ IsCascade squares ∅ (fun k : Fin 2 => if k = 0 then some true else some false) := by
  intro h
  have h0 := h 0
  have : (0 : Fin 2) ∈ needOf squares (some true) := by
    simp [needOf, squares, second, DoubleSquare.needs]
  have hmem := h0 (by simpa using this)
  simp [available] at hmem

end ConstructionExample

end DarkTower.AIF
