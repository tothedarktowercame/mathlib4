import DarkTower.AIF.HoleJointFit

namespace DarkTower.AIF
open DarkTower.WarMachine.LifecycleHole
open Cascade.CascadeTransition

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every fact in the current context has a citation ID. -/
structure Context (V : Type*) where
  holds : Finset V
  cite : ∀ v, v ∈ holds → String

variable {tension : Hole → Finset V → Finset V → Prop}
    {ground : Hole → Finset V → Finset V → Finset V → Prop}
    {result : Hole → Finset V → Finset V → Finset V → Finset V → Prop}
    {h : Hole} {ctx : Context V} {want : Finset V} {q : DoubleSquare V}

/-- Reading B. Only THEN answers the hole. Exact equality rules out both
missing requested facts and extra outputs attributed to the same hole. -/
def HoleFit (ctx : Context V) (want : Finset V) (q : DoubleSquare V)
    (tension : Hole → Finset V → Finset V → Prop)
    (ground : Hole → Finset V → Finset V → Finset V → Prop)
    (result : Hole → Finset V → Finset V → Finset V → Finset V → Prop)
    (h : Hole) : Prop :=
  q.ifHolds ⊆ ctx.holds ∧ q.howeverHolds ⊆ ctx.holds ∧ q.becauseHolds ⊆ ctx.holds ∧
  q.thenYields = want ∧ ¬ want ⊆ ctx.holds ∧ JointFit tension ground result h q

theorem HoleFit.joint (fit : HoleFit ctx want q tension ground result h) :
    JointFit tension ground result h q := fit.2.2.2.2.2

theorem HoleFit.guard (fit : HoleFit ctx want q tension ground result h)
    (clear : Disjoint q.spoiledBy ctx.holds) : guard q.applied ctx.holds := by
  obtain ⟨hi, hw, hg, he, missing, _⟩ := fit
  rw [← he] at missing
  exact ⟨Finset.union_subset (Finset.union_subset hi hw) hg, clear, missing⟩

/-- The successful branch of the applied kernel, with citations for new facts. -/
def Context.after (ctx : Context V) (q : DoubleSquare V) (newId : V → String) : Context V where
  holds := ctx.holds ∪ q.applied.produces
  cite v _ := if hv : v ∈ ctx.holds then ctx.cite v hv else newId v

theorem HoleFit.success (fit : HoleFit ctx want q tension ground result h) (newId : V → String) :
    patternKernel q.applied ctx.holds (ctx.after q newId).holds = q.inEffect ∧
    want ⊆ (ctx.after q newId).holds ∧
    ¬ HoleFit (ctx.after q newId) want q tension ground result h := by
  have reached : want ⊆ (ctx.after q newId).holds := by
    rw [← fit.2.2.2.1]
    exact Finset.subset_union_right
  have changed : (ctx.after q newId).holds ≠ ctx.holds :=
    fun e => fit.2.2.2.2.1 (e ▸ reached)
  refine ⟨?_, reached, fun again => again.2.2.2.2.1 reached⟩
  unfold patternKernel
  rw [if_pos (show (ctx.after q newId).holds = ctx.holds ∪ q.applied.produces from rfl),
    if_neg changed, add_zero]
  rfl

end

namespace HoleSquareExample

/-- Synthetic particulars for one-authority-per-question. The count of
ingested and marked missions belongs to the done-test, outside the square. -/
inductive Fact
  | twoAnswers | copyTrusted | copiedList | readsOwnerList | manualSync
  deriving DecidableEq, Fintype

open Fact

def hole : Hole :=
  ⟨"highlighter", ⟨⟨⟨"example", "example"⟩, "example", "example"⟩, ⟨0, 1⟩⟩,
    .operator, .typed "every ingested mission is in what the highlighter reads"⟩

def want : Finset Fact := {readsOwnerList}

def ctx : Context Fact where
  holds := {twoAnswers, copyTrusted, copiedList}
  cite v _ := match v with
    | twoAnswers => "MAP:two-places"
    | copyTrusted => "MAP:second-copy"
    | _ => "MAP:copied-list"

def square : DoubleSquare Fact where
  ifHolds := {twoAnswers}
  howeverHolds := {copyTrusted}
  becauseHolds := {copiedList}
  thenYields := {readsOwnerList}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := zero_le_one
  inEffect_le_one := le_rfl

def tension (_ : Hole) (i w : Finset Fact) : Prop :=
  i = {twoAnswers} ∧ w = {copyTrusted}

def ground (_ : Hole) (i w g : Finset Fact) : Prop :=
  twoAnswers ∈ i ∧ copyTrusted ∈ w ∧ g = {copiedList}

/-- One owner per fact, with the reader asking the owner's list. -/
def result (_ : Hole) (i w g r : Finset Fact) : Prop :=
  twoAnswers ∈ i ∧ copyTrusted ∈ w ∧ copiedList ∈ g ∧ r = {readsOwnerList}

theorem accepted : HoleFit ctx want square tension ground result hole := by
  refine ⟨by decide, by decide, by decide, rfl, by decide, ?_⟩
  simp [JointFit, square, tension, ground, result]

theorem enabled : guard square.applied ctx.holds :=
  accepted.guard (by simp [square])

def filled := ctx.after square (fun _ => "example:owner-list")

theorem realised : patternKernel square.applied ctx.holds filled.holds = 1 ∧
    want ⊆ filled.holds ∧ ¬ HoleFit filled want square tension ground result hole :=
  accepted.success _

def missing : Context Fact where
  holds := {twoAnswers, copyTrusted}
  cite v hv := ctx.cite v ((show {twoAnswers, copyTrusted} ⊆ ctx.holds by decide) hv)

theorem missing_ground : ¬ HoleFit missing want square tension ground result hole := by
  intro fit
  have hc := fit.2.2.1 (show copiedList ∈ square.becauseHolds by simp [square])
  simp [missing] at hc

def disputed : DoubleSquare Fact := { square with thenYields := {manualSync} }

theorem disputed_result (judge : Hole → Finset Fact → Finset Fact → Finset Fact → Finset Fact → Prop) :
    ¬ HoleFit ctx want disputed tension ground judge hole := by
  intro fit
  have he := fit.2.2.2.1
  simp [disputed, want] at he

theorem already_realised : ¬ HoleFit filled want square tension ground result hole :=
  realised.2.2

def haveVsWant : DoubleSquare Fact := { square with howeverHolds := ∅, becauseHolds := ∅ }

theorem no_tension (judge : Hole → Finset Fact → Finset Fact → Prop) :
    ¬ HoleFit ctx want haveVsWant judge ground result hole :=
  fun fit => not_jointFit_of_empty rfl fit.joint

end HoleSquareExample
end DarkTower.AIF
