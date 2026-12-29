import DarkTower.AIF.Construction
import DarkTower.WarMachine.LifecycleHoleTypes

namespace DarkTower.AIF
open DarkTower.WarMachine.LifecycleHole

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The caller supplies the three judgments. The hole indexes them without
assigning any of its fields to a corner. -/
def JointFit (tension : Hole → Finset V → Finset V → Prop)
    (ground : Hole → Finset V → Finset V → Finset V → Prop)
    (result : Hole → Finset V → Finset V → Finset V → Finset V → Prop)
    (h : Hole) (q : DoubleSquare V) : Prop :=
  q.howeverHolds.Nonempty ∧
  tension h q.ifHolds q.howeverHolds ∧
  ground h q.ifHolds q.howeverHolds q.becauseHolds ∧
  result h q.ifHolds q.howeverHolds q.becauseHolds q.thenYields

theorem not_jointFit_of_empty {tension ground result} {h : Hole} {q : DoubleSquare V}
    (empty : q.howeverHolds = ∅) : ¬ JointFit tension ground result h q := by
  intro fit
  exact Finset.not_nonempty_empty (empty ▸ fit.1)

theorem construction_not_jointFit {tension ground result} (h : Hole) (b : Bool) :
    ¬ JointFit tension ground result h (ConstructionExample.squares b) :=
  not_jointFit_of_empty rfl

theorem both_construction_squares {tension ground result} (h : Hole) :
    ¬ JointFit tension ground result h (ConstructionExample.squares false) ∧
    ¬ JointFit tension ground result h (ConstructionExample.squares true) :=
  ⟨construction_not_jointFit h false, construction_not_jointFit h true⟩

namespace JointFitExample

/-- A synthetic example. Two jobs request the same time slot on a single press.
The shared constraint is exclusive use, and the proposed result is a schedule
with separate slots. The hole is an independent example index. -/
inductive Fact
  | firstRequest | secondRequest | exclusivePress | separateSlots
  deriving DecidableEq, Fintype

open Fact

def hole : Hole :=
  ⟨"example", ⟨⟨⟨"example", "example"⟩, "example", "example"⟩, ⟨0, 1⟩⟩, .operator, .untyped⟩

def square : DoubleSquare Fact where
  ifHolds := {firstRequest}
  howeverHolds := {secondRequest}
  becauseHolds := {exclusivePress}
  thenYields := {separateSlots}
  spoiledBy := ∅
  inEffect := 1
  inEffect_nonneg := zero_le_one
  inEffect_le_one := le_rfl

def tension (_ : Hole) (i w : Finset Fact) : Prop :=
  i = {firstRequest} ∧ w = {secondRequest}

def ground (_ : Hole) (i w g : Finset Fact) : Prop :=
  firstRequest ∈ i ∧ secondRequest ∈ w ∧ g = {exclusivePress}

def result (_ : Hole) (i w g r : Finset Fact) : Prop :=
  firstRequest ∈ i ∧ secondRequest ∈ w ∧ exclusivePress ∈ g ∧ r = {separateSlots}

theorem accepted : JointFit tension ground result hole square := by
  simp [JointFit, square, tension, ground, result]

/-- The same particulars and the same ground and result, with tension denied. -/
def denied (_ : Hole) (_ _ : Finset Fact) : Prop := False

theorem nonempty_not_sufficient :
    square.howeverHolds.Nonempty ∧
    ¬ denied hole square.ifHolds square.howeverHolds ∧
    ground hole square.ifHolds square.howeverHolds square.becauseHolds ∧
    result hole square.ifHolds square.howeverHolds square.becauseHolds square.thenYields ∧
    ¬ JointFit denied ground result hole square :=
  ⟨accepted.1, id, accepted.2.2.1, accepted.2.2.2, fun fit => fit.2.1⟩

end JointFitExample
end DarkTower.AIF
