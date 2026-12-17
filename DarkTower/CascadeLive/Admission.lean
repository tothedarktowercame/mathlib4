import Mathlib

/-!
# Cascade Live admission kernel

This file gives a constructive meaning to two Cascade Live rules:

* admitted missions are accessed through a named hole; and
* admitted missions serve a named benefit.

It does not claim that the running Cascade Live dispatcher already uses this
kernel.  That implementation-correspondence obligation is separate.
-/

namespace DarkTower.CascadeLive

/-- The part of the Cascade Live graph needed by the first admission laws. -/
structure Graph (Mission Hole Benefit : Type) where
  throughHole : Hole → Mission → Prop
  servesBenefit : Mission → Benefit → Prop

/--
Constructive evidence that one mission may be admitted.  There is no
constructor that omits either the access hole or the benefit.
-/
structure AdmissionEvidence {Mission Hole Benefit : Type}
    (graph : Graph Mission Hole Benefit) (mission : Mission) where
  hole : Hole
  accessed : graph.throughHole hole mission
  benefit : Benefit
  serves : graph.servesBenefit mission benefit

/-- An admission retains the evidence that licensed it. -/
structure Admission {Mission Hole Benefit : Type}
    (graph : Graph Mission Hole Benefit) where
  mission : Mission
  evidence : AdmissionEvidence graph mission

theorem admitted_through_hole {Mission Hole Benefit : Type}
    {graph : Graph Mission Hole Benefit} (admission : Admission graph) :
    ∃ hole, graph.throughHole hole admission.mission :=
  ⟨admission.evidence.hole, admission.evidence.accessed⟩

theorem admitted_serves_benefit {Mission Hole Benefit : Type}
    {graph : Graph Mission Hole Benefit} (admission : Admission graph) :
    ∃ benefit, graph.servesBenefit admission.mission benefit :=
  ⟨admission.evidence.benefit, admission.evidence.serves⟩

theorem no_admission_without_hole {Mission Hole Benefit : Type}
    {graph : Graph Mission Hole Benefit} {mission : Mission}
    (absent : ∀ hole, ¬ graph.throughHole hole mission) :
    ¬ Nonempty (AdmissionEvidence graph mission) := by
  rintro ⟨evidence⟩
  exact absent evidence.hole evidence.accessed

theorem no_admission_without_benefit {Mission Hole Benefit : Type}
    {graph : Graph Mission Hole Benefit} {mission : Mission}
    (absent : ∀ benefit, ¬ graph.servesBenefit mission benefit) :
    ¬ Nonempty (AdmissionEvidence graph mission) := by
  rintro ⟨evidence⟩
  exact absent evidence.benefit evidence.serves

/-! A finite falsifier: the bad mission has neither relation and cannot be admitted. -/

namespace Falsifier

inductive Mission where | aligned | orphan
inductive Hole where | requestedWork
inductive Benefit where | inspectableWork

def graph : Graph Mission Hole Benefit where
  throughHole
    | .requestedWork, .aligned => True
    | _, .orphan => False
  servesBenefit
    | .aligned, .inspectableWork => True
    | .orphan, _ => False

def alignedEvidence : AdmissionEvidence graph .aligned where
  hole := .requestedWork
  accessed := trivial
  benefit := .inspectableWork
  serves := trivial

example : Nonempty (AdmissionEvidence graph .aligned) := ⟨alignedEvidence⟩

example : ¬ Nonempty (AdmissionEvidence graph .orphan) := by
  apply no_admission_without_hole
  intro hole
  cases hole
  simp [graph]

example : ¬ Nonempty (AdmissionEvidence graph .orphan) := by
  apply no_admission_without_benefit
  intro benefit
  cases benefit
  simp [graph]

end Falsifier

end DarkTower.CascadeLive
