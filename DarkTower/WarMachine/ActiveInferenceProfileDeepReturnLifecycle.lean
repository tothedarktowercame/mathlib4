import DarkTower.WarMachine.ActiveInferenceProfileDeepReturn
import DarkTower.WarMachine.LifecycleTurn

/-!
# Lifecycle request adapter for a deep-profile return

This file is deliberately above both the profile and lifecycle layers.  It
turns every considered coherent unit into a named, hole-specific local action
and proves the resulting `OperatorReturnRequest` satisfies
`OperatorReturnValid`.  The profile module therefore does not import the
lifecycle request type downward.
-/

namespace DarkTower.WarMachine

open LifecycleHole
open LifecycleTurn
open ActiveInferenceProfileDeep

universe u

variable {I : Type u} [DecidableEq I]

def unitConsideredAction (hole : Hole) (render : Finset I → String)
    (reason : String) (unit : Finset I) : ConsideredLocalAction where
  holeId := hole.id
  action := render unit
  insufficientReason := reason

def deepReturnRequest (reading : MissionReading) (question : String)
    (spans : List ReadingSpan) (render : Finset I → String) (reason : String)
    (r : DeepReturnRecord (I := I) Hole) : OperatorReturnRequest where
  question := question
  readingHash := reading.contentHash
  citedSpans := spans
  ground := .localStepsInsufficient
    (r.consideredUnits.map (unitConsideredAction r.hole render reason))

theorem deepReturnRequest_valid (reading : MissionReading) (question : String)
    (spans : List ReadingSpan) (render : Finset I → String) (reason : String)
    (hq : question ≠ "") (hspans : spans ≠ [])
    (hwell : ∀ span ∈ spans, span.startByte < span.endByte)
    (hrender : ∀ unit, render unit ≠ "") (hreason : reason ≠ "")
    (r : DeepReturnRecord (I := I) Hole) :
    OperatorReturnValid reading r.hole
      (deepReturnRequest reading question spans render reason r) := by
  refine ⟨hq, rfl, hspans, hwell, ?_⟩
  constructor
  · simpa using r.considered_nonempty
  · intro item hitem
    simp only [deepReturnRequest, List.mem_map] at hitem
    rcases hitem with ⟨unit, _, rfl⟩
    exact ⟨rfl, hrender unit, hreason⟩

/-- The actual lifecycle adapter.  `decode` is evidence that the textual
action names in the lifecycle request retain, rather than erase, the coherent
units from the profile record. -/
def lifecycleReturnAdapter (reading : MissionReading) (question : String)
    (spans : List ReadingSpan) (render : Finset I → String)
    (decode : String → Finset I) (reason : String)
    (hq : question ≠ "") (hspans : spans ≠ [])
    (hwell : ∀ span ∈ spans, span.startByte < span.endByte)
    (hrender : ∀ unit, render unit ≠ "") (hreason : reason ≠ "")
    (hdecode : ∀ unit, decode (render unit) = unit) :
    DeepReturnAdapter (I := I) Hole OperatorReturnRequest where
  toEnvelope := fun r =>
    (r.hole, deepReturnRequest reading question spans render reason r)
  requestUnits := fun request =>
    match request.ground with
    | .operatorReserved => []
    | .localStepsInsufficient considered => considered.map (decode ∘ (·.action))
  valid := OperatorReturnValid reading
  maps_hole := fun _ => rfl
  maps_considered := fun r => by
    simp [deepReturnRequest, Function.comp_def, unitConsideredAction, hdecode]
  request_valid := deepReturnRequest_valid reading question spans render reason
    hq hspans hwell hrender hreason

end DarkTower.WarMachine
