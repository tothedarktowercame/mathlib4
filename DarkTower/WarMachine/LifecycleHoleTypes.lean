import DarkTower.WarMachine.LiveField

namespace DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LiveField

abbrev Identity := String

structure MissionReading where
  source : SourcePin
  contentHash : String
  receiptHash : String
  deriving DecidableEq, Repr

def MissionReading.FreshFor (r : MissionReading) (live : SourcePin) : Prop :=
  r.source = live ∧ r.contentHash = live.sha256

inductive Resolver where | operator | agent (identity : Identity)
  deriving DecidableEq, Repr

/-- A half-open citation into the pinned mission reading. -/
structure ReadingSpan where
  startByte : Nat
  endByte : Nat
  deriving DecidableEq, Repr

end DarkTower.WarMachine.LifecycleTurn

namespace DarkTower.WarMachine.LifecycleHole

open DarkTower.WarMachine.LifecycleTurn

abbrev HoleId := String
abbrev HoleStatement := String

structure HolePlace where
  reading : MissionReading
  span : ReadingSpan
  deriving DecidableEq, Repr

inductive HoleTyping where
  | untyped
  | typed (statement : HoleStatement)
  | filled (statement : HoleStatement)
  deriving DecidableEq, Repr

/-- The place, identity and routing information are not a fill claim. -/
structure Hole where
  id : HoleId
  place : HolePlace
  resolver : Resolver
  typing : HoleTyping
  deriving DecidableEq, Repr

def Hole.fillClaim (h : Hole) : Option HoleStatement :=
  match h.typing with
  | .typed statement => some statement
  | _ => none

end DarkTower.WarMachine.LifecycleHole
