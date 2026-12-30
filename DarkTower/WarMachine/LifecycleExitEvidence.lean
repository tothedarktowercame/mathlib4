import DarkTower.WarMachine.LifecycleExitBid
import DarkTower.WarMachine.LifecycleHoleRows

/-! # Evidence for a lifecycle exit

Check the cited material required for a Met verdict. The supplied spans must come
from the mission reading. Each stage's criterion is the lifecycle document's exit
criterion for that stage, read at a pinned commit; at INSTANTIATE the mission's own
numbered completion list is supplied as well. That source is a rule of the command
(mission apparatus hole A9), not a statement of this file. This check does not judge
their substance.
-/

namespace DarkTower.WarMachine.LifecycleExitEvidence

open LifecycleExitBid (Bid)
open LifecycleExitOrder (Stage)
open LifecycleTurn (ReadingSpan)
open LifecycleHole (HoleTyping)
open LifecycleHoleRows (Row Scope)

structure Evidence where
  criteria : List String
  gap : Option String
  existing : Option ReadingSpan
  missing : Option ReadingSpan
  scope : Option ReadingSpan
  benefit : Option ReadingSpan
  demos : List (String × ReadingSpan)

def Cited (s : ReadingSpan) : Prop := s.startByte < s.endByte

def Has (s : Option ReadingSpan) : Prop := ∃ x, s = some x ∧ Cited x

-- Follow Joe's 2026-12-29 10:39Z ruling, not the earlier A9 sentence pinned at b995a10f.
def NeedsStatements (p : Stage) : Prop :=
  p = .phase .verify ∨ p = .phase .instantiate ∨ p = .phase .document

def Meets (b : Bid) (e : Evidence) (rs : List Row) : Prop :=
  e.criteria ≠ [] ∧ (∀ c ∈ e.criteria, ∃ x, (c, x) ∈ b.claims) ∧
  (NeedsStatements b.phase → ∀ r ∈ rs, r.scope = .inScope → r.hole.typing ≠ .untyped) ∧
  (b.phase = .phase .identify → e.gap = some b.construction ∧ Has e.existing ∧ Has e.missing ∧
    Has e.scope ∧ Has e.benefit) ∧
  (b.phase = .phase .instantiate →
    (∀ r ∈ rs, r.scope = .inScope → ∃ q, r.hole.typing = .filled q) ∧
    ∀ c ∈ e.criteria, ∃ x, (c, x) ∈ e.demos ∧ Cited x)

instance decidableHas (s : Option ReadingSpan) : Decidable (Has s) := by
  cases s with
  | none => exact isFalse (by simp [Has])
  | some x => exact decidable_of_iff (x.startByte < x.endByte) (by simp [Has, Cited])

-- Search just the supplied pairs, rather than all possible spans.
local instance claimDecidable (c : String) (xs : List (String × ReadingSpan)) :
    Decidable (∃ x, (c, x) ∈ xs) :=
  decidable_of_iff (∃ p ∈ xs, p.1 = c) (by
    constructor
    · rintro ⟨⟨k, x⟩, h, rfl⟩
      exact ⟨x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨(c, x), h, rfl⟩)

local instance demoDecidable (c : String) (xs : List (String × ReadingSpan)) :
    Decidable (∃ x, (c, x) ∈ xs ∧ Cited x) :=
  decidable_of_iff (∃ p ∈ xs, p.1 = c ∧ p.2.startByte < p.2.endByte) (by
    constructor
    · rintro ⟨⟨k, x⟩, h, rfl, hx⟩
      exact ⟨x, h, hx⟩
    · rintro ⟨x, h, hx⟩
      exact ⟨(c, x), h, rfl, hx⟩)

local instance filledDecidable (t : HoleTyping) : Decidable (∃ q, t = .filled q) := by
  cases t with
  | filled q => exact isTrue ⟨q, rfl⟩
  | untyped | typed _ => exact isFalse (by simp)

instance decidableMeets (b : Bid) (e : Evidence) (rs : List Row) : Decidable (Meets b e rs) := by
  unfold Meets NeedsStatements
  infer_instance

namespace Examples

open LifecycleExitBid.Examples (identifyBid)

def identifyEvidence : Evidence :=
  { criteria := ["what exists", "what is missing"]
    gap := some identifyBid.construction
    existing := some ⟨0, 22⟩
    missing := some ⟨23, 52⟩
    scope := some ⟨53, 68⟩
    benefit := some ⟨69, 92⟩
    demos := [] }

def row (scope : Scope) (typing : HoleTyping) : Row :=
  ⟨⟨"r", ⟨identifyBid.reading, ⟨93, 110⟩⟩, .agent "author", typing⟩, scope, none, none⟩

theorem identify_met : Meets identifyBid identifyEvidence [] := by decide

theorem missing_benefit :
    ¬ Meets identifyBid { identifyEvidence with benefit := none } [] := by decide

theorem missing_scope :
    ¬ Meets identifyBid { identifyEvidence with scope := none } [] := by decide

theorem empty_gap_span :
    ¬ Meets identifyBid { identifyEvidence with missing := some ⟨23, 23⟩ } [] := by decide

theorem untyped_in_scope :
    Meets identifyBid identifyEvidence [row .inScope .untyped] := by decide

theorem untyped_set_aside :
    Meets identifyBid identifyEvidence [row (.setAside "deferred") .untyped] := by decide

theorem derive_untyped :
    Meets { identifyBid with phase := .phase .derive } identifyEvidence
      [row .inScope .untyped] := by decide

def verifyBid : Bid :=
  { identifyBid with phase := .phase .verify, construction := "Constraint check",
                     claims := [("constraints", ⟨0, 22⟩)] }
def verifyEvidence : Evidence := ⟨["constraints"], none, none, none, none, none, []⟩

theorem verify_untyped_refused :
    ¬ Meets verifyBid verifyEvidence [row .inScope .untyped] := by decide
theorem verify_set_aside :
    Meets verifyBid verifyEvidence [row (.setAside "deferred") .untyped] := by decide
theorem verify_typed :
    Meets verifyBid verifyEvidence [row .inScope (.typed "Check constraints")] := by decide

def instantiateBid : Bid :=
  { identifyBid with
    phase := .phase .instantiate
    construction := "The index displays and filters exit verdicts."
    claims := [("display", ⟨0, 18⟩), ("filter", ⟨19, 45⟩)] }

def instantiateEvidence : Evidence :=
  ⟨["display", "filter"], none, none, none, none, none,
    [("display", ⟨46, 65⟩), ("filter", ⟨66, 92⟩)]⟩

theorem instantiate_met :
    Meets instantiateBid instantiateEvidence [row .inScope (.filled "Show exit verdicts")] := by decide

theorem missing_demo :
    ¬ Meets instantiateBid { instantiateEvidence with demos := [("display", ⟨46, 65⟩)] }
      [row .inScope (.filled "Show exit verdicts")] := by decide

theorem typed_not_filled :
    ¬ Meets instantiateBid instantiateEvidence [row .inScope (.typed "Show exit verdicts")] := by decide

theorem empty_criteria :
    ¬ Meets identifyBid { identifyEvidence with criteria := [] } [] := by decide

end Examples
end DarkTower.WarMachine.LifecycleExitEvidence
