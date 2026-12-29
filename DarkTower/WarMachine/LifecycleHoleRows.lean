import DarkTower.WarMachine.LifecycleCountSlice

/-! # Mission-file rows alongside lifecycle holes

No work or availability rule reads `needs` because Joe has not settled what the Needs line means.
The table checks only that any named IDs occur in the same reading.
-/

namespace DarkTower.WarMachine.LifecycleHoleRows

open LifecycleHole (Hole)
open LifecycleTurn LifecycleCountSlice

inductive Scope where
  | inScope
  | setAside (reason : String)
  deriving DecidableEq, Repr

structure Row where
  hole : Hole
  scope : Scope
  /-- An absent line is `none`. The written line “Needs: none” is `some []`. -/
  needs : Option (List HoleId)
  belief : Option ℚ

def TableOK (s : LifecycleState) (rs : List Row) : Prop :=
  rs.map Row.hole = s.holes ∧ (s.holes.map (·.id)).Nodup ∧
  ∀ r ∈ rs, r.hole.place.reading = s.reading ∧
    (∀ ids, r.needs = some ids → ∀ i ∈ ids, ∃ t ∈ rs, t.hole.id = i) ∧
    (∀ b, r.belief = some b → 0 ≤ b ∧ b ≤ 1 ∧ s.claimBelief r.hole.id = b)

def Available (rs : List Row) (r : Row) : Prop :=
  r ∈ rs ∧ r.scope = .inScope

noncomputable def priorOf (r : Row) (b : ℚ) (_h : r.belief = some b)
    (lo : 0 ≤ b) (hi : b ≤ 1) : DarkTower.AIF.HandedDown (Fin StateN) :=
  handedPrior b lo hi

namespace Apparatus

-- The three breadcrumb sections of M-mission-apparatus.md, read 2026-12-29.
def reading (receipt : String) : MissionReading :=
  let sha := "b995a10f9dcbf06a32f78ced897834408b437ac823b9912ca74611d7a230afc7"
  ⟨⟨"futon0/holes/missions/M-mission-apparatus.md", sha⟩, sha, receipt⟩

def a1 (receipt : String) : Row :=
  ⟨⟨"A1", ⟨reading receipt, ⟨44113, 44810⟩⟩, .agent "claude-67",
    .typed "a mission's holes and its fitted patterns are written in the mission file in a form a program reads; the watcher that already ingests the file carries them to the store; nothing else is written by hand."⟩,
    .inScope, some [], some (1/2)⟩

def a5 (receipt : String) : Row :=
  ⟨⟨"A5", ⟨reading receipt, ⟨46726, 47168⟩⟩, .operator, .untyped⟩,
    .setAside "no work on old missions; Joe 2026-12-28 23:50Z", some [], none⟩

def a9 (receipt : String) : Row :=
  ⟨⟨"A9", ⟨reading receipt, ⟨48640, 50894⟩⟩, .agent "claude-67",
    .typed "one command takes a mission file, a bid to exit the file's first lifecycle phase without a Met exit line (who bids, the construction offered, the criteria it is claimed to satisfy, the lines cited), and one judgment on that bid (Met or Not met, who judged); it writes that phase's exit line and the status line together and nothing else; it never requires the operator; the judgment is a separate act from the bid and no phase is an exception; for IDENTIFY the written gap is the bid, and the judgment is the act of taking the mission on into MAP: whoever takes it on is agreeing that the gap exists (Joe 2026-12-29); it refuses an IDENTIFY Met when the gap has no cited location for what exists and what is missing, or when the file has no benefit reading; it refuses any Met while a hole in scope lacks its statement, refuses INSTANTIATE Met while a hole in scope is not filled, refuses when the file changed since it was read, and refuses a phase other than the first unmet one; the mission file is its only state; a mission whose file changed after its last exit line is listed by the existing status check."⟩,
    .inScope, some ["A1"], some (1/2)⟩

def rows (receipt : String) : List Row := [a1 receipt, a5 receipt, a9 receipt]

-- Leave all beliefs not written in these rows and the other state inputs open.
def state (receipt : String) (other typing : HoleId → ℚ)
    (threshold : ResolutionThreshold) (trail : List String) : LifecycleState :=
  ⟨reading receipt, .derive, (rows receipt).map Row.hole,
    fun i => if i = "A1" ∨ i = "A9" then 1/2 else other i, typing, threshold, trail⟩

theorem tableOK (receipt : String) (other typing : HoleId → ℚ)
    (threshold : ResolutionThreshold) (trail : List String) :
    TableOK (state receipt other typing threshold trail) (rows receipt) := by
  simp [TableOK, state, rows, a1, a5, a9]
  norm_num

theorem a1_available (receipt : String) : Available (rows receipt) (a1 receipt) :=
  ⟨by simp [rows], rfl⟩

theorem a9_available (receipt : String) : Available (rows receipt) (a9 receipt) :=
  ⟨by simp [rows], rfl⟩

theorem a5_unavailable (receipt : String) : ¬ Available (rows receipt) (a5 receipt) := by
  intro h
  cases h.2

theorem a1_prior (receipt : String) :
    priorOf (a1 receipt) (1/2) rfl (by norm_num) (by norm_num) =
      handedPrior (1/2) (by norm_num) (by norm_num) := rfl

theorem missing_needs_distinct (receipt : String) :
    { a1 receipt with needs := none } ≠ a1 receipt := by
  intro h
  cases congrArg Row.needs h

theorem disagreement_refused (receipt : String) (other typing : HoleId → ℚ)
    (threshold : ResolutionThreshold) (trail : List String) :
    ¬ TableOK (state receipt other typing threshold trail)
      [{ a1 receipt with belief := some 0 }, a5 receipt, a9 receipt] := by
  intro h
  have bad := (h.2.2 { a1 receipt with belief := some 0 } (by simp)).2.2 0 rfl
  norm_num [state, a1] at bad

end Apparatus
end DarkTower.WarMachine.LifecycleHoleRows
