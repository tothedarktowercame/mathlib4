import DarkTower.WarMachine.LifecycleExitOrder
import DarkTower.WarMachine.LifecycleHoleTypes

/-! # A bid to exit and its independent judgment

The work produces a bid. A separate judgment names that exact bid and comes
from outside the work in every phase. For IDENTIFY the written gap is the
construction, and taking the mission on into MAP is the positive judgment.
This relation checks the judgment, leaving the phase criteria to the exit check.
-/

namespace DarkTower.WarMachine.LifecycleExitBid

open LifecycleExitOrder
open LifecycleTurn (Identity MissionReading ReadingSpan)

structure Bid where
  reading : MissionReading
  phase : Stage
  bidder : Identity
  workers : List Identity
  construction : String
  claims : List (String × ReadingSpan)
  deriving DecidableEq

inductive Judgment where
  | refuse (b : Bid) (judge : Identity)
  | accept (b : Bid) (judge : Identity)
  | takeMap (b : Bid) (judge : Identity)

def Outside (b : Bid) (j : Identity) : Prop :=
  j ≠ "" ∧ j ≠ b.bidder ∧ j ∉ b.workers

def DecideBid (b : Bid) (j : Judgment) (v : Verdict) : Prop :=
  match j with
  | .refuse x who => x = b ∧ Outside b who ∧ v = .notMet
  | .accept x who => x = b ∧ Outside b who ∧ b.phase ≠ .phase .identify ∧ v = .met
  | .takeMap x who => x = b ∧ Outside b who ∧ b.phase = .phase .identify ∧ v = .met

instance decidableDecideBid (b : Bid) (j : Judgment) (v : Verdict) :
    Decidable (DecideBid b j v) := by
  cases j <;> dsimp [DecideBid, Outside] <;> infer_instance

/-- All three acts bind the exact bid and require an outside judge. -/
theorem judgment_bound (b : Bid) (j : Judgment) (v : Verdict) (h : DecideBid b j v) :
    match j with
    | .refuse x who | .accept x who | .takeMap x who => x = b ∧ Outside b who := by
  cases j <;> exact ⟨h.1, h.2.1⟩

namespace Examples

-- Prepared readings, with half-open byte spans into the example text.
def identifyBid : Bid :=
  { reading := ⟨⟨"example.md", "example-hash"⟩, "example-hash", "example-receipt"⟩
    phase := .phase .identify
    bidder := "author"
    workers := ["worker"]
    construction := "The index lists files. It lacks their exit verdicts."
    claims := [("what exists", ⟨0, 22⟩), ("what is missing", ⟨23, 52⟩)] }

def changedBid : Bid :=
  { identifyBid with construction := "The index lists files. It lacks their owners." }

def mapBid : Bid :=
  { identifyBid with
    phase := .phase .map
    construction := "The reader lists files. The index omits exit verdicts."
    claims := [("survey answer", ⟨0, 23⟩), ("ready versus missing", ⟨24, 54⟩)] }

theorem bidder_refused :
    ¬ DecideBid identifyBid (.refuse identifyBid "author") .notMet ∧
    ¬ DecideBid identifyBid (.accept identifyBid "author") .met ∧
    ¬ DecideBid identifyBid (.takeMap identifyBid "author") .met ∧
    ¬ DecideBid mapBid (.accept mapBid "author") .met := by decide

theorem worker_refused :
    ¬ DecideBid identifyBid (.refuse identifyBid "worker") .notMet ∧
    ¬ DecideBid identifyBid (.takeMap identifyBid "worker") .met ∧
    ¬ DecideBid mapBid (.accept mapBid "worker") .met := by decide

theorem empty_judge_refused :
    ¬ DecideBid identifyBid (.refuse identifyBid "") .notMet ∧
    ¬ DecideBid identifyBid (.takeMap identifyBid "") .met ∧
    ¬ DecideBid mapBid (.accept mapBid "") .met := by decide

theorem changed_bid_refused :
    ¬ DecideBid identifyBid (.refuse changedBid "reader") .notMet ∧
    ¬ DecideBid identifyBid (.takeMap changedBid "reader") .met ∧
    ¬ DecideBid mapBid (.accept { mapBid with construction := changedBid.construction } "reader")
      .met := by decide

theorem plain_accept_refused :
    ¬ DecideBid identifyBid (.accept identifyBid "reader") .met := by decide

theorem take_map_advances :
    DecideBid identifyBid (.takeMap identifyBid "reader") .met ∧
    (Update (LifecycleExitOrder.Examples.start false) identifyBid.phase .met).2 =
      some (.phase .map) := by decide

theorem refusal_stays_open :
    DecideBid identifyBid (.refuse identifyBid "reader") .notMet ∧
    (Update (LifecycleExitOrder.Examples.start false) identifyBid.phase .notMet).2 =
      some (.phase .identify) := by decide

theorem map_accepts :
    DecideBid mapBid (.accept mapBid "reader") .met ∧
    ¬ DecideBid mapBid (.takeMap mapBid "reader") .met := by decide

end Examples
end DarkTower.WarMachine.LifecycleExitBid
