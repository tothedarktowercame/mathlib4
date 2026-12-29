import DarkTower.WarMachine.LifecycleExitEvidence

/-! # A lifecycle exit step

The output pairs the updated verdicts with the first stage still open.
The reading, evidence and judgment are supplied inputs. This relation
checks the proposed result and grants no authority to write a file.
-/

namespace DarkTower.WarMachine.LifecycleExitStep

open LifecycleExitOrder LifecycleExitBid LifecycleExitEvidence
open LifecycleHoleRows (Row TableOK)
open LifecycleTurn (LifecycleState LifecyclePhase)

def ExitStep (live : LiveField.SourcePin) (s : LifecycleState) (rs : List Row)
    (head : Bool) (xs : Exits) (e : Evidence) (b : Bid) (j : Judgment)
    (out : Exits × Option Stage) : Prop :=
  TableOK s rs ∧ b.reading = s.reading ∧ b.reading.FreshFor live ∧
  xs.map Prod.fst = order head ∧ firstOpen xs = some b.phase ∧
  b.bidder ≠ "" ∧ b.construction ≠ "" ∧ b.claims ≠ [] ∧
  (∀ x ∈ b.claims, x.1 ≠ "" ∧ Cited x.2) ∧
  ∃ v, DecideBid b j v ∧ (v = .met → Meets b e rs) ∧ out = Update xs b.phase v

variable {live : LiveField.SourcePin} {s : LifecycleState} {rs : List Row}
  {head : Bool} {xs : Exits} {e : Evidence} {b : Bid} {j : Judgment}
  {out : Exits × Option Stage}

theorem ExitStep.judgment (h : ExitStep live s rs head xs e b j out) :
    match j with
    | .refuse x who | .accept x who | .takeMap x who => x = b ∧ Outside b who := by
  obtain ⟨_, _, _, _, _, _, _, _, _, v, decision, _, _⟩ := h
  cases j <;> exact judgment_bound b _ v decision

theorem ExitStep.refusal_stays {x : Bid} {who : LifecycleTurn.Identity}
    (h : ExitStep live s rs head xs e b (.refuse x who) out) :
    out.2 = some b.phase := by
  obtain ⟨_, _, _, ordered, first, _, _, _, _, v, decision, _, rfl⟩ := h
  have unique : (xs.map Prod.fst).Nodup := ordered ▸ order_nodup head
  rw [decision.2.2]
  exact firstOpen_notMet xs b.phase unique first

theorem ExitStep.advance_requires_evidence (h : ExitStep live s rs head xs e b j out)
    (changed : out.2 ≠ some b.phase) : Meets b e rs := by
  have step := h
  obtain ⟨_, _, _, _, _, _, _, _, _, v, decision, evidence, _⟩ := h
  apply evidence
  cases j with
  | refuse x who => exact (changed step.refusal_stays).elim
  | accept => exact decision.2.2.2
  | takeMap => exact decision.2.2.2

namespace Examples

open LifecycleExitOrder.Examples (start)
open LifecycleExitBid.Examples (identifyBid mapBid)
open LifecycleExitEvidence.Examples (identifyEvidence row instantiateBid instantiateEvidence)

def state (p : LifecyclePhase) (rs : List Row) : LifecycleState :=
  ⟨identifyBid.reading, p, rs.map Row.hole, fun _ => 0, fun _ => 0,
    ⟨"review", 3/4, by norm_num, by norm_num⟩, []⟩

def pin : LiveField.SourcePin := identifyBid.reading.source

def advance : Exits × Option Stage := Update (start false) identifyBid.phase .met

theorem identify_to_map :
    ExitStep pin (state .identify []) [] false (start false) identifyEvidence identifyBid
      (.takeMap identifyBid "reader") advance ∧ advance.2 = some (.phase .map) := by
  refine ⟨⟨?_, rfl, ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide, by decide, ?_,
    .met, by decide, fun _ => LifecycleExitEvidence.Examples.identify_met, rfl⟩, rfl⟩
  · simp [TableOK, state]
  · simp [identifyBid, Cited]

theorem identify_with_untyped :
    let rs := [row .inScope .untyped]
    ExitStep pin (state .identify rs) rs false (start false) identifyEvidence identifyBid
      (.takeMap identifyBid "reader") advance ∧ advance.2 = some (.phase .map) := by
  refine ⟨⟨?_, rfl, ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide, by decide, ?_,
    .met, by decide, fun _ => LifecycleExitEvidence.Examples.untyped_in_scope, rfl⟩, rfl⟩
  · simp [TableOK, state, row]
  · simp [identifyBid, Cited]

theorem stale_refused :
    ¬ ExitStep { pin with sha256 := "changed" } (state .identify []) [] false (start false)
      identifyEvidence identifyBid (.takeMap identifyBid "reader") advance := by
  intro h
  have bad := congrArg LiveField.SourcePin.sha256 h.2.2.1.1
  simp [identifyBid] at bad

def mapEvidence : Evidence :=
  { identifyEvidence with criteria := ["survey answer", "ready versus missing"] }

theorem wrong_phase_refused :
    Meets mapBid mapEvidence [] ∧
    ¬ ExitStep pin (state .identify []) [] false (start false) mapEvidence mapBid
      (.accept mapBid "reader") (Update (start false) mapBid.phase .met) := by
  refine ⟨by decide, ?_⟩
  intro h
  have bad := h.2.2.2.2.1
  change some (Stage.phase .identify) = some (Stage.phase .map) at bad
  cases bad

theorem missing_benefit_refused :
    ¬ ExitStep pin (state .identify []) [] false (start false)
      { identifyEvidence with benefit := none } identifyBid (.takeMap identifyBid "reader") advance := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, v, decision, evidence, _⟩ := h
  exact LifecycleExitEvidence.Examples.missing_benefit (evidence decision.2.2.2)

theorem identify_refusal :
    let out := Update (start false) identifyBid.phase .notMet
    ExitStep pin (state .identify []) [] false (start false) identifyEvidence identifyBid
      (.refuse identifyBid "reader") out ∧ out.2 = some (.phase .identify) := by
  refine ⟨⟨?_, rfl, ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide, by decide, ?_,
    .notMet, by decide, by simp, rfl⟩, rfl⟩
  · simp [TableOK, state]
  · simp [identifyBid, Cited]

def beforeInstantiate : Exits := (order false).map fun p =>
  (p, if p = .phase .instantiate ∨ p = .phase .document then .notStarted else .met)

theorem instantiate_to_document :
    let rs := [row .inScope (.filled "Show exit verdicts")]
    let out := Update beforeInstantiate instantiateBid.phase .met
    ExitStep pin (state .instantiate rs) rs false beforeInstantiate instantiateEvidence instantiateBid
      (.accept instantiateBid "reader") out ∧ out.2 = some (.phase .document) := by
  refine ⟨⟨?_, rfl, ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide, by decide, ?_,
    .met, by decide, fun _ => LifecycleExitEvidence.Examples.instantiate_met, rfl⟩, rfl⟩
  · simp [TableOK, state, row]
  · simp [instantiateBid, Cited]

end Examples
end DarkTower.WarMachine.LifecycleExitStep
