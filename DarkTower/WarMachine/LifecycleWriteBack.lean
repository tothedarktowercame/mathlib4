import DarkTower.WarMachine.LifecycleHoleContextTable
import DarkTower.WarMachine.LifecycleExitStep

/-! # Separate writes for a fill and a phase judgment

A snapshot pairs the hole rows with the exit verdicts. The first open
stage is read from the verdicts. Only a fill changes a row.
-/
namespace DarkTower.WarMachine.LifecycleWriteBack
open DarkTower.AIF (Context)
open LifecycleHoleRows LifecycleHoleContext
open LifecycleExitOrder LifecycleExitBid LifecycleExitEvidence LifecycleExitStep
open LifecycleTurn (LifecycleState)

def WriteFill (rs : List Row) (r : Row) (next : List Row) : Prop :=
  r.scope = .inScope ∧ (∃ q, r.hole.typing = .typed q) ∧ ¬ Waiting rs r ∧
  ∃ pre post, rs = pre ++ r :: post ∧ next = pre ++ fill r :: post ∧
    ∀ u ∈ pre ++ post, u.hole.id ≠ r.hole.id

abbrev Snapshot := List Row × Exits

def FillWrite (a : Snapshot) (r : Row) (z : Snapshot) : Prop :=
  WriteFill a.1 r z.1 ∧ z.2 = a.2

def ExitWrite (a z : Snapshot) (live : LiveField.SourcePin) (s : LifecycleState)
    (head : Bool) (e : Evidence) (b : Bid) (j : Judgment) : Prop :=
  z.1 = a.1 ∧ ExitStep live s a.1 head a.2 e b j (z.2, firstOpen z.2)

theorem FillWrite.unchanged {a z : Snapshot} {r : Row} (h : FillWrite a r z) :
    z.2 = a.2 ∧ firstOpen z.2 = firstOpen a.2 := ⟨h.2, congrArg firstOpen h.2⟩

theorem WriteFill.moves {V : Type*} [Fintype V] [DecidableEq V]
    {rs next : List Row} {r : Row} (h : WriteFill rs r next)
    (stated : Context V) (want : LifecycleHole.HoleId → Finset V) (u : Row) :
    want r.hole.id ⊆ (contextOf stated want next).holds ∧ ¬ WaitingOn next u r.hole.id := by
  obtain ⟨scope, typed, _, pre, post, _, rfl, unique⟩ := h
  have m := moved (stated := stated) (wantOf := want) (r := u) scope typed unique
  have mem (x : Row) : x ∈ pre ++ fill r :: post ↔ x ∈ fill r :: (pre ++ post) := by
    simp only [List.mem_append, List.mem_cons]
    tauto
  constructor
  · intro v hv
    rcases held.mp (m.1 hv) with hs | ⟨x, hx, hf, hw⟩
    · exact held.mpr (.inl hs)
    · exact held.mpr (.inr ⟨x, (mem x).mpr hx, hf, hw⟩)
  · rintro ⟨dep, x, hx, eq, missing⟩
    exact m.2 ⟨dep, x, (mem x).mp hx, eq, missing⟩

variable {a z : Snapshot} {live : LiveField.SourcePin} {s : LifecycleState}
  {head : Bool} {e : Evidence} {b : Bid} {j : Judgment}

theorem ExitWrite.unchanged (h : ExitWrite a z live s head e b j) : z.1 = a.1 := h.1

theorem advance (h : (∃ r, FillWrite a r z) ∨ ExitWrite a z live s head e b j)
    (changed : firstOpen z.2 ≠ firstOpen a.2) :
    ExitStep live s a.1 head a.2 e b j (z.2, firstOpen z.2) ∧ Meets b e a.1 ∧
      (match j with
       | .refuse x who | .accept x who | .takeMap x who => x = b ∧ Outside b who) := by
  have step := (h.resolve_left fun ⟨_, f⟩ => changed f.unchanged.2).2
  refine ⟨step, step.advance_requires_evidence (step.2.2.2.2.1 ▸ changed), ?_⟩
  cases j <;> exact step.judgment

theorem combined_refused (rowsChanged : z.1 ≠ a.1) (exitsChanged : z.2 ≠ a.2) :
    ¬ ((∃ r, FillWrite a r z) ∨ ExitWrite a z live s head e b j) :=
  fun h => h.elim (fun ⟨_, f⟩ => exitsChanged f.2) (fun x => rowsChanged x.1)

namespace Examples
open LifecycleHoleRows.Apparatus LifecycleHoleContextTable

theorem nine_fill (k : String) (xs : Exits) :
    FillWrite (table k (a1 k), xs) (a1 k) (table k (fill (a1 k)), xs) := by
  refine ⟨⟨rfl, ⟨_, rfl⟩, (ready k).1, [], _, rfl, rfl, ?_⟩, rfl⟩
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem late_blocked (k : String) (b : Bid) (e : Evidence) (late : NeedsStatements b.phase) :
    ¬ Meets b e (table k (fill (a1 k))) := by
  intro met
  exact met.2.2.1 late (a2 k) (by simp [table]) rfl rfl

theorem late_stays (k : String) {xs : Exits} {out : Exits × Option Stage}
    (late : NeedsStatements b.phase)
    (step : ExitStep live s (table k (fill (a1 k))) head xs e b j out) :
    out.2 = some b.phase := by
  by_contra changed
  exact late_blocked k b e late (step.advance_requires_evidence changed)

def three (k : String) := LifecycleHoleContext.Example.updated k
def exits : Exits := (order false).map fun p =>
  (p, if p = .phase .identify ∨ p = .phase .map then .met else .notStarted)

theorem three_fill (k : String) : FillWrite (rows k, exits) (a1 k) (three k, exits) := by
  refine ⟨⟨rfl, ⟨_, rfl⟩, ?_, [], [a5 k, a9 k], rfl, rfl, by simp [a1, a5, a9]⟩, rfl⟩
  simp [Waiting, WaitingOn, Names, a1]

def bid (k : String) : Bid :=
  ⟨reading k, .phase .derive, "author", ["worker"], "Operations",
    [("implementable from DERIVE", ⟨35619, 36392⟩)]⟩
def evidence : Evidence :=
  ⟨["implementable from DERIVE"], none, none, none, none, none, []⟩

def prepared (k : String) (rs : List Row) : LifecycleState :=
  model k rs (fun _ => 0) (fun _ => 0) ⟨"review", 3/4, by norm_num, by norm_num⟩ []

def outcomes (k : String) (rs : List Row) : Prop :=
  let check := fun v j => ExitWrite (rs, exits) (rs, (Update exits (bid k).phase v).1)
    (reading k).source (prepared k rs) false evidence (bid k) j
  check .notMet (.refuse (bid k) "reader") ∧
  check .met (.accept (bid k) "reader") ∧
  (Update exits (bid k).phase .notMet).2 = some (.phase .derive) ∧
  (Update exits (bid k).phase .met).2 = some (.phase .argue)

theorem judgments_on (k : String) (rs : List Row) (ok : TableOK (prepared k rs) rs) :
    outcomes k rs := by
  refine ⟨⟨rfl, ok, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, .notMet, ?_, by simp, rfl⟩,
    ⟨rfl, ok, rfl, ⟨rfl, rfl⟩, rfl, rfl, ?_, ?_, ?_, ?_, .met, ?_, ?_, rfl⟩, rfl, rfl⟩
  all_goals simp [bid, Cited, DecideBid, Outside, Meets, NeedsStatements, evidence]

theorem judgments (k : String) : outcomes k (three k) := by
  apply judgments_on
  simp [TableOK, prepared, model, three, Example.updated, fill, a1, a5, a9]
  norm_num

theorem nine_judgments (k : String) : outcomes k (table k (fill (a1 k))) := by
  apply judgments_on
  simp [TableOK, prepared, model, table, fill, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]
  norm_num

theorem nine_moves (k : String) :
    let rs := table k (fill (a1 k))
    Example.wants "A1" ⊆ (contextOf Example.statedFacts Example.wants rs).holds ∧
      ¬ WaitingOn rs (a9 k) "A1" :=
  (nine_fill k exits).1.moves Example.statedFacts Example.wants (a9 k)

theorem combined (k : String) :
    let before : Snapshot := (rows k, exits)
    let after : Snapshot := (three k, (Update exits (bid k).phase .met).1)
    ¬ ((∃ r, FillWrite before r after) ∨
      ExitWrite before after live s false evidence (bid k) (.accept (bid k) "reader")) := by
  apply combined_refused
  · simp [three, Example.updated, rows, fill, a1]
  · change (Update exits (.phase .derive) .met).1 ≠ exits
    decide

theorem refused (k : String) (rs next : List Row) :
    ¬ WriteFill rs (a2 k) next ∧ ¬ WriteFill rs (a5 k) next ∧
    ¬ WriteFill rs (fill (a1 k)) next := by
  simp [WriteFill, a2, raw, a5, a1, fill]

end Examples
end DarkTower.WarMachine.LifecycleWriteBack
