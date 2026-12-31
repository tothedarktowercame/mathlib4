import DarkTower.WarMachine.LifecyclePlanBoundary
import DarkTower.WarMachine.LifecycleHoleWork
import DarkTower.WarMachine.LifecycleHoleCandidates
import DarkTower.WarMachine.SelectionMissionReading

/-!
A fresh mission starts with one untyped hole. Its purpose is to name a benefit
or to realise the named benefits. Keep the ordered names in the same link key
as selection, beside the hole. A saved mission takes precedence over this start.

The one outstanding goal distinguishes an open start from delivery. It is not
a fitted square or a claim about a span of text. Typing, evidence, the catalogue,
the judge, the Hazel file and observation of realisation are separate work.
-/

namespace DarkTower.WarMachine.LifecycleStart
open LifecycleTurn LifecycleHole LifecycleHoleRows LifecyclePlanBoundary
open LifecycleCountSlice LifecycleHoleWork
open SelectionMissionField (Link)
open SelectionMissionReading (Key key)

structure StartInput where
  id : String
  text : MissionReading
  benefits : Link String
  nonempty : benefits ≠ .set []

/-- A selected field row already carries the mission id and the full link. -/
def fromRow (r : SelectionMissionField.Row String) (text : MissionReading)
    (h : r.kind ≠ .set []) : StartInput :=
  ⟨r.id, text, r.kind, h⟩

abbrev State := Mission Unit (Key String)

inductive Goal where
  | nameBenefit
  | unrealised (names : List String)
  deriving DecidableEq

/-- The empty span cites no passage. No statement has yet been proposed. -/
def row (x : StartInput) : Row :=
  ⟨⟨"initial", ⟨x.text, ⟨0, 0⟩⟩, .agent "agent", .untyped⟩, .inScope, some [], some (1/2)⟩

/-- The only goal is outstanding, with no established facts or citations. -/
def start (x : StartInput) : State :=
  ⟨⟨x.id, key x.benefits, [], false, true⟩, [row x],
    ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim⟩,
    fun i => if i = (row x).hole.id then {()} else ∅⟩

/-- Display the purpose beside the fresh row, using the mission's stored key. -/
def startingHole (x : StartInput) : Row × Goal :=
  (row x, match (start x).entry.link with
    | none => .nameBenefit
    | some (.inl b) => .unrealised [b]
    | some (.inr bs) => .unrealised bs)

theorem named_nonempty (x : StartInput) (bs : List String)
    (h : (startingHole x).2 = .unrealised bs) : bs ≠ [] := by
  cases hx : x.benefits with
  | none => simp [startingHole, start, hx, key] at h
  | single b => simp [startingHole, start, hx, key] at h; simp [← h]
  | set names =>
    simp [startingHole, start, hx, key] at h
    subst bs
    intro empty
    exact x.nonempty (hx.trans (by rw [empty]))

def initial (saved : Option State) (x : StartInput) : State :=
  saved.getD (start x)

theorem resume (m : State) (x : StartInput) : initial (some m) x = m := rfl

theorem start_total (saved : Option State) (x : StartInput) :
    (saved = none ∧ initial saved x = start x) ∨
    ∃ m, saved = some m ∧ initial saved x = m := by
  cases saved with
  | none => exact .inl ⟨rfl, rfl⟩
  | some m => exact .inr ⟨m, rfl, rfl⟩

theorem start_not_delivered (x : StartInput) :
    (start x).entry.delivered = false ∧
    startOf (fun _ : Unit => start x) () = ∅ ∧
    report (fun _ : Unit => start x) () ∅ = .«partial» {(row x).hole.id} := by
  refine ⟨rfl, ?_, ?_⟩
  · ext v
    simp [startOf, LifecycleHoleContext.held, creditedRows, start, row, LifecycleHoleContext.Filled]
  · simp [report, missing, start, row]

theorem start_can_work (x : StartInput) (proposal : HoleStatement) :
    CanWork (start x).rows (row x) (.typeHole (row x).hole.id proposal) ∧
    (row x).belief = some (1/2) :=
  ⟨⟨⟨by simp [start], rfl⟩, by simp [row], rfl, rfl⟩, rfl⟩

/-- The row lookup hands down the two equally weighted, unprobed states. -/
theorem start_prior_defined (x : StartInput) :
    ∃ h : (row x).belief = some (1/2),
      let d := priorOf (row x) (1/2) h (by norm_num) (by norm_num)
      d.first.p (stateEquiv (.holds, .notProbed)) = 1/2 ∧
      d.first.p (stateEquiv (.fails, .notProbed)) = 1/2 ∧
      ∀ t, d.first.p (stateEquiv (t, .probed)) = 0 := by
  refine ⟨rfl, ?_⟩
  simp [priorOf, handedPrior, LifecycleTurnModel.initial]
  norm_num

theorem no_benefit_first_step (x : StartInput) (h : x.benefits = .none) :
    (start x).rows = [row x] ∧ startingHole x = (row x, .nameBenefit) := by
  simp [startingHole, start, h, key]

theorem several_benefits_kept (x : StartInput) (bs : List String) (h : x.benefits = .set bs) :
    (initial none x).entry.link = some (.inr bs) ∧
    startingHole x = (row x, .unrealised bs) := by
  simp [initial, startingHole, start, h, key]

/-- A fresh context cannot supply the nonempty HOWEVER required for joint fit. -/
theorem no_fit (x : StartInput) (q : DarkTower.AIF.DoubleSquare Unit)
    (tension : Hole → Finset Unit → Finset Unit → Prop)
    (ground : Hole → Finset Unit → Finset Unit → Finset Unit → Prop)
    (result : Hole → Finset Unit → Finset Unit → Finset Unit → Finset Unit → Prop) :
    ¬ DarkTower.AIF.HoleFit
      (LifecycleHoleContext.contextOf (start x).stated (start x).wantOf (start x).rows)
      ((start x).wantOf (row x).hole.id) q tension ground result (row x).hole := by
  intro fit
  obtain ⟨v, hv⟩ := fit.2.2.2.2.2.1
  have held := fit.2.1 hv
  have free : ∀ t ∈ (start x).rows, t.needs.getD [] = [] := by simp [start,row]
  rw [← freeFacts (start x) free] at held
  change v ∈ startOf (fun _ : Unit => start x) () at held
  rw [(start_not_delivered x).2.1] at held
  exact Finset.notMem_empty v held

/-- Typing is available, but a fill dispatch still needs a typed row. -/
theorem only_return {I : Type} [DecidableEq I] (x : StartInput)
    (pin : LifecycleHoleCandidates.Pinned I) (habit : LifecycleHoleCandidates.Handed I)
    (u : Finset I) :
    u ∈ LifecycleHoleCandidates.Candidates (start x).rows pin habit ↔ u = ∅ := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨_, i, _, r, hr, _, _, _, _, ⟨q, typed⟩, _⟩)
  · exact h
  · have eq : r = row x := by simpa [start] using hr
    subst r
    simp [row] at typed

namespace Example

def text (id : String) : MissionReading := ⟨⟨id, "hash"⟩, "hash", "receipt"⟩
def single : StartInput := ⟨"a", text "a", .single "x", by decide⟩
def several : StartInput := ⟨"b", text "b", .set ["y", "z"], by decide⟩
def unnamed : StartInput := ⟨"c", text "c", .none, by decide⟩

theorem fixture : ∀ x ∈ [single, several, unnamed],
    initial none x = start x ∧ initial (some (start x)) x = start x ∧
    (start x).entry.delivered = false ∧ (start x).rows = [row x] ∧
    (row x).hole.typing = .untyped ∧ (row x).hole.resolver = .agent "agent" ∧
    (row x).needs = some [] ∧ (row x).belief = some (1/2) ∧
    report (fun _ : Unit => start x) () ∅ = .«partial» {"initial"} ∧
    CanWork (start x).rows (row x) (.typeHole "initial" "proposal") ∧
    (priorOf (row x) (1/2) rfl (by norm_num) (by norm_num)).first.p
      (stateEquiv (.holds, .notProbed)) = 1/2 := by
  intro x _
  obtain ⟨_, hp, _⟩ := start_prior_defined x
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (start_not_delivered x).2.2,
    (start_can_work x "proposal").1, hp⟩

theorem purposes :
    (startingHole single).2 = .unrealised ["x"] ∧
    (startingHole several).2 = .unrealised ["y", "z"] ∧
    (startingHole unnamed).2 = .nameBenefit :=
  ⟨rfl, rfl, rfl⟩

end Example
end DarkTower.WarMachine.LifecycleStart
