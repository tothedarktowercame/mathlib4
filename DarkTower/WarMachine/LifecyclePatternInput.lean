import DarkTower.WarMachine.LifecycleHoleContextTable

namespace DarkTower.WarMachine.LifecyclePatternInput
open DarkTower.AIF LifecycleHole LifecycleHoleRows LifecycleHoleContext
open LifecycleTurn (Identity MissionReading ReadingSpan)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reading supplies the pin. The judgments are inputs. -/
structure FittedPattern (V : Type*) [Fintype V] [DecidableEq V] where
  patternId : String
  patternHash : String
  reading : MissionReading
  rowId : HoleId
  square : DoubleSquare V
  cite : ∀ v, v ∈ square.ifHolds ∪ square.howeverHolds ∪ square.becauseHolds → ReadingSpan
  fitter : Identity
  judge : Identity
  tension : Hole → Finset V → Finset V → Prop
  ground : Hole → Finset V → Finset V → Finset V → Prop
  result : Hole → Finset V → Finset V → Finset V → Finset V → Prop

/-- The reader supplies the text named by the reading hash. All citations use
its UTF-8 byte length. -/
def PatternInput (text : String) (rows : List Row) (stated : Context V) (wantOf : HoleId → Finset V)
    (fp : FittedPattern V) : Prop :=
  (∀ t ∈ rows, t.hole.place.reading = fp.reading) ∧
  (∀ v hv, let span := fp.cite v hv; span.startByte < span.endByte ∧ span.endByte ≤ text.utf8ByteSize) ∧
  fp.fitter ≠ "" ∧ fp.judge ≠ "" ∧ fp.judge ≠ fp.fitter ∧
  ∃ r ∈ rows, r.hole.id = fp.rowId ∧ (∀ t ∈ rows, t.hole.id = fp.rowId → t = r) ∧
    r.scope = .inScope ∧ ¬ Filled r ∧
    HoleFit (contextOf stated wantOf rows) (wantOf r.hole.id) fp.square fp.tension fp.ground fp.result r.hole

variable {body : String} {rows : List Row} {stated : Context V} {wantOf : HoleId → Finset V}
    {fp : FittedPattern V} {r : Row}

theorem PatternInput.fit (p : PatternInput body rows stated wantOf fp) (hr : r ∈ rows)
    (id : r.hole.id = fp.rowId) :
    HoleFit (contextOf stated wantOf rows) (wantOf r.hole.id) fp.square fp.tension fp.ground fp.result r.hole := by
  obtain ⟨t, _, _, unique, _, _, fit⟩ := p.2.2.2.2.2
  exact unique r hr id ▸ fit

theorem PatternInput.joint (p : PatternInput body rows stated wantOf fp) (hr : r ∈ rows)
    (id : r.hole.id = fp.rowId) : JointFit fp.tension fp.ground fp.result r.hole fp.square :=
  (p.fit hr id).joint

theorem PatternInput.noDebt (p : PatternInput body rows stated wantOf fp) (hr : r ∈ rows)
    (id : r.hole.id = fp.rowId) (aside : String → Prop) (i : HoleId) (v : V)
    (input : v ∈ fp.square.ifHolds ∨ v ∈ fp.square.howeverHolds ∨ v ∈ fp.square.becauseHolds) :
    ¬ (WaitingOn rows r i ∧ Owed aside stated wantOf rows i v) :=
  fun h => (refusal h.1 h.2 input).2.2 (p.fit hr id)

namespace Example
open Apparatus LifecycleHoleContextTable

/-- Synthetic facts and judgments for A1. Either competing format may be
the IF, with the same missing link, common ground and intended record. -/
inductive Fact
  | files | graph | missingLink | sharedSource | machineRecord
  deriving Fintype, DecidableEq

open Fact

def statedFacts : Context Fact :=
  ⟨{files, graph, missingLink, sharedSource}, fun _ _ => "synthetic:MAP"⟩

def wants (i : HoleId) : Finset Fact := if i = "A1" then {machineRecord} else ∅

def text := "files\ngraph\nmissing\nshared"

def span : Fact → ReadingSpan
  | files => ⟨0, 5⟩
  | graph => ⟨6, 11⟩
  | missingLink => ⟨12, 19⟩
  | _ => ⟨20, 26⟩

def candidate (k : String) (b : Bool) : FittedPattern Fact where
  patternId := if b then "synthetic:graph" else "synthetic:files"
  patternHash := if b then "synthetic:hash-graph" else "synthetic:hash-files"
  reading := reading k
  rowId := "A1"
  square := ⟨{if b then graph else files}, {missingLink}, {sharedSource}, {machineRecord},
    ∅, 1, zero_le_one, le_rfl⟩
  cite v _ := span v
  fitter := "example-fitter"
  judge := "example-judge"
  tension _ i w := (i = {files} ∨ i = {graph}) ∧ w = {missingLink}
  ground _ _ w g := missingLink ∈ w ∧ g = {sharedSource}
  result _ _ _ g y := sharedSource ∈ g ∧ y = {machineRecord}

def nine (k : String) := table k (a1 k)

theorem accepted (k : String) (b : Bool) :
    PatternInput text (nine k) statedFacts wants (candidate k b) := by
  refine ⟨?_, ?_, by simp [candidate], by simp [candidate], by simp [candidate], a1 k, by simp [nine, table], rfl, ?_, rfl, ?_, ?_⟩
  · simp [nine, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw, candidate]
  · intro v _
    rw [show text.utf8ByteSize = 26 by decide +kernel]
    cases v <;> norm_num [candidate, span]
  · simp [nine, table, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw, candidate]
  · simp [Filled, a1]
  · cases b <;> simp [HoleFit, JointFit, held, statedFacts, wants, candidate, nine,
      table, Filled, a1, a2, a3, a4, a5, a6, a7, a8, a9, raw]

theorem alternatives (k : String) :
    PatternInput text (nine k) statedFacts wants (candidate k false) ∧
    PatternInput text (nine k) statedFacts wants (candidate k true) ∧
    (candidate k false).rowId = (candidate k true).rowId ∧
    (candidate k false).square ≠ (candidate k true).square := by
  refine ⟨accepted k false, accepted k true, rfl, fun eq => ?_⟩
  have h := congrArg DoubleSquare.ifHolds eq
  simp [candidate] at h

def changed (k : String) : FittedPattern Fact :=
  { candidate k false with reading := { reading k with contentHash := "synthetic:other" } }

theorem wrongReading (k : String) : ¬ PatternInput text (nine k) statedFacts wants (changed k) := by
  intro p
  have h := congrArg MissionReading.contentHash (p.1 (a1 k) (by simp [nine, table]))
  simp [changed, reading, a1] at h

theorem selfJudged (k : String) :
    ¬ PatternInput text (nine k) statedFacts wants { candidate k false with judge := "example-fitter" } :=
  fun p => p.2.2.2.2.1 rfl

theorem aside (k : String) :
    ¬ PatternInput text (nine k) statedFacts wants { candidate k false with rowId := "A5" } := by
  rintro ⟨_, _, _, _, _, r, _, _, unique, scope, _⟩
  have h := unique (a5 k) (by simp [nine, table]) rfl
  exact by cases h.symm ▸ scope

theorem filled (k : String) :
    ¬ PatternInput text (table k (fill (a1 k))) statedFacts wants (candidate k false) := by
  rintro ⟨_, _, _, _, _, r, _, _, unique, _, openRow, _⟩
  have h := unique (fill (a1 k)) (by simp [table]) rfl
  exact openRow (h ▸ (show Filled (fill (a1 k)) by simp [Filled, fill, a1]))

theorem emptySpan (k : String) :
    ¬ PatternInput text (nine k) statedFacts wants { candidate k false with cite := fun _ _ => ⟨7, 7⟩ } := by
  intro p
  have bad := p.2.1 files (by simp [candidate])
  exact Nat.lt_irrefl 7 bad.1

theorem outsideSpan (k : String) :
    ¬ PatternInput text (nine k) statedFacts wants { candidate k false with cite := fun _ _ => ⟨26, 27⟩ } := by
  intro p
  have bad := p.2.1 files (by simp [candidate])
  exact (by decide +kernel : ¬ 27 ≤ text.utf8ByteSize) bad.2

end Example
end DarkTower.WarMachine.LifecyclePatternInput
