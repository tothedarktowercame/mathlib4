import DarkTower.WarMachine.Proof2.AdjudicationCounts

/-! C6: observation_label_reader selects the current check name AND loaded source
identity. Observer identity remains independent. Store admission/unique-label
validation precede this projection; no claim that arbitrary labels are admitted. -/
namespace DarkTower.WarMachine.Proof2.ChannelIdentity
open AdjudicationCounts
structure Mechanism where
  name : String
  source : String
  deriving DecidableEq
structure Label (κ V : Type*) where
  record : Record κ V
  mechanism : Option Mechanism
variable {κ V : Type*}
/-- **PARTIAL 2026-12-07 — the mechanism filter only; the click's reader also
refuses on store, identity, descriptor, code-identity, and duplicate-key
checks, and excludes classes lacking cell coverage or the minimum count.** The
full reader is `readRatesInputs`.

**The current population.** The labels the rates are measured from: those whose recorded
check mechanism (its name and loaded source) is the one now loaded for the label's token class.
A label made under another name or an earlier source of the check is left out. -/
def currentPopulation (loaded : κ → Mechanism) (labels : List (Label κ V)) :
    List (Label κ V) :=
  labels.filter fun l => decide (l.mechanism = some (loaded l.record.tokenClass))
/-- **PARTIAL 2026-12-07 — the mechanism filter only; the click's reader also
refuses on store, identity, descriptor, code-identity, and duplicate-key
checks, and excludes classes lacking cell coverage or the minimum count.** The
full reader is `readRatesInputs`.

Project records from the current mechanism population. -/
def recordsFor (loaded : κ → Mechanism) (labels : List (Label κ V)) : List (Record κ V) :=
  (currentPopulation loaded labels).map Label.record

/-! ## The complete engineering reader boundary

The threshold five and two-cell coverage are A-S Revision 3 engineering
checks; the searched active-inference references state neither rule.
-/

inductive ReadRatesRefusal where
  | pathRequired
  | storeUninitialized
  | invalidLabelStore
  | identityFailure
  | mechanismIdentityRequired
  | noMechanicalCheck
  | checkDescriptorMismatch
  | codeIdentityUnregistered
  | codeIdentityMismatch
  | duplicateLabelKey
  deriving DecidableEq, Repr

inductive ExclusionReason where
  | oneCellUnobserved
  | belowMinimum
  deriving DecidableEq, Repr

structure ClassCounts where
  present : Nat
  absent : Nat
  deriving DecidableEq, Repr

structure ClassExclusion (κ : Type*) where
  tokenClass : κ
  reason : ExclusionReason
  counts : ClassCounts
  deriving DecidableEq, Repr

structure ReadRatesSuccess (κ V : Type*) where
  records : List (Record κ V)
  excluded : List (ClassExclusion κ)
  minimum : Nat

/-- Every value on which the Clojure reader branches before the population
projection. The snapshot error retains its exact refusal constructor; the two
optional failures pass through the identity and descriptor checks. -/
structure ReadRatesInput (κ V : Type*) where
  snapshot : Except ReadRatesRefusal (List (Label κ V))
  identityFailure : Option ReadRatesRefusal
  mechanismIdentityPresent : Bool
  descriptorFailure : Option ReadRatesRefusal
  codeIdentityMatches : Bool
  labelKeysUnique : Bool
  seenClasses : List κ

def readerMinimum : Nat := 5

def classCounts [DecidableEq κ] (c : κ) (rs : List (Record κ V)) : ClassCounts :=
  { present := (rs.filter fun r => decide
      (r.tokenClass = c ∧ r.admitted = some .present)).length
    absent := (rs.filter fun r => decide
      (r.tokenClass = c ∧ r.admitted = some .absent)).length }

def exclusionReason (n : ClassCounts) : Option ExclusionReason :=
  if n.present = 0 ∨ n.absent = 0 then some .oneCellUnobserved
  else if n.present < readerMinimum ∨ n.absent < readerMinimum then some .belowMinimum
  else none

def readRatesSuccess [DecidableEq κ] (loaded : κ → Mechanism)
    (labels : List (Label κ V)) (seenClasses : List κ) : ReadRatesSuccess κ V :=
  let current := recordsFor loaded labels
  let classes := (seenClasses ++ current.map Record.tokenClass).eraseDups
  let excluded := classes.filterMap fun c =>
    (exclusionReason (classCounts c current)).map fun reason =>
      { tokenClass := c, reason := reason, counts := classCounts c current }
  let eligible := classes.filter fun c => (exclusionReason (classCounts c current)).isNone
  { records := current.filter fun r => decide (r.tokenClass ∈ eligible)
    excluded := excluded
    minimum := readerMinimum }

/-- Total model of `observation-label-reader/read-rates-inputs`. Store and
identity failures refuse in Clojure order. Minimum and coverage do not refuse
the whole read: `readRatesSuccess` excludes only the affected classes. -/
def readRatesInputs [DecidableEq κ] (loaded : κ → Mechanism)
    (input : ReadRatesInput κ V) : Except ReadRatesRefusal (ReadRatesSuccess κ V) :=
  match input.snapshot with
  | .error e => .error e
  | .ok labels =>
    match input.identityFailure with
    | some e => .error e
    | none => if !input.mechanismIdentityPresent then .error .mechanismIdentityRequired
      else match input.descriptorFailure with
      | some e => .error e
      | none => if !input.codeIdentityMatches then .error .codeIdentityMismatch
        else if !input.labelKeysUnique then .error .duplicateLabelKey
        else .ok (readRatesSuccess loaded labels input.seenClasses)

/-- Exact success condition, including the constructed success value. -/
theorem readRatesInputs_ok_iff [DecidableEq κ] (loaded : κ → Mechanism)
    (input : ReadRatesInput κ V) (out : ReadRatesSuccess κ V) :
    readRatesInputs loaded input = .ok out ↔
      ∃ labels, input.snapshot = .ok labels ∧
        input.identityFailure = none ∧ input.mechanismIdentityPresent = true ∧
        input.descriptorFailure = none ∧ input.codeIdentityMatches = true ∧
        input.labelKeysUnique = true ∧
        out = readRatesSuccess loaded labels input.seenClasses := by
  rcases input with ⟨snapshot, identityFailure, mechanismIdentityPresent,
    descriptorFailure, codeIdentityMatches, labelKeysUnique, seenClasses⟩
  cases snapshot <;> cases identityFailure <;> cases mechanismIdentityPresent <;>
    cases descriptorFailure <;> cases codeIdentityMatches <;> cases labelKeysUnique <;>
    simp [readRatesInputs] <;> constructor <;> intro h <;> cases h <;> rfl

/-- A successful read contains exactly the current-mechanism records whose
class passes both-cell coverage and the five-per-cell threshold. -/
theorem readRatesInputs_ok_records [DecidableEq κ] (loaded : κ → Mechanism)
    (input : ReadRatesInput κ V) (out : ReadRatesSuccess κ V)
    (h : readRatesInputs loaded input = .ok out) :
    ∃ labels, input.snapshot = .ok labels ∧
      out.records = (readRatesSuccess loaded labels input.seenClasses).records := by
  have hi := (readRatesInputs_ok_iff loaded input out).mp h
  obtain ⟨labels, hs, _, _, _, _, _, hout⟩ := hi
  exact ⟨labels, hs, by simpa [hout]⟩

def emptyReadRatesInput (snapshot : Except ReadRatesRefusal (List (Label Unit Unit))) :
    ReadRatesInput Unit Unit :=
  { snapshot := snapshot, identityFailure := none,
    mechanismIdentityPresent := true, descriptorFailure := none,
    codeIdentityMatches := true, labelKeysUnique := true, seenClasses := [] }

/-! Each top-level refusal branch and one success are executable instances. -/

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded (emptyReadRatesInput (.error .storeUninitialized)) =
      .error .storeUninitialized := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded (emptyReadRatesInput (.error .pathRequired)) =
      .error .pathRequired := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded (emptyReadRatesInput (.error .invalidLabelStore)) =
      .error .invalidLabelStore := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with identityFailure := some .identityFailure } =
      .error .identityFailure := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with mechanismIdentityPresent := false } =
      .error .mechanismIdentityRequired := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with descriptorFailure := some .noMechanicalCheck } =
      .error .noMechanicalCheck := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with descriptorFailure := some .checkDescriptorMismatch } =
      .error .checkDescriptorMismatch := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with descriptorFailure := some .codeIdentityUnregistered } =
      .error .codeIdentityUnregistered := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with codeIdentityMatches := false } =
      .error .codeIdentityMismatch := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      { emptyReadRatesInput (.ok []) with labelKeysUnique := false } =
      .error .duplicateLabelKey := rfl

example (loaded : Unit → Mechanism) :
    readRatesInputs loaded
      (emptyReadRatesInput (.ok [])) =
      .ok { records := [], excluded := [], minimum := 5 } := by
  rfl

theorem current_iff (loaded : κ → Mechanism) (labels : List (Label κ V)) (l : Label κ V) :
    l ∈ currentPopulation loaded labels ↔
      l ∈ labels ∧ l.mechanism = some (loaded l.record.tokenClass) := by
  simp [currentPopulation]
theorem wrongMechanismExcluded (loaded : κ → Mechanism) (labels : List (Label κ V))
    (l : Label κ V) (h : l.mechanism ≠ some (loaded l.record.tokenClass)) :
    l ∉ currentPopulation loaded labels := by
  simp [currentPopulation, h]
theorem unstampedExcluded (loaded : κ → Mechanism) (labels : List (Label κ V))
    (l : Label κ V) (h : l.mechanism = none) : l ∉ currentPopulation loaded labels := by
  simp [currentPopulation, h]
theorem everyCountedRecordHasCurrentIdentity (loaded : κ → Mechanism)
    (labels : List (Label κ V)) (r : Record κ V) (h : r ∈ recordsFor loaded labels) :
    ∃ l ∈ labels, l.record = r ∧ l.mechanism = some (loaded r.tokenClass) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  have hp := (current_iff loaded labels l).mp hl
  exact ⟨l, hp.1, rfl, hp.2⟩
example : (some ({name := "C3", source := "sha"} : Mechanism)) ≠
    some ({name := "C4", source := "sha"} : Mechanism) := by decide
example : (some ({name := "C3", source := "old"} : Mechanism)) ≠
    some ({name := "C3", source := "new"} : Mechanism) := by decide
/-! Named instances of the per-class exclusion rule, for comparison with
`observation-label-reader/rates-inputs` (futon2 `scripts/wm_alignment_r7_reader.clj`). -/

/-- A class with an empty cell is excluded as one-cell-unobserved, before the minimum is looked at. -/
theorem exclusionReason_zero_cell :
    exclusionReason { present := 0, absent := 3 } = some .oneCellUnobserved := by decide

/-- Both cells observed but one below five: excluded as below-minimum. -/
theorem exclusionReason_below_minimum :
    exclusionReason { present := 5, absent := 4 } = some .belowMinimum := by decide

/-- Five in each cell: not excluded. -/
theorem exclusionReason_eligible :
    exclusionReason { present := 5, absent := 5 } = none := by decide

end DarkTower.WarMachine.Proof2.ChannelIdentity
