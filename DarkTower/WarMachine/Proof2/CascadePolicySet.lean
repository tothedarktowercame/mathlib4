import DarkTower.WarMachine.Holes

/-!
# The cascade-grain policy set

The supplied menu ranges over the same ordered cascade keys used by the
production habit prior. Provenance and typed absences retain their existing
meaning; declaring this set does not fill missing identity information.
-/

namespace DarkTower.WarMachine.Proof2.CascadePolicySet

/-- The cascade-grain policy key: `[mission, ordered pattern ids, semilattice]`
(`cascade_prior.clj` `policy-key`). Pattern ORDER in `shown` is kept; semilattice
edge order is not. -/
structure PolicyKey (M P : Type*) where
  mission : M
  shown : List P
  semilattice : List (P × P)
  deriving DecidableEq

/-- What `policy-key-for` records ABOUT the key it built: the three standing
absences, carried rather than silently defaulted. -/
structure KeyProvenance where
  /-- A1: the mission slot was filled from a target that may be an INSTANCE
  below the mission. -/
  missionMayBeInstance : Bool
  /-- A2: `shown` came from the constructor replay, because the click carries no
  precedence. -/
  shownFromReplay : Bool
  /-- A3: no reader maps containment and co-application edges, so the
  semilattice is empty. -/
  semilatticeUnmapped : Bool

/-- `policy-key-for`'s five typed refusals (`:34-65`). None of them is a zero
count: a record with no key is EXCLUDED and reported. -/
inductive KeyAbsence where
  | enactmentNamesNoCandidate
  | candidateNotInClick
  | targetAbsent
  | precedenceAbsent (distinctPrecedences : ℕ)
  | noPolicyIdentity
  deriving DecidableEq

/-- **PARTIAL 2026-12-07 — the set of keys only; the click's field keeps one
family row per declaration, with failures.** See `familiesForField`.

The extensional set of cascade keys in the supplied policy menu. -/
def cascadePolicySet (menu : List (PolicyKey M P)) : Set (PolicyKey M P) :=
  {key | key ∈ menu}

@[simp] theorem mem_cascadePolicySet (menu : List (PolicyKey M P))
    (key : PolicyKey M P) : key ∈ cascadePolicySet menu ↔ key ∈ menu := Iff.rfl

/-! ## The pre-choice field's first four engineering checks

Friston 2017, `refs/friston2017.txt:221-231`, supplies only a finite set of
policies, each returning a sequence of actions. Graph loading and source-shape
checks are engineering checks with no literature source found.
-/

inductive SourceKind where
  | absent
  | head
  | itemSection
  | other
  deriving DecidableEq, Repr

/-- The fields read by `families-for-field`'s outer `cond`. `sourceAbsent`
retains the caller's typed reason; an absent item line is `none`. -/
structure Declaration (Target Failure : Type*) where
  targetId : Target
  sourceKind : SourceKind
  sourceAbsent : Option Failure
  itemLine : Option Int
  deriving DecidableEq, Repr

inductive FieldFailure (Failure : Type*) where
  | reported (reason : Failure)
  | sourceKindUnsupported
  | targetItemLineAbsent
  deriving DecidableEq, Repr

inductive GraphLoad (Failure : Type*) where
  | loaded
  | refused (reason : Failure)
  deriving DecidableEq, Repr

/-- A row always retains its target. A failed row has one failure and no
policy payload; a computed row carries the payload produced by the later
digest/reading/square/policy-family stages. -/
inductive FamilyResult (Target Failure Payload : Type*) where
  | failed (targetId : Target) (failure : FieldFailure Failure)
  | computed (targetId : Target) (payload : Payload)
  deriving DecidableEq, Repr

@[simp] def FamilyResult.targetId : FamilyResult Target Failure Payload → Target
  | .failed target _ => target
  | .computed target _ => target

def positiveItemLine : Option Int → Bool
  | some n => decide (0 < n)
  | none => false

/-- **Assumption, not something the Clojure does.** The Clojure does not
re-target a computed row: `policy-family` takes the row's target id from the
reading it is given. `withTarget` records the assumption that the reading
returned for a declaration carries that declaration's target id. A reading
with a different target id would give a row the Lean does not describe. -/
def FamilyResult.withTarget (target : Target) :
    FamilyResult Target Failure Payload → FamilyResult Target Failure Payload
  | .failed _ failure => .failed target failure
  | .computed _ payload => .computed target payload

@[simp] theorem FamilyResult.withTarget_targetId
    (result : FamilyResult Target Failure Payload) (target : Target) :
    (result.withTarget target).targetId = target := by
  cases result <;> rfl

def familyForDeclaration (graph : GraphLoad Failure)
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload)
    (declaration : Declaration Target Failure) : FamilyResult Target Failure Payload :=
  match graph with
    | .refused reason => .failed declaration.targetId (.reported reason)
    | .loaded =>
      match declaration.sourceAbsent with
      | some reason => .failed declaration.targetId (.reported reason)
      | none =>
        match declaration.sourceKind with
        | .other => .failed declaration.targetId .sourceKindUnsupported
        | .itemSection =>
          if positiveItemLine declaration.itemLine then
            (compute declaration).withTarget declaration.targetId
          else .failed declaration.targetId .targetItemLineAbsent
        | .absent => (compute declaration).withTarget declaration.targetId
        | .head => (compute declaration).withTarget declaration.targetId

@[simp] theorem familyForDeclaration_targetId (graph : GraphLoad Failure)
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload)
    (declaration : Declaration Target Failure) :
    (familyForDeclaration graph compute declaration).targetId = declaration.targetId := by
  rcases declaration with ⟨target, kind, absent, itemLine⟩
  cases graph <;> cases absent <;> cases kind <;>
    by_cases h : positiveItemLine itemLine <;>
      simp [familyForDeclaration, h] <;>
      generalize hr : compute _ = result <;> cases result <;> rfl

/-- The outer boundary of Clojure `families-for-field`. `compute` is an
explicit input standing for the out-of-scope digest, reading, occurrence-square
and `policy-family` work in the final `:else` branch. No row is dropped and no
whole-field `Except` is introduced. -/
def familiesForField (graph : GraphLoad Failure)
    (declarations : List (Declaration Target Failure))
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload) :
    List (FamilyResult Target Failure Payload) :=
  declarations.map (familyForDeclaration graph compute)

@[simp] theorem familiesForField_length (graph : GraphLoad Failure)
    (declarations : List (Declaration Target Failure))
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload) :
    (familiesForField graph declarations compute).length = declarations.length := by
  simp [familiesForField]

@[simp] theorem familiesForField_targets (graph : GraphLoad Failure)
    (declarations : List (Declaration Target Failure))
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload) :
    (familiesForField graph declarations compute).map FamilyResult.targetId =
      declarations.map Declaration.targetId := by
  induction declarations with
  | nil => rfl
  | cons d ds ih =>
    change (familyForDeclaration graph compute d).targetId ::
      (familiesForField graph ds compute).map FamilyResult.targetId =
      d.targetId :: ds.map Declaration.targetId
    rw [familyForDeclaration_targetId, ih]

theorem familiesForField_refused (reason : Failure)
    (declarations : List (Declaration Target Failure))
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload) :
    familiesForField (.refused reason) declarations compute =
      declarations.map fun d => FamilyResult.failed d.targetId (.reported reason) := by
  simp [familiesForField, familyForDeclaration]

def fixtureCompute (d : Declaration Nat String) : FamilyResult Nat String Unit :=
  .computed d.targetId ()

def headDeclaration (target : Nat) : Declaration Nat String :=
  { targetId := target, sourceKind := .head, sourceAbsent := none, itemLine := none }

theorem graph_refusal_instance :
    familiesForField (.refused "graph-path-not-supplied") [headDeclaration 1]
      fixtureCompute = [.failed 1 (.reported "graph-path-not-supplied")] := rfl

theorem source_absent_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .head,
         sourceAbsent := some "target-source-path-absent", itemLine := none }]
      fixtureCompute = [.failed 1 (.reported "target-source-path-absent")] := rfl

theorem unsupported_kind_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .other, sourceAbsent := none, itemLine := none }]
      fixtureCompute = [.failed 1 .sourceKindUnsupported] := rfl

theorem item_line_absent_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .itemSection, sourceAbsent := none, itemLine := none }]
      fixtureCompute = [.failed 1 .targetItemLineAbsent] := rfl

theorem success_two_entries_instance :
    familiesForField .loaded [headDeclaration 1, headDeclaration 2] fixtureCompute =
      [.computed 1 (), .computed 2 ()] := rfl

theorem duplicate_target_rows_instance :
    familiesForField .loaded [headDeclaration 1, headDeclaration 1] fixtureCompute =
      [.computed 1 (), .computed 1 ()] := rfl

theorem source_absent_precedes_kind_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .other,
         sourceAbsent := some "source-absent", itemLine := none }]
      fixtureCompute = [.failed 1 (.reported "source-absent")] := rfl

theorem graph_precedes_source_absent_instance :
    familiesForField (.refused "graph-refused")
      [{ targetId := 1, sourceKind := .head,
         sourceAbsent := some "source-absent", itemLine := none }]
      fixtureCompute = [.failed 1 (.reported "graph-refused")] := rfl

/-! ## Reads before `policy-family`

These are engineering read checks. The filesystem operations themselves are
explicit results; this section states their short-circuiting composition.
-/

inductive DigestRead (Failure Digest : Type*) where
  | failed (reason : Failure)
  | read (digest : Digest)
  deriving DecidableEq, Repr

structure ReadingRead (Digest Reading : Type*) where
  value : Reading
  absent : Bool
  excerptDigest : Digest
  analysisDigest : Digest
  deriving DecidableEq, Repr

structure SquaresRead (Failure Squares : Type*) where
  value : Squares
  absentReason : Option Failure
  deriving DecidableEq, Repr

def FamilyResult.mapPayload (f : Payload → Payload') :
    FamilyResult Target Failure Payload → FamilyResult Target Failure Payload'
  | .failed target failure => .failed target failure
  | .computed target payload => .computed target (f payload)

/-- The portion of `families-for-field` after its outer `cond` and before the
inside of `policy-family`. `policyFamily` is that later constructor;
`attachContract` models attaching a present source contract to every policy in
its computed payload; `enrichSquaresFailure` adds the reading's excerpt and
analysis digests to an absent-square reason. -/
def computeFamily (target : Target) (exception : Option Failure)
    (digest : DigestRead Failure Digest) (reading : ReadingRead Digest Reading)
    (squares : SquaresRead Failure Squares) (requireSquares : Bool)
    (emptySquares : Squares)
    (enrichSquaresFailure : Failure → Digest → Digest → Failure)
    (policyFamily : Reading → Squares → FamilyResult Target Failure Payload)
    (attachContract : Payload → Payload) : FamilyResult Target Failure Payload :=
  match exception with
  | some reason => .failed target (.reported reason)
  | none =>
    match digest with
    | .failed reason => .failed target (.reported reason)
    | .read _ =>
      if reading.absent then
        (policyFamily reading.value emptySquares).mapPayload attachContract
      else
        match squares.absentReason with
        | some reason =>
          if requireSquares then
            .failed target (.reported
              (enrichSquaresFailure reason reading.excerptDigest reading.analysisDigest))
          else (policyFamily reading.value squares.value).mapPayload attachContract
        | none => (policyFamily reading.value squares.value).mapPayload attachContract

def fixtureReading (absent : Bool) : ReadingRead Nat String :=
  { value := "reading", absent := absent, excerptDigest := 11, analysisDigest := 22 }

def fixtureSquares (reason : Option String) : SquaresRead String String :=
  { value := "squares", absentReason := reason }

def fixturePolicyFamily (_reading _squares : String) : FamilyResult Nat String String :=
  .computed 99 "policy"

def fixtureEnrich (reason : String) (excerpt analysis : Nat) : String :=
  reason ++ ":" ++ toString excerpt ++ ":" ++ toString analysis

theorem digest_failure_instance :
    computeFamily 1 none (.failed "target-head-template-only") (fixtureReading false)
      (fixtureSquares (some "occurrence-squares-not-authored")) true "empty"
      fixtureEnrich fixturePolicyFamily (· ++ "+contract") =
      .failed 1 (.reported "target-head-template-only") := rfl

theorem source_unreadable_instance :
    computeFamily 1 (some "target-source-unreadable") (.read 7) (fixtureReading false)
      (fixtureSquares none) false "empty" fixtureEnrich fixturePolicyFamily id =
      .failed 1 (.reported "target-source-unreadable") := rfl

theorem required_squares_absent_instance :
    computeFamily 1 none (.read 7) (fixtureReading false)
      (fixtureSquares (some "occurrence-squares-not-authored")) true "empty"
      fixtureEnrich fixturePolicyFamily id =
      .failed 1 (.reported "occurrence-squares-not-authored:11:22") := rfl

theorem successful_family_instance :
    computeFamily 1 none (.read 7) (fixtureReading false) (fixtureSquares none)
      true "empty" fixtureEnrich fixturePolicyFamily (· ++ "+contract") =
      .computed 99 "policy+contract" := rfl

theorem digest_precedes_squares_instance :
    computeFamily 1 none (.failed "digest-failed") (fixtureReading false)
      (fixtureSquares (some "squares-absent")) true "empty"
      fixtureEnrich fixturePolicyFamily id = .failed 1 (.reported "digest-failed") := rfl

theorem absent_reading_skips_squares_instance :
    computeFamily 1 none (.read 7) (fixtureReading true)
      (fixtureSquares (some "must-not-be-read")) true "empty"
      fixtureEnrich fixturePolicyFamily id = .computed 99 "policy" := rfl

theorem optional_squares_absent_instance :
    computeFamily 1 none (.read 7) (fixtureReading false)
      (fixtureSquares (some "occurrence-squares-not-authored")) false "empty"
      fixtureEnrich fixturePolicyFamily id = .computed 99 "policy" := rfl

/-- Packet-a's preservation theorem applies unchanged to the real computed
branch: `computeFamily` may fail or compute, but `familiesForField` retains and
re-targets exactly one result per declaration. -/
theorem familiesForField_computeFamily_targets (graph : GraphLoad Failure)
    (declarations : List (Declaration Target Failure))
    (compute : Declaration Target Failure → FamilyResult Target Failure Payload) :
    (familiesForField graph declarations compute).map FamilyResult.targetId =
      declarations.map Declaration.targetId :=
  familiesForField_targets graph declarations compute

#print axioms PolicyKey
#print axioms KeyProvenance
#print axioms KeyAbsence
#print axioms cascadePolicySet
#print axioms mem_cascadePolicySet
theorem item_line_zero_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .itemSection, sourceAbsent := none, itemLine := some 0 }]
      fixtureCompute = [.failed 1 .targetItemLineAbsent] := by decide

theorem item_line_positive_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .itemSection, sourceAbsent := none, itemLine := some 3 }]
      fixtureCompute = [.computed 1 ()] := by decide

theorem duplicate_target_failed_rows_instance :
    familiesForField .loaded
      [{ targetId := 1, sourceKind := .head,
         sourceAbsent := some "target-source-path-absent", itemLine := none },
       { targetId := 1, sourceKind := .other, sourceAbsent := none, itemLine := none }]
      fixtureCompute =
      [.failed 1 (.reported "target-source-path-absent"), .failed 1 .sourceKindUnsupported] := rfl

#print axioms familiesForField_length
#print axioms familiesForField_targets
#print axioms familiesForField_refused

end DarkTower.WarMachine.Proof2.CascadePolicySet
