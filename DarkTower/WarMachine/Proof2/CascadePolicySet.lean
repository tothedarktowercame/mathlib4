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

/-- **The set of keys of the click's policy field.** The field itself (one
family row per declaration, kept policies, ordered failures, excluded
retraction ids) is stated by `familiesForField`, `computeFamily` and
`policyFamily`; this set is its projection (`cascadePolicySet_fieldKeys`),
which forgets rows, order, duplicates across rows and failures.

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

/-! ## The complete family row and ordered failure ledger -/

inductive FamilyStatus where
  | failed
  | computed
  deriving DecidableEq, Repr

/-- The common carrier returned per target by Clojure `policy-family`.
`distinctCount` and `failureCount` below are derived, rather than stored, so
they cannot disagree with their lists. The production `reported-count` is not
present here because the reported policy list is an input to the next packet. -/
structure FamilyRow (Target Policy Failure RetractionId : Type*) where
  status : FamilyStatus
  targetId : Target
  policies : List Policy
  failures : List Failure
  excludedRetractionIds : List RetractionId
  deriving DecidableEq, Repr

def FamilyRow.distinctCount (row : FamilyRow Target Policy Failure RetractionId) : Nat :=
  row.policies.length

def FamilyRow.failureCount (row : FamilyRow Target Policy Failure RetractionId) : Nat :=
  row.failures.length

@[simp] theorem FamilyRow.distinctCount_eq (row : FamilyRow Target Policy Failure RetractionId) :
    row.distinctCount = row.policies.length := rfl

@[simp] theorem FamilyRow.failureCount_eq (row : FamilyRow Target Policy Failure RetractionId) :
    row.failureCount = row.failures.length := rfl

/-- Adapter for the single-result carrier used by packets a/b. Those packets
have one failure or a computed payload and no retraction ledger. The caller
states how a computed payload exposes its policy list. -/
def FamilyResult.toFamilyRow (policiesOf : Payload → List Policy) :
    FamilyResult Target Failure Payload →
      FamilyRow Target Policy (FieldFailure Failure) RetractionId
  | .failed target failure =>
      { status := .failed, targetId := target, policies := [], failures := [failure],
        excludedRetractionIds := [] }
  | .computed target payload =>
      { status := .computed, targetId := target, policies := policiesOf payload, failures := [],
        excludedRetractionIds := [] }

/-- The ordered ledger part of Clojure `target-policy-family/policy-family`.
The kept policies and every failure group are inputs: their construction is
R6c2. An absent reading has its single registry failure and bypasses every
present-reading group. For a present reading the order is void citations,
retained-revision failures, seed-not-in-graph, isolated-seed, the supplied
retraction failures, and finally `emptyPolicyFailure` exactly when no policy
is kept. -/
def policyFamilyLedger (target : Target) (readingAbsent : Option Failure)
    (kept : List Policy) (voidFailures retainedFailures : List Failure)
    (seedNotInGraph isolatedSeed : Option Failure) (retractionFailures : List Failure)
    (emptyPolicyFailure : Failure) (excludedRetractionIds : List RetractionId) :
    FamilyRow Target Policy Failure RetractionId :=
  match readingAbsent with
  | some failure =>
    { status := .failed, targetId := target, policies := [], failures := [failure],
      excludedRetractionIds := [] }
  | none =>
    let failures := voidFailures ++ retainedFailures ++ seedNotInGraph.toList ++
      isolatedSeed.toList ++ retractionFailures ++
      (if kept.isEmpty then [emptyPolicyFailure] else [])
    { status := if kept.isEmpty then .failed else .computed
      targetId := target
      policies := kept
      failures := failures
      excludedRetractionIds := excludedRetractionIds }

theorem stale_reading_ledger_instance :
    policyFamilyLedger 1 (some "stale-target-reading") ([] : List Nat) [] [] none none []
      "empty-policy-family" ([] : List Nat) =
      { status := .failed, targetId := 1, policies := [],
        failures := ["stale-target-reading"], excludedRetractionIds := [] } := rfl

theorem no_current_reading_ledger_instance :
    policyFamilyLedger 1 (some "no-current-target-reading") ([] : List Nat) [] [] none none []
      "empty-policy-family" ([] : List Nat) =
      { status := .failed, targetId := 1, policies := [],
        failures := ["no-current-target-reading"], excludedRetractionIds := [] } := rfl

theorem void_failure_group_instance :
    policyFamilyLedger 1 none [10] ["void-pattern-citation"] [] none none []
      "empty-policy-family" ([] : List Nat) =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["void-pattern-citation"], excludedRetractionIds := [] } := rfl

theorem retained_failure_group_instance :
    policyFamilyLedger 1 none [10] [] ["retained-failure"] none none []
      "empty-policy-family" ([] : List Nat) =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["retained-failure"], excludedRetractionIds := [] } := rfl

theorem seed_failure_group_instance :
    policyFamilyLedger 1 none [10] [] [] (some "seed-not-in-graph")
      (some "isolated-seed") [] "empty-policy-family" ([] : List Nat) =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["seed-not-in-graph", "isolated-seed"], excludedRetractionIds := [] } := rfl

theorem retraction_failure_group_instance :
    policyFamilyLedger 1 none [10] [] [] none none ["retraction-failure"]
      "empty-policy-family" ([] : List Nat) =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["retraction-failure"], excludedRetractionIds := [] } := rfl

theorem empty_failure_group_instance :
    policyFamilyLedger 1 none ([] : List Nat) [] [] none none []
      "empty-policy-family" ([] : List Nat) =
      { status := .failed, targetId := 1, policies := [],
        failures := ["empty-policy-family"], excludedRetractionIds := [] } := rfl

theorem two_failure_groups_order_instance :
    policyFamilyLedger 1 none [10] ["void"] ["retained"] none none []
      "empty" ([] : List Nat) =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["void", "retained"], excludedRetractionIds := [] } := rfl

theorem all_five_failure_groups_order_instance :
    policyFamilyLedger 1 none ([] : List Nat) ["void"] ["retained"] (some "unknown")
      (some "isolated") ["retraction"] "empty" ([] : List Nat) =
      { status := .failed, targetId := 1, policies := [],
        failures := ["void", "retained", "unknown", "isolated", "retraction", "empty"],
        excludedRetractionIds := [] } := rfl

theorem empty_with_other_failures_instance :
    policyFamilyLedger 1 none ([] : List Nat) ["void"] [] none none ["retraction"]
      "empty" ([] : List Nat) =
      { status := .failed, targetId := 1, policies := [],
        failures := ["void", "retraction", "empty"], excludedRetractionIds := [] } := rfl

theorem computed_with_failures_instance :
    policyFamilyLedger 1 none [10] ["void"] [] none none ["retraction"]
      "empty" [77] =
      { status := .computed, targetId := 1, policies := [10],
        failures := ["void", "retraction"], excludedRetractionIds := [77] } := rfl

/-! ## Structural first-occurrence deduplication -/

def deduplicateBy [DecidableEq Identity] (identity : Policy → Identity)
    (policies : List Policy) : List Policy :=
  (policies.reverse.pwFilter fun left right => identity left ≠ identity right).reverse

theorem mem_deduplicateBy [DecidableEq Identity] (identity : Policy → Identity)
    {policy : Policy} {policies : List Policy}
    (h : policy ∈ deduplicateBy identity policies) : policy ∈ policies := by
  have hpw : policy ∈ policies.reverse.pwFilter
      (fun left right => identity left ≠ identity right) := by
    simpa [deduplicateBy] using h
  have hrev : policy ∈ policies.reverse := List.pwFilter_subset _ hpw
  simpa using hrev

theorem identities_nodup_deduplicateBy [DecidableEq Identity] (identity : Policy → Identity)
    (policies : List Policy) : (deduplicateBy identity policies).map identity |>.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  simp only [deduplicateBy, List.pairwise_reverse]
  simpa [ne_comm] using
    (List.pairwise_pwFilter (R := fun left right : Policy => identity left ≠ identity right)
      policies.reverse)

structure KeptPolicy (Policy : Type*) where
  policy : Policy
  twinProvenanceAttached : Bool
  deriving DecidableEq, Repr

inductive PolicyOrigin where
  | reported
  | retraction
  deriving DecidableEq, Repr

structure OriginPolicy (Policy : Type*) where
  policy : Policy
  origin : PolicyOrigin
  deriving DecidableEq, Repr

/-- The Clojure kept list: first reported policy per identity; a retained twin
marks the base entry as carrying retained provenance; retained non-twins enter
after the base; a final first-occurrence dedup matches the production code. -/
def keptPolicies [DecidableEq Identity] (identity : Policy → Identity)
    (reported retained : List Policy) : List (KeptPolicy Policy) :=
  let base := deduplicateBy identity reported
  let retainedUnique := deduplicateBy identity retained
  let baseIds := base.map identity
  let markedBase := base.map fun policy =>
    { policy := policy
      twinProvenanceAttached := decide (identity policy ∈ retainedUnique.map identity) }
  let newRetained := retainedUnique.filter fun policy => decide (identity policy ∉ baseIds)
  deduplicateBy (fun entry => identity entry.policy)
    (markedBase ++ newRetained.map fun policy =>
      { policy := policy, twinProvenanceAttached := false })

/-- Retraction ids are taken from the first-occurrence dedup of reported rows
followed by retraction rows. Thus a retraction sharing a reported identity has
no excluded id. `stableId` is the production hash, supplied rather than
restated. -/
def excludedRetractionIds [DecidableEq Identity] (identity : Policy → Identity)
    (stableId : Target → Identity → PolicyId) (target : Target)
    (reported retractions : List Policy) : List PolicyId :=
  let oldRoute := deduplicateBy (fun entry : OriginPolicy Policy => identity entry.policy)
    (reported.map (fun policy => { policy := policy, origin := .reported }) ++
      retractions.map (fun policy => { policy := policy, origin := .retraction }))
  (oldRoute.filter fun entry => entry.origin = .retraction).map fun entry =>
    stableId target (identity entry.policy)

theorem excludedRetractionIds_eq_first_retraction_origins [DecidableEq Identity]
    (identity : Policy → Identity) (stableId : Target → Identity → PolicyId)
    (target : Target) (reported retractions : List Policy) :
    excludedRetractionIds identity stableId target reported retractions =
      ((deduplicateBy (fun entry : OriginPolicy Policy => identity entry.policy)
        (reported.map (fun policy => { policy := policy, origin := .reported }) ++
         retractions.map (fun policy => { policy := policy, origin := .retraction }))).filter
        fun entry => entry.origin = .retraction).map
          (fun entry => stableId target (identity entry.policy)) := rfl

theorem kept_identities_nodup [DecidableEq Identity] (identity : Policy → Identity)
    (reported retained : List Policy) :
    ((keptPolicies identity reported retained).map fun entry => identity entry.policy).Nodup := by
  exact identities_nodup_deduplicateBy (fun entry : KeptPolicy Policy => identity entry.policy) _

theorem kept_identity_origin [DecidableEq Identity] (identity : Policy → Identity)
    (reported retained : List Policy) (entry : KeptPolicy Policy)
    (h : entry ∈ keptPolicies identity reported retained) :
    (∃ policy ∈ reported, identity policy = identity entry.policy) ∨
      ∃ policy ∈ retained, identity policy = identity entry.policy := by
  have hsource := mem_deduplicateBy (fun e : KeptPolicy Policy => identity e.policy) h
  rcases List.mem_append.mp hsource with hbase | hretained
  · obtain ⟨policy, hpolicy, rfl⟩ := List.mem_map.mp hbase
    left
    exact ⟨policy, mem_deduplicateBy identity hpolicy, rfl⟩
  · obtain ⟨policy, hpolicy, rfl⟩ := List.mem_map.mp hretained
    right
    exact ⟨policy, mem_deduplicateBy identity (List.mem_of_mem_filter hpolicy), rfl⟩

theorem retraction_only_identity_not_kept [DecidableEq Identity] (identity : Policy → Identity)
    (reported retained : List Policy) (retraction : Policy)
    (hr : ∀ policy ∈ reported, identity policy ≠ identity retraction)
    (ht : ∀ policy ∈ retained, identity policy ≠ identity retraction) :
    identity retraction ∉ (keptPolicies identity reported retained).map
      (fun entry => identity entry.policy) := by
  intro h
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp h
  rcases kept_identity_origin identity reported retained entry hentry with ho | ho
  · obtain ⟨policy, hp, hid⟩ := ho
    exact hr policy hp (hid.trans heq)
  · obtain ⟨policy, hp, hid⟩ := ho
    exact ht policy hp (hid.trans heq)

def identityNat (n : Nat) := n
def stableIdNat (target identity : Nat) := target * 100 + identity

theorem duplicate_reported_first_kept_instance :
    keptPolicies identityNat [1, 1, 2] [] =
      [{ policy := 1, twinProvenanceAttached := false },
       { policy := 2, twinProvenanceAttached := false }] := by decide

theorem retained_twin_attaches_instance :
    keptPolicies identityNat [1] [1] =
      [{ policy := 1, twinProvenanceAttached := true }] := by decide

theorem retained_non_twin_appends_instance :
    keptPolicies identityNat [1] [2] =
      [{ policy := 1, twinProvenanceAttached := false },
       { policy := 2, twinProvenanceAttached := false }] := by decide

/-- Which duplicate survives: the first. The other instances use policies that
are their own identity and cannot tell the two apart. -/
theorem deduplicateBy_keeps_first_instance :
    deduplicateBy (Prod.fst : Nat × Bool → Nat) [(1, false), (1, true), (2, false)] =
      [(1, false), (2, false)] := by decide

theorem duplicate_new_retained_first_kept_instance :
    keptPolicies identityNat [1] [2, 2] =
      [{ policy := 1, twinProvenanceAttached := false },
       { policy := 2, twinProvenanceAttached := false }] := by decide

theorem retraction_only_excluded_instance :
    keptPolicies identityNat [1] [] =
      [{ policy := 1, twinProvenanceAttached := false }] ∧
    excludedRetractionIds identityNat stableIdNat 9 [1] [2] = [902] := by decide

theorem retraction_equal_reported_has_no_excluded_id_instance :
    excludedRetractionIds identityNat stableIdNat 9 [1] [1] = [] := by decide

theorem empty_reported_one_retained_instance :
    keptPolicies identityNat [] [2] =
      [{ policy := 2, twinProvenanceAttached := false }] := by decide

/-! ## Status, whole-family composition, and key projection -/

theorem policyFamilyLedger_computed_iff (target : Target) (kept : List Policy)
    (void retained : List Failure) (unknown isolated : Option Failure)
    (retraction : List Failure) (empty : Failure) (excluded : List RetractionId) :
    (policyFamilyLedger target none kept void retained unknown isolated retraction empty excluded).status =
        .computed ↔ kept ≠ [] := by
  cases kept <;> simp [policyFamilyLedger]

theorem policyFamilyLedger_empty_failure_last_iff (target : Target) (kept : List Policy)
    (void retained : List Failure) (unknown isolated : Option Failure)
    (retraction : List Failure) (empty : Failure) (excluded : List RetractionId)
    (hfresh : empty ∉ void ++ retained ++ unknown.toList ++ isolated.toList ++ retraction) :
    (policyFamilyLedger target none kept void retained unknown isolated retraction empty excluded).failures.getLast? =
        some empty ↔ kept = [] := by
  cases kept with
  | nil => simp [policyFamilyLedger]
  | cons policy rest =>
    simp only [policyFamilyLedger, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hnot : (void ++ retained ++ unknown.toList ++ isolated.toList ++ retraction).getLast? ≠
        some empty := by
      intro hlast
      obtain ⟨ys, heq⟩ := List.getLast?_eq_some_iff.mp hlast
      apply hfresh
      rw [heq]
      simp
    simp only [List.append_nil]
    constructor
    · intro hlast
      exact (hnot hlast).elim
    · intro himpossible
      cases himpossible

theorem policyFamilyLedger_failureCount (target : Target) (kept : List Policy)
    (void retained : List Failure) (unknown isolated : Option Failure)
    (retraction : List Failure) (empty : Failure) (excluded : List RetractionId) :
    (policyFamilyLedger target none kept void retained unknown isolated retraction empty excluded).failureCount =
      void.length + retained.length + unknown.toList.length + isolated.toList.length +
        retraction.length + (if kept.isEmpty then 1 else 0) := by
  cases kept <;>
    simp [policyFamilyLedger, FamilyRow.failureCount, List.length_append] <;> omega

/-- The present/absent family boundary composed from c1's ledger and c2's
structural construction. Failure groups remain explicit inputs. -/
def policyFamily [DecidableEq Identity] (identity : Policy → Identity)
    (stableId : Target → Identity → PolicyId) (target : Target)
    (readingAbsent : Option Failure) (reported retained retractions : List Policy)
    (voidFailures retainedFailures : List Failure)
    (seedNotInGraph isolatedSeed : Option Failure) (retractionFailures : List Failure)
    (emptyPolicyFailure : Failure) :
    FamilyRow Target (KeptPolicy Policy) Failure PolicyId :=
  policyFamilyLedger target readingAbsent (keptPolicies identity reported retained)
    voidFailures retainedFailures seedNotInGraph isolatedSeed retractionFailures
    emptyPolicyFailure
    (excludedRetractionIds identity stableId target reported retractions)

theorem policyFamily_whole_row_instance :
    policyFamily identityNat stableIdNat 9 none [1, 1] [1] [2]
      ["void"] [] none none [] "empty" =
      { status := .computed, targetId := 9,
        policies := [{ policy := 1, twinProvenanceAttached := true }],
        failures := ["void"], excludedRetractionIds := [902] } := by decide

def fieldKeys (key : Policy → PolicyKey M P)
    (field : List (FamilyRow Target Policy Failure RetractionId)) : List (PolicyKey M P) :=
  field.flatMap fun row => row.policies.map key

theorem cascadePolicySet_fieldKeys (key : Policy → PolicyKey M P)
    (field : List (FamilyRow Target Policy Failure RetractionId)) :
    cascadePolicySet (fieldKeys key field) =
      { k | ∃ row ∈ field, ∃ policy ∈ row.policies, key policy = k } := by
  ext k
  simp [cascadePolicySet, fieldKeys]

def FamilyRow.WellFormed (row : FamilyRow Target Policy Failure RetractionId) : Prop :=
  row.status = .failed → row.policies = []

theorem failed_row_contributes_no_keys (key : Policy → PolicyKey M P)
    (row : FamilyRow Target Policy Failure RetractionId) (hwell : row.WellFormed)
    (hfailed : row.status = .failed) : fieldKeys key [row] = [] := by
  simp [fieldKeys, hwell hfailed]

/-- The ledger's own rows satisfy the invariant `failed_row_contributes_no_keys`
assumes: a failed row has no policies. -/
theorem policyFamilyLedger_wellFormed (target : Target) (readingAbsent : Option Failure)
    (kept : List Policy) (void retained : List Failure) (unknown isolated : Option Failure)
    (retraction : List Failure) (empty : Failure) (excluded : List RetractionId) :
    (policyFamilyLedger target readingAbsent kept void retained unknown isolated retraction
      empty excluded).WellFormed := by
  cases readingAbsent <;> cases kept <;> simp [policyFamilyLedger, FamilyRow.WellFormed]

def duplicateFixtureKey (_policy : Nat) : PolicyKey Unit Nat :=
  { mission := (), shown := [1], semilattice := [] }

def duplicateFixtureRow : FamilyRow Nat Nat String Nat :=
  { status := .computed, targetId := 1, policies := [7], failures := [],
    excludedRetractionIds := [] }

theorem duplicate_rows_projection_loss_instance :
    (fieldKeys duplicateFixtureKey [duplicateFixtureRow, duplicateFixtureRow]).length = 2 ∧
    cascadePolicySet (fieldKeys duplicateFixtureKey [duplicateFixtureRow, duplicateFixtureRow]) =
      { duplicateFixtureKey 7 } := by
  constructor
  · rfl
  · ext key
    simp [cascadePolicySet, fieldKeys, duplicateFixtureKey, duplicateFixtureRow]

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
