import Aesop

/-!
# Engineering independence chain

This file states an engineering invariant of the War Machine runner.  Its only
requirement source is catalogue R9's sentence, recorded in `RD-R9.md`:
"A verdict moves only on evidence its maker did not produce."

The definitions below state the ordered behaviour of
`futon2.aif.r9-checker/check-independence`.  They are not a literature
derivation.  They state no other part of R9: in particular, they do not state
that informative evidence shrinks belief variance, that F falls on average,
that both G terms respond to stress, or that abstention fires under high
uncertainty.

Cryptographic hashes and timestamp parsing are outside this model.  Their
Clojure helper results enter as observed Booleans, named below.
-/

namespace DarkTower.WarMachine.EngineeringIndependenceChain

/-- Which equality failed at Clojure's `join!`.  The enclosing refusal keyword
is always `:r9/unjoinable-producer-reviewer-pair`; `failed-join` carries this
name. -/
inductive JoinName where
  | declaredAuthorToProducerAgent
  | declaredReviewerToReviewerAgent
  | reviewRequestDigest
  | reviewReceiptVerification
  | producerTraceToJob
  | reviewerTraceToJob
  | reviewPrecedesAdmission
  deriving DecidableEq, Repr

/-- Facts read by `futon2.aif.r9-checker/check-independence`, in a form that
retains every absence and Boolean distinction on which it branches.

`producerJobValid` and `reviewerJobValid` are the observations made by
`require-job`: the value is a map and has a nonblank `:job-id`.
`reviewRequestDigestJoin` includes `request-digest`'s SHA-256 comparison.
`reviewPrecedesAdmission` contains `before-or-equal?`'s timestamp
parse/comparison together with both values' presence. `anchorValid` contains `valid-anchor?`'s schema, status,
authority, and checker-source SHA comparison. -/
structure Observation where
  declaredAuthor : Option String
  declaredReviewer : Option String
  producerJobValid : Bool
  reviewerJobValid : Bool
  producerAgent : Option String
  reviewerAgent : Option String
  artifactRefsEqual : Bool
  reviewRequestDigestJoin : Bool
  reviewReceiptVerificationJoin : Bool
  producerTraceJoin : Bool
  reviewerTraceJoin : Bool
  executedReviewWithToolEvents : Bool
  reviewPrecedesAdmission : Bool
  anchorValid : Bool
  deriving DecidableEq, Repr

/-- The successful payload retained by the Clojure admission record. -/
structure Admission where
  author : String
  reviewer : String
  deriving DecidableEq, Repr

/-- The refusal reasons emitted by `check-independence`, preserving the exact
Clojure keyword in each constructor's docstring. -/
inductive Refusal where
  /-- `:r9/producer-identity-missing` -/
  | producerIdentityMissing
  /-- `:r9/reviewer-identity-missing` -/
  | reviewerIdentityMissing
  /-- `:r9/producer-job-missing` -/
  | producerJobMissing
  /-- `:r9/reviewer-job-missing` -/
  | reviewerJobMissing
  /-- `:r9/author-equals-reviewer` -/
  | authorEqualsReviewer
  /-- `:r9/unjoinable-producer-reviewer-pair`, with Clojure's `failed-join`. -/
  | unjoinableProducerReviewerPair (join : JoinName)
  /-- `:r9/artifact-binding-mismatch` -/
  | artifactBindingMismatch
  /-- `:r9/review-execution-missing` -/
  | reviewExecutionMissing
  /-- `:r9/anchor-missing` -/
  | anchorMissing
  deriving DecidableEq, Repr

inductive Result where
  | admitted (admission : Admission)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

/-- One optional-value step in the ordered Clojure chain. -/
def optionStep (value : Option α) (missing : Refusal) (next : α → Result) : Result :=
  match value with
  | none => .refused missing
  | some value => next value

/-- One Boolean guard in the ordered Clojure chain. -/
def boolStep (holds : Bool) (failure : Refusal) (next : Result) : Result :=
  if holds then next else .refused failure

/-- One decidable equality/inequality guard in the ordered Clojure chain. -/
def propStep (holds : Prop) [Decidable holds] (failure : Refusal) (next : Result) : Result :=
  if holds then next else .refused failure

@[simp] theorem optionStep_admitted_iff (value : Option α) (missing : Refusal)
    (next : α → Result) (admission : Admission) :
    optionStep value missing next = .admitted admission ↔
      ∃ x, value = some x ∧ next x = .admitted admission := by
  cases value <;> simp [optionStep]

@[simp] theorem boolStep_admitted_iff (holds : Bool) (failure : Refusal)
    (next : Result) (admission : Admission) :
    boolStep holds failure next = .admitted admission ↔
      holds = true ∧ next = .admitted admission := by
  cases holds <;> simp [boolStep]

@[simp] theorem propStep_admitted_iff (holds : Prop) [Decidable holds] (failure : Refusal)
    (next : Result) (admission : Admission) :
    propStep holds failure next = .admitted admission ↔
      holds ∧ next = .admitted admission := by
  by_cases h : holds <;> simp [propStep, h]

/-- The ordered decision chain of Clojure `check-independence`.  Its order is
observable whenever more than one condition fails, because Clojure throws on
the first refusal. -/
def checkIndependence (o : Observation) : Result :=
  optionStep o.declaredAuthor .producerIdentityMissing fun author =>
  optionStep o.declaredReviewer .reviewerIdentityMissing fun reviewer =>
  boolStep o.producerJobValid .producerJobMissing <|
  boolStep o.reviewerJobValid .reviewerJobMissing <|
  optionStep o.producerAgent .producerIdentityMissing fun producerAgent =>
  optionStep o.reviewerAgent .reviewerIdentityMissing fun reviewerAgent =>
  propStep (author ≠ reviewer) .authorEqualsReviewer <|
  propStep (author = producerAgent)
    (.unjoinableProducerReviewerPair .declaredAuthorToProducerAgent) <|
  propStep (reviewer = reviewerAgent)
    (.unjoinableProducerReviewerPair .declaredReviewerToReviewerAgent) <|
  boolStep o.artifactRefsEqual .artifactBindingMismatch <|
  boolStep o.reviewRequestDigestJoin
    (.unjoinableProducerReviewerPair .reviewRequestDigest) <|
  boolStep o.reviewReceiptVerificationJoin
    (.unjoinableProducerReviewerPair .reviewReceiptVerification) <|
  boolStep o.producerTraceJoin
    (.unjoinableProducerReviewerPair .producerTraceToJob) <|
  boolStep o.reviewerTraceJoin
    (.unjoinableProducerReviewerPair .reviewerTraceToJob) <|
  boolStep o.executedReviewWithToolEvents .reviewExecutionMissing <|
  boolStep o.reviewPrecedesAdmission
    (.unjoinableProducerReviewerPair .reviewPrecedesAdmission) <|
  boolStep o.anchorValid .anchorMissing <|
  .admitted ⟨author, reviewer⟩

/-- Admission is exactly the conjunction of every observation accepted by the
ordered checker.  The statement expands the conditions rather than hiding them
behind a second helper predicate. -/
theorem checkIndependence_admitted_iff (o : Observation) (author reviewer : String) :
    checkIndependence o = .admitted ⟨author, reviewer⟩ ↔
      o.declaredAuthor = some author ∧
      o.declaredReviewer = some reviewer ∧
      o.producerJobValid = true ∧
      o.reviewerJobValid = true ∧
      o.producerAgent = some author ∧
      o.reviewerAgent = some reviewer ∧
      author ≠ reviewer ∧
      o.artifactRefsEqual = true ∧
      o.reviewRequestDigestJoin = true ∧
      o.reviewReceiptVerificationJoin = true ∧
      o.producerTraceJoin = true ∧
      o.reviewerTraceJoin = true ∧
      o.executedReviewWithToolEvents = true ∧
      o.reviewPrecedesAdmission = true ∧
      o.anchorValid = true := by
  simp [checkIndependence]
  aesop

/-- A successful Clojure admission always records distinct author and reviewer
identities. -/
theorem admitted_author_ne_reviewer (o : Observation) (a : Admission)
    (h : checkIndependence o = .admitted a) : a.author ≠ a.reviewer := by
  rw [checkIndependence_admitted_iff] at h
  exact h.2.2.2.2.2.2.1

/-- The complete valid fixture from `futon2.aif.r9-checker-test`, after its
bootstrap anchor is attached, represented by the facts the checker observes. -/
def admittedFixture : Observation where
  declaredAuthor := some "codex-17"
  declaredReviewer := some "claude-15"
  producerJobValid := true
  reviewerJobValid := true
  producerAgent := some "codex-17"
  reviewerAgent := some "claude-15"
  artifactRefsEqual := true
  reviewRequestDigestJoin := true
  reviewReceiptVerificationJoin := true
  producerTraceJoin := true
  reviewerTraceJoin := true
  executedReviewWithToolEvents := true
  reviewPrecedesAdmission := true
  anchorValid := true

theorem admitted_fixture :
    checkIndependence admittedFixture = .admitted ⟨"codex-17", "claude-15"⟩ := by decide

theorem producer_identity_missing_fixture :
    checkIndependence { admittedFixture with declaredAuthor := none } =
      .refused .producerIdentityMissing := by decide

theorem reviewer_identity_missing_fixture :
    checkIndependence { admittedFixture with declaredReviewer := none } =
      .refused .reviewerIdentityMissing := by decide

theorem producer_job_missing_fixture :
    checkIndependence { admittedFixture with producerJobValid := false } =
      .refused .producerJobMissing := by decide

theorem reviewer_job_missing_fixture :
    checkIndependence { admittedFixture with reviewerJobValid := false } =
      .refused .reviewerJobMissing := by decide

theorem author_equals_reviewer_fixture :
    checkIndependence { admittedFixture with
      declaredReviewer := some "codex-17", reviewerAgent := some "codex-17" } =
      .refused .authorEqualsReviewer := by decide

theorem declared_author_join_failure_fixture :
    checkIndependence { admittedFixture with producerAgent := some "other" } =
      .refused (.unjoinableProducerReviewerPair .declaredAuthorToProducerAgent) := by decide

theorem declared_reviewer_join_failure_fixture :
    checkIndependence { admittedFixture with reviewerAgent := some "other" } =
      .refused (.unjoinableProducerReviewerPair .declaredReviewerToReviewerAgent) := by decide

theorem artifact_binding_mismatch_fixture :
    checkIndependence { admittedFixture with artifactRefsEqual := false } =
      .refused .artifactBindingMismatch := by decide

theorem review_request_digest_join_failure_fixture :
    checkIndependence { admittedFixture with reviewRequestDigestJoin := false } =
      .refused (.unjoinableProducerReviewerPair .reviewRequestDigest) := by decide

theorem review_receipt_join_failure_fixture :
    checkIndependence { admittedFixture with reviewReceiptVerificationJoin := false } =
      .refused (.unjoinableProducerReviewerPair .reviewReceiptVerification) := by decide

theorem producer_trace_join_failure_fixture :
    checkIndependence { admittedFixture with producerTraceJoin := false } =
      .refused (.unjoinableProducerReviewerPair .producerTraceToJob) := by decide

theorem reviewer_trace_join_failure_fixture :
    checkIndependence { admittedFixture with reviewerTraceJoin := false } =
      .refused (.unjoinableProducerReviewerPair .reviewerTraceToJob) := by decide

theorem review_execution_missing_fixture :
    checkIndependence { admittedFixture with executedReviewWithToolEvents := false } =
      .refused .reviewExecutionMissing := by decide

theorem review_precedes_admission_join_failure_fixture :
    checkIndependence { admittedFixture with reviewPrecedesAdmission := false } =
      .refused (.unjoinableProducerReviewerPair .reviewPrecedesAdmission) := by decide

theorem anchor_missing_fixture :
    checkIndependence { admittedFixture with anchorValid := false } =
      .refused .anchorMissing := by decide

/-- Clojure resolves declared-author absence before declared-reviewer absence. -/
theorem order_identity_before_reviewer_fixture :
    checkIndependence { admittedFixture with
      declaredAuthor := none, declaredReviewer := none } =
      .refused .producerIdentityMissing := by decide

/-- Clojure resolves equal identities before a later artifact mismatch. -/
theorem order_equal_identity_before_artifact_fixture :
    checkIndependence { admittedFixture with
      declaredReviewer := some "codex-17", reviewerAgent := some "codex-17",
      artifactRefsEqual := false } = .refused .authorEqualsReviewer := by decide

#print axioms checkIndependence_admitted_iff
#print axioms admitted_author_ne_reviewer
#print axioms admitted_fixture

end DarkTower.WarMachine.EngineeringIndependenceChain
