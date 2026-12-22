import DarkTower.WarMachine.Requirements

/-!
# The War Machine runs against the live field

This module makes the field publication and its source pins part of click
conformance.  The projector remains responsible for checking that the bytes
named by a publication digest decode to `LiveFieldPublication.candidates`.

The checker must decode publication `p` from the Giraffe run named by `p.ref`,
independently of the click's own record; a click that supplies both sides proves
nothing.  Exclusion reasons are recorded here, not justified here.  Run
`6bba2043` excluded 143 of 397 candidates, and Joe has not ruled on those
exclusions.
-/

namespace DarkTower.WarMachine.LiveField

structure FieldRef where
  giraffeRunId : String
  manifestSha256 : String
  deriving DecidableEq, Repr

structure SourcePin where
  path : String
  sha256 : String
  deriving DecidableEq, Repr

/-- Reasons recorded against a published item that was not admitted.

An exclusion is the War Machine's own decision about an item it has read in
full (Joe, 2026-12-22).  Only `capabilityWithoutPopulation` is one.  The other
four are what the 2026-12-20 producer recorded when an item could not be read
or classified; they stay here so that old records can be written down, and
`isDecision` is false for them:

* `unreadNew`: the publication had no row for the item;
* `completionDefinitionNotFound`: no completion definition was located in the
  item's file;
* `relationUnrecognised`: the item had no area row, so no relation was read;
* `noBenefitPath`: as recorded by that producer.  In run `512e33df` 57 of its
  58 uses were "no reader row"; the remaining one was the decision now named
  `capabilityWithoutPopulation`, which that record does not distinguish. -/
inductive ExclusionReason where
  | completionDefinitionNotFound
  | unreadNew
  | relationUnrecognised
  | noBenefitPath
  | capabilityWithoutPopulation
  deriving DecidableEq, Repr

/-- True when the reason is a decision about a fully read item, false when it
records a failure to read or classify the item. -/
def ExclusionReason.isDecision : ExclusionReason → Bool
  | .capabilityWithoutPopulation => true
  | .completionDefinitionNotFound => false
  | .unreadNew => false
  | .relationUnrecognised => false
  | .noBenefitPath => false

structure ExcludedCandidate where
  target : String
  reason : Option ExclusionReason
  deriving DecidableEq, Repr

structure LiveFieldPublication where
  ref : FieldRef
  candidates : List String
  sources : List (String × SourcePin)
  deriving DecidableEq, Repr

/-- The facts that must be retained at the selection boundary and at close.
`Acceptance` is abstract: this clause constrains its source, not its form. -/
structure ClickRecord (Acceptance : Type) where
  fieldRef : FieldRef
  admitted : List String
  excluded : List ExcludedCandidate
  selected : String
  selectedSource : Option SourcePin
  readingSource : Option SourcePin
  observationSource : Option SourcePin
  acceptance : Acceptance
  demonstrationField : Option FieldRef

def excludedTargets (r : ClickRecord Acceptance) : List String :=
  r.excluded.map (·.target)

def publicationSource (p : LiveFieldPublication) (target : String) : Option SourcePin :=
  (p.sources.find? (fun row => row.1 == target)).map (·.2)

/- Each named Boolean is also the name reported by `failingConjuncts`. -/
def fieldPublicationMatches (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Bool :=
  r.fieldRef == p.ref

def admittedUnique (r : ClickRecord Acceptance) : Bool :=
  r.admitted.Nodup

def excludedUnique (r : ClickRecord Acceptance) : Bool :=
  (excludedTargets r).Nodup

def admittedExcludedDisjoint (r : ClickRecord Acceptance) : Bool :=
  (excludedTargets r).all (· ∉ r.admitted)

/-- Equality as sets, after the separate no-duplicates checks. -/
def completePublishedField (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Bool :=
  p.candidates.all (· ∈ r.admitted ++ excludedTargets r) &&
    (r.admitted ++ excludedTargets r).all (· ∈ p.candidates)

/-- Every exclusion carries a reason, and the reason is a decision.  An item
that could not be read or classified is not excluded by this clause: listing
it as excluded makes the click non-conforming. -/
def exclusionsTyped (r : ClickRecord Acceptance) : Bool :=
  r.excluded.all (·.reason.any (·.isDecision))

def selectedPublished (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Bool :=
  r.selected ∈ p.candidates

def selectedAdmitted (r : ClickRecord Acceptance) : Bool :=
  r.selected ∈ r.admitted

def selectedSourcePinned (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Bool :=
  r.selectedSource == publicationSource p r.selected && r.selectedSource.isSome

def readingFromSelectedSource (r : ClickRecord Acceptance) : Bool :=
  r.readingSource == r.selectedSource && r.readingSource.isSome

def observationFromSelectedSource (r : ClickRecord Acceptance) : Bool :=
  r.observationSource == r.selectedSource && r.observationSource.isSome

def demonstrationNamesField (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Bool :=
  r.demonstrationField == some p.ref

/-- The live-field part of run-facts conformance, with each conjunct named by
the definition that decides it. -/
def RunsAgainstLiveField (p : LiveFieldPublication) (r : ClickRecord Acceptance) : Prop :=
  fieldPublicationMatches p r = true ∧
  admittedUnique r = true ∧
  excludedUnique r = true ∧
  admittedExcludedDisjoint r = true ∧
  completePublishedField p r = true ∧
  exclusionsTyped r = true ∧
  selectedPublished p r = true ∧
  selectedAdmitted r = true ∧
  selectedSourcePinned p r = true ∧
  readingFromSelectedSource r = true ∧
  observationFromSelectedSource r = true ∧
  demonstrationNamesField p r = true

instance (p : LiveFieldPublication) (r : ClickRecord Acceptance) :
    Decidable (RunsAgainstLiveField p r) := by
  unfold RunsAgainstLiveField
  infer_instance

def failingConjuncts (p : LiveFieldPublication) (r : ClickRecord Acceptance) : List String :=
  [ ("field-publication-matches", fieldPublicationMatches p r),
    ("admitted-unique", admittedUnique r),
    ("excluded-unique", excludedUnique r),
    ("admitted-excluded-disjoint", admittedExcludedDisjoint r),
    ("complete-published-field", completePublishedField p r),
    ("exclusions-typed", exclusionsTyped r),
    ("selected-published", selectedPublished p r),
    ("selected-admitted", selectedAdmitted r),
    ("selected-source-pinned", selectedSourcePinned p r),
    ("reading-from-selected-source", readingFromSelectedSource r),
    ("observation-from-selected-source", observationFromSelectedSource r),
    ("demonstration-names-field", demonstrationNamesField p r) ]
    |>.filterMap fun (name, passed) => if passed then none else some name

/-- Existing `RunFacts` conformance and live-field conformance are one check,
not separate outer-loop criteria. -/
def conforms (p : LiveFieldPublication) (r : ClickRecord Acceptance)
    (facts : Requirements.RunFacts) : Bool :=
  Requirements.conforms facts && decide (RunsAgainstLiveField p r)

namespace Examples

def field : FieldRef := ⟨"giraffe-live-1", "manifest-live-1"⟩
def otherField : FieldRef := ⟨"giraffe-other", "manifest-other"⟩
def pinA : SourcePin := ⟨"/live/A.md", "sha-A"⟩
def pinB : SourcePin := ⟨"/live/B.md", "sha-B"⟩

def publication : LiveFieldPublication where
  ref := field
  candidates := ["A", "B", "C", "D", "E", "F"]
  sources := [("A", pinA), ("B", pinB)]

def good : ClickRecord Unit where
  fieldRef := field
  admitted := ["A", "B", "C", "D", "E"]
  excluded := [⟨"F", some .capabilityWithoutPopulation⟩]
  selected := "A"
  selectedSource := some pinA
  readingSource := some pinA
  observationSource := some pinA
  acceptance := ()
  demonstrationField := some field

def fixedFive := { good with admitted := ["A", "B", "C", "D", "E"], excluded := [] }
def selectedForeign := { good with selected := "Z", selectedSource := none }
def foreignReading := { good with readingSource := some pinB }
def foreignObservation := { good with observationSource := some pinB }
def wrongDemonstration := { good with demonstrationField := some otherField }
def untypedExclusion := { good with excluded := [⟨"F", none⟩] }
def missingCandidate := { good with admitted := ["A", "B", "C", "D"], excluded := [⟨"F", some .capabilityWithoutPopulation⟩] }
def failureListedAsExclusion := { good with excluded := [⟨"F", some .noBenefitPath⟩] }

theorem good_accepted : RunsAgainstLiveField publication good := by decide
theorem fixed_five_refused : ¬ RunsAgainstLiveField publication fixedFive := by decide
theorem selected_foreign_refused : ¬ RunsAgainstLiveField publication selectedForeign := by decide
theorem foreign_reading_refused : ¬ RunsAgainstLiveField publication foreignReading := by decide
theorem foreign_observation_refused : ¬ RunsAgainstLiveField publication foreignObservation := by decide
theorem wrong_demonstration_refused : ¬ RunsAgainstLiveField publication wrongDemonstration := by decide
theorem untyped_exclusion_refused : ¬ RunsAgainstLiveField publication untypedExclusion := by decide
theorem missing_candidate_refused : ¬ RunsAgainstLiveField publication missingCandidate := by decide
theorem failure_listed_as_exclusion_refused :
    ¬ RunsAgainstLiveField publication failureListedAsExclusion := by decide
theorem failure_listed_as_exclusion_fails_only_typed :
    failingConjuncts publication failureListedAsExclusion = ["exclusions-typed"] := by decide

#eval failingConjuncts publication fixedFive
#eval failingConjuncts publication selectedForeign
#eval failingConjuncts publication foreignReading
#eval failingConjuncts publication foreignObservation
#eval failingConjuncts publication wrongDemonstration
#eval failingConjuncts publication untypedExclusion
#eval failingConjuncts publication missingCandidate

end Examples

namespace RealRun6bba2043

/-- A hand transcription of the live field in run
`2026-12-20-6bba2043-9300-4057-8c6c-bca58b33ab3e`: all 254 admitted
and 143 excluded target ids, with the four exclusion reasons used by the run. -/
def field : FieldRef :=
  ⟨"20261220T075450.587Z-7bc41ca4",
   "b704e08cb83d9e2ccaab9905bd426774bfc384891c5afd9f3093aaf2ab6eba94"⟩

def selectedPin : SourcePin :=
  ⟨"/home/joe/code/futon3c/holes/missions/M-typed-memories.md",
   "13398bac747d23631c659e1e55695802032b08c40da6ee1c82d9897b2536f515"⟩

def admitted : List String :=
  ["M-typed-memories",
  "M-prior-mathematics",
  "M-superpod-mark2",
  "E-clean-up-substrate-2",
  "E-implementing-G-over-cascades",
  "M-wm-capability-claim",
  "M-aif-policy-conditioned-eig",
  "M-u88-contextual-preferences",
  "M-essay-corpus-substrate",
  "M-essays-edit-cycle",
  "M-expressions-of-interest",
  "M-daily-scan-multi-axis-queue",
  "E-efe-trustworthy-over-starmap",
  "E-live-means-live",
  "E-warranted-play",
  "T-outer-target-novelty-term",
  "M-pattern-mining",
  "M-vsatarcs-invariants-integration",
  "M-efe-bge-followon-actions",
  "M-landscape-positioning",
  "M-text-sidecar",
  "M-pattern-posteriors",
  "M-mission-scopes-into-substrate-2",
  "M-tpg-coupling-evolution",
  "M-xor-coupling-probe",
  "E-arxana-workflow-management",
  "M-futonzero-generative",
  "M-futonzero-mvp",
  "M-joe-told-me-about-futon",
  "M-stack-hud-refactor",
  "M-the-futon-stack-Q6-r12-design-choices",
  "M-the-futon-stack",
  "M-usage-hacking",
  "M-xtdb-22x-benchmarking",
  "M-a-wmc-scaling",
  "M-actuator-spec-3a-eig-leg",
  "M-aif-ants-port",
  "M-aif-faithfulness",
  "M-aif-wiring",
  "M-arguing-worlds",
  "M-composition-aware-reward",
  "M-custom-harness",
  "M-digital-nomad-patterns",
  "M-fold-self-play",
  "M-goals-and-holes",
  "M-legacy-sorry-cleanup",
  "M-marks-to-labels",
  "M-open-learning-system",
  "M-operational-vocabulary",
  "M-patchboard-viz",
  "M-path-to-real",
  "M-peradam-mechanization",
  "M-post-mining-ingest",
  "M-aif-a-matrix-faithfulness",
  "M-formal-war-machine",
  "M-reflective-discipline",
  "M-wm-aif-policy-grain-compliance",
  "M-wm-tripwires",
  "M-zaif-harness-v1",
  "M-emacs-cursor-peripheral",
  "M-mission-coherence-patterns",
  "M-weird-modernism",
  "M-agents-queue",
  "M-aif-over-the-operator",
  "M-apm-on-lean36",
  "M-case-studies",
  "M-chipwitz-corps",
  "M-codex-sorry-loop",
  "M-federated-agency-hardening",
  "M-formal-agency",
  "M-inbox-zero-claim-lifecycle",
  "M-intent-curvature",
  "M-memory-retrieval",
  "M-omni-wm-runner",
  "M-sigils-reconsidered",
  "M-single-entry-point",
  "M-smart-emacs-cursor",
  "M-state-snapshot-witness",
  "M-turns-first",
  "M-warrant-limit",
  "M-xenotype-its",
  "M-zai-learning-loop",
  "M-arxana-hardening",
  "M-essays-diachronic-model",
  "M-essays-retraction-visibility",
  "M-futon-enrichment",
  "M-peeragogy-rewrite",
  "M-simulating-or-training-as-learning-system",
  "M-war-machine-vsatarcs-interop",
  "M-web-arxana-missions",
  "M-web-arxana-ui-improvements",
  "M-aif-tokamak",
  "M-categorical-code",
  "M-exotype-xenotype-eoc",
  "M-fulab-wiring-survey",
  "M-lab-standard",
  "M-metaca-search",
  "M-propagators",
  "M-sci-reproduction-replay-ledger",
  "M-landing-practice",
  "M-informal-lean-alignment",
  "M-mark8",
  "M-artificial-stack-exchange",
  "M-canon-fingerprint-store",
  "M-differentiable-math",
  "M-metric-harness",
  "M-paper-reverse-morphogenesis",
  "M-another-university",
  "M-buyer-discovery",
  "M-cold-chain",
  "M-interim-director-long-tail",
  "M-NA2026-outreach-debrief",
  "M-value-creation-loop",
  "E-SO-to-XT",
  "E-agency-run-resumes",
  "E-agency-turn-hardening",
  "E-agency-work-orders",
  "E-aif-docs-live",
  "E-apm-A3-ingest-efficiency",
  "E-apm-drainer",
  "E-apm-halftime-pre-go-live-D",
  "E-candidate-queue-xtdb-shape-v0",
  "E-classical-wastage-scanner",
  "E-codex-visibility-after-resume",
  "E-compression-conductor-runbook",
  "E-consulting-positioning",
  "E-discover-terms-as-dictionary-construction",
  "E-entity-point-read-latency",
  "E-essay-versioning-ux",
  "E-evidence-flows-everywhere",
  "E-first-flights-typed-grounds-tail-closure",
  "E-formalisation-defect-memories",
  "E-futon-memories",
  "E-futon1b-by-id-ignores-system-as-of",
  "E-futon1b-fairness-etc",
  "E-held-work-ledger",
  "E-invariant-stepper",
  "E-lean-code-docs-alignment",
  "E-mathse-xtdb-benchmark",
  "E-memory-latency",
  "E-memory-v3-staging",
  "E-memory-whitepaper-v2-programme",
  "E-mine-mission-transitions",
  "E-mining-qual-loop",
  "E-outer-loop",
  "E-outer-loop-improvement",
  "E-pattern-census-and-orphans",
  "E-pitch-precision-ledger",
  "E-port-wiring-map",
  "E-post-commit-hooks-for-web",
  "E-scope-view",
  "E-starmap-efe-hardening",
  "E-superpod-hardening",
  "E-typed-holes-example-self",
  "E-unsolicited-pouch-turns",
  "E-usage-aware-dispatch",
  "E-voxterm-multiplexed-conversation",
  "E-wm-algorithms",
  "E-xtdb-plan-cache-heap",
  "E-zaif-life-findings",
  "E-象-2000-wm-seam",
  "T-arxana-direct-reads",
  "T-cx-new-blocks-emacs",
  "T-evidence-pinned-to-mutable-prose-26082026",
  "T-fail-invoke-error",
  "T-meta-self-heal-dedicated-transaction",
  "T-open-question-docs-and-data-review",
  "T-overlap-modes-as-factor-precision",
  "T-q2-q4-q8-recomputable-on-every-run",
  "T-watu-replay-layer",
  "T-wm-turns-are-not-operator-turns",
  "T-wm-wrong-corpus-26082026",
  "T-wm01-runtime-error-reference-19092026",
  "T-zai-chat-transient-timeout",
  "M-fold-ansatz",
  "M-run-produces-its-own-brief",
  "M-action-cost-modelling",
  "M-giraffe",
  "M-the-perfect-crime",
  "M-wm-wiring",
  "M-webarxana",
  "M-recommendation-bindings",
  "M-stack-stereolithography",
  "M-distributed-frontiermath",
  "M-distributed-proofreaders",
  "M-descriptive-essay-of-the-stack",
  "M-pudding-peradams",
  "M-war-machine-aif-completion",
  "E-agency-invariants",
  "E-aif-post-mission-mining",
  "E-btoa-candidate-queue-reweighting-v0",
  "E-early-memories-review",
  "E-park-delivery-losses",
  "E-possible-world-regulator",
  "E-prove-memory-useful",
  "E-virtual-patterns",
  "M-apm-capability-ratchet",
  "M-futonzero-prelim-practice",
  "M-patterns-done-right",
  "M-G-over-cascades",
  "M-a4a-structure-node",
  "M-aif-stack",
  "M-zaif-harness",
  "M-G-wm-wiring",
  "M-aif-gap-epistemic-affordance",
  "M-wm-strategic-mission-selection",
  "M-pattern-application-diagnostic",
  "M-bounded-disposition",
  "M-diagramprover",
  "M-populate-substrate-2",
  "M-shared-memory-control-build-test",
  "M-war-machine-pilot",
  "M-象-2000",
  "M-象-cascade",
  "M-arxana-roundtrip",
  "M-editorial-assistant",
  "M-librarian",
  "M-vsatarcs-writer",
  "M-coupling-as-constraint",
  "M-differentiable-code",
  "M-a-sorry-enterprise",
  "M-eoi-outbox-management",
  "M-hypergraph-operator",
  "M-self-improvement-loop",
  "M-stack-geometry",
  "M-trip-journal",
  "M-war-machine-wiring",
  "M-differentiable-substrate",
  "M-hyperreal-dictionary-planning",
  "M-pheromone-field",
  "M-superpod-mark3",
  "M-symbol-grounding",
  "M-autonomous-doc-maintenance",
  "M-self-documenting-stack",
  "M-signal-roll-up",
  "M-war-machine-aif-last-mile",
  "M-war-machine-frontend-upgrade1",
  "M-becoming-nomad",
  "E-C-realization",
  "E-capability-graph-ui-polish",
  "E-efe-education",
  "E-memory-v3-programme",
  "E-pattern-peripheral",
  "E-pattern-promotion-and-gc",
  "E-proof2a-holes",
  "E-starmap-full-registry-scan",
  "E-substrate-metrics",
  "E-superpod-ct-nlp-intrinsic-eval",
  "E-unified-live-surface",
  "E-wm-operator-observations",
  "E-象-evaluation-strategy",
  "E-象-repl-cycle",
  "E-象-spec-wiring",
  "T-outer-target-g-policy-prior"]

def excluded : List ExcludedCandidate :=
  [⟨"E-arxana-variant-documents", some .completionDefinitionNotFound⟩,
  ⟨"E-paperprinter-cleanup", some .completionDefinitionNotFound⟩,
  ⟨"E-autoclock-wow", some .completionDefinitionNotFound⟩,
  ⟨"E-canonical-paperprinter", some .completionDefinitionNotFound⟩,
  ⟨"E-circus-in-practice", some .completionDefinitionNotFound⟩,
  ⟨"E-euclid-tutor", some .completionDefinitionNotFound⟩,
  ⟨"E-expensive-model-grant", some .completionDefinitionNotFound⟩,
  ⟨"E-final-plop-before-next-click", some .completionDefinitionNotFound⟩,
  ⟨"E-giraffe-top-twenty-verdict", some .completionDefinitionNotFound⟩,
  ⟨"E-interpret-at-the-click", some .completionDefinitionNotFound⟩,
  ⟨"E-is-F-typically-supplied", some .completionDefinitionNotFound⟩,
  ⟨"E-kimi-openai-api", some .completionDefinitionNotFound⟩,
  ⟨"E-ne-autocomplete", some .completionDefinitionNotFound⟩,
  ⟨"E-paperprinter-game", some .completionDefinitionNotFound⟩,
  ⟨"E-patch-agent-evidence-leaks", some .completionDefinitionNotFound⟩,
  ⟨"E-question-log", some .completionDefinitionNotFound⟩,
  ⟨"E-seven-animals-seven-factors", some .completionDefinitionNotFound⟩,
  ⟨"E-stands-alone", some .completionDefinitionNotFound⟩,
  ⟨"E-triangle-cubed-interview", some .completionDefinitionNotFound⟩,
  ⟨"E-triangle-cubed-interview-run-2026-12-05", some .completionDefinitionNotFound⟩,
  ⟨"E-war-machine-viewer", some .completionDefinitionNotFound⟩,
  ⟨"E-wm-alignment", some .completionDefinitionNotFound⟩,
  ⟨"E-wm-pattern-interface", some .completionDefinitionNotFound⟩,
  ⟨"E-workplan-validation", some .completionDefinitionNotFound⟩,
  ⟨"T-exogenous-evidence-update-rule", some .completionDefinitionNotFound⟩,
  ⟨"T-futon-client-on-a-phone", some .completionDefinitionNotFound⟩,
  ⟨"T-pattern-search-reads-stale-index", some .completionDefinitionNotFound⟩,
  ⟨"T-stepper-pending-records", some .completionDefinitionNotFound⟩,
  ⟨"T-wm-excessive-guardrails-19092026", some .completionDefinitionNotFound⟩,
  ⟨"E-hazel-mode", some .completionDefinitionNotFound⟩,
  ⟨"E-hazel-slices", some .completionDefinitionNotFound⟩,
  ⟨"E-mozilla-fellowship-routemap", some .completionDefinitionNotFound⟩,
  ⟨"E-prose-to-hole", some .completionDefinitionNotFound⟩,
  ⟨"E-tt-mirror-line-mode-discovery", some .completionDefinitionNotFound⟩,
  ⟨"E-dog-helps", some .completionDefinitionNotFound⟩,
  ⟨"E-paperprinter-full-run", some .completionDefinitionNotFound⟩,
  ⟨"M-pattern-retrieval-calibration", some .unreadNew⟩,
  ⟨"E-tt-mirror-residual", some .unreadNew⟩,
  ⟨"E-wm-want-credit", some .unreadNew⟩,
  ⟨"E-pattern-monkey", some .unreadNew⟩,
  ⟨"T-vscode-01-client-contract", some .relationUnrecognised⟩,
  ⟨"M-mojira", some .relationUnrecognised⟩,
  ⟨"E-half-mil-audit", some .relationUnrecognised⟩,
  ⟨"M-implementation-reconsidered", some .relationUnrecognised⟩,
  ⟨"M-arxana-together-background", some .relationUnrecognised⟩,
  ⟨"M-futon-clean", some .relationUnrecognised⟩,
  ⟨"M-notes-into-memory", some .relationUnrecognised⟩,
  ⟨"M-xtdb-fast", some .relationUnrecognised⟩,
  ⟨"M-aif4iad", some .relationUnrecognised⟩,
  ⟨"M-cascade-live-causal", some .relationUnrecognised⟩,
  ⟨"M-daydreamer-redux", some .relationUnrecognised⟩,
  ⟨"M-ways-of-working", some .relationUnrecognised⟩,
  ⟨"M-file-change-hygiene", some .relationUnrecognised⟩,
  ⟨"M-mojira-lexicon", some .relationUnrecognised⟩,
  ⟨"M-formal-patterns-redux", some .relationUnrecognised⟩,
  ⟨"E-arse-cq", some .relationUnrecognised⟩,
  ⟨"E-cross-prototype-geometry", some .relationUnrecognised⟩,
  ⟨"E-daily-loop-burn-in", some .relationUnrecognised⟩,
  ⟨"E-feature-constellation", some .relationUnrecognised⟩,
  ⟨"E-futon-questions", some .relationUnrecognised⟩,
  ⟨"E-gflownets-fold", some .relationUnrecognised⟩,
  ⟨"E-giraffe-qc-followups", some .relationUnrecognised⟩,
  ⟨"E-loss-function-shape", some .relationUnrecognised⟩,
  ⟨"E-pace-layered-tower", some .relationUnrecognised⟩,
  ⟨"T-bug-report-feed-ui", some .relationUnrecognised⟩,
  ⟨"T-fixture-becomes-registry-26082026", some .relationUnrecognised⟩,
  ⟨"T-jvm-provenance-before-multi-jvm", some .relationUnrecognised⟩,
  ⟨"T-strategic-cascade-emits-disconnected-patterns", some .relationUnrecognised⟩,
  ⟨"M-arxana-incubator", some .relationUnrecognised⟩,
  ⟨"E-elephant-2000-feature-completeness-demo", some .relationUnrecognised⟩,
  ⟨"T-vscode-05-send-a-turn-and-stream-the-reply", some .relationUnrecognised⟩,
  ⟨"M-pattern-donkey", some .relationUnrecognised⟩,
  ⟨"M-any-key-ctrl", some .relationUnrecognised⟩,
  ⟨"M-arxana-demos", some .relationUnrecognised⟩,
  ⟨"M-arxana-together-apart", some .relationUnrecognised⟩,
  ⟨"M-arxana-together", some .relationUnrecognised⟩,
  ⟨"M-reader-clear", some .relationUnrecognised⟩,
  ⟨"E-wm-construct-validity", some .relationUnrecognised⟩,
  ⟨"T-vscode-02-the-stream-conforms-to-the-contract", some .relationUnrecognised⟩,
  ⟨"T-vscode-03-provider-capabilities", some .relationUnrecognised⟩,
  ⟨"T-vscode-04-extension-scaffold-and-agent-roster", some .relationUnrecognised⟩,
  ⟨"T-vscode-06-interrupt-a-running-turn", some .relationUnrecognised⟩,
  ⟨"T-vscode-07-jobs-view", some .relationUnrecognised⟩,
  ⟨"T-vscode-08-parked-work-view", some .relationUnrecognised⟩,
  ⟨"T-vscode-09-record-the-turn-for-xiang", some .relationUnrecognised⟩,
  ⟨"E-cascade-real", some .noBenefitPath⟩,
  ⟨"E-causal-coupling-top-down", some .noBenefitPath⟩,
  ⟨"E-memory-causal-integration", some .noBenefitPath⟩,
  ⟨"E-globe2-candidate-bridge-v0", some .noBenefitPath⟩,
  ⟨"E-iatc-model", some .noBenefitPath⟩,
  ⟨"E-mfuton-silver", some .noBenefitPath⟩,
  ⟨"M-joe-reflection", some .noBenefitPath⟩,
  ⟨"M-latex-wysiwyg", some .noBenefitPath⟩,
  ⟨"E-A-B-C-career-mode-economics", some .noBenefitPath⟩,
  ⟨"E-R2-red-ring-fill", some .noBenefitPath⟩,
  ⟨"E-R6-red-ring-fill", some .noBenefitPath⟩,
  ⟨"E-aif-ants-epistemics", some .noBenefitPath⟩,
  ⟨"E-aif-cascade", some .noBenefitPath⟩,
  ⟨"E-aif-daisyworld", some .noBenefitPath⟩,
  ⟨"E-apm-cross-paper-dependency-graph", some .noBenefitPath⟩,
  ⟨"E-apm-halftime-B1-options", some .noBenefitPath⟩,
  ⟨"E-business-exotype-audit", some .noBenefitPath⟩,
  ⟨"E-cascade-sampler-sampler", some .noBenefitPath⟩,
  ⟨"E-cold-storage", some .noBenefitPath⟩,
  ⟨"E-distributed-formalisation", some .noBenefitPath⟩,
  ⟨"E-fix-cx-cr-runners-to-clock-in", some .noBenefitPath⟩,
  ⟨"E-fold-embed-pipeline", some .noBenefitPath⟩,
  ⟨"E-futon-mfuton-successor-requirements", some .noBenefitPath⟩,
  ⟨"E-futon-workshop-demo", some .noBenefitPath⟩,
  ⟨"E-hierarchical-preferences", some .noBenefitPath⟩,
  ⟨"E-iatc-expository-alignment", some .noBenefitPath⟩,
  ⟨"E-informal-proof-checking-final-checklist", some .noBenefitPath⟩,
  ⟨"E-interim-director-followups", some .noBenefitPath⟩,
  ⟨"E-known-uses-and-competitors", some .noBenefitPath⟩,
  ⟨"E-memory-whitepaper-plan", some .noBenefitPath⟩,
  ⟨"E-memory-whitepaper-v2-plan", some .noBenefitPath⟩,
  ⟨"E-memory-whitepaper-v3-programme", some .noBenefitPath⟩,
  ⟨"E-old-arxiv-block-detection", some .noBenefitPath⟩,
  ⟨"E-operator-turn-modelling-2026-08-25", some .noBenefitPath⟩,
  ⟨"E-proof-dialogues", some .noBenefitPath⟩,
  ⟨"E-prove-salingaros-cascade-scorer", some .noBenefitPath⟩,
  ⟨"E-repl-lost-dictated-turn", some .noBenefitPath⟩,
  ⟨"E-sanitize-invalid-EDN", some .noBenefitPath⟩,
  ⟨"E-strategy-recognizer", some .noBenefitPath⟩,
  ⟨"E-substrate-2-timetravel", some .noBenefitPath⟩,
  ⟨"E-t01A05-repair-plan", some .noBenefitPath⟩,
  ⟨"E-transitive-proxy-ghosts", some .noBenefitPath⟩,
  ⟨"E-turn-dsl", some .noBenefitPath⟩,
  ⟨"E-ukrn-paper-v2.4-comments", some .noBenefitPath⟩,
  ⟨"E-vwm", some .noBenefitPath⟩,
  ⟨"E-xtdb-types-cleanup", some .noBenefitPath⟩,
  ⟨"E-argument-game-search", some .noBenefitPath⟩,
  ⟨"E-ground-G", some .noBenefitPath⟩,
  ⟨"E-mo-query-phylogeny", some .noBenefitPath⟩,
  ⟨"E-scope-audit", some .noBenefitPath⟩,
  ⟨"E-superpod-mark3", some .noBenefitPath⟩,
  ⟨"E-the-dark-tower-2", some .noBenefitPath⟩,
  ⟨"E-exotype-ct-grounding", some .noBenefitPath⟩,
  ⟨"E-flight-aif", some .noBenefitPath⟩,
  ⟨"E-question-driven-scope-coverage", some .noBenefitPath⟩,
  ⟨"E-structure-first-concepts", some .noBenefitPath⟩,
  ⟨"E-war-machine-qa", some .noBenefitPath⟩,
  ⟨"E-象-catchup", some .noBenefitPath⟩]

def publication : LiveFieldPublication where
  ref := field
  candidates := admitted ++ excluded.map (·.target)
  sources := [("M-typed-memories", selectedPin)]

/-- The run records the selected source but not the want source, acceptance
source, or a demonstration-level field reference.  Those fields remain
`none`, so this real run does not conform merely because its field partition
is complete. -/
def click : ClickRecord Unit where
  fieldRef := field
  admitted := admitted
  excluded := excluded
  selected := "M-typed-memories"
  selectedSource := some selectedPin
  readingSource := none
  observationSource := none
  acceptance := ()
  demonstrationField := none

theorem retained_unknowns_refuse : ¬ RunsAgainstLiveField publication click := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, wantKnown, _, _⟩
  simp [readingFromSelectedSource, click] at wantKnown

#eval failingConjuncts publication click

end RealRun6bba2043

#print axioms Examples.good_accepted
#print axioms Examples.fixed_five_refused
#print axioms Examples.selected_foreign_refused
#print axioms Examples.foreign_reading_refused
#print axioms Examples.foreign_observation_refused
#print axioms Examples.wrong_demonstration_refused
#print axioms Examples.untyped_exclusion_refused
#print axioms Examples.missing_candidate_refused
#print axioms RealRun6bba2043.retained_unknowns_refuse

end DarkTower.WarMachine.LiveField
