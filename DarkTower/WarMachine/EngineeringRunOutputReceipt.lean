import DarkTower.WarMachine.R10ScheduledEntrypoint

/-!
# Engineering projection of a terminal run output

This module states the engineering invariant implemented by
`futon2.aif.wm.run-output/receipt`. Its only normative source is R10 of the
catalogue: “The loop runs on a schedule without an operator and persists a
queryable trace; it counts as live only when a step changed authoritative
state, and a step that could only do nothing is recorded as such.”

The function below states only the terminal output projection. It does not
compare authoritative state before and after a run, disable a schedule, or
recognise a window of no-op ticks. No literature derivation is claimed.
-/

namespace DarkTower.WarMachine.EngineeringRunOutputReceipt

/-- The only two outcomes which `receipt` regards as grounded, plus every
other outcome keyword. The string in `other` is preserved in the receipt. -/
inductive Outcome where
  | groundedChange
  | groundedProgress
  | other (keyword : String)
  deriving DecidableEq, Repr

/-- An EDN value at the observational boundary used by the projection.
`text` is Clojure's `(str value)`. This retains a value separately from the
text on which `clojure.string/blank?` operates. -/
structure Value where
  raw : String
  text : String
  deriving DecidableEq, Repr

/-- `futon2.aif.wm.run-output/replay-step?`: the string contains a first
`->`, and the strings on both sides of that occurrence are nonblank. -/
def blankString (s : String) : Bool :=
  s.toList.all Char.isWhitespace

private def splitArrowChars : List Char → List Char → Option (List Char × List Char)
  | before, '-' :: '>' :: after => some (before.reverse, after)
  | before, char :: rest => splitArrowChars (char :: before) rest
  | _, [] => none

def replayStep (s : String) : Bool :=
  match splitArrowChars [] s.toList with
  | some (before, after) =>
      !before.all Char.isWhitespace && !after.all Char.isWhitespace
  | none => false

/-- The distinction made by `(sequential? steps)`. -/
inductive Steps where
  | notSequential
  | sequential (entries : List String)
  deriving DecidableEq, Repr

/-- The retained feature-card fields read by `receipt`. `none` represents an
absent/nil EDN value; no replacement value is inserted here. -/
structure FeatureCard where
  built : Option Value
  wantCoverage : Option Value
  matchesIntent : Option Value
  thingsToTry : Steps
  reviewerNote : Option Value
  foldRef : Option Value
  proofRef : Option Value
  deriving DecidableEq, Repr

/-- The separate outcomes of `(map? card)`: absent, present but not a map, or
a map whose fields can be inspected. -/
inductive FeatureCardInput where
  | absent
  | nonMap
  | map (card : FeatureCard)
  deriving DecidableEq, Repr

/-- The portion of the runner result consumed by `receipt`. -/
structure RunResult where
  outcome : Outcome
  featureCard : FeatureCardInput
  morningBriefRef : Option Value
  deriving DecidableEq, Repr

/-- The artifact pointer is an independent optional argument to `receipt`. -/
abbrev GroundedCommit := Value

inductive ArtifactKind where
  | fold
  | proof
  | morningBrief
  deriving DecidableEq, Repr

structure Artifact where
  kind : ArtifactKind
  value : Value
  deriving DecidableEq, Repr

structure PresentReceipt where
  built : Value
  wantCoverage : Value
  matchesIntent : Option Value
  outcome : Outcome
  pointer : Option GroundedCommit
  replay : List String
  reviewerNote : Option Value
  supportingArtifacts : List Artifact
  deriving DecidableEq, Repr

/-- The three `:status` branches of the Clojure receipt. The two optional
fields in `present` correspond exactly to the typed absence maps inserted for
`:no-grounded-artifact-pointer` and `:no-reviewer-note`. -/
inductive Receipt where
  | absent (outcome : Outcome)   -- `:reason :run-not-grounded`
  | missing (outcome : Outcome)  -- `:reason :validated-output-evidence-not-retained`
  | present (output : PresentReceipt)
  deriving DecidableEq, Repr

private def nonblankValue : Option Value → Bool
  | some value => !blankString value.text
  | none => false

private def replayEntries : Steps → Option (List String)
  | .notSequential => none
  | .sequential [] => none
  | .sequential entries =>
      if entries.all replayStep then some entries else none

private def supportingArtifacts (result : RunResult) (card : FeatureCard) : List Artifact :=
  (match card.foldRef with
   | some value => [{ kind := .fold, value }]
   | none => []) ++
  (match card.proofRef with
   | some value => [{ kind := .proof, value }]
   | none => []) ++
  (match result.morningBriefRef with
   | some value => [{ kind := .morningBrief, value }]
   | none => [])

/-- Total statement of `futon2.aif.wm.run-output/receipt`, in its Clojure
branch order. -/
def receipt (result : RunResult) (groundedCommit : Option GroundedCommit) : Receipt :=
  match result.outcome with
  | .other keyword => .absent (.other keyword)
  | groundedOutcome =>
      match result.featureCard with
      | .absent | .nonMap => .missing groundedOutcome
      | .map card =>
          if nonblankValue card.built && nonblankValue card.wantCoverage then
            match replayEntries card.thingsToTry, card.built, card.wantCoverage with
            | some entries, some built, some wantCoverage =>
                .present {
                  built
                  wantCoverage
                  matchesIntent := card.matchesIntent
                  outcome := groundedOutcome
                  pointer := groundedCommit
                  replay := entries
                  reviewerNote := card.reviewerNote
                  supportingArtifacts := supportingArtifacts result card }
            | _, _, _ => .missing groundedOutcome
          else .missing groundedOutcome

/-- A receipt is present exactly under the expanded conditions tested by the
Clojure grounded branch. -/
theorem receipt_present_iff (result : RunResult) (groundedCommit : Option GroundedCommit) :
    (∃ output, receipt result groundedCommit = .present output) ↔
      (result.outcome = .groundedChange ∨ result.outcome = .groundedProgress) ∧
      ∃ card built wantCoverage entries,
        result.featureCard = .map card ∧
        card.built = some built ∧
        card.wantCoverage = some wantCoverage ∧
        blankString built.text = false ∧
        blankString wantCoverage.text = false ∧
        card.thingsToTry = .sequential entries ∧
        entries ≠ [] ∧ entries.all replayStep = true := by
  rcases result with ⟨outcome, featureCard, morningBriefRef⟩
  cases outcome <;> cases featureCard <;>
    simp [receipt, nonblankValue, replayEntries]
  all_goals
    rename_i card
    cases card
    simp
  all_goals aesop

/-- Whether the receipt itself supplies a grounded/live label. -/
def receiptReportedLive (result : RunResult) (groundedCommit : Option GroundedCommit) : Bool :=
  match receipt result groundedCommit with
  | .present _ => true
  | _ => false

/-- The receipt supports `HonestLiveness` only if an independent state
comparison establishes that every present receipt changed state. The click
does not establish the `presentChangedState` premise. -/
theorem receipt_honest_liveness_of_present_changed
    {State : Type} [DecidableEq State]
    (result : RunResult) (groundedCommit : Option GroundedCommit)
    (beforeState afterState : State)
    (presentChangedState :
      (∃ output, receipt result groundedCommit = .present output) →
        beforeState ≠ afterState) :
    R10ScheduledEntrypoint.HonestLiveness
      [{ beforeState, afterState,
         reportedLive := receiptReportedLive result groundedCommit }] := by
  intro tick retained labelled
  simp only [List.mem_singleton] at retained
  subst tick
  simp only [receiptReportedLive] at labelled
  split at labelled
  next output h =>
    exact presentChangedState ⟨output, h⟩
  next => simp at labelled

private def text (s : String) : Value := { raw := s, text := s }
private def validCard : FeatureCard :=
  { built := some (text "built")
    wantCoverage := some (text "covered")
    matchesIntent := some (text "true")
    thingsToTry := .sequential ["open -> observe"]
    reviewerNote := some (text "reviewed")
    foldRef := some (text "fold.edn")
    proofRef := some (text "proof.txt") }
private def resultWith (outcome : Outcome) (card : FeatureCardInput) : RunResult :=
  { outcome, featureCard := card, morningBriefRef := some (text "brief.edn") }

theorem grounded_change_instance :
    ∃ output, receipt (resultWith .groundedChange (.map validCard)) (some (text "abc123")) =
      .present output := by
  exact ⟨_, rfl⟩

theorem grounded_progress_instance :
    ∃ output, receipt (resultWith .groundedProgress (.map validCard)) none =
      .present output := by
  exact ⟨_, rfl⟩

theorem non_grounded_instance :
    receipt (resultWith (.other "refused") (.map validCard)) none =
      .absent (.other "refused") := by rfl

theorem absent_feature_card_instance :
    receipt (resultWith .groundedChange .absent) none = .missing .groundedChange := by rfl

theorem non_map_feature_card_instance :
    receipt (resultWith .groundedChange .nonMap) none = .missing .groundedChange := by rfl

theorem absent_built_instance :
    receipt (resultWith .groundedChange (.map { validCard with built := none })) none =
      .missing .groundedChange := by rfl

theorem absent_want_coverage_instance :
    receipt (resultWith .groundedChange (.map { validCard with wantCoverage := none })) none =
      .missing .groundedChange := by rfl

theorem blank_built_instance :
    receipt
      (resultWith .groundedChange
        (.map { validCard with built := some { raw := "spaces", text := "   " } })) none =
      .missing .groundedChange := by rfl

theorem blank_want_coverage_instance :
    receipt
      (resultWith .groundedChange
        (.map { validCard with wantCoverage := some { raw := "spaces", text := "   " } })) none =
      .missing .groundedChange := by rfl

theorem absent_steps_instance :
    receipt (resultWith .groundedChange (.map { validCard with thingsToTry := .notSequential })) none =
      .missing .groundedChange := by rfl

theorem empty_steps_instance :
    receipt (resultWith .groundedChange (.map { validCard with thingsToTry := .sequential [] })) none =
      .missing .groundedChange := by rfl

theorem invalid_replay_step_instance :
    receipt
      (resultWith .groundedChange
        (.map { validCard with thingsToTry := .sequential ["no arrow"] })) none =
      .missing .groundedChange := by rfl

theorem absent_reviewer_note_instance :
    ∃ output,
      receipt
          (resultWith .groundedChange (.map { validCard with reviewerNote := none })) none =
          .present output ∧
        output.reviewerNote = none := by
  exact ⟨_, rfl, rfl⟩

end DarkTower.WarMachine.EngineeringRunOutputReceipt
