import DarkTower.WarMachine.WholeClickReturnExamples
import DarkTower.WarMachine.WholeClickReviewProjection

/-! A constructed one-row mission at the seventh and eighth independent
checks of one reviewer. The caller supplies zero plan fuel. -/
namespace DarkTower.WarMachine.WholeClick.ReviewerExample
open scoped Classical
noncomputable section
open LifecycleClick (Action EntryOn)
open LifecycleTrustChoice (ReviewerVersion)
open WholeClick.Example (x q atSave)
open LifecycleTurn (ObservationValue)

def version : ReviewerVersion := ⟨"reviewer","in-use instructions"⟩
def revised : ReviewerVersion := {version with instructionsHash := "revised instructions"}

private def fitA := LifecycleClick.pattern x
private def askTyping : Action := .typeHole "initial" (LifecycleClick.key fitA)

private def seatBRead : LifecyclePreferenceTable.ChanceReadout :=
  ⟨1/2, ⟨1,by norm_num⟩, ⟨9/10,by norm_num⟩, (fun _ => 1/2),
    (fun _ => ⟨1/4,by norm_num⟩), (fun _ => ⟨1/4,by norm_num⟩),
    some (version.reviewer,version.instructionsHash),false⟩

private def fitTrail : List LifecycleClick.Entry :=
  [.fitted (LifecycleClick.note fitA q) .fits (some ∅)]

private def fittedForB :=
  WholeClickTables.attach (LifecycleClick.state x .untyped (1/2) fitTrail) (some seatBRead)

theorem fittedForBFromFit :
    fittedForB = WholeClickTables.attach (LifecycleClick.fitted x q) (some seatBRead) :=
  congrArg (fun s => WholeClickTables.attach s (some seatBRead)) (LifecycleClick.fittedOne x q).symm

private def typingFrom (seat : String) : LifecycleClick.Verdict :=
  .typing fitA q "adequacy-review" .adequate ∅ "" (some seat)

theorem fitAReviewerB :
    let t := resultOf fittedForB (LifecycleClick.seen x) askTyping (typingFrom version.reviewer) none false none true
    t.mission.rows.map (·.hole.typing) = [.typed q] ∧
    ∃ b, t.trail.getLast? = some (.typing b ∅ .adequate ∅ ∅ ""
      (some (version.reviewer,version.instructionsHash))) ∧
      b.observation.evidence.judge = version.reviewer ∧ b.posteriorAdequate = 9/10 := by
  have eligible : LifecycleFirstFit.EligibleIndex (LifecycleClick.seen x).text
      fittedForB.mission (LifecycleClick.judgments fittedForB.trail)
      (LifecycleClick.single fitA) (LifecycleClick.only fitA) (LifecycleStart.row x) :=
    LifecycleClick.eligible x fitTrail (by
      simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,fitTrail])
  have fit : LifecycleClick.heldFit (LifecycleClick.seen x) fittedForB (LifecycleStart.row x).hole.id fitA q :=
    ⟨⟨rfl,rfl,by simp [fitA,LifecycleClick.seen,LifecycleClick.keys]⟩,
      ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,LifecycleClick.state,fitTrail,WholeClickTables.attach,fittedForB]⟩
  have writer := LifecycleClick.applyTypingWith (LifecycleClick.seen x) q "adequacy-review" .adequate
    ∅ fit eligible "" (some version.reviewer)
  unfold resultOf
  simp only [Bool.false_eq_true,if_false,SituatedMove.step]
  have act : askTyping = .typeHole (LifecycleStart.row x).hole.id (LifecycleClick.key fitA) := rfl
  rw [act]
  change (_ : LifecycleClick.Saved).mission.rows.map (·.hole.typing) = _ ∧ _
  rw [show typingFrom version.reviewer = LifecycleClick.VerdictOn.typing fitA q "adequacy-review"
    .adequate ∅ "" (some version.reviewer) from rfl,writer]
  have full := LifecycleClick.oneComparison eligible
  have noPart : LifecycleClick.partFacts fittedForB (LifecycleStart.row x).hole.id fitA ∅ = ∅ := by
    simp [LifecycleClick.partFacts,full]
  rw [if_pos (Finset.empty_subset _),full,noPart]
  simp [WholeClickTables.reviewedTyping,WholeClickTables.stampTyping,LifecycleClick.chanceReading,
    seatBRead,version,fitA,LifecycleClick.pattern,LifecycleClick.patternOn,fittedForB,fitTrail,
    WholeClickTables.attach,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row,
    LifecycleClick.typingRead,LifecycleFirstFit.write,LifecycleFirstFit.replaceRow,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

theorem fitAJudgeARefused :
    let v := typingFrom fitA.judge
    resultOf fittedForB (LifecycleClick.seen x) askTyping v none false none true =
      {fittedForB with trail := fittedForB.trail ++
        [.rejected askTyping .wrongTypingReviewer (LifecycleClick.describe v)]} := by
  unfold resultOf
  exact WholeClickTables.wrongTypingReviewer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (by decide)



/-- A constant legacy reply supplies seat A before any learning.
Its old and guarded moves differ even after both fields are erased. -/
theorem legacyReplyChangesTheProjectedMove :
    let v := LifecycleClick.proposal x q .adequate
    let old := resultOf (LifecycleClick.fitted x q) (LifecycleClick.seen x) askTyping v none false
    let live := resultOf fittedForB (LifecycleClick.seen x) askTyping v none false none true
    projectReviewSave old ≠ projectReviewSave live := by
  let v := LifecycleClick.proposal x q .adequate
  let old := resultOf (LifecycleClick.fitted x q) (LifecycleClick.seen x) askTyping v none false
  let live := resultOf fittedForB (LifecycleClick.seen x) askTyping v none false none true
  have installed : old = LifecycleClick.first x q := by
    unfold old resultOf LifecycleClick.first LifecycleClick.click
    rw [(LifecycleClick.typedChoice x q).1]
    rfl
  have stopped : live =
      {fittedForB with trail := fittedForB.trail ++
        [.rejected askTyping .wrongTypingReviewer (LifecycleClick.describe v)]} := by
    unfold live resultOf
    exact WholeClickTables.wrongTypingReviewer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (by decide)
  change projectReviewSave old ≠ projectReviewSave live
  rw [stopped]
  apply projectionKeepsRefusedTypingDifference
  intro same
  have row : old.mission.rows.map (·.hole.typing) = fittedForB.mission.rows.map (·.hole.typing) :=
    congrArg (fun m => m.rows.map (·.hole.typing)) same
  rw [installed,(LifecycleClick.run_two x q).2.1] at row
  exact LifecycleHole.HoleTyping.noConfusion (List.cons.inj row).1

/-- A stored two would give the legacy pass update 18/17.
The learning entry refuses before scoring even without a reviewer. -/
theorem invalidBeliefWithoutReviewer (reply : Reply) :
    let i := atSave (LifecycleClick.state x (.typed q) 2 [])
    click i reply true =
      .error (.savedBeliefRefusal (SelectionRunRecord.evidence i.raw) "a") (.invalidSavedBelief "a") := by
  dsimp only
  apply clickRefusesInvalidBelief
  have bad : WholeClickBeliefCheck.saved (LifecycleClick.state x (.typed q) 2 []) = false := by
    rw [WholeClickBeliefCheck.saved]
    norm_num [LifecycleClick.state,WholeClickBeliefCheck.row,WholeClickBeliefCheck.probability]
  unfold invalidSavedBelief
  simp [atSave,WholeClick.Example.input3,WholeClick.Example.raw,
    WholeClick.Example.i₁,SelectionMissionField.Example.a,SelectionMissionField.Example.b,
    SelectionMissionField.Example.e,SelectionMissionField.Example.row,SelectionMissionField.Row.id,bad]

def typedSave : LifecycleClick.Saved :=
  let b := LifecycleClick.judge x q .adequate
  let b := {b with observation := {b.observation with evidence :=
    {b.observation.evidence with judge := version.reviewer}}}
  LifecycleClick.state x (.typed q) (1/2)
    [.typing b ∅ .adequate ∅ ∅ "" (some (version.reviewer,version.instructionsHash))]

def priorChecks (n : ℕ) :=
  LifecycleTrustChoice.learnAll (LifecycleTrustChoice.startLearning ∅)
    ((List.range n).map fun i => .trust version (LifecycleTrustChoice.Streak.refuted i))

theorem priorChecksKeepRevised (n : ℕ) :
    (priorChecks n).book revised = LifecycleTrustChoice.initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have different : revised ≠ version := by decide
    simp only [priorChecks,List.range_succ,List.map_append,List.map_singleton,
      LifecycleTrustChoice.learnAll,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [LifecycleTrustChoice.otherVersionUnchanged _ _ _ _ different]
    exact ih

theorem revisedStartsAtNineTenths (n : ℕ) :
    LifecycleTrustChoice.readAgreement
      (LifecycleTrustChoice.learned ((priorChecks n).book revised)) = 9/10 := by
  rw [priorChecksKeepRevised]
  have seed : LifecycleTrustChoice.learned LifecycleTrustChoice.initial = 1 :=
    LifecycleReviewerTrust.startPrecision
  rw [seed, LifecycleTrustChoice.readAgreementAtStart]

def input (n : ℕ) : ClickInput :=
  {atSave typedSave with
    fuel := some 0
    tables := {WholeClickTables.initial with reviewer := some version, reviewLearning := priorChecks n}}

def observation :=
  {LifecycleClick.evidence ObservationValue.recordedMismatch with
    judge := "independent checker", artifactRevision := "first attempt"}

def review : LifecycleClick.FillReview :=
  { diagnosis := some ⟨.statement,observation.judge,"independent diagnosis",
      "The statement does not express the promised check."⟩ }

def independentMiss : LifecycleClick.Verdict := .fill q observation [] (some review)

private def preparedRow : LifecycleHoleRows.Row :=
  { LifecycleStart.row x with
    hole := {(LifecycleStart.row x).hole with typing := .typed q}
    belief := some (1/2) }

theorem scriptedFillTeaches :
    (WholeClickTables.reviewCalls ∅
      (step typedSave (LifecycleClick.seen x) (.attemptFill "initial") independentMiss)).filterMap
        (fun | .trust key _ => some key | .audit _ => none) = [version] := by
  have selected : typedSave.mission.rows.find? (fun t => t.hole.id == preparedRow.hole.id) = some preparedRow := rfl
  have good : LifecycleClick.canFill typedSave preparedRow preparedRow.hole.id ∧
      preparedRow.hole.typing = .typed q ∧ observation.holeId = preparedRow.hole.id ∧
      LifecycleTurn.JudgeIndependent observation ∧ observation.instrument =
        LifecycleFirstStep.Defaults.provisional.instrument ∧ [] = LifecycleClick.assumed typedSave preparedRow := by
    simp [LifecycleClick.canFill, LifecycleClick.waitingNeed, LifecycleClick.assumed,
      typedSave,preparedRow,observation,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row,
      LifecycleHoleRows.Available,LifecycleTurn.JudgeIndependent,LifecycleClick.evidence,LifecycleTurn.Examples.obs, LifecycleFirstStep.Defaults.provisional]
  have fresh : ¬ LifecycleSplit.repeatedRevision typedSave preparedRow.hole.id observation := by
    simp [LifecycleSplit.repeatedRevision,typedSave,LifecycleClick.state]
  have unused : LifecycleClick.seenFill typedSave preparedRow.hole.id q observation.artifactRevision = false := rfl
  have valid : LifecycleClick.validReview observation (some review) := by
    simp [LifecycleClick.validReview,LifecycleClick.finalVerdict, review,observation,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleTurn.Examples.obs,LifecycleFirstStep.Defaults.provisional]
  have ok : ∀ d, review.diagnosis = some d → d.judge = observation.judge ∧
      d.judge ≠ observation.author ∧ d.receipt ≠ "" := by
    simp [review, observation, LifecycleClick.evidence, LifecycleTurn.Examples.obs]
  have saved := LifecycleClick.validNoteWrite (LifecycleClick.seen x) typedSave preparedRow q observation [] review
    selected good fresh unused valid ok
  have id : preparedRow.hole.id = "initial" := rfl
  rw [id] at saved
  unfold step
  simp only [SituatedMove.step,independentMiss]
  rw [saved]
  rfl

def reply : Reply := fun _ _ a =>
  if a = .attemptFill "initial" then independentMiss else .nothing

def near := click (input 6) reply true
def eighth := click (input 7) reply true

def nextVersion : ClickInput :=
  let next := carryTo (input 7) reply none none true
  {next with tables := {next.tables with reviewer := some revised}}

theorem nextVersionKeepsRecord :
    nextVersion.tables.reviewLearning = (carryTo (input 7) reply none none true).tables.reviewLearning := rfl

theorem nextVersionComparesNewPair :
    (WholeClickTables.selectedReviewer nextVersion.tables) =
      (carryTo (input 7) reply none none true).tables.reviewLearning.book revised := rfl

end
end DarkTower.WarMachine.WholeClick.ReviewerExample
