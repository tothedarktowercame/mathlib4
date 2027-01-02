import DarkTower.WarMachine.WholeClickReviewerExample
import DarkTower.WarMachine.WholeClickLiveReadings

/-! Constructed whole-click examples for one reviewer and two instruction hashes. -/
namespace DarkTower.WarMachine.WholeClick.ReviewerExamples
noncomputable section
open scoped Classical
open ReviewerExample
open WholeClick.Example (x q raw i₁ input3 fixtureView atSave pendingRaw typedSelected disposed3)
open SelectionMissionField.Example (a b e pin)
open LifecycleClick (Action)
open LifecycleTrustChoice (learned ReviewerVersion)
open SelectionRunRecord (run)
open WholeClickTables

set_option maxHeartbeats 180000
set_option maxRecDepth 8192

private abbrev view := fixtureView "a"
private abbrev K := LifecycleReviewerTable.Key
private abbrev R := LifecycleReviewerTable.Receipt

private theorem nextPrior (n : ℕ) :
    priorChecks (n+1) =
      LifecycleTrustChoice.learnStep (priorChecks n) (.trust version (LifecycleTrustChoice.Streak.refuted n)) := by
  simp [priorChecks,List.range_succ,List.map_append,LifecycleTrustChoice.learnAll,List.foldl_append]

private theorem equivalents (n : ℕ) :
    (priorChecks n).book version = LifecycleTrustChoice.Streak.history n ∧
    (priorChecks n).audit = LifecycleReviewerTable.initial ∧
    (priorChecks n).scheduled = ∅ ∧
    (priorChecks n).trustSeen = (LifecycleTrustChoice.Streak.history n).table.seen ∧
    ∀ k ∈ (priorChecks n).trustSeen, k.mission = "constructed" ∧ k.place < n := by
  induction n with
  | zero =>
    simp [priorChecks,LifecycleTrustChoice.Streak.history,LifecycleTrustChoice.startLearning,
      LifecycleTrustChoice.emptyBook,LifecycleTrustChoice.initial,LifecycleReviewerTrust.initial,
      LifecycleTrustChoice.learnAll]
  | succ n ih =>
    have unseen : (LifecycleTrustChoice.Streak.refuted n).id ∉ (priorChecks n).trustSeen := by
      intro used
      exact (Nat.lt_irrefl n) (ih.2.2.2.2 (LifecycleTrustChoice.Streak.refuted n).id used).2
    have notSeen : (LifecycleTrustChoice.Streak.refuted n).id ∉ (LifecycleTrustChoice.Streak.history n).table.seen := by
      rwa [← ih.2.2.2.1]
    have noAudit : (LifecycleTrustChoice.Streak.refuted n).id ∉ (priorChecks n).audit.seen := by
      rw [ih.2.1]
      simp [LifecycleReviewerTable.initial]
    rw [nextPrior]
    simp only [LifecycleTrustChoice.learnStep,LifecycleTrustChoice.learn,LifecycleTrustChoice.recordCheck,
      noAudit,ih.2.2.1,Finset.notMem_empty,if_false,unseen,or_false,ih.1]
    cases h : (LifecycleTrustChoice.Streak.history n).named with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      refine ⟨?_,ih.2.1,trivial,?_,?_⟩
      · change Function.update (priorChecks n).book version _ version = _
        rw [Function.update_self,ih.1]
        rfl
      · rw [ih.2.2.2.1,LifecycleTrustChoice.Streak.history]
        change _ = (if (LifecycleTrustChoice.Streak.history n).named = true ∨
          (LifecycleTrustChoice.Streak.refuted n).id ∈ (LifecycleTrustChoice.Streak.history n).table.seen
          then LifecycleTrustChoice.Streak.history n else _).table.seen
        simp only [h, Bool.false_eq_true,notSeen,or_false,if_false]
        rw [LifecycleReviewerTrust.update,if_neg notSeen]
      · intro key member
        rcases Finset.mem_insert.mp member with rfl | old
        · exact ⟨rfl,Nat.lt_succ_self n⟩
        · exact ⟨(ih.2.2.2.2 key old).1,Nat.lt_succ_of_lt (ih.2.2.2.2 key old).2⟩
    | true =>
      simp only [if_true]
      have keep : LifecycleTrustChoice.Streak.history (n+1) = LifecycleTrustChoice.Streak.history n := by
        rw [LifecycleTrustChoice.Streak.history]
        change (if (LifecycleTrustChoice.Streak.history n).named = true ∨
          (LifecycleTrustChoice.Streak.refuted n).id ∈ (LifecycleTrustChoice.Streak.history n).table.seen
          then LifecycleTrustChoice.Streak.history n else _) = _
        simp [h]
      rw [keep]
      exact ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,
        fun key mem => ⟨(ih.2.2.2.2 key mem).1,Nat.lt_succ_of_lt (ih.2.2.2.2 key mem).2⟩⟩

private theorem beforeValid : WholeClickBeliefCheck.saved typedSave = true := by
  rw [WholeClickBeliefCheck.saved]
  norm_num only [typedSave,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row,
    List.all_cons,List.all_nil,WholeClickBeliefCheck.entry,WholeClickBeliefCheck.row,
    WholeClickBeliefCheck.probability,List.attach_nil]
  rw [show typedSave.splits = [] from rfl,
    show (LifecycleClick.judge x q .adequate).priorAdequate = 1/2 from rfl,
    show (LifecycleClick.judge x q .adequate).posteriorAdequate = 9/10 from rfl]
  norm_num [Option.all,WholeClickBeliefCheck.probability]

private theorem clean (n : ℕ) : invalidSavedBelief (input n) = none := by
  simp [invalidSavedBelief,input,atSave,input3,i₁,raw,a,b,e,SelectionMissionField.Example.row,
    SelectionMissionField.Row.id,beforeValid]

private theorem feed (n : ℕ) : (input n).fed = pendingRaw := by
  simp [input,atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    input3,i₁,pendingRaw,raw,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
    typedSave,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  constructor <;> funext id <;> by_cases eq : id = "a" <;>
    simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,SelectionRunRecord.Example.one,
      SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,
      SelectionFeasibility.scan,SelectionFeasibility.observation,
      show (LifecycleClick.judge x q .adequate).observation.verdict = .adequate from rfl]

private theorem ready (n : ℕ) :
    admittedDecision (input n) true = .work (run pendingRaw) 1 a x typedSave view
      (openingPlan (input n) typedSave view [] true) [] := by
  rw [admittedDecisionClean _ (clean n)]
  have found : lookup (input n) 1 = some a := by
    simp [lookup,feed n,show SelectionRunRecord.dispose pendingRaw = _ from disposed3]
    rfl
  have refresh : LifecycleClick.refresh x typedSave = typedSave := by
    apply LifecycleClick.refreshSame
    simp [typedSave,LifecycleClick.state,LifecycleStart.row]
  unfold decide
  dsimp only
  simp only [feed, typedSelected, found]
  dsimp only [input,input3,atSave]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false, dif_neg not_false, Function.update_self]
  change (if (clearChances (LifecycleClick.refresh x typedSave)).mission.entry.id ≠ "a"
    then _ else _) = _
  rw [refresh,clearChancesClean _ (by rfl)]
  rfl

private theorem planCount {A : Type} [DecidableEq A] (good : Finset A → Finset Empty → Prop)
    (xs : List A) (ok : good ∅ ∅) : 0 < (SituatedPlanFuel.plans good 4 xs).length := by
  apply List.length_pos_of_mem (a := SituatedPlanFuel.padded 4 [])
  simp only [SituatedPlanFuel.plans,List.mem_dedup,List.mem_map]
  refine ⟨[],?_,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨[],?_,by simp⟩
  simp [ok,List.nil_sublist]

private theorem readFor (s : LifecycleClick.Saved) (t : Tables) (k : ReviewerVersion)
    (selected : t.reviewer = some k) (start : t.starts.counts = LifecycleStartLearning.initial.counts)
    (bare : LifecycleClick.chanceReading s = none) (valid : WholeClickBeliefCheck.saved s = true) :
    ∃ read, reading s (some t) = some read ∧
      ∀ id, read.attempt id = LifecycleClick.prior s (.attemptFill id) := by
  have someRead : ∃ read, reading s (some t) = some read := by
    simp [reading,selected]
  obtain ⟨read,projected⟩ := someRead
  refine ⟨read,projected,fun id => ?_⟩
  have readEq := congrArg (fun ch : SituatedChancesChoice.Chances ([] : LifecycleFirstFit.Catalogue Unit) =>
      ch.fill id) (sourceSelected s t k selected read projected [])
  change read.attempt id = WholeClickLearnedReadings.boundedAttempt t.starts s id at readEq
  rw [readEq,WholeClickLearnedReadings.boundedAttempt,
    show attemptPrior t.starts s id = attemptPrior LifecycleStartLearning.initial s id by
      unfold attemptPrior; rw [start],
    show attemptPrior LifecycleStartLearning.initial s id = LifecycleClick.storedPrior s id from priorAsStored s id,
    LifecycleClick.priorWithoutReading _ _ bare]
  obtain ⟨lo,hi⟩ := WholeClickBeliefCheck.storedPriorInRange s valid id
  rw [SituatedHandOver.bound,min_eq_right hi,max_eq_right lo]

private theorem exitProjection (s : LifecycleClick.Saved) (l : LifecycleFirstFit.Catalogue Unit)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i)) :
    let ch := some (source read l)
    SituatedPlanFuel.exit view s (SituatedPlanFuel.attemptsFor view l s ch)
      (SituatedPlanFuel.holesFor view l s ch) (SituatedMove.reasonsFor s ch) = SituatedPlanFuel.exit view s := by
  have fills : (SituatedChancesChoice.onSave l s (source read l)).fill =
      fun i => LifecycleClick.prior s (.attemptFill i) := by
    funext i
    simp [SituatedChancesChoice.onSave,SituatedChancesChoice.today,source,same]
  have attempt : SituatedPlanFuel.attemptsFor view l s (some (source read l)) =
      SituatedHandOver.attempts view s := by
    simp only [SituatedPlanFuel.attemptsFor,Option.map_some,Option.getD_some,
      SituatedChancesChoice.attempts,SituatedHandOver.attempts,fills]
    rfl
  have holes : SituatedPlanFuel.holesFor view l s (some (source read l)) =
      SituatedNextMove.holeTies view s := by
    simp only [SituatedPlanFuel.holesFor,Option.map_some,Option.getD_some,
      SituatedChancesChoice.holeTies,SituatedNextMove.holeTies]
    congr 2
    funext a
    apply forall_congr
    intro b
    cases ea : a.val <;> cases eb : b.val <;>
      simp [SituatedChancesChoice.holeScore,LifecycleClick.holeScore,ea,eb,fills]
  have why : SituatedMove.reasonsFor s (some (source read l)) = SituatedMove.reasons s := by
    simp only [SituatedMove.reasonsFor,Option.map_some,fills,SituatedMove.reasons]
    apply List.map_congr_left
    intro r _
    rfl
  dsimp only
  rw [attempt,holes,why]

private def exhaustedExit {T : ℕ} (d : SituatedPlanFuel.Decision T) : Option SituatedPlanFuel.Exit :=
  match d with
  | .exhausted _ _ result => some result
  | _ => none

private theorem zeroLeft {A : Type} [Fintype A] [DecidableEq A]
    (s : LifecycleClick.Saved) (trial : SituatedFitRow.ModelTrial Unit A 4)
    (f : A → Action) (xs : List A) (good : Finset A → Finset Empty → Prop)
    (ok : good ∅ ∅) :
    (SituatedPlanFuel.compare (by decide : 2 ≤ 4) s trial f xs good 0).result.scan.left ≠ [] := by
  rw [(SituatedPlanFuel.compared (by decide : 2 ≤ 4) s trial f xs good 0).2.1,List.drop_zero]
  intro empty
  have pos := planCount good xs ok
  rw [empty] at pos
  exact (Nat.lt_irrefl 0) pos

private theorem zeroDecision (s : LifecycleClick.Saved)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i))
    (openMission : LifecycleClick.delivered s = false)
    (ordinary : SituatedMove.catalogue view s [] = .inr [])
    (special : SituatedRetyping.catalogue view s [] = .inr []) :
    exhaustedExit (SituatedReplan.decideMove (show 2 ≤ plannedLength by decide) view s [] 0
      (some (source read))) = some (SituatedPlanFuel.exit view s) := by
  let ht : 2 ≤ plannedLength := by decide
  let ch : SituatedChancesChoice.Chances ([] : LifecycleFirstFit.Catalogue Unit) := source read []
  by_cases newer : SituatedRetyping.special view s
  · let r := SituatedRetyping.scan ht view s [] [] 0 (some ch)
    have left : r.result.scan.left ≠ [] := by
      dsimp only [r,SituatedRetyping.scan]
      exact zeroLeft _ _ _ _ _ (SituatedRetyping.hand view s [])
    simp only [SituatedReplan.decideMove,if_pos newer,SituatedRetyping.resolve,openMission,
      Bool.false_eq_true,if_false,special,Option.map_some]
    unfold SituatedRetyping.decide
    change exhaustedExit (if h : r.result.scan.left = [] then _ else _) = _
    rw [dif_neg left]
    exact congrArg some (exitProjection s [] read same)
  · let hand := SituatedMove.inHand view s [] [] ordinary
    let r := SituatedPlanFuel.scan ht view [] s hand 0 (some ch)
    have left : r.result.scan.left ≠ [] := by
      dsimp only [r]
      unfold SituatedPlanFuel.scan
      dsimp only
      by_cases extra : SituatedNextMove.extra view s = []
      · rw [if_pos extra]
        by_cases req : SituatedFitRow.requests view s = ∅
        · rw [if_pos req]
          exact zeroLeft _ _ _ _ _ (by simp [SituatedMissionTrial.allowed])
        · rw [if_neg req]
          exact zeroLeft _ _ _ _ _ (by simp [SituatedFitRow.allowed])
      · rw [if_neg extra]
        exact zeroLeft _ _ _ _ _ (by simp [SituatedSplitRow.allowed])
    simp only [SituatedReplan.decideMove,if_neg newer,SituatedPlanFuel.decideMove,openMission,
      Bool.false_eq_true,if_false]
    suffices ∀ (u : SituatedMove.Name ⊕ LifecycleFirstFit.Catalogue Unit)
        (ok : ∀ l, u = .inr l → SituatedFitRow.InHand view l s),
        u = .inr [] →
      exhaustedExit (SituatedPlanFuel.resolve ht view s 0 u ok (some (source read))) =
        some (SituatedPlanFuel.exit view s) from this _ _ ordinary
    intro u ok e
    subst u
    unfold SituatedPlanFuel.resolve SituatedPlanFuel.decide
    simp only [Option.map_some]
    change exhaustedExit (if h : r.result.scan.left = [] then _ else _) = _
    rw [dif_neg left]
    exact congrArg some (exitProjection s [] read same)

private theorem zeroChoice (s : LifecycleClick.Saved)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i))
    (openMission : LifecycleClick.delivered s = false)
    (ordinary : SituatedMove.catalogue view s [] = .inr [])
    (special : SituatedRetyping.catalogue view s [] = .inr [])
    (named : Bool) :
    reviewedPlan s view [] (some 0) (some (source read)) named =
      ((SituatedPlanFuel.exit view s).move,
        if named then match SituatedPlanFuel.exit view s with
          | .attempt .. => false
          | .returned _ => !(Decidable.decide (LifecycleTrustChoice.writeMenu view s).Nonempty)
        else false) := by
  have cert := zeroDecision s read same openMission ordinary special
  cases hd : SituatedReplan.decideMove (show 2 ≤ plannedLength by decide) view s [] 0
      (some (source read)) with
  | heldAlready | missingPattern | complete =>
    rw [hd] at cert
    contradiction
  | exhausted r left exit =>
    rw [hd] at cert
    have eq : exit = SituatedPlanFuel.exit view s := Option.some.inj cert
    subst exit
    cases named
    · simp only [reviewedUnmarked,plan,SituatedReplan.compare,hd,SituatedPlanFuel.Decision.move, Bool.false_eq_true, if_false]
    · simp only [reviewedPlan,if_true,openMission,Bool.false_eq_true,if_false,compared,SituatedReplan.compare,hd]
      cases SituatedPlanFuel.exit view s <;> rfl

private def rowAt (b : ℚ) : LifecycleHoleRows.Row :=
  {LifecycleStart.row x with
    hole := {(LifecycleStart.row x).hole with typing := .typed q}
    belief := some b}

private def audit : LifecycleClick.FillAudit :=
  ⟨observation,review,x.text.contentHash,
    some (LifecycleClick.update (LifecycleClick.typingBelief typedSave "initial") .recordedMismatch),none⟩

private def checkedSave : LifecycleClick.Saved :=
  LifecycleClick.writeFill typedSave (rowAt (LifecycleClick.update (1/2) .recordedMismatch))
    (.fill q observation (1/2) (LifecycleClick.update (1/2) .recordedMismatch) [] (some audit))

private theorem writeCheck (read : LifecyclePreferenceTable.ChanceReadout)
    (prior : read.attempt "initial" = 1/2) :
    LifecycleClick.apply view (attach typedSave (some read)) (.attemptFill "initial")
      independentMiss (some read.attempt) =
    {checkedSave with current := (attach typedSave (some read)).current} := by
  let s := attach typedSave (some read)
  let r := rowAt (1/2)
  have sought : s.mission.rows.find? (fun row => row.hole.id == r.hole.id) = some r := rfl
  have good : LifecycleClick.canFill s r r.hole.id ∧ r.hole.typing = .typed q ∧
      observation.holeId = r.hole.id ∧ LifecycleTurn.JudgeIndependent observation ∧
      observation.instrument = LifecycleFirstStep.Defaults.provisional.instrument ∧
      [] = LifecycleClick.assumed s r := by
    simp [LifecycleClick.canFill,LifecycleClick.waitingNeed,LifecycleClick.assumed,s,r,
      typedSave,rowAt,observation,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row,
      LifecycleHoleRows.Available,LifecycleTurn.JudgeIndependent,LifecycleClick.evidence,
      LifecycleTurn.Examples.obs,LifecycleFirstStep.Defaults.provisional,attach]
  have fresh : ¬ LifecycleSplit.repeatedRevision s r.hole.id observation := by
    simp [LifecycleSplit.repeatedRevision,s,r,typedSave,LifecycleClick.state,attach]
  have unused : LifecycleClick.seenFill s r.hole.id q observation.artifactRevision = false := rfl
  have valid : LifecycleClick.validReview observation (some review) := by
    simp [LifecycleClick.validReview,LifecycleClick.finalVerdict,review,observation,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleTurn.Examples.obs,LifecycleFirstStep.Defaults.provisional]
  have ok : ∀ d, review.diagnosis = some d → d.judge = observation.judge ∧
      d.judge ≠ observation.author ∧ d.receipt ≠ "" := by
    simp [review,observation,LifecycleClick.evidence,LifecycleTurn.Examples.obs]
  have saved := LifecycleClick.validNoteWrite view s r q observation [] review sought good fresh unused valid ok
  have id : r.hole.id = "initial" := rfl
  rw [id] at saved
  rw [applyAttached,show independentMiss = .fill q observation [] (some review) from rfl,saved]
  rw [show LifecycleClick.finalVerdict observation (some review) = observation from rfl,
    show observation.value = .recordedMismatch from rfl,if_neg (show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide),
    show LifecycleClick.prior s (.attemptFill "initial") = read.attempt "initial" from attachedPrior _ _ _,
    prior]
  rfl

private def moveAt (read : LifecyclePreferenceTable.ChanceReadout) (ties : List Action) : Move :=
  let before := attach typedSave (some read)
  let m := performed (step before view (.attemptFill "initial") independentMiss [] ties (some read.attempt))
    view [] (some 0) (some read)
  {m with after := unprojectAfter typedSave (some read) m.after}

private theorem checkedMove (read : LifecyclePreferenceTable.ChanceReadout) (ties : List Action)
    (prior : read.attempt "initial" = 1/2) :
    (moveAt read ties).after = checkedSave := by
  have none : SituatedRetyping.withdrawal view (attach typedSave (some read)) []
      (.attemptFill "initial") = none := by
    simp [SituatedRetyping.withdrawal,SituatedRetyping.withdrawals,LifecycleRetype.candidates,
      attach,typedSave,LifecycleClick.state]
  unfold moveAt performed
  dsimp only
  simp only [step,resultOf,none,if_true,Option.map_some,Option.isSome_some,
    SituatedRetyping.write,SituatedRetyping.remember,SituatedMove.step,
    WholeClickTables.reviewedTyping]
  rw [writeCheck read prior]
  rfl

private theorem typedMenu (b : ℚ) (trail : List LifecycleClick.Entry) :
    LifecycleClick.actions view (LifecycleClick.state x (.typed q) b trail) =
      {.attemptFill "initial",.stop} := by
  exact SituatedMove.Example.typedMenu x q b trail

private theorem checkedAsState :
    checkedSave = LifecycleClick.state x (.typed q) (LifecycleClick.update (1/2) .recordedMismatch)
      (typedSave.trail ++ [.fill q observation (1/2) (LifecycleClick.update (1/2) .recordedMismatch) [] (some audit)]) := rfl

private theorem listings (s : LifecycleClick.Saved)
    (menu : LifecycleClick.actions view s = {.attemptFill "initial",.stop})
    (noneFit : ∀ f comp, LifecycleClick.EntryOn.fitted f .fits comp ∉ s.trail) :
    SituatedMove.catalogue view s [] = .inr [] ∧ SituatedRetyping.catalogue view s [] = .inr [] := by
  have names : SituatedMove.names view s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k present
    have act := (SituatedMove.needed view s k).mp present
    rw [menu] at act
    simp at act
  have noName (k : SituatedMove.Name) : ¬ SituatedRetyping.ordinaryName view s k := by
    rintro ⟨f,comp,mem,_⟩
    exact noneFit f comp mem
  have alt (r : LifecycleHoleRows.Row) : SituatedRetyping.alternatives view s r = [] := by
    unfold SituatedRetyping.alternatives
    split <;> simp [noName]
  have empty : s.mission.rows.flatMap
      (fun r => (SituatedRetyping.alternatives view s r).map fun k => (r.hole.id,k)) = [] := by
    exact List.flatMap_eq_nil_iff.mpr (fun r _ => by rw [alt]; rfl)
  exact ⟨by simp [SituatedMove.catalogue,names,SituatedMove.scan],
    by simp [SituatedRetyping.catalogue,SituatedRetyping.names,names,empty,SituatedMove.scan]⟩

private def lesson : R :=
  ⟨⟨⟨"a","initial",x.text.contentHash,q,0⟩,version.reviewer,"adequacy-review",.adequate⟩,
    .fault observation.artifactRevision,1,observation.judge,"independent diagnosis",.recordedMismatch⟩

private theorem fromCheck : LifecycleReviewerTable.fromSave checkedSave = [lesson] := by
  rfl

private theorem versionOfCheck :
    LifecycleTrustChoice.versionAt checkedSave lesson = some version ∧
    lesson.judgment.judge = version.reviewer ∧
    lesson.result = .recordedMismatch := by
  exact ⟨rfl,rfl,rfl⟩

private theorem olderOpen (n : ℕ) (h : n = 6 ∨ n = 7) :
    (LifecycleTrustChoice.Streak.history n).named = false := by
  rcases h with rfl | rfl
  · cases e : (LifecycleTrustChoice.Streak.history 6).named
    · rfl
    · have h : LifecycleTrustChoice.Streak.history 7 = LifecycleTrustChoice.Streak.history 6 := by
        rw [show 7 = 6+1 by decide, LifecycleTrustChoice.Streak.history]
        change (if (LifecycleTrustChoice.Streak.history 6).named = true ∨ _ then _ else _) = _
        rw [if_pos (.inl e)]
      have hh := LifecycleTrustChoice.Streak.sevenOpen
      rw [h,e] at hh
      contradiction
  · exact LifecycleTrustChoice.Streak.sevenOpen

private theorem agreesAtMark (n : ℕ) (old : (LifecycleTrustChoice.Streak.history n).named = false) :
    (LifecycleTrustChoice.Streak.history (n+1)).named = true ↔
      LifecycleReviewerTrust.agreement (learned (LifecycleTrustChoice.Streak.history (n+1))) ≤
        LifecycleTrustChoice.faultMark :=
  LifecycleTrustChoice.observeMark _ _ old (by
    intro used
    have mem : (LifecycleTrustChoice.Streak.refuted n).id ∈ (priorChecks n).trustSeen := by
      rwa [(equivalents n).2.2.2.1]
    exact (Nat.lt_irrefl n) ((equivalents n).2.2.2.2 _ mem).2)

private theorem lessonUnseen (n : ℕ) : lesson.id ∉ (priorChecks n).trustSeen := by
  intro used
  have wrong := ((equivalents n).2.2.2.2 _ used).1
  change "a" = "constructed" at wrong
  contradiction

private def taught (n : ℕ) :=
  LifecycleTrustChoice.learnStep (priorChecks n) (.trust version lesson)

private theorem sameChoice {A : Type} {p q : A → Prop} (eq : p = q)
    (a : ∃ v, p v) (b : ∃ v, q v) : Classical.choose a = Classical.choose b := by
  subst q
  rfl

private theorem sameRate (n : ℕ) (rate : ℝ) :
    LifecycleReviewerTrust.step LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed rate lesson =
      LifecycleReviewerTrust.step LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed rate
        (LifecycleTrustChoice.Streak.refuted n) := by
  let r := LifecycleTrustChoice.Streak.refuted n
  have rawEq (z : ℝ) :
      LifecycleReviewerTrust.rawRate LifecycleReviewerTable.seed rate lesson z =
        LifecycleReviewerTrust.rawRate LifecycleReviewerTable.seed rate r z := by
    rw [LifecycleReviewerTrust.seedRate,LifecycleReviewerTrust.seedRate]
    rfl
  have settled :
      LifecycleReviewerTrust.settled LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed rate lesson =
        LifecycleReviewerTrust.settled LifecycleReviewerTrust.provisional LifecycleReviewerTable.seed rate r := by
    unfold LifecycleReviewerTrust.settled
    apply sameChoice
    funext z
    rw [rawEq]
  unfold LifecycleReviewerTrust.step
  rw [settled]
  congr 1

private theorem lessonMatches (n : ℕ) (old : (LifecycleTrustChoice.Streak.history n).named = false) :
    learned ((taught n).book version) = learned (LifecycleTrustChoice.Streak.history (n+1)) ∧
    ((taught n).book version).named = (LifecycleTrustChoice.Streak.history (n+1)).named := by
  have eq := equivalents n
  have noAudit : lesson.id ∉ (priorChecks n).audit.seen := by
    rw [eq.2.1]
    simp [LifecycleReviewerTable.initial]
  have unseen : lesson.id ∉ (LifecycleTrustChoice.Streak.history n).table.seen := by
    rw [← eq.2.2.2.1]
    exact lessonUnseen n
  have refutedUnseen : (LifecycleTrustChoice.Streak.refuted n).id ∉
      (LifecycleTrustChoice.Streak.history n).table.seen := by
    intro mem
    rw [← eq.2.2.2.1] at mem
    exact (Nat.lt_irrefl n) (eq.2.2.2.2 _ mem).2
  simp only [taught,LifecycleTrustChoice.learnStep,LifecycleTrustChoice.learn,
    LifecycleTrustChoice.recordCheck,noAudit,eq.2.2.1,Finset.notMem_empty,
    eq.1,old,Bool.false_eq_true,lessonUnseen,or_false,if_false]
  change learned (Function.update (priorChecks n).book version _ version) = _ ∧
    (Function.update (priorChecks n).book version _ version).named = _
  rw [Function.update_self,eq.1,LifecycleTrustChoice.Streak.history]
  let prev := LifecycleTrustChoice.Streak.history n
  let r := LifecycleTrustChoice.Streak.refuted n
  change learned (if prev.named = true ∨ lesson.id ∈ prev.table.seen then prev else _) =
      learned (if prev.named = true ∨ r.id ∈ prev.table.seen then prev else _) ∧
    (if prev.named = true ∨ lesson.id ∈ prev.table.seen then prev else _).named =
      (if prev.named = true ∨ r.id ∈ prev.table.seen then prev else _).named
  have f₁ : ¬ (prev.named = true ∨ lesson.id ∈ prev.table.seen) := by simp [prev,old,unseen]
  have f₂ : ¬ (prev.named = true ∨ r.id ∈ prev.table.seen) := by simp [prev,r,old,refutedUnseen]
  rw [if_neg f₁,if_neg f₂]
  change LifecycleReviewerTrust.precision _ (LifecycleReviewerTrust.update _ _ _ _).rate =
      LifecycleReviewerTrust.precision _ (LifecycleReviewerTrust.update _ _ _ _).rate ∧
    LifecycleTrustChoice.atMark (LifecycleReviewerTrust.precision _ (LifecycleReviewerTrust.update _ _ _ _).rate) =
      LifecycleTrustChoice.atMark (LifecycleReviewerTrust.precision _ (LifecycleReviewerTrust.update _ _ _ _).rate)
  rw [LifecycleReviewerTrust.update,if_neg unseen,LifecycleReviewerTrust.update,if_neg refutedUnseen]
  dsimp only
  rw [sameRate n (LifecycleTrustChoice.Streak.history n).table.rate]
  exact ⟨rfl,rfl⟩

private theorem missPrior : LifecycleClick.update (1/2) .recordedMismatch = 1/10 :=
  LifecycleStartLearning.firstReadings.1

private theorem afterValid : WholeClickBeliefCheck.saved checkedSave = true := by
  unfold checkedSave
  apply WholeClickBeliefCheck.writeFillInRange _ _ _ beforeValid
  · change WholeClickBeliefCheck.probability (LifecycleClick.update (1/2) .recordedMismatch) = true
    rw [missPrior]
    norm_num [WholeClickBeliefCheck.probability]
  · have typed : audit.typingAfter = some (1/2) := by
      change some (LifecycleClick.update (9/10) .recordedMismatch) = _
      norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
        LifecycleTurn.Examples.instrument,show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
    simp only [WholeClickBeliefCheck.entry,Option.all_some,typed,missPrior]
    norm_num [WholeClickBeliefCheck.probability]


private theorem shelf (trail : List LifecycleClick.Entry)
    (b : ℚ) (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior (LifecycleClick.state x (.typed q) b trail) (.attemptFill i)) :
    let plain := LifecycleClick.state x (.typed q) b trail
    let s := attach plain (some read)
    LifecycleClick.delivered s = false ∧
    LifecycleClick.actions view s = {.attemptFill "initial",.stop} ∧
    (SituatedHandOver.attempts view s = {"initial"} ↔ LifecycleClick.wins b) ∧
    (SituatedHandOver.attempts view s = ∅ ↔ ¬ LifecycleClick.wins b) := by
  dsimp only
  let plain := LifecycleClick.state x (.typed q) b trail
  let s := attach plain (some read)
  change LifecycleClick.delivered s = false ∧
    LifecycleClick.actions view s = {.attemptFill "initial",.stop} ∧
    (SituatedHandOver.attempts view s = {"initial"} ↔ LifecycleClick.wins b) ∧
    (SituatedHandOver.attempts view s = ∅ ↔ ¬ LifecycleClick.wins b)
  have openMission : LifecycleClick.delivered plain = false := by
    simp [plain,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row]
  have act : LifecycleClick.actions view s = {.attemptFill "initial",.stop} :=
    (WholeClickLiveReadings.attachedActions plain view read same).trans (typedMenu b trail)
  have prior : LifecycleClick.prior plain (.attemptFill "initial") = b := rfl
  have attempts (i : String) : i ∈ SituatedHandOver.attempts view s ↔ i = "initial" ∧ LifecycleClick.wins b := by
    rw [SituatedHandOver.offered,act]
    simp only [Finset.mem_insert,Finset.mem_singleton,Action.attemptFill.injEq,reduceCtorEq,or_false]
    apply and_congr_right
    intro eq
    subst i
    change LifecycleClick.beats s "initial" ↔ LifecycleClick.wins b
    unfold LifecycleClick.beats
    rw [show LifecycleClick.prior s (.attemptFill "initial") = read.attempt "initial" from attachedPrior _ _ _,
      same "initial",prior]
    exact LifecycleClick.startWin b
  refine ⟨(attachedDelivered _ _).trans openMission,act,?_,?_⟩
  · constructor
    · intro one
      have mem : "initial" ∈ SituatedHandOver.attempts view s := by rw [one]; simp
      exact ((attempts _).mp mem).2
    · intro win
      ext i
      rw [attempts i,Finset.mem_singleton]
      simp only [win,and_true]
  · constructor
    · intro empty win
      have m := (attempts "initial").mpr ⟨rfl,win⟩
      exact Finset.notMem_empty _ (empty ▸ m)
    · intro lose
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun i hm => lose ((attempts i).mp hm).2)

private theorem callsFromMove (read : LifecyclePreferenceTable.ChanceReadout)
    (ties : List Action) (prior : read.attempt "initial" = 1/2) :
    reviewCalls ∅ (moveAt read ties) = [.trust version lesson] := by
  have copy := checkedMove read ties prior
  unfold reviewCalls reviewerReceipts
  change (((LifecycleReviewerTable.fromSave (moveAt read ties).after).filter
    (fun r => Decidable.decide (typedSave.trail.length ≤ r.later))).filterMap
      (LifecycleTrustChoice.versionedCall ∅ (moveAt read ties).after)) = _
  rw [copy,fromCheck]
  rfl

private theorem nextState (n : ℕ) (read : LifecyclePreferenceTable.ChanceReadout)
    (ties : List Action) (prior : read.attempt "initial" = 1/2) :
    let t := replayLive (input n).tables [moveAt read ties]
    t.starts.counts = LifecycleStartLearning.initial.counts ∧
    t.reviewer = some version ∧ t.reviewLearning = taught n := by
  let m := moveAt read ties
  have sched : (input n).tables.reviewLearning.scheduled = ∅ := (equivalents n).2.2.1
  have copy := checkedMove read ties prior
  have first : readFirst m = some ⟨⟨("a","initial"),none,.recordedMismatch⟩,1/2⟩ := by
    unfold readFirst
    have exactMove : startMove m = ⟨.attemptFill "initial",attach typedSave (some read),
      checkedSave,none⟩ := by
      unfold startMove
      rw [show m.after = _ from copy]
      rfl
    rw [exactMove,show LifecycleStartChoice.readFirst ⟨.attemptFill "initial",attach typedSave (some read),
      checkedSave,none⟩ =
      some ⟨("a","initial"),none,.recordedMismatch⟩ by
        simp [LifecycleStartChoice.readFirst,LifecycleStartChoice.fresh,LifecycleStartChoice.hasOwnResult,
          LifecycleStartChoice.namesResult,LifecycleStartLearning.recorded,checkedSave,LifecycleClick.writeFill,
          typedSave,LifecycleClick.state,LifecycleStart.start,LifecycleStart.row,attach,observation,
          LifecycleClick.evidence,LifecycleTurn.Examples.obs,show x.id = "a" from rfl],
      show m.after = _ from copy]
    rfl
  change (replayLive (input n).tables [m]).starts.counts = _ ∧ _ ∧ _
  refine ⟨?_,rfl,?_⟩
  · unfold replayLive startReplay
    simp only [List.filterMap_cons,List.filterMap_nil,first,List.foldl_cons,List.foldl_nil]
    unfold updateFirst
    split
    · simp [newWhole,LifecycleStartLearning.update,LifecycleStartLearning.initial,input,WholeClickTables.initial]
    · rfl
  · simp only [replayLive,reviewerReplay,List.flatMap_cons,List.flatMap_nil,List.append_nil,sched]
    rw [callsFromMove read ties prior]
    rfl


private theorem checkedReasons (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior checkedSave (.attemptFill i)) :
    SituatedMove.reasons (attach checkedSave (some read)) = SituatedMove.reasons checkedSave := by
  unfold SituatedMove.reasons
  apply List.map_congr_left
  intro r member
  have listed : r ∈ checkedSave.mission.rows := (List.mem_filter.mp member).1
  rw [show checkedSave.mission.rows = [rowAt (LifecycleClick.update (1/2) .recordedMismatch)] from rfl] at listed
  have free : r.needs.getD [] = [] := by
    rw [List.mem_singleton.mp listed]
    rfl
  have wins : SituatedHandOver.beats (attach checkedSave (some read)) r.hole.id =
      SituatedHandOver.beats checkedSave r.hole.id := by
    change LifecycleClick.beats (attach checkedSave (some read)) r.hole.id =
      LifecycleClick.beats checkedSave r.hole.id
    unfold LifecycleClick.beats
    rw [attachedPrior,same]
    exact propext (LifecycleClick.startWin _)
  unfold SituatedMove.why
  dsimp only
  rw [wins]
  simp [LifecycleClick.canFill,LifecycleClick.waitingNeed,free]
  rfl

private theorem ended (n : ℕ) (which : n = 6 ∨ n = 7) :
    ∃ (m : Move) (ties : List Action) (trace : Trace),
      click (input n) reply true = .work (run pendingRaw) "a" (.act (.attemptFill "initial") [] ties) trace ∧
      trace.moves = [m] ∧ reviewCalls ∅ m = [.trust version lesson] ∧
      trace.reviewerNamed = (LifecycleTrustChoice.Streak.history (n+1)).named ∧
      trace.ending = (if (LifecycleTrustChoice.Streak.history (n+1)).named then .reviewerInstructions (SituatedMove.reasons trace.last)
        else .returned (SituatedMove.reasons trace.last)) ∧
      (liveTablesAt (input n) (click (input n) reply true) plannedLength true).reviewLearning = taught n := by
  let t := (input n).tables
  obtain ⟨r,proj,same⟩ := readFor typedSave t version rfl rfl rfl beforeValid
  let s := attach typedSave (some r)
  have prior : r.attempt "initial" = 1/2 := same _
  have ordinary : (LifecycleTrustChoice.Streak.history n).named = false := olderOpen n which
  have named₀ : reviewerNamed (some t) = false := by
    change ((priorChecks n).book version).named = false
    rw [(equivalents n).1,ordinary]
  obtain ⟨op,menu,win,_⟩ := shelf typedSave.trail (1/2) r same
  have noneFit : ∀ f comp, LifecycleClick.EntryOn.fitted f .fits comp ∉ s.trail := by
    intro f comp
    change _ ∉ typedSave.trail
    simp [typedSave,LifecycleClick.state]
  obtain ⟨cat,cat'⟩ := listings s menu noneFit
  have work : (SituatedHandOver.attempts view s).Nonempty := by
    have nonempty : SituatedHandOver.attempts view s = {"initial"} := win.mpr LifecycleClick.winsHalf
    rw [nonempty]
    exact Finset.singleton_nonempty _
  obtain ⟨id,ex,_,offered⟩ := SituatedPlanFuel.exitAttempt view s work
  have idEq : id = "initial" := by
    rw [show LifecycleClick.actions view s = _ from menu] at offered
    simpa only [Finset.mem_insert,Finset.mem_singleton,Action.attemptFill.injEq,reduceCtorEq,or_false] using offered
  subst id
  let ties := SituatedMove.ties (SituatedNextMove.ordered view s ++ [.stop]) (SituatedNextMove.holeTies view s)
  have sameR (i : String) : r.attempt i = LifecycleClick.prior s (.attemptFill i) :=
    (attachedPrior _ _ _).symm
  have pick : reviewedPlan s view [] (some 0) (some (source r)) false =
      (.act (.attemptFill "initial") [] ties,false) := by
    rw [zeroChoice s r sameR op cat cat',ex]
    rfl
  have opening : openingPlan (input n) typedSave view [] true = .act (.attemptFill "initial") [] ties := by
    simp only [openingPlan,show (input n).activeTables true = some t from rfl,proj,fromAttach,
      Option.map_some,named₀]
    exact congrArg Prod.fst pick
  let m := moveAt r ties
  let t' := replayLive t [m]
  have next := nextState n r ties prior
  have mAfter := checkedMove r ties prior
  have checks := callsFromMove r ties prior
  have mark : reviewerNamed (some t') = (LifecycleTrustChoice.Streak.history (n+1)).named := by
    have selected : t'.reviewer = some version := next.2.1
    rw [show reviewerNamed (some t') = (t'.reviewLearning.book version).named by
      simp only [reviewerNamed,Option.any_some,selectedReviewer,selected,Option.elim_some], next.2.2]
    exact (lessonMatches n ordinary).2
  obtain ⟨r',proj',same'⟩ := readFor checkedSave t' version
    next.2.1 next.1 rfl afterValid
  let s' := attach checkedSave (some r')
  have sameR' (i : String) : r'.attempt i = LifecycleClick.prior s' (.attemptFill i) :=
    (attachedPrior _ _ _).symm
  have shelfAfter := shelf _ _ r' (by rw [← checkedAsState]; exact same')
  rw [← checkedAsState] at shelfAfter
  obtain ⟨op',menu',_,lose⟩ := shelfAfter
  have noneFit' : ∀ f comp, LifecycleClick.EntryOn.fitted f .fits comp ∉ s'.trail := by
    intro f comp
    change _ ∉ checkedSave.trail
    simp [checkedSave,LifecycleClick.writeFill,typedSave,LifecycleClick.state]
  obtain ⟨cat₁,cat₁'⟩ := listings s' menu' noneFit'
  have idle : SituatedPlanFuel.exit view s' = .returned (SituatedMove.reasons s') := by
    apply (SituatedPlanFuel.exitReturn view s').mpr
    apply lose.mpr
    rw [missPrior]
    exact LifecycleClick.losesRetry
  have noWrite : LifecycleTrustChoice.writeMenu view s' = ∅ := by
    change LifecycleTrustChoice.writeMenu view (attach checkedSave (some r')) = ∅
    simp [LifecycleTrustChoice.writeMenu,menu']
  have pick' : reviewedPlan s' view [] (some 0) (some (source r')) (reviewerNamed (some t')) =
      (.returned (SituatedMove.reasons s'),reviewerNamed (some t')) := by
    rw [zeroChoice s' r' sameR' op' cat₁ cat₁',idle,noWrite]
    cases reviewerNamed (some t') <;> simp [SituatedPlanFuel.Exit.move]
  have executed : click (input n) reply true = .work (run pendingRaw) "a"
      (.act (.attemptFill "initial") [] ties)
      ⟨[m],checkedSave,view,(if reviewerNamed (some t') then .reviewerInstructions (SituatedMove.reasons s')
        else .returned (SituatedMove.reasons s')),some .noList,[],none,
        compared s' view [] (some 0) (some (source r')),reviewerNamed (some t')⟩ := by
    rw [click,ready,opening]
    unfold complete
    change ClickRecordOn.work _ _ _ {drive reply 4 typedSave view [] none (input n).costs
      (input n).preferences (some 0) (some t) with listIssue := _} = _
    rw [drive]
    dsimp only
    rw [proj,fromAttach,Option.map_some,named₀,pick]
    let rest := drive reply 3 m.after
      view [] none (input n).costs (input n).preferences (some 0) (some t')
    change ClickRecordOn.work _ "a" _
      {rest with moves := m :: rest.moves, ending := rest.ending.advance, listIssue := some .noList} = _
    have tail : drive reply 3 checkedSave view [] none (input n).costs
        (input n).preferences (some 0) (some t') =
        ⟨[],checkedSave,view,(if reviewerNamed (some t') then .reviewerInstructions (SituatedMove.reasons s')
          else .returned (SituatedMove.reasons s')),some .noList,[],none,
          compared s' view [] (some 0) (some (source r')),reviewerNamed (some t')⟩ := by
      rw [drive]
      dsimp only
      simp only [proj',fromAttach,Option.map_some]
      rw [show reviewedPlan (attach checkedSave (some r')) view [] (some 0) (some (source r'))
          (reviewerNamed (some t')) = (.returned (SituatedMove.reasons s'),reviewerNamed (some t'))
        from pick']
      rfl
    dsimp only [rest]
    rw [show m.after = checkedSave from mAfter,tail]
    cases reviewerNamed (some t') <;> rfl
  refine ⟨m,ties,_,executed,rfl,checks,mark,?_,?_⟩
  · rw [mark,checkedReasons r' same']
  · rw [executed]
    exact next.2.2

/-- With seven checks the actual click records one check and returns ordinarily. -/
theorem sevenReturns :
    ∃ trace, (∃ action, near = .work (run pendingRaw) "a" action trace) ∧
      trace.moves.length = 1 ∧ trace.reviewerNamed = false ∧
      trace.ending = .returned (SituatedMove.reasons trace.last) := by
  obtain ⟨_,_,trace,run,moves,_,named,ending,_⟩ := ended 6 (.inl rfl)
  exact ⟨trace,⟨_,run⟩,by rw [moves]; rfl,named.trans LifecycleTrustChoice.Streak.sevenOpen,
    by simpa [LifecycleTrustChoice.Streak.sevenOpen] using ending⟩

/-- The eighth check is saved in this click. Its work trace ends by naming the instructions. -/
theorem eighthNames :
    ∃ trace m, (∃ action, eighth = .work (run pendingRaw) "a" action trace) ∧
      trace.moves = [m] ∧ reviewCalls ∅ m = [.trust version lesson] ∧
      trace.reviewerNamed = true ∧ trace.ending = .reviewerInstructions (SituatedMove.reasons trace.last) := by
  obtain ⟨m,_,trace,run,moves,check,named,ending,_⟩ := ended 7 (.inr rfl)
  exact ⟨trace,m,⟨_,run⟩,moves,check,named.trans LifecycleTrustChoice.Streak.eightNamed,
    by simpa [LifecycleTrustChoice.Streak.eightNamed] using ending⟩

/-- The checks produce exactly the agreements of the certified streak,
so its bounds apply to the tables obtained by running these clicks. -/
theorem exactAgreement :
    let z (n : ℕ) := LifecycleReviewerTrust.agreement
      (learned ((liveTablesAt (input n) (click (input n) reply true) plannedLength true).reviewLearning.book version))
    z 6 = LifecycleReviewerTrust.agreement (learned (LifecycleTrustChoice.Streak.history 7)) ∧
    z 7 = LifecycleReviewerTrust.agreement (learned (LifecycleTrustChoice.Streak.history 8)) ∧
    LifecycleTrustChoice.faultMark < z 6 ∧ z 7 ≤ LifecycleTrustChoice.faultMark := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := ended 6 (.inl rfl)
  obtain ⟨_,_,_,_,_,_,_,_,b⟩ := ended 7 (.inr rfl)
  dsimp only
  rw [a,b,(lessonMatches 6 (olderOpen 6 (.inl rfl))).1,(lessonMatches 7 (olderOpen 7 (.inr rfl))).1]
  refine ⟨rfl,rfl,lt_of_not_ge (fun h => ?_), (agreesAtMark 7 LifecycleTrustChoice.Streak.sevenOpen).mp
    LifecycleTrustChoice.Streak.eightNamed⟩
  have no := (agreesAtMark 6 (olderOpen 6 (.inl rfl))).mpr h
  rw [LifecycleTrustChoice.Streak.sevenOpen] at no
  contradiction

/-- The same carried save and book are available. The next comparison
uses the new hash at the starting agreement and takes the unmarked path. -/
theorem revisedReadsFresh :
    nextVersion.saved = (carryTo (input 7) reply none none true).saved ∧
    nextVersion.tables.reviewLearning = (carryTo (input 7) reply none none true).tables.reviewLearning ∧
    (nextVersion.tables.reviewLearning.book version).named = true ∧
    LifecycleTrustChoice.readAgreement (learned (selectedReviewer nextVersion.tables)) = 9/10 ∧
    reviewerNamed (nextVersion.activeTables true) = false := by
  obtain ⟨_,_,_,_,_,_,_,_,actual⟩ := ended 7 (.inr rfl)
  have carry : (carryTo (input 7) reply none none true).tables.reviewLearning = taught 7 := actual
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · rw [nextVersionKeepsRecord,carry]
    exact (lessonMatches 7 LifecycleTrustChoice.Streak.sevenOpen).2.trans LifecycleTrustChoice.Streak.eightNamed
  · rw [nextVersionComparesNewPair,carry]
    have same := LifecycleTrustChoice.otherVersionUnchanged (priorChecks 7) version revised lesson (by decide)
    exact (congrArg (fun r => LifecycleTrustChoice.readAgreement (learned r)) same).trans
      (revisedStartsAtNineTenths 7)
  · change (selectedReviewer nextVersion.tables).named = false
    rw [nextVersionComparesNewPair,carry]
    have same := LifecycleTrustChoice.otherVersionUnchanged (priorChecks 7) version revised lesson (by decide)
    rw [show (taught 7).book revised = (priorChecks 7).book revised from same,priorChecksKeepRevised]
    rfl

/-- With the carried table and the revised hash, no opening comparison
can request a reviewer-instructions ending. -/
theorem revisedOpeningUnmarked (s : LifecycleClick.Saved) (c : LifecycleClick.View)
    (ps : Supply Unit) :
    let projected := reading s (nextVersion.activeTables true)
    let before := attach s projected
    let read := fromCarrier before projected
    reviewedPlan before c ps nextVersion.fuel (read.map source)
      (reviewerNamed (nextVersion.activeTables true)) =
      (plan before c ps nextVersion.fuel (read.map source), false) := by
  dsimp only
  rw [revisedReadsFresh.2.2.2.2,reviewedUnmarked]

end
end DarkTower.WarMachine.WholeClick.ReviewerExamples
