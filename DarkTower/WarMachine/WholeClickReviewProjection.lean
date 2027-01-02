import DarkTower.WarMachine.WholeClickRuntime

/-! The two fields omitted when comparing learning and legacy records. -/
namespace DarkTower.WarMachine.WholeClick
open LifecycleClick (SavedOn ViewOn EntryOn)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def projectReviewEntry : EntryOn V → EntryOn V
  | .typing b omitted said found covered words _ => .typing b omitted said found covered words
  | e => e

def projectReviewSave (s : SavedOn V) : SavedOn V :=
  {clearChances s with
    trail := s.trail.map projectReviewEntry
    splits := s.splits.attach.map (fun e => {e.val with original := projectReviewSave e.val.original})}
termination_by sizeOf s
decreasing_by
  rcases s with ⟨mission,trail,splits,current⟩
  rcases e with ⟨⟨original,proposal,accepted,posteriors,ended⟩,mem⟩
  have inside := List.sizeOf_lt_of_mem mem
  simp at inside ⊢
  omega

def projectReviewMove (m : MoveOn V) : MoveOn V :=
  {m with before := projectReviewSave m.before, after := projectReviewSave m.after}

def projectReviewRecord : ClickRecordOn V → ClickRecordOn V
  | .work r id a t => .work r id a {t with
      last := projectReviewSave t.last, moves := t.moves.map projectReviewMove}
  | x => x

/-- Count through the first changed table in the versioned run. -/
def versionedLessonCut (t : WholeClickTables.Tables) : List (MoveOn V) → ℕ
  | [] => 0
  | m :: ms =>
    let next := WholeClickTables.replayLive t [m]
    if next = t then 1 + versionedLessonCut next ms else 1

/-- The gate on both writer routes either refuses a mismatched reply or
records the selected pair and the corresponding typing posterior. -/
theorem selectedTypingResult (i : String) (key : String × String)
    (p : LifecyclePatternInput.FittedPattern V) (q receipt words : String)
    (said : LifecycleHole.TypingVerdict) (omitted found covered : Finset V)
    (judge : Option String) (before after : SavedOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) (seat hash : String)
    (b : LifecycleHole.TypingBreadcrumb)
    (projected : LifecycleClick.chanceReading before = some read)
    (selected : read.reviewerVersion = some (seat, hash))
    (evidence : b.observation.evidence.judge = judge.getD p.judge)
    (written : after.trail = before.trail ++ [.typing b omitted said found covered words]) :
    let a := LifecycleClick.Action.typeHole i key
    let v := LifecycleClick.VerdictOn.typing p q receipt said omitted words judge
    let result := WholeClickTables.reviewedTyping a v before after
    result = {before with trail := before.trail ++
        [.rejected a .wrongTypingReviewer (LifecycleClick.describe v)]} ∨
      ∃ typed : LifecycleHole.TypingBreadcrumb,
        result.trail = before.trail ++ [.typing typed omitted said found covered words (some (seat, hash))] ∧
        typed.observation.evidence.judge = seat ∧
        typed.posteriorAdequate = LifecycleTrustChoice.posteriorAt read.reviewer.val b.observation.verdict := by
  dsimp only
  by_cases right : judge.getD p.judge = seat
  · have fromSeat := evidence.trans right
    rw [WholeClickTables.reviewedTypingWrites _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      projected selected right fromSeat written]
    exact Or.inr ⟨_,rfl,fromSeat,rfl⟩
  · exact Or.inl (WholeClickTables.wrongTypingReviewer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rfl projected selected right)

/-- The selected reviewer can use the legacy instrument only at its seed.
The guarded breadcrumb then uses the legacy agreement of nine tenths. -/
theorem legacyInstrumentReading (s : SavedOn V) (t : WholeClickTables.Tables)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : WholeClickTables.reading s (some t) = some read)
    (legacy : read.useReviewLaw = false) : read.reviewer.val = 9/10 := by
  simp only [WholeClickTables.reading,Option.bind_some] at projected
  split at projected
  · contradiction
  · cases projected
    have seed : LifecycleTrustChoice.learned (WholeClickTables.selectedReviewer t) = 1 :=
      not_not.mp (of_decide_eq_false legacy)
    simp only [seed,LifecycleTrustChoice.readAgreementAtStart]

/-- The measured wait uses the original save even when the comparison
used a projected readout. The terminal state keeps that original save. -/
theorem driveWaitInput (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : LifecycleCostLearning.Table)
    (book : LifecyclePreferenceTable.Book) (fuel : Option ℕ)
    (tables : Option WholeClickTables.Tables) (learn : Bool) (ds : LifecycleClick.ReturnReasons)
    (pick : let read := WholeClickTables.reading s tables
      (reviewedPlan (WholeClickTables.attach s read) c ps fuel (read.map WholeClickTables.source)
        (WholeClickTables.reviewerNamed tables)).1 = .returned ds) :
    let t := drive reply (n+1) s c ps frame tab book fuel tables learn
    t.wait = measure frame s c .stop ∧ t.last = s := by
  rw [drive]
  simp only [WholeClickTables.fromAttach,pick]
  constructor <;> first | rfl | trivial

/-- At every action, with or without a projection, the recorded reply
and measurement are those obtained by passing the entire original save. -/
theorem driveActionInput (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : LifecycleCostLearning.Table)
    (book : LifecyclePreferenceTable.Book) (fuel : Option ℕ)
    (tables : Option WholeClickTables.Tables) (learn : Bool) (a : LifecycleClick.Action)
    (p : List (Option LifecycleClick.Action)) (b : List LifecycleClick.Action)
    (pick : let read := WholeClickTables.reading s tables
      (reviewedPlan (WholeClickTables.attach s read) c ps fuel (read.map WholeClickTables.source)
        (WholeClickTables.reviewerNamed tables)).1 = .act a p b) :
    ∃ m, (drive reply (n+1) s c ps frame tab book fuel tables learn).moves.head? = some m ∧
      m.verdict = reply s c a ∧ m.receipt = measure frame s c a ∧
      ((WholeClickTables.reading s tables).isSome = true → m.after.current = s.current) := by
  rw [drive]
  simp only [WholeClickTables.fromAttach,pick]
  let read := WholeClickTables.reading s tables
  let before := WholeClickTables.attach s read
  let written := performed (step before c a (reply s c a) p b
    (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
  let m := {written with after := unprojectAfter s read written.after}
  have verdict : m.verdict = reply s c a := by
    change written.verdict = _
    unfold written
    cases fuel <;> cases read <;> simp only [performed,step]
  have dry : m.receipt = none := by
    change written.receipt = _
    unfold written
    cases fuel <;> cases read <;> simp only [performed,step]
  have current (active : read.isSome = true) : m.after.current = s.current := by
    change (unprojectAfter s read written.after).current = _
    cases h : read <;> simp_all [unprojectAfter]
  cases frame with
  | none => exact ⟨m,rfl,verdict,dry,current⟩
  | some f =>
    by_cases h : (measure (some f) s c a).any (fun r => r.level.isNone) = true
    · simp only [h,if_true]
      exact ⟨{m with receipt := measure (some f) s c a},rfl,verdict,rfl,current⟩
    · simp only [h]
      exact ⟨{m with receipt := measure (some f) s c a},rfl,verdict,rfl,current⟩

private theorem attemptPriorInRange (t : WholeClickTables.Tables)
    (s : SavedOn V) (clean : WholeClickBeliefCheck.saved s = true) (id : String) :
    0 ≤ WholeClickTables.attemptPrior t.starts s id ∧ WholeClickTables.attemptPrior t.starts s id ≤ 1 := by
  by_cases fresh : LifecycleStartChoice.fresh s id = true
  · simpa only [WholeClickTables.attemptPrior,LifecycleStartChoice.prior,if_pos fresh] using
      LifecycleStartChoice.startBounds LifecycleStartChoice.floor t.starts.counts
        (by norm_num [LifecycleStartChoice.floor])
  · simpa only [WholeClickTables.attemptPrior,LifecycleStartChoice.prior,if_neg fresh] using
      WholeClickBeliefCheck.storedPriorInRange s clean id

/-- Admitted saves use their actual attempt prior in both reviewer modes.
The comparison's defensive bound is the identity on this input domain. -/
theorem projectedAttemptExact (t : WholeClickTables.Tables) (s : SavedOn V)
    (clean : WholeClickBeliefCheck.saved s = true) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : WholeClickTables.reading s (some t) = some read) (id : String) :
    read.attempt id = WholeClickTables.attemptPrior t.starts s id := by
  cases version : t.reviewer with
  | some k =>
    let fits : LifecycleFirstFit.Catalogue V := []
    have h := congrArg (fun ch : SituatedChancesChoice.Chances fits => ch.fill id)
      (WholeClickTables.sourceSelected s t k version read projected fits)
    change read.attempt id = WholeClickLearnedReadings.boundedAttempt t.starts s id at h
    exact h.trans (WholeClickLearnedReadings.boundedAttemptKeeps _ _ _
      (attemptPriorInRange t s clean id).1 (attemptPriorInRange t s clean id).2)
  | none =>
    simp only [WholeClickTables.reading,Option.bind_some,version,Option.isNone_none,if_true] at projected
    split at projected
    · contradiction
    · cases projected
      rfl

theorem projectedAttemptInRange (t : WholeClickTables.Tables) (s : SavedOn V)
    (clean : WholeClickBeliefCheck.saved s = true) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : WholeClickTables.reading s (some t) = some read) (id : String) :
    0 ≤ read.attempt id ∧ read.attempt id ≤ 1 := by
  rw [projectedAttemptExact t s clean read projected id]
  exact attemptPriorInRange t s clean id

/-- Removing the chance from an attached start preserves the presence of
the cost and preference readout. An old missing readout is still missing. -/
theorem projectionKeepsReadoutPresence (s : SavedOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) (plain : s.current = none) :
    (projectReviewSave (WholeClickTables.attach s (some read))).current ≠
      (projectReviewSave s).current := by
  rw [projectReviewSave,projectReviewSave]
  simp [clearChances,WholeClickTables.attach,plain]


/-- The mandated seat refusal changes the actual mission when the old
writer would have installed the statement. Neither erased field accounts
for that difference. -/
theorem projectionKeepsRefusedTypingDifference (before old : SavedOn V)
    (a : LifecycleClick.Action) (answer : LifecycleClick.Answer V)
    (installed : old.mission ≠ before.mission) :
    projectReviewSave old ≠
      projectReviewSave {before with trail := before.trail ++ [.rejected a .wrongTypingReviewer answer]} := by
  intro eq
  have same := congrArg SavedOn.mission eq
  rw [projectReviewSave,projectReviewSave] at same
  exact installed same

section Range
open WholeClickBeliefCheck (saved row entry probability)

private theorem checkedEntries (s : SavedOn V) (clean : saved s = true) :
    ∀ e ∈ s.trail, entry e = true := by
  rw [saved] at clean
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp clean).1).2

private theorem replaceTrailInRange (s : SavedOn V) (l : List (EntryOn V))
    (clean : saved s = true) (checked : l.all entry = true) : saved {s with trail := l} = true := by
  rw [saved] at clean ⊢
  obtain ⟨aggregate,history⟩ := Bool.and_eq_true_iff.mp clean
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp aggregate).1,checked⟩,history⟩

private theorem mapRowsInRange (s : SavedOn V) (f : LifecycleHoleRows.Row → LifecycleHoleRows.Row)
    (clean : saved s = true) (bounded : ∀ r ∈ s.mission.rows, row r = true → row (f r) = true) :
    saved {s with mission := {s.mission with rows := s.mission.rows.map f}} = true := by
  rw [saved] at clean ⊢
  obtain ⟨aggregate,history⟩ := Bool.and_eq_true_iff.mp clean
  obtain ⟨kept,trail⟩ := Bool.and_eq_true_iff.mp aggregate
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,trail⟩,history⟩
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp hr
  exact bounded u mem (List.all_eq_true.mp kept _ mem)

private theorem withdrawInRange (s : SavedOn V) (id : String) (clean : saved s = true) :
    saved (LifecycleRetype.withdraw s id) = true := by
  apply mapRowsInRange s _ clean
  intro r _ checked
  simpa only [row,(LifecycleRetype.fields id r).2.2.2.2.2] using checked

private theorem resetInRange (s : SavedOn V) (id : String) (clean : saved s = true) :
    saved (LifecycleRetype.replace s id) = true := by
  apply mapRowsInRange s _ clean
  intro r _ checked
  unfold LifecycleRetype.reset
  split
  · norm_num [row,probability,LifecycleFirstStep.Defaults.provisional]
  · exact checked

private theorem unchangedAttemptInRange (s : SavedOn V) (clean : saved s = true)
    (plain : LifecycleClick.chanceReading s = none) (id : String) :
    0 ≤ LifecycleClick.prior s (.attemptFill id) ∧ LifecycleClick.prior s (.attemptFill id) ≤ 1 := by
  rw [LifecycleClick.priorWithoutReading _ _ plain]
  exact WholeClickBeliefCheck.storedPriorInRange s clean id

private theorem writeInRange (c : ViewOn V) (s : SavedOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (w : Option LifecycleRetype.Withdrawal)
    (read : Option (String → ℚ)) (clean : saved s = true)
    (bounds : ∀ id, 0 ≤ read.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ∧
      read.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ≤ 1) :
    saved (SituatedRetyping.write c s w a v read) = true := by
  cases w with
  | none => exact WholeClickBeliefCheck.applyInRange c s a v read clean bounds
  | some d =>
    have closed := withdrawInRange s d.row clean
    have retyped : saved (LifecycleRetype.retype c s d v) = true := by
      unfold LifecycleRetype.retype
      apply resetInRange
      -- A typing action has no attempt prior. Use a constant supplied prior
      -- to prove the range of the very same write.
      have same : LifecycleClick.apply c (LifecycleRetype.withdraw s d.row) (.typeHole d.row d.fit) v
          (some (fun _ => 1/2)) =
          LifecycleClick.apply c (LifecycleRetype.withdraw s d.row) (.typeHole d.row d.fit) v := by
        cases v <;> rfl
      rw [← same]
      exact WholeClickBeliefCheck.applyInRange _ _ _ _ _ closed (fun _ => by norm_num)
    cases v <;> try exact retyped
    case typing p q receipt verdict omitted words reviewer =>
      simp only [SituatedRetyping.write]
      split
      · exact retyped
      · exact WholeClickBeliefCheck.passiveInRange (LifecycleRetype.withdraw s d.row)
          [.rejected a .noFitInHand (LifecycleClick.describe (.typing p q receipt verdict omitted words reviewer))]
          closed rfl

private theorem stampPreservesEntry (q : LifecycleClick.FitQuestion) (e : EntryOn V) :
    entry (SituatedRetyping.stamp q e) = entry e := by
  cases e <;> try rfl
  case fitted f verdict comparison => cases verdict <;> rfl
  case rejected action reason answer => cases action <;> cases reason <;> cases answer <;> rfl

private theorem rememberedInRange (c : ViewOn V) (s u : SavedOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (clean : saved s = true) (checked : saved u = true) :
    saved (SituatedRetyping.remember c s a v u) = true := by
  cases a <;> try exact checked
  case fitRow id =>
    simp only [SituatedRetyping.remember]
    split_ifs
    · exact checked
    · apply replaceTrailInRange u _ checked
      rw [List.all_append]
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (checkedEntries s clean),?_⟩
      apply List.all_eq_true.mpr
      intro e he
      obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
      rw [stampPreservesEntry]
      exact checkedEntries u checked _ (List.mem_of_mem_drop mem)

private theorem reviewerStampInRange (read : LifecyclePreferenceTable.ChanceReadout) (e : EntryOn V)
    (checked : entry e = true) : entry (WholeClickTables.stampTyping read e) = true := by
  cases e <;> try exact checked
  case typing b omitted said found covered words reviewer =>
    cases version : read.reviewerVersion with
    | none => simpa only [WholeClickTables.stampTyping,version] using checked
    | some k =>
      rcases k with ⟨seat,hash⟩
      simp only [WholeClickTables.stampTyping,version]
      split
      · simp only [entry,LifecycleTrustChoice.typingBreadcrumbAt]
        apply Bool.and_eq_true_iff.mpr
        refine ⟨by norm_num [probability],?_⟩
        have lo := read.reviewer.property.1
        have hi := read.reviewer.property.2
        cases b.observation.verdict <;> exact decide_eq_true (by simp only [LifecycleTrustChoice.posteriorAt]; constructor <;> linarith)
      · exact checked

private theorem reviewedInRange (a : LifecycleClick.Action) (v : LifecycleClick.VerdictOn V)
    (s u : SavedOn V) (clean : saved s = true) (checked : saved u = true) :
    saved (WholeClickTables.reviewedTyping a v s u) = true := by
  cases a <;> cases v <;> try exact checked
  case typeHole.typing id key p q receipt verdict omitted words judge =>
    cases active : LifecycleClick.chanceReading s with
    | none => simp only [WholeClickTables.reviewedTyping,active]; exact checked
    | some read =>
      cases version : read.reviewerVersion with
      | none => simp only [WholeClickTables.reviewedTyping,active,version]; exact checked
      | some k =>
        rcases k with ⟨seat,hash⟩
        simp only [WholeClickTables.reviewedTyping,active,version]
        split
        · exact WholeClickBeliefCheck.passiveInRange _ _ clean rfl
        · apply replaceTrailInRange u _ checked
          rw [List.all_append]
          apply Bool.and_eq_true_iff.mpr
          constructor
          · exact List.all_eq_true.mpr fun e mem =>
              checkedEntries u checked _ (List.mem_of_mem_take mem)
          · apply List.all_eq_true.mpr
            intro e he
            obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
            exact reviewerStampInRange _ old (checkedEntries u checked _ (List.mem_of_mem_drop mem))

end Range

section DriveRange
open WholeClickBeliefCheck (saved)

private theorem projectedWriteInRange (c : ViewOn V) (s : SavedOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (w : Option LifecycleRetype.Withdrawal)
    (bounded : Bool) (attempt : Option (String → ℚ)) (learn : Bool) (clean : saved s = true)
    (bounds : ∀ id, 0 ≤ attempt.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ∧
      attempt.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ≤ 1) :
    saved (resultOf s c a v w bounded attempt learn) = true := by
  cases learn <;> cases bounded
  · exact WholeClickBeliefCheck.applyInRange _ _ _ _ _ clean bounds
  · exact rememberedInRange _ _ _ _ _ clean (writeInRange _ _ _ _ _ _ clean bounds)
  · exact reviewedInRange _ _ _ _ clean (WholeClickBeliefCheck.applyInRange _ _ _ _ _ clean bounds)
  · exact reviewedInRange _ _ _ _ clean
      (rememberedInRange _ _ _ _ _ clean (writeInRange _ _ _ _ _ _ clean bounds))

private theorem performedInRange (c : ViewOn V) (s : SavedOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (p : List (Option LifecycleClick.Action)) (b : List LifecycleClick.Action)
    (ps : Supply V) (fuel : Option ℕ) (read : Option LifecyclePreferenceTable.ChanceReadout)
    (clean : saved s = true)
    (bounds : ∀ id, 0 ≤ read.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k.attempt id) ∧
      read.elim (LifecycleClick.prior s (.attemptFill id)) (fun k => k.attempt id) ≤ 1) :
    let m := step s c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)
    saved (performed m c ps fuel read).after = true := by
  have priorRange : ∀ id,
      0 ≤ (read.map LifecyclePreferenceTable.ChanceReadout.attempt).elim
        (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ∧
      (read.map LifecyclePreferenceTable.ChanceReadout.attempt).elim
        (LifecycleClick.prior s (.attemptFill id)) (fun k => k id) ≤ 1 := by
    intro id
    cases read <;> exact bounds id
  cases fuel with
  | none =>
    cases read
    · exact WholeClickBeliefCheck.applyInRange _ _ _ _ _ clean priorRange
    · exact reviewedInRange _ _ _ _ clean
        (WholeClickBeliefCheck.applyInRange _ _ _ _ _ clean priorRange)
  | some fuel => exact projectedWriteInRange _ _ _ _ _ _ _ _ clean priorRange


private theorem plainResultCurrent (s : SavedOn V) (c : ViewOn V) (a : LifecycleClick.Action)
    (v : LifecycleClick.VerdictOn V) (w : Option LifecycleRetype.Withdrawal)
    (bounded : Bool) : (resultOf s c a v w bounded).current = s.current := by
  cases bounded
  · exact applyCurrent _ _ _ _
  · have remembered (u : SavedOn V) : (SituatedRetyping.remember c s a v u).current = u.current := by
      cases a <;> try rfl
      simp only [SituatedRetyping.remember]
      split_ifs <;> rfl
    change (SituatedRetyping.remember c s a v (SituatedRetyping.write c s w a v)).current = s.current
    rw [remembered]
    cases w with
    | none => exact applyCurrent _ _ _ _
    | some w =>
      have current : (LifecycleRetype.retype c s w v).current = s.current := by
        unfold LifecycleRetype.retype LifecycleRetype.replace
        rw [applyCurrent]
        rfl
      cases v <;> try exact current
      simp only [SituatedRetyping.write]
      split <;> first | exact current | rfl

private theorem attachInRange (s : SavedOn V) (read : Option LifecyclePreferenceTable.ChanceReadout)
    (clean : saved s = true) : saved (WholeClickTables.attach s read) = true := by
  cases read with
  | none => exact clean
  | some r =>
    unfold WholeClickTables.attach
    rw [WholeClickBeliefCheck.setCurrentInRange]
    exact clean

/-- The drive preserves beliefs used by decisions, scores, lessons and
restoration. A refused answer remains evidence outside this range check. -/
theorem driveInRange (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : LifecycleCostLearning.Table)
    (book : LifecyclePreferenceTable.Book) (fuel : Option ℕ) (tables : Option WholeClickTables.Tables)
    (learn : Bool) (clean : saved s = true) (plain : LifecycleClick.chanceReading s = none) :
    let trace := drive reply n s c ps frame tab book fuel tables learn
    saved trace.last = true ∧ ∀ m ∈ trace.moves, saved m.after = true := by
  induction n generalizing s c ps frame tab book tables with
  | zero => exact ⟨clean,fun _ h => (List.not_mem_nil h).elim⟩
  | succ n ih =>
    rw [drive]
    let read := WholeClickTables.reading s tables
    let before := WholeClickTables.attach s read
    simp only [WholeClickTables.fromAttach]
    have beforeClean := attachInRange s read clean
    have bounds (id : String) : 0 ≤ read.elim (LifecycleClick.prior before (.attemptFill id)) (fun k => k.attempt id) ∧
        read.elim (LifecycleClick.prior before (.attemptFill id)) (fun k => k.attempt id) ≤ 1 := by
      cases h : read with
      | none =>
        have same : before = s := by simp [before,h]
        rw [same]
        exact unchangedAttemptInRange s clean plain id
      | some r =>
        cases tableEq : tables with
        | none => simp [read,tableEq] at h
        | some table =>
          have found : WholeClickTables.reading s tables = some r := h
          rw [tableEq] at found
          exact projectedAttemptInRange table s clean r found id
    cases pick : (reviewedPlan before c ps fuel (read.map WholeClickTables.source)
        (WholeClickTables.reviewerNamed tables)).1 <;> try exact ⟨clean,fun _ h => (List.not_mem_nil h).elim⟩
    rename_i a p b
    let v := reply s c a
    let written := performed (step before c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
    let m := {written with after := unprojectAfter s read written.after}
    have moved : saved written.after = true := performedInRange _ _ _ _ _ _ _ _ _ beforeClean bounds
    have afterClean : saved m.after = true := by
      cases h : read with
      | none => simpa only [m,unprojectAfter,h,Option.elim_none] using moved
      | some _ => simpa only [m,unprojectAfter,h,Option.elim_some,WholeClickBeliefCheck.setCurrentInRange] using moved
    have afterPlain : LifecycleClick.chanceReading m.after = none := by
      cases h : read with
      | none =>
        have same : before = s := by simp [before,h]
        have cur : written.after.current = before.current := by
          cases fuel with
          | none =>
            simp only [written,h,performed,Option.map_none]
            exact stepCurrent _ _ _ _ _ _
          | some f =>
            simp only [written,h,performed,step,Option.map_none,Option.isSome_none]
            exact plainResultCurrent _ _ _ _ _ true
        simp only [m,unprojectAfter,h,Option.elim_none,LifecycleClick.chanceReading,cur,same]
        exact plain
      | some _ => simpa only [m,unprojectAfter,h,Option.elim_some,LifecycleClick.chanceReading] using plain
    cases frame with
    | none =>
      let next := (SituatedMove.step c before a v).2
      let supply := extend ps before c a v
      let nextTables := if learn then WholeClickTables.nextTables tables m else tables
      have stable := ih m.after next supply none tab book nextTables afterClean afterPlain
      exact ⟨stable.1,by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | old
        · exact afterClean
        · exact stable.2 z old⟩
    | some f =>
      let recorded := {m with receipt := measure (some f) s c a}
      dsimp only
      by_cases marked : (measure (some f) s c a).any (fun r => r.level.isNone) = true
      · try rw [if_pos marked]
        exact ⟨afterClean,fun z hz => (List.mem_singleton.mp hz) ▸ afterClean⟩
      · try rw [if_neg marked]
        let next := (SituatedMove.step c before a v).2
        let supply := extend ps before c a v
        let tab' := recorded.receipt.elim tab (LifecycleCostLearning.update tab)
        let book' := recorded.learn book
        let nextTables := if learn then WholeClickTables.nextTables tables recorded else tables
        have valid : saved (afterReceipt m.after tab' book') = true := by
          unfold afterReceipt
          rw [WholeClickBeliefCheck.setCurrentInRange]
          exact afterClean
        have noChance : LifecycleClick.chanceReading (afterReceipt m.after tab' book') = none := rfl
        have stable := ih (afterReceipt m.after tab' book') next supply (some f) tab' book' nextTables valid noChance
        exact ⟨stable.1,by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | old
          · exact afterClean
          · exact stable.2 z old⟩

end DriveRange

section SavedRange
open WholeClickBeliefCheck (saved)

/-- The stored ending retains the range of readable beliefs.
Refused reply payloads remain evidence outside this check. -/
theorem traceSavedInRange (t : TraceOn V) (clean : saved t.last = true) : saved t.saved = true := by
  cases h : t.ending
  all_goals simp only [TraceOn.saved,h,LifecycleClick.appendReturn,LifecycleClick.appendPassive]
  all_goals first | exact clean | exact WholeClickBeliefCheck.passiveInRange _ _ clean rfl

private theorem updateStoreInRange (st : StoreOn V) (id : MissionId) (s : SavedOn V)
    (clean : saved s = true) (older : ∀ i t, st i = some t → saved t = true)
    (i : MissionId) (t : SavedOn V) :
    Function.update st id (some (persisted s)) i = some t → saved t = true := by
  intro h
  by_cases same : i = id
  · subst i
    rw [Function.update_self] at h
    cases Option.some.inj h
    unfold persisted
    rw [WholeClickBeliefCheck.setCurrentInRange]
    exact clean
  · rw [Function.update_of_ne same] at h
    exact older i t h

/-- At each checkpoint, only beliefs the machine can read are checked.
Refused reply payloads remain evidence outside this check. -/
theorem storeTraceInRange (st : StoreOn V) (id : MissionId) (t : TraceOn V) (k : ℕ)
    (older : ∀ i u, st i = some u → saved u = true)
    (last : saved t.last = true) (moves : ∀ m ∈ t.moves, saved m.after = true) :
    ∀ i u, closeStore (saveMoves st id (t.moves.take k)) id t k i = some u → saved u = true := by
  have kept : ∀ m ∈ t.moves.take k, saved m.after = true :=
    fun m h => moves m (List.mem_of_mem_take h)
  have fold (ms : List (MoveOn V)) (st : StoreOn V)
      (older : ∀ i u, st i = some u → saved u = true)
      (known : ∀ m ∈ ms, saved m.after = true) :
      ∀ i u, saveMoves st id ms i = some u → saved u = true := by
    induction ms generalizing st with
    | nil => exact older
    | cons m ms ih =>
      apply ih
      · exact updateStoreInRange st id m.after (known m List.mem_cons_self) older
      · exact fun a h => known a (List.mem_cons_of_mem _ h)
  have base := fold _ st older kept
  unfold closeStore
  split
  · cases t.ending
    all_goals first | exact base | exact updateStoreInRange _ _ _ (traceSavedInRange t last) base
  · exact base

end SavedRange


section ClickRange
open WholeClickBeliefCheck (saved row entry probability)

private theorem freshInRange (x : LifecycleStart.StartInput) (want : Finset V) :
    saved (LifecycleClick.freshFor x want) = true := by
  rw [saved]
  norm_num [LifecycleStart.start,LifecycleStart.row,row,probability]

private theorem refreshInRange (x : LifecycleStart.StartInput) (s : SavedOn V) (clean : saved s = true) :
    saved (LifecycleClick.refresh x s) = true := by
  apply mapRowsInRange s _ clean
  intro r _ known
  simpa only [row,(LifecycleClick.reanchorFields x r).2.2.2.2.2] using known

private theorem resumeInRange (x : LifecycleStart.StartInput) (fact : V) (earlier : Option (SavedOn V))
    (list : Option (LifecycleClick.JudgedList V)) (clean : earlier.all saved = true) :
    saved (LifecycleClick.resumeOn x fact earlier list) = true := by
  cases earlier with
  | none =>
    cases list with
    | none => exact freshInRange x {fact}
    | some l =>
      simp only [LifecycleClick.resumeOn]
      split
      · exact WholeClickBeliefCheck.passiveInRange _ _ (freshInRange x l.goals) rfl
      · exact freshInRange x {fact}
  | some s =>
    cases list with
    | none => exact refreshInRange x s clean
    | some l =>
      simp only [LifecycleClick.resumeOn]
      split
      · apply replaceTrailInRange _ _ (freshInRange x l.goals)
        rw [List.all_append]
        exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (checkedEntries s clean),rfl⟩
      · exact refreshInRange x s clean

/-- Admission establishes the store theorem's premise at every id the
click can select. The store itself can also contain off-roster ids. -/
theorem admittedRosterBelief (i : ClickInputOn V) (clean : invalidSavedBelief i = none)
    (r : SelectionMissionField.Row String) (listed : r ∈ i.raw.roster)
    (s : SavedOn V) (stored : i.saved r.id = some s) : saved s = true := by
  let bad := fun row : SelectionMissionField.Row String =>
    (i.saved row.id).any (fun s => !saved s)
  change (i.raw.roster.find? bad).map (·.id) = none at clean
  have absent : i.raw.roster.find? bad = none := by
    cases h : i.raw.roster.find? bad with
    | none => rfl
    | some row => simp [h] at clean
  have passed := List.find?_eq_none.mp absent r listed
  change ¬ (i.saved r.id).any (fun s => !saved s) = true at passed
  simpa [stored] using passed

/-- The gate keeps rejected draft evidence verbatim. It admits the
same underlying save with any such payload, including an invalid prior. -/
theorem rejectedDraftEvidence (s : SavedOn V) (a : LifecycleClick.Action)
    (why : LifecycleClick.Rejection) (drafts : List (LifecycleSplit.Proposal V)) :
    saved {s with trail := s.trail ++ [.rejected a why (.proposals drafts)]} = saved s := by
  rw [saved,saved]
  simp [entry]

private theorem workingInRange (i : ClickInputOn V) (s : SavedOn V) (clean : saved s = true) :
    saved (working i s) = true ∧ LifecycleClick.chanceReading (working i s) = none := by
  unfold working
  split
  · exact ⟨(WholeClickBeliefCheck.setCurrentInRange s _).trans clean,chanceReadingClear s⟩
  · exact ⟨(WholeClickBeliefCheck.setCurrentInRange s _).trans clean,rfl⟩

/-- The work click preserves the range of beliefs that its readers can use.
Refused reply payloads remain evidence outside this check. -/
theorem learnedStoreInRange (i : ClickInputOn V) (reply : ReplyOn V) (k : ℕ)
    (older : ∀ id t, i.saved id = some t → saved t = true) :
    ∀ id t, storeAt i.saved (click i reply true) k id = some t → saved t = true := by
  unfold click
  cases choice : admittedDecision i true with
  | noMission _ => exact older
  | error _ _ => exact older
  | work record target row x s c a ps =>
    have decided : decide i true = .work record target row x s c a ps := by
      cases h : invalidSavedBelief i with
      | none => rwa [admittedDecisionClean i h] at choice
      | some id => simp [admittedDecision,h] at choice
    have initial := (chosen_is_layer1_forMode i true decided).2.2.2.2.1
    have prior : (i.saved row.id).all saved = true := by
      cases olderSave : i.saved row.id with
      | none => rfl
      | some t => exact older row.id t olderSave
    have ready := workingInRange i _ (resumeInRange x (i.fact row.id) (i.saved row.id) (i.conditions row.id) prior)
    rw [← initial] at ready
    have safe := driveInRange reply plannedLength s c ps i.frame i.costs i.preferences i.fuel
      (i.activeTables true) true ready.1 ready.2
    exact storeTraceInRange _ _ _ _ older safe.1 safe.2

end ClickRange

end
end DarkTower.WarMachine.WholeClick
