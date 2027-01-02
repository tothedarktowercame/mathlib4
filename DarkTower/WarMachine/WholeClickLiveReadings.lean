import DarkTower.WarMachine.WholeClickRuntime
import DarkTower.WarMachine.LifecycleStartChoiceCore
import DarkTower.WarMachine.LifecycleRequestChoicePlan

/-! The checkpoint's projections with no reviewer version selected.
The versioned comparison is identified by `WholeClickTables.sourceSelected`. -/
namespace DarkTower.WarMachine.WholeClickLiveReadings
open LifecycleClick (SavedOn)
open LifecycleFirstFit (Catalogue)
open SituatedChancesChoice (Chance Chances)
open WholeClickTables (Tables reading source selectedReviewer)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- With the request table unread, the recorded projection supplies the
verified starting-belief comparison, including the split question. -/
theorem startOnly (t : Tables) (s : SavedOn V) (fits : Catalogue V)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some t) = some read)
    (unchanged : t.requests = LifecycleRequestChoice.initial) (legacy : t.reviewer = none) :
    source read fits =
      LifecycleStartChoice.chances LifecycleStartChoice.floor t.starts.counts
        (by norm_num [LifecycleStartChoice.floor]) fits s := by
  simp only [reading,Option.bind_some,legacy,Option.isNone_none,if_true] at projected
  split at projected
  · contradiction
  · cases projected
    apply Chances.ext
    · funext i
      apply Subtype.ext
      change ((LifecycleRequestChoice.law t.requests.counts .full : ℚ) : ℝ) *
        LifecycleStartChoice.requestChance LifecycleStartChoice.floor t.starts.counts s i = _
      rw [unchanged, show LifecycleRequestChoice.law LifecycleRequestChoice.initial.counts .full = 1 from
        LifecycleRequestChoice.startCover, Rat.cast_one,one_mul]
      rfl
    · rfl
    · rfl
    · rfl
    · simp [source,selectedReviewer,legacy,show LifecycleTrustChoice.learned LifecycleTrustChoice.initial = 1 from LifecycleReviewerTrust.startPrecision]
      rfl

/-- With the starting table unread, the recorded projection supplies the
verified request comparison over the whole menu. -/
theorem requestOnly (t : Tables) (s : SavedOn V) (fits : Catalogue V)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some t) = some read)
    (unchanged : t.starts = LifecycleStartLearning.initial) (legacy : t.reviewer = none)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i)) :
    source read fits = LifecycleRequestChoice.learnedChances fits s t.requests.counts := by
  have fill := funext same
  simp only [reading,Option.bind_some,legacy,Option.isNone_none,if_true] at projected
  split at projected
  · contradiction
  · cases projected
    have seed : t.starts.counts = LifecycleStartLearning.seed := by rw [unchanged]; rfl
    apply Chances.ext
    · funext i
      apply Subtype.ext
      change ((LifecycleRequestChoice.law t.requests.counts .full : ℚ) : ℝ) *
        LifecycleStartChoice.requestChance LifecycleStartChoice.floor t.starts.counts s i =
        LifecycleRequestTable.requestChance s i (LifecycleRequestChoice.law t.requests.counts .full)
      rw [seed, LifecycleStartChoice.requestAtSeed, LifecycleRequestChoice.requestFactor]
    · funext i
      apply Subtype.ext
      change LifecycleStartChoice.requestChance LifecycleStartChoice.floor t.starts.counts s (fits.get i).1.rowId = _
      rw [seed, LifecycleStartChoice.requestAtSeed]
      rfl
    · exact fill
    · funext i
      apply Subtype.ext
      change LifecycleStartChoice.questionChance LifecycleStartChoice.floor t.starts.counts s i = _
      rw [seed,LifecycleStartChoice.questionChance,LifecycleStartChoice.seedStart]
      split <;> rfl
    · simp [source,selectedReviewer,legacy,show LifecycleTrustChoice.learned LifecycleTrustChoice.initial = 1 from LifecycleReviewerTrust.startPrecision]
      rfl

private theorem askedOnTable (c : LifecycleClick.ViewOn V) (s : SavedOn V) (i : String)
    (asked : i ∈ SituatedFitRow.requests c s) : i ∈ s.mission.rows.map (·.hole.id) := by
  have work := (SituatedFitRow.offered c s i).mp asked
  simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,
    List.mem_flatMap] at work
  rcases work with bad | ⟨r,listed,h⟩
  · contradiction
  · apply List.mem_map.mpr
    refine ⟨r,listed,?_⟩
    by_cases closed : LifecycleClick.settled s r
    · simp [closed] at h
    · rw [if_neg closed] at h
      rcases List.mem_append.mp h with h | h
      · split at h
        · exact ((LifecycleClick.offersFitting c s r i).mp h).1.symm
        · simp at h
      · split at h <;> simp at h

/-- On the ordinary requested menu, the live projection has the
winners of the verified request-table comparison. -/
theorem projectedRequests (t : Tables) (s : SavedOn V) (fits : Catalogue V)
    (c : LifecycleClick.ViewOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    {T : ℕ} (ht : 2 ≤ T) (projected : reading s (some t) = some read)
    (unchanged : t.starts = LifecycleStartLearning.initial) (legacy : t.reviewer = none)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i))
    (ordinary : SituatedNextMove.extra c s = [])
    (requests : SituatedFitRow.requests c s ≠ ∅) :
    SituatedChancesChoice.winners c fits s (source read fits) ht =
      LifecycleRequestChoice.winners c fits s ht t.requests := by
  let rs := SituatedFitRow.requests c s
  let ch := LifecycleRequestChoice.learnedChances fits s t.requests.counts
  let used := SituatedChancesChoice.onSave fits s ch
  have filled : used.fill = fun i => LifecycleClick.prior s (.attemptFill i) := by
    funext i
    simp [used,ch,SituatedChancesChoice.onSave,LifecycleRequestChoice.learnedChances,
      SituatedChancesChoice.today]
  have work : SituatedChancesChoice.attempts c fits s used = SituatedHandOver.attempts c s := by
    simp only [SituatedChancesChoice.attempts,SituatedHandOver.attempts,LifecycleClick.beats,filled]
    rfl
  have rates : SituatedChancesChoice.rate fits used = SituatedHandOver.rate s := by
    change (fun i => SituatedSplitRow.prob (used.fill i)) = SituatedHandOver.rate s
    rw [filled]
    rfl
  have entries : (fun i => (SituatedChancesChoice.entryChance fits used rs i).val) =
      LifecycleRequestChoice.chanceOf fits s rs t.requests.counts := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      have named := askedOnTable c s i.val i.property
      change ((if i.val ∈ s.mission.rows.map (·.hole.id) then ch.request i.val else
        (SituatedChancesChoice.today fits s).request i.val) : Chance).val =
        LifecycleRequestTable.requestChance s i.val (LifecycleRequestChoice.law t.requests.counts .full)
      rw [if_pos named]
      all_goals rfl
  have pred : SituatedChancesChoice.ordinary fits s used rs
      (SituatedChancesChoice.attempts c fits s used) =
      LifecycleRequestChoice.prediction c fits s rs t.requests.counts := by
    apply SituatedChancesChoice.predictionExt
    funext a x z
    simp only [SituatedChancesChoice.ordinary,LifecycleRequestChoice.prediction,
      SituatedHandOver.predict,work,rates,entries]
  have trial : SituatedChancesChoice.requestedTrial c fits s used rs ht =
      LifecycleRequestChoice.expanded c fits s rs ht t.requests.counts := by
    change SituatedFitRow.buildTrial s
      (SituatedChancesChoice.ordinary fits s used rs (SituatedChancesChoice.attempts c fits s used))
      (SituatedFitRow.allowed c fits s rs) ht = _
    rw [pred]
    all_goals rfl
  rw [requestOnly t s fits read projected unchanged legacy same]
  simp only [SituatedChancesChoice.winners,ordinary,if_true,SituatedChancesChoice.ordinaryTrial,
    LifecycleRequestChoice.winners,LifecycleRequestChoice.trial,if_neg requests]
  change SituatedNextMove.winnersFor fits s ht rs (.inr (SituatedChancesChoice.requestedTrial c fits s used rs ht)) =
    SituatedNextMove.winnersFor fits s ht rs (.inr (LifecycleRequestChoice.expanded c fits s rs ht t.requests.counts))
  rw [trial]

/-- All attempts in the live hole trial read the same start projection
as the separately verified first-try comparison. -/
theorem projectedHoles (t : Tables) (s : SavedOn V) (fits : Catalogue V)
    (c : LifecycleClick.ViewOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading s (some t) = some read) (legacy : t.reviewer = none) :
    SituatedChancesChoice.holeTies c fits s (source read fits) =
      LifecycleStartChoice.holeTies LifecycleStartChoice.floor t.starts.counts c s := by
  have attempt (i : String) : read.attempt i = WholeClickTables.attemptPrior t.starts s i := by
    simp only [reading,Option.bind_some,legacy,Option.isNone_none,if_true] at projected
    split at projected
    · contradiction
    · cases projected
      rfl
  let menu := SituatedNextMove.holeMenu c s
  have point :
      (fun a : ↥menu => SituatedChancesChoice.holeScore fits s
        (SituatedChancesChoice.onSave fits s (source read fits)) a.val) =
      LifecycleStartChoice.holeScore LifecycleStartChoice.floor t.starts.counts s menu := by
    funext a
    cases kind : a.val <;> try solve
      | simp only [SituatedChancesChoice.holeScore,LifecycleStartChoice.holeScore,kind,
          LifecycleClick.holeScore]
    case attemptFill i =>
      have inMenu : a.val ∈ SituatedNextMove.holeMenu c s := a.property
      rw [SituatedNextMove.holeMenu,Finset.mem_filter] at inMenu
      have mem : LifecycleClick.Action.attemptFill i ∈ LifecycleClick.actions c s :=
        kind ▸ inMenu.1
      obtain ⟨r,listed,_,work⟩ := (LifecycleStartChoice.menuAttempt c s i).mp mem
      have eq := work.2.2.1.symm
      have readOn := WholeClickTables.scoredPrior read fits s r listed
      rw [eq] at readOn
      simp only [SituatedChancesChoice.holeScore,LifecycleStartChoice.holeScore,kind,readOn,attempt]
      all_goals rfl
  exact congrArg (fun score : ↥menu → EReal =>
    (Finset.univ.filter fun a : ↥menu => ∀ b : ↥menu, score a ≤ score b).image Subtype.val) point

/-- The guarded fault menu and the comparison using supplied chances
minimize exactly the same hole scores on the working save. -/
theorem attachedHoleTies (s : SavedOn V) (fits : Catalogue V) (c : LifecycleClick.ViewOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) :
    let before := WholeClickTables.attach s (some read)
    SituatedChancesChoice.holeTies c fits before (source read fits) =
      SituatedNextMove.holeTies c before := by
  dsimp only
  let before := WholeClickTables.attach s (some read)
  let used := SituatedChancesChoice.onSave fits before (source read fits)
  let menu := SituatedNextMove.holeMenu c before
  have fills (id : String) : used.fill id = LifecycleClick.prior before (.attemptFill id) := by
    simp only [used,SituatedChancesChoice.onSave]
    split
    · exact (WholeClickTables.attachedPrior s read id).symm
    · rfl
  have scores : (fun a : ↥menu => SituatedChancesChoice.holeScore fits before used a.val) =
      LifecycleClick.holeScore before menu := by
    funext a
    cases kind : a.val <;> simp only [SituatedChancesChoice.holeScore,LifecycleClick.holeScore,kind,fills]
  exact congrArg (fun score : ↥menu → EReal =>
    (Finset.univ.filter fun a : ↥menu => ∀ b : ↥menu, score a ≤ score b).image Subtype.val) scores

private theorem attachedBeats (s : SavedOn V) (read : LifecyclePreferenceTable.ChanceReadout)
    (i : String) (same : read.attempt i = LifecycleClick.prior s (.attemptFill i)) : LifecycleClick.beats (WholeClickTables.attach s (some read)) i ↔
      LifecycleClick.beats s i := by
  let before := WholeClickTables.attach s (some read)
  unfold LifecycleClick.beats
  rw [WholeClickTables.attachedPrior,same]
  change LifecycleClick.liveWins before.current (LifecycleClick.prior s (.attemptFill i)) ↔
    LifecycleClick.liveWins s.current (LifecycleClick.prior s (.attemptFill i))
  cases h : s.current with
  | none =>
    have cur : before.current = some {LifecyclePreferenceTable.startReadout with chances := some read} := by
      simp only [before,WholeClickTables.attach,h,Option.getD_none]
    rw [cur]
    exact LifecycleClick.startWin (LifecycleClick.prior s (.attemptFill i))
  | some reading =>
    have cur : before.current = some {reading with chances := some read} := by
      simp only [before,WholeClickTables.attach,h,Option.getD_some]
    rw [cur]
    rfl

/-- An unchanged attempt reading preserves the ordinary offers. A new
reading can change which dependencies the row may assume. -/
theorem attachedActions (s : SavedOn V) (c : LifecycleClick.ViewOn V)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i)) :
    LifecycleClick.actions c (WholeClickTables.attach s (some read)) = LifecycleClick.actions c s := by
  let before := WholeClickTables.attach s (some read)
  have sameAssumptions (r : LifecycleHoleRows.Row) :
      LifecycleClick.assumed before r = LifecycleClick.assumed s r := by
    unfold LifecycleClick.assumed
    apply List.filter_congr
    intro i _
    apply decide_eq_decide.mpr
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      exists_congr (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
        and_congr_right (fun _ => and_congr_right (fun _ => or_congr_right (attachedBeats s read i (same i)))))))))
  have canFill (r : LifecycleHoleRows.Row) :
      LifecycleClick.canFill before r r.hole.id ↔ LifecycleClick.canFill s r r.hole.id := by
    simp only [LifecycleClick.canFill,LifecycleClick.waitingNeed,sameAssumptions]
    rfl
  show LifecycleClick.actions c before = LifecycleClick.actions c s
  unfold LifecycleClick.actions LifecycleClick.menu
  congr 2
  exact List.flatMap_congr fun r _ => by
    have eq := propext (canFill r)
    rw [eq]
    rfl

/-- The ordinary request trial uses the request counts and the unchanged
attempt reading in this comparison. -/
theorem requestsIgnoreCarrier (t : LifecycleRequestChoice.Table) (s : SavedOn V)
    (fits : Catalogue V) (c : LifecycleClick.ViewOn V)
    (read : LifecyclePreferenceTable.ChanceReadout) {T : ℕ} (ht : 2 ≤ T)
    (requests : SituatedFitRow.requests c s ≠ ∅)
    (same : ∀ i, read.attempt i = LifecycleClick.prior s (.attemptFill i)) :
    LifecycleRequestChoice.winners c fits (WholeClickTables.attach s (some read)) ht t =
      LifecycleRequestChoice.winners c fits s ht t := by
  let before := WholeClickTables.attach s (some read)
  let rs := SituatedFitRow.requests c s
  have sameMenu : LifecycleClick.actions c before = LifecycleClick.actions c s :=
    attachedActions s c read same
  have sameRequests : SituatedFitRow.requests c before = rs := by
    rw [SituatedFitRow.requests,sameMenu]
    rfl
  have attempts : SituatedHandOver.attempts c before = SituatedHandOver.attempts c s := by
    ext i
    rw [SituatedHandOver.offered,SituatedHandOver.offered,sameMenu]
    exact and_congr_right (fun _ => attachedBeats s read i (same i))
  have rates : SituatedHandOver.rate before = SituatedHandOver.rate s := by
    funext i
    have eq : LifecycleClick.prior before (.attemptFill i) = LifecycleClick.prior s (.attemptFill i) :=
      (WholeClickTables.attachedPrior s read i).trans (same i)
    simp only [SituatedHandOver.rate,eq]
  have changePrediction : LifecycleRequestChoice.prediction c fits before rs t.counts =
      LifecycleRequestChoice.prediction c fits s rs t.counts := by
    unfold LifecycleRequestChoice.prediction
    simp only [attempts,rates]
    exact SituatedHandOver.contextEq (s := before) (t := s) ⟨List.Perm.refl _,rfl,rfl⟩
      (SituatedFitRow.owner fits rs) _ _ _ _ _ _
  have expanded : LifecycleRequestChoice.expanded c fits before rs ht t.counts =
      LifecycleRequestChoice.expanded c fits s rs ht t.counts := by
    unfold LifecycleRequestChoice.expanded
    rw [changePrediction]
    all_goals rfl
  change LifecycleRequestChoice.winners c fits before ht t = _
  unfold LifecycleRequestChoice.winners LifecycleRequestChoice.trial
  rw [sameRequests,if_neg requests,if_neg requests,expanded]
  rfl

/-- A strict winner in the ordinary full comparison is the action of
the click's opening plan. The score and tie record are left to that plan. -/
theorem openingWinner (i : WholeClick.ClickInputOn V) (s : SavedOn V)
    (c : LifecycleClick.ViewOn V) (ps : WholeClick.Supply V) (fits : Catalogue V)
    (read : LifecyclePreferenceTable.ChanceReadout) (a : LifecycleClick.Action)
    (unbounded : i.fuel = none)
    (unmarked : WholeClickTables.reviewerNamed (some i.tables) = false)
    (projected : reading s (some i.tables) = some read)
    (available : SituatedMove.catalogue c (WholeClickTables.attach s (some read)) ps = .inr fits)
    (openRow : LifecycleClick.delivered s = false)
    (wins : SituatedChancesChoice.winners c fits (WholeClickTables.attach s (some read))
      (source read fits) (show 2 ≤ WholeClick.plannedLength by decide) = {some a})
    (offered : a ∈ LifecycleClick.actions c (WholeClickTables.attach s (some read)))
    (work : a ≠ .stop) :
    ∃ p h, WholeClick.openingPlan i s c ps true = .act a p h := by
  let before := WholeClickTables.attach s (some read)
  have visible : LifecycleClick.delivered before = false :=
    (WholeClickTables.attachedDelivered s (some read)).trans openRow
  have member := SituatedNextMove.covers c before offered work
  have first : SituatedNextMove.first (SituatedNextMove.ordered c before) {a} = some a := by
    cases e : SituatedNextMove.first (SituatedNextMove.ordered c before) {a} with
    | none => exact (SituatedNextMove.firstMiss e member (Finset.mem_singleton_self _)).elim
    | some b => exact congrArg some (Finset.mem_singleton.mp (SituatedNextMove.member e))
  unfold WholeClick.openingPlan
  simp only [WholeClick.ClickInputOn.activeTables,if_true,projected,WholeClickTables.fromAttach,
    Option.map_some,unmarked,WholeClick.reviewedUnmarked,WholeClick.plan,unbounded,
    SituatedReplan.compare,SituatedMove.decideMove,
    WholeClickTables.attachedDelivered,openRow,Bool.false_eq_true,if_false]
  have rewritten : SituatedMove.finish c before (show 2 ≤ WholeClick.plannedLength by decide)
      (SituatedMove.catalogue c before ps) (SituatedMove.inHand c before ps)
      (some (source read)) =
      SituatedMove.move c before (show 2 ≤ WholeClick.plannedLength by decide)
        (SituatedMove.inHand c before ps fits available) (some (source read fits)) := by
    suffices ∀ (menu : SituatedMove.Name ⊕ Catalogue V) (eq : menu = .inr fits)
        (ok : ∀ l, menu = .inr l → SituatedFitRow.InHand c l before),
        SituatedMove.finish c before (show 2 ≤ WholeClick.plannedLength by decide)
          menu ok (some (source read)) =
        SituatedMove.move c before (show 2 ≤ WholeClick.plannedLength by decide)
          (ok fits eq) (some (source read fits)) from
      this _ available _
    intro menu eq ok
    cases eq
    rfl
  rw [rewritten]
  have best : SituatedChancesChoice.winners c fits before (source read fits)
      (show 2 ≤ WholeClick.plannedLength by decide) = {some a} := wins
  simp only [SituatedMove.move,Option.map_some,Option.getD_some,best,
    SituatedChancesChoice.chooseFrom,visible,Bool.false_eq_true,if_false]
  have add : SituatedChancesChoice.additions ({some a} : Finset (Option LifecycleClick.Action)) = {a} := by
    simp [SituatedChancesChoice.additions]
  simp only [add,first,Option.getD_some,work,if_false,reduceCtorEq]
  exact ⟨_,_,rfl⟩

/-- The scored prior is the one present in the new fill entry. A
parent's restoration keeps that entry as the reader of the lesson. -/
theorem scoredFillEntry (c : LifecycleClick.ViewOn V) (s : SavedOn V)
    (fits : Catalogue V) (read : LifecyclePreferenceTable.ChanceReadout)
    (r : LifecycleHoleRows.Row) (statement : String) (o : LifecycleTurn.HoleObservation)
    (ids : List String) (review : Option LifecycleClick.FillReview)
    (listed : r ∈ s.mission.rows)
    (found : (s.mission.rows.find? fun t => t.hole.id == r.hole.id) = some r)
    (good : LifecycleClick.canFill s r r.hole.id ∧ r.hole.typing = .typed statement ∧
      o.holeId = r.hole.id ∧ LifecycleTurn.JudgeIndependent o ∧
      o.instrument = LifecycleFirstStep.Defaults.provisional.instrument ∧
      ids = LifecycleClick.assumed s r ∧ LifecycleClick.validReview o review)
    (unique : ¬ LifecycleSplit.repeatedRevision s r.hole.id o)
    (unused : LifecycleClick.seenFill s r.hole.id statement o.artifactRevision = false) :
    let prior := (SituatedChancesChoice.onSave fits s (source read fits)).fill r.hole.id
    let final := LifecycleClick.finalVerdict o review
    (LifecycleClick.apply c s (.attemptFill r.hole.id) (.fill statement o ids review)
      (some read.attempt)).trail[s.trail.length]? =
      some (.fill statement final prior (LifecycleClick.update prior final.value) ids
        (LifecycleClick.auditOf s r o review)) := by
  dsimp only
  rw [WholeClickTables.scoredPrior read fits s r listed]
  rw [LifecycleClick.fillAtPrior c s r statement o ids review read.attempt found good unique unused]
  split <;> simp [LifecycleSplit.restoreTrail,LifecycleClick.writeFill]

/-- The worker's accepted report lowers the same prior used to compare
the attempt. Reports do not supply a first judged outcome to the table. -/
theorem scoredReportEntry (c : LifecycleClick.ViewOn V) (s : SavedOn V)
    (fits : Catalogue V) (read : LifecyclePreferenceTable.ChanceReadout)
    (r : LifecycleHoleRows.Row) (statement worker words receipt : String)
    (listed : r ∈ s.mission.rows)
    (found : (s.mission.rows.find? fun t => t.hole.id == r.hole.id) = some r)
    (work : LifecycleClick.canFill s r r.hole.id) (typed : r.hole.typing = .typed statement)
    (openRow : ¬ LifecycleClick.settled s r)
    (unused : LifecycleClick.seenReport s r.hole.id worker receipt = false) :
    let prior := (SituatedChancesChoice.onSave fits s (source read fits)).fill r.hole.id
    let ids := LifecycleClick.assumed s r
    (LifecycleClick.apply c s (.attemptFill r.hole.id)
      (.notDone r.hole.id statement worker words receipt ids)
      (some read.attempt)).trail[s.trail.length]? =
      some (.notDone r.hole.id statement worker words receipt prior
        (LifecycleClick.update prior .recordedMismatch) ids r.hole.place.reading.contentHash) := by
  dsimp only
  rw [WholeClickTables.scoredPrior read fits s r listed]
  rw [LifecycleClick.reportAtPrior c s r statement worker words receipt read.attempt
    found work typed openRow unused]
  simp [LifecycleClick.writeFill]

/-- For a first judged result the table reader recovers the prior from
the exact entry used by the writer, including on a measured move. -/
theorem firstReadPrior (m : WholeClick.MoveOn V) (r : LifecycleHoleRows.Row)
    (q : String) (o : LifecycleTurn.HoleObservation) (b next : ℚ) (ids : List String)
    (audit : Option LifecycleClick.FillAudit)
    (action : m.action = .attemptFill r.hole.id)
    (row : (m.before.mission.rows.find? fun t => t.hole.id == r.hole.id) = some r)
    (fresh : LifecycleStartChoice.fresh m.before r.hole.id = true)
    (same : o.holeId = r.hole.id)
    (entry : m.after.trail[m.before.trail.length]? = some (.fill q o b next ids audit)) :
    (WholeClickTables.readFirst m).map WholeClickTables.FirstReading.prior = some b := by
  simp [WholeClickTables.readFirst,LifecycleStartChoice.readFirst,WholeClickTables.startMove,
    action,row,fresh,entry,same]

/-- The guarded first-result update uses the comparison's prior. The
new counts consume the prior read from the fill, when the recorded
receipt is the first measured one for that row. -/
theorem firstLessonUsesScored (t : Tables) (s : SavedOn V) (fits : Catalogue V)
    (r : LifecycleHoleRows.Row) (read : LifecyclePreferenceTable.ChanceReadout)
    (l : WholeClickTables.FirstReading)
    (listed : r ∈ s.mission.rows)
    (fresh : LifecycleStartChoice.fresh s r.hole.id = true)
    (projected : reading s (some t) = some read)
    (saved : l.prior = read.attempt r.hole.id)
    (within : 0 ≤ l.prior ∧ l.prior ≤ 1)
    (whole : WholeClickTables.newWhole t.starts l.receipt) :
    let prior := (SituatedChancesChoice.onSave fits s (source read fits)).fill r.hole.id
    ∃ (lo : 0 ≤ prior) (hi : prior ≤ 1),
      (WholeClickTables.updateFirst t.starts l).counts =
        WholeClickTables.addFirst t.starts.counts prior l.receipt.verdict lo hi := by
  dsimp only
  rw [WholeClickTables.scoredPrior read fits s r listed, ← saved]
  exact ⟨within.1,within.2,WholeClickTables.readsPrior _ _
    (saved.trans (WholeClickTables.projectedFirstPrior _ _ _ _ projected fresh))
    within.1 within.2 whole⟩

theorem reviewerFixed (s : SavedOn V) (t : Tables) (r : LifecyclePreferenceTable.ChanceReadout)
    (legacy : t.reviewer = none) (projected : reading s (some t) = some r) :
    r.reviewer.val = 9/10 := by
  simp only [reading,Option.bind_some,legacy] at projected
  split at projected
  · contradiction
  · cases projected
    simp [selectedReviewer,legacy,show LifecycleTrustChoice.learned LifecycleTrustChoice.initial = 1 from LifecycleReviewerTrust.startPrecision,
      LifecycleTrustChoice.readAgreementAtStart]

end
end DarkTower.WarMachine.WholeClickLiveReadings
