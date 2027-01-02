import DarkTower.WarMachine.WholeClickTableRequestExample
import DarkTower.WarMachine.WholeClickTableExamples

/-! Constructed whole-click histories. One stores a partial fit and
uses its lesson on the next click. The other stores a measured first
miss and uses its lesson on the next move of the same click. -/
namespace DarkTower.WarMachine.WholeClickLearningExamples

open WholeClick WholeClickTables
open WholeClickTables.ClickExample (requestInput requestView requestReady requestHistory
  wholeRequestThreshold)
open SituatedPlanFuel.Example (ra rb)
open LifecycleRequestTable.Example (mission)
open LifecycleFirstFit.Example (alt)
open scoped Classical
noncomputable section

/-- The same library pattern is fitted on the other row, where its
instantiated THEN covers only one of the two facts owed. -/
private def partialPattern : LifecyclePatternInput.FittedPattern (Fin 3) :=
  { alt with
    rowId := "other"
    square := ⟨{0},{1},{0},{0},∅,1,zero_le_one,le_rfl⟩
    cite i _ := if i = 0 then ⟨0,11⟩ else ⟨12,23⟩
    result := fun _ _ _ _ then_ => then_ = {0} }

private def requestReply (answered : Bool) : ReplyOn (Fin 3) :=
  fun _ _ _ => if answered then .fit [(partialPattern,"One fact",.fits)] else .nothing

private def singleRequest : ClickInputOn (Fin 3) :=
  {requestInput 4 with frame := some fun _ _ _ => ("threshold-request",.unknown ["reader"])}

private def requestMove (answered : Bool) (p : List (Option LifecycleClick.Action))
    (h : List LifecycleClick.Action) : MoveOn (Fin 3) :=
  let read := reading mission (singleRequest.activeTables true)
  let before := attach mission read
  let m := step before requestView rb (requestReply answered mission requestView rb) p h
    (read.map LifecyclePreferenceTable.ChanceReadout.attempt)
  {m with
    after := unprojectAfter mission read m.after
    receipt := measure singleRequest.frame mission requestView rb}

private theorem requestPicked : ∃ p h,
    openingPlan (requestInput 4) mission requestView [alt] true = .act rb p h := by
  have observed := (wholeRequestThreshold (requestReply true)).1
  rw [click,requestReady,complete] at observed
  change ((drive (requestReply true) plannedLength mission requestView [alt]
    (requestInput 4).frame (requestInput 4).costs (requestInput 4).preferences
    (requestInput 4).fuel ((requestInput 4).activeTables true)).moves.head?).map
      MoveOn.action = some rb at observed
  rw [show plannedLength = 4 from rfl,drive] at observed
  unfold openingPlan
  have unmarked : reviewerNamed ((requestInput 4).activeTables true) = false := rfl
  simp only [unmarked,reviewedUnmarked] at observed ⊢
  generalize equation : plan (attach mission (reading mission ((requestInput 4).activeTables true)))
    requestView [alt] (requestInput 4).fuel
    ((fromCarrier (attach mission (reading mission ((requestInput 4).activeTables true)))
      (reading mission ((requestInput 4).activeTables true))).map source) = picked
  rw [equation] at observed
  cases picked with
  | heldAlready => simp at observed
  | missingPattern _ _ => simp at observed
  | returned _ => simp at observed
  | act a p h =>
    rw [show (requestInput 4).frame = none from rfl] at observed
    simp only [List.head?_cons,Option.map_some,performedAction,step] at observed
    change some a = some rb at observed
    cases Option.some.inj observed
    exact ⟨p,h,rfl⟩

private def requestTrace (answered : Bool) (p : List (Option LifecycleClick.Action))
    (h : List LifecycleClick.Action) : TraceOn (Fin 3) :=
  let m := requestMove answered p h
  ⟨[m],m.after,requestView,.unmeasured (.unknown ["reader"]),some .noList,
    extend [alt] m.before requestView rb m.verdict,none,none,false⟩

private theorem requestRun (answered : Bool) :
    ∃ p h, click singleRequest (requestReply answered) true =
      .work (SelectionRunRecord.run WholeClick.SplitExample.freshRaw) "a" (.act rb p h)
        (requestTrace answered p h) := by
  obtain ⟨p,h,picked⟩ := requestPicked
  refine ⟨p,h,?_⟩
  have ready : admittedDecision singleRequest true = admittedDecision (requestInput 4) true := rfl
  rw [click,ready,requestReady,complete,picked]
  change ClickRecordOn.work _ _ _ ({drive (requestReply answered) 4 mission requestView
    [alt] singleRequest.frame singleRequest.costs singleRequest.preferences singleRequest.fuel
    (singleRequest.activeTables true) with listIssue := some .noList}) = _
  rw [drive]
  unfold openingPlan at picked
  dsimp only at picked ⊢
  rw [show singleRequest.activeTables true = (requestInput 4).activeTables true from rfl,
    show singleRequest.fuel = (requestInput 4).fuel from rfl,picked,fromAttach]
  have noMark (m : MoveOn (Fin 3)) :
      reviewerNamed (nextTables ((requestInput 4).activeTables true) m) = false := rfl
  simp only [show singleRequest.frame = some (fun _ _ _ =>
      ("threshold-request",LifecycleCostLearning.Measurement.unknown ["reader"])) from rfl,
    WholeClick.measure,show LifecycleCostLearning.column rb = some .fitRow from rfl,
    Option.bind_some,Option.map_some,LifecycleCostLearning.Receipt.level,Option.isNone_none,
    Option.any_some,noMark,if_true]
  unfold requestTrace requestMove
  rw [show singleRequest.activeTables true = (requestInput 4).activeTables true from rfl]
  generalize reading mission ((requestInput 4).activeTables true) = read
  cases read <;> cases answered <;> rfl

private theorem oneRequest (answered : Bool) :
    ∃ p h, (click singleRequest (requestReply answered) true).moves = [requestMove answered p h] := by
  obtain ⟨p,h,run⟩ := requestRun answered
  exact ⟨p,h,congrArg ClickRecordOn.moves run⟩

private theorem requestFinish : LifecycleClick.finish mission = ∅ := by
  ext i
  simp [LifecycleClick.finish,mission,SituatedFitRow.Example.mixed,
    LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.other,LifecycleStart.row,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0]

private theorem requestOwed :
    mission.mission.wantOf "other" \ LifecycleClick.finish mission = {0,1} := by
  rw [requestFinish,Finset.sdiff_empty]; rfl

private theorem answeredAfter (p : List (Option LifecycleClick.Action))
    (h : List LifecycleClick.Action) :
    persisted (requestMove true p h).after =
      {mission with trail := mission.trail ++ [.fitted (LifecycleClick.note partialPattern "One fact")
        .fits (some {1})]} := by
  let before := attach mission (reading mission (singleRequest.activeTables true))
  let note := LifecycleClick.note partialPattern "One fact"
  have sameMission : before.mission = mission.mission := by
    unfold before attach
    split <;> rfl
  have sameTrail : before.trail = mission.trail := by
    unfold before attach
    split <;> rfl
  have missing : LifecycleClick.missing before "other" partialPattern = {1} := by
    change (before.mission.wantOf "other" \ LifecycleClick.finish before) \ {0} = _
    rw [show LifecycleClick.finish before = LifecycleClick.finish mission by
      unfold LifecycleClick.finish; rw [sameMission],sameMission,requestOwed]
    decide +kernel
  have old : partialPattern.patternHash ∉ LifecycleClick.answered "other" requestView.textHash before := by
    rw [show LifecycleClick.answered "other" requestView.textHash before =
      LifecycleClick.answered "other" requestView.textHash mission by
      unfold LifecycleClick.answered LifecycleClick.refused; rw [sameTrail]]
    simp [LifecycleClick.answered,LifecycleClick.refused,mission,SituatedFitRow.Example.mixed,LifecycleClick.note,
      LifecycleClick.citation,partialPattern,alt,LifecycleFirstFit.Example.pattern]
  have listed : LifecycleClick.listedPattern requestView "other" partialPattern := by
    exact ⟨rfl,rfl,by simp [requestView,SituatedFitRow.Example.view,LifecycleClick.key,
      LifecycleClick.samples,partialPattern]⟩
  have allowed : LifecycleClick.mayJudge requestView before partialPattern.patternHash partialPattern.judge := by
    simp [LifecycleClick.mayJudge,LifecycleClick.listedWriter,LifecycleClick.writtenBy,sameTrail,
      requestView,SituatedFitRow.Example.view,LifecycleClick.samples,partialPattern,alt,
      LifecycleFirstFit.Example.pattern,mission,SituatedFitRow.Example.mixed]
  simp only [requestMove,persistedUnprojectAfter]
  change persisted (LifecycleClick.apply requestView before (.fitRow "other")
    (.fit [(partialPattern,"One fact",.fits)])
    ((reading mission (singleRequest.activeTables true)).map LifecyclePreferenceTable.ChanceReadout.attempt)) = _
  simp only [LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,
    List.foldl_nil,LifecycleClick.recordFit,if_neg old,if_neg (not_not_intro listed),
    if_pos allowed,missing]
  unfold before attach
  split <;> rfl

private theorem answeredReceipt (p : List (Option LifecycleClick.Action))
    (h : List LifecycleClick.Action) :
    requestReceipt (requestMove true p h) = some ⟨("a",1),some .part⟩ := by
  let before := attach mission (reading mission (singleRequest.activeTables true))
  let note := LifecycleClick.note partialPattern "One fact"
  have sameMission : before.mission = mission.mission := by
    unfold before attach
    split <;> rfl
  have sameTrail : before.trail = mission.trail := by
    unfold before attach
    split <;> rfl
  have newTrail : (requestMove true p h).after.trail = before.trail ++ [.fitted note .fits (some {1})] := by
    rw [sameTrail]
    exact congrArg LifecycleClick.SavedOn.trail (answeredAfter p h)
  have beforeTrail : before.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] :=
    sameTrail
  have owns : before.mission.entry.id = "a" := by rw [sameMission]; rfl
  have found :
      LifecycleRequestTable.reply before (requestMove true p h).after rb = some .part := by
    unfold LifecycleRequestTable.reply
    change LifecycleRequestTable.batch
      (((requestMove true p h).after.trail.drop before.trail.length).map
        (LifecycleRequestTable.reading "other" (before.mission.wantOf "other" \ LifecycleClick.finish before))) = _
    rw [newTrail,beforeTrail,show LifecycleClick.finish before = LifecycleClick.finish mission by
      unfold LifecycleClick.finish; rw [sameMission],sameMission,requestOwed]
    decide +kernel
  unfold requestReceipt
  change (if before.trail.length < (requestMove true p h).after.trail.length then
    some (LifecycleRequestTable.fromMove (before.mission.entry.id,before.trail.length)
      before (requestMove true p h).after rb) else none) = _
  rw [if_pos (by rw [newTrail,beforeTrail]; decide),LifecycleRequestTable.fromMove,owns,found]
  rw [beforeTrail]; rfl

private theorem quietReceipt (p : List (Option LifecycleClick.Action))
    (h : List LifecycleClick.Action) :
    requestReceipt (requestMove false p h) = some ⟨("a",1),none⟩ := by
  let before := attach mission (reading mission (singleRequest.activeTables true))
  have beforeTrail : before.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅)] := by
    unfold before attach
    split <;> rfl
  have owns : before.mission.entry.id = "a" := by
    unfold before attach
    split <;> rfl
  have afterTrail : (requestMove false p h).after.trail =
      before.trail ++ [.rejected (.fitRow "other") .wrongAction .nothing] := by
    simp only [requestMove,unprojectAfter]
    rw [beforeTrail]
    cases reading mission (singleRequest.activeTables true) <;> rfl
  have receipt := unansweredReceipt (requestMove false p h) "other" rfl
    (by change before.trail.length < _; rw [afterTrail,beforeTrail]; decide)
    (by
      unfold LifecycleRequestTable.reply
      change LifecycleRequestTable.batch
        (((requestMove false p h).after.trail.drop before.trail.length).map
          (LifecycleRequestTable.reading "other" _)) = _
      rw [afterTrail,beforeTrail]; rfl)
  change requestReceipt (requestMove false p h) = some ⟨(before.mission.entry.id,before.trail.length),none⟩ at receipt
  rwa [owns,beforeTrail] at receipt

/-- Click one asks on the constructed four-part history. Its answer,
or silence in the near case, is read by the actual carry to click two. -/
theorem carriedRequest (answered : Bool) :
    ((click singleRequest (requestReply answered) true).moves.head?).map MoveOn.action = some rb ∧
    (carryTo singleRequest (requestReply answered) none none true).tables.requests =
      LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2 (requestHistory 4).requests
        ⟨("a",1),if answered then some .part else none⟩ := by
  obtain ⟨p,h,one⟩ := oneRequest answered
  have receipt : requestReceipt (requestMove answered p h) =
      some ⟨("a",1),if answered then some .part else none⟩ := by
    cases answered
    · exact quietReceipt p h
    · exact answeredReceipt p h
  constructor
  · rw [one]; rfl
  · rw [carryLearning]
    simp only [liveTablesAt,if_true,one,show plannedLength = 4 from rfl,replayLive,
      List.take_succ_cons,List.take_nil,List.filterMap_cons,List.filterMap_nil,
      receipt,LifecycleRequestChoice.carry,List.foldl_cons,List.foldl_nil]; rfl

/-- The learned cover carried out of the first real click. A silent
reply changes no counts, while the partial takes the cover to 2/3. -/
theorem carriedCover (answered : Bool) :
    LifecycleRequestChoice.law
      (carryTo singleRequest (requestReply answered) none none true).tables.requests.counts .full =
      if answered then 2/3 else 5/7 := by
  rw [(carriedRequest answered).2]
  let t := LifecycleRequestChoice.Example.after 4
  have unseen : ("a",1) ∉ t.seen := by
    decide +kernel
  have full := (LifecycleRequestChoice.Example.history 4).1
  have total := (LifecycleRequestChoice.Example.history 4).2.1
  cases answered
  · change LifecycleRequestChoice.law
      (LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2 t ⟨("a",1),none⟩).counts .full = _
    rw [LifecycleRequestChoice.silentCounts _ _ _ rfl, LifecycleRequestChoice.Example.reading]
    norm_num
  · change LifecycleRequestChoice.law
      (LifecycleRequestChoice.update LifecycleRequestTable.settings.2.2 t ⟨("a",1),some .part⟩).counts .full = _
    unfold LifecycleRequestChoice.update
    rw [if_neg unseen]
    change LifecycleRequestChoice.law
      (LifecycleRequestChoice.add LifecycleRequestTable.settings.2.2 t.counts .part) .full = 2/3
    unfold LifecycleRequestChoice.law
    rw [LifecycleRequestChoice.totalAfter]
    norm_num [LifecycleRequestChoice.add,LifecycleRequestTable.settings,
      show LifecycleRequestTable.Outcome.full ≠ .part by decide,
      show t.counts.conc .full = 10 from full,
      show LifecycleRequestChoice.total t.counts = 10 + 4 from total]

/-- If the carried click has a first move, that move's reader sees the
cover earned by click one. The choice of action is separate. -/
theorem carriedOpeningReading (answered : Bool) (reply : ReplyOn (Fin 3)) (m : MoveOn (Fin 3))
    (executed : (click (carryTo singleRequest (requestReply answered) none none true)
      reply true).moves[0]? = some m) :
    ∃ read : LifecyclePreferenceTable.ChanceReadout,
      m.before.current.bind (·.chances) = some read ∧
        read.cover.val = if answered then 2/3 else 5/7 := by
  let next := carryTo singleRequest (requestReply answered) none none true
  have law := carriedCover answered
  change LifecycleRequestChoice.law next.tables.requests.counts .full = _ at law
  obtain ⟨base, attached⟩ := learningAtMove next reply 0 m executed
  have before : liveTablesAt next (click next reply true) 0 true = next.tables := by
    rfl
  rw [before] at attached
  have nonseed : ¬ (firstPrior next.tables.starts = 1/2 ∧
      LifecycleRequestChoice.law next.tables.requests.counts .full = 1) := by
    rw [law]
    cases answered <;> norm_num
  rw [reading,Option.bind_some,if_neg (fun h => nonseed h.2)] at attached
  exact ⟨_,by rw [attached]; rfl,law⟩

private def trainedSave (answered : Bool) : LifecycleClick.SavedOn (Fin 3) :=
  {mission with trail := mission.trail ++
    [if answered then .fitted (LifecycleClick.note partialPattern "One fact") .fits (some {1})
      else .rejected (.fitRow "other") .wrongAction .nothing]}

private abbrev carried (answered : Bool) :=
  carryTo singleRequest (requestReply answered) none none true

private theorem carriedState (answered : Bool) :
    (carried answered).saved = Function.update singleRequest.saved "a" (some (trainedSave answered)) ∧
    (carried answered).costs.counts = LifecycleCostLearning.seed ∧
    (carried answered).costs.seen ≠ ∅ ∧
    LifecyclePreferenceTable.project (carried answered).costs.counts (carried answered).preferences =
      LifecyclePreferenceTable.startReadout := by
  obtain ⟨p,h,run⟩ := requestRun answered
  unfold carried carryTo machineAt
  dsimp only
  rw [run]
  have saved : persisted (requestMove answered p h).after = trainedSave answered := by
    cases answered
    · simp only [requestMove,persistedUnprojectAfter]
      change persisted (LifecycleClick.apply requestView
        (attach mission (reading mission (singleRequest.activeTables true)))
        (.fitRow "other") .nothing
        ((reading mission (singleRequest.activeTables true)).map LifecyclePreferenceTable.ChanceReadout.attempt)) = _
      simp only [LifecycleClick.apply]
      unfold attach
      split <;> rfl
    · exact answeredAfter p h
  have sizes : [requestMove answered p h].take plannedLength = [requestMove answered p h] := rfl
  constructor
  · simp only [storeAt,requestTrace,closeStore,saveMoves,sizes,List.foldl_cons,List.foldl_nil,saved]
    split <;> rfl
  · simp [costAt,TraceOn.receiptsAt,LifecycleCostLearning.carry,plannedLength,
      LifecycleCostLearning.update,LifecycleCostLearning.initial, preferenceAt,
      ClickRecordOn.closedAt,TraceOn.learnAt,TraceOn.learnWait,requestTrace,requestMove,
      WholeClick.measure,LifecycleCostLearning.column,MoveOn.learn,
      LifecyclePreferenceTable.closeClick,LifecyclePreferenceTable.observe,
      LifecyclePreferenceTable.project,LifecyclePreferenceTable.initial,LifecyclePreferenceTable.startReadout,
      singleRequest,requestInput,LifecycleCostLearning.Receipt.level, LifecycleGuardedPreference.ready]

open LifecycleFirstFit.Example (input other)
open SelectionRunRecord (run)
open SelectionMissionField.Example (a b e)

private def trainedWork (answered : Bool) : LifecycleClick.SavedOn (Fin 3) :=
  {trainedSave answered with current := some LifecyclePreferenceTable.startReadout}

private theorem allOpen (r : LifecycleHoleRows.Row) (listed : r ∈ mission.mission.rows) :
    ¬ LifecycleClick.settled mission r ∧ r.hole.typing = .untyped := by
  change r ∈ [LifecycleStart.row input,other] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  have untyped : r.hole.typing = .untyped := by
    rcases listed with rfl | rfl <;> rfl
  refine ⟨?_,untyped⟩
  rintro (credit | ⟨_,covered⟩)
  · obtain ⟨q,h⟩ := LifecyclePlanBoundary.creditFilled _ _ credit
    rw [untyped] at h
    simp at h
  · change mission.mission.wantOf r.hole.id ⊆ LifecycleClick.finish mission at covered
    rw [requestFinish] at covered
    rcases listed with rfl | rfl <;> exact (by decide : ¬ (_ : Finset (Fin 3)) ⊆ ∅) covered

private theorem trainedReady (answered : Bool) :
    admittedDecision (carried answered) true = .work (run WholeClick.SplitExample.freshRaw) 1
      WholeClick.SplitExample.mission input (trainedWork answered) requestView
      (openingPlan (carried answered) (trainedWork answered) requestView [alt] true) [alt] := by
  obtain ⟨saved,cost,seen,readout⟩ := carriedState answered
  have clean : invalidSavedBelief (carried answered) = none := by
    have cleanSave : WholeClickBeliefCheck.saved (trainedSave answered) = true := by
      rw [WholeClickBeliefCheck.saved]
      cases answered <;> norm_num [trainedSave,mission,SituatedFitRow.Example.mixed,
        LifecycleFirstFit.Example.two,WholeClickBeliefCheck.entry,
        WholeClickBeliefCheck.row,WholeClickBeliefCheck.probability,LifecycleFirstFit.Example.other,
        LifecycleStart.row]
    unfold invalidSavedBelief
    rw [saved,show (carried answered).raw = singleRequest.raw from rfl]
    simp [singleRequest,requestInput,WholeClick.SplitExample.freshRaw,
      WholeClick.SplitExample.mission,WholeClick.Example.raw,SelectionMissionField.Example.row,
      a,b,e,SelectionMissionField.Row.id]
    simpa [one_div] using cleanSave
  rw [admittedDecisionClean _ clean]
  have openRow : LifecycleClick.delivered (trainedSave answered) = false := by
    change LifecycleClick.delivered mission = false
    unfold LifecycleClick.delivered
    have listed : LifecycleStart.row input ∈ mission.mission.rows := by
      change LifecycleStart.row input ∈ [LifecycleStart.row input,other]; simp
    rw [Bool.eq_false_iff]
    exact fun h => (allOpen _ listed).1 (of_decide_eq_true (List.all_eq_true.mp h _ listed) rfl)
  have readTrail : SelectionFeasibility.readings (trainedSave answered) = [] := by
    cases answered <;> rfl
  have pending : WholeClickDelivered.pending (trainedSave answered) = false := by cases answered <;> rfl
  have prefer : LifecyclePreferenceTable.selectionC (carried answered).preferences =
      SelectionFeasibility.preference := by
    obtain ⟨p,h,run⟩ := requestRun answered
    unfold carried carryTo machineAt
    dsimp only
    rw [run]
    simp [preferenceAt, ClickRecordOn.closedAt,TraceOn.learnAt,TraceOn.learnWait,
      requestTrace,requestMove,MoveOn.learn,LifecyclePreferenceTable.observe,
      WholeClick.measure,LifecycleCostLearning.column,LifecycleCostLearning.Receipt.level,
      LifecyclePreferenceTable.initial,LifecyclePreferenceTable.closeClick,
      LifecyclePreferenceTable.selectionC, LifecycleGuardedPreference.ready,
      singleRequest,requestInput,plannedLength]
  have fed : (carried answered).fed = WholeClick.SplitExample.freshRaw := by
    unfold ClickInputOn.fed
    rw [saved,prefer,show (carried answered).raw = WholeClick.SplitExample.freshRaw from rfl]
    unfold WholeClickDelivered.feedOn
    · simp [singleRequest,requestInput,WholeClick.SplitExample.freshRaw,WholeClick.SplitExample.mission,
        WholeClick.Example.raw,SelectionMissionField.Example.row,a,b,e,SelectionMissionField.Row.id,
        WholeClickDelivered.markOn,openRow]
      constructor
      · funext id
        by_cases named : id = "a"
        · subst id
          simp [pending]
        · simp [named]
      · funext id
        by_cases named : id = "a"
        · subst id
          simp only [Function.update_self]
          unfold SelectionFeasibility.fromSave
          simp only [Option.elim_some,readTrail,Option.elim_none]
        · rw [Function.update_of_ne named]
          change SelectionFeasibility.fromSave (if id = "a" then some mission else none) = _
          simp only [if_neg named]
          rfl
  have found : lookup (carried answered) 1 = some WholeClick.SplitExample.mission := by
    simp [lookup,fed,WholeClick.SplitExample.disposed]
    rfl
  have refresh : LifecycleClick.refresh input (trainedSave answered) = trainedSave answered := by
    apply LifecycleClick.refreshSame
    intro r hr
    change r ∈ [LifecycleStart.row input,other] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl,rfl⟩
  have restore : (carried answered).saved "a" = some (trainedSave answered) := by
    rw [saved,Function.update_self]
  unfold WholeClick.decide
  dsimp only
  simp only [fed,WholeClick.SplitExample.pickedFirst,found]
  rw [dif_neg (show WholeClick.SplitExample.mission.kind ≠ .set [] by decide)]
  change (if input.text.source ≠ input.text.source ∨ input.text.contentHash ≠ input.text.source.sha256
    then _ else _) = _
  rw [if_neg (show ¬ (input.text.source ≠ input.text.source ∨
      input.text.contentHash ≠ input.text.source.sha256) from not_or.mpr ⟨not_not_intro rfl,not_not_intro rfl⟩)]
  change (if (working (carried answered)
    (LifecycleClick.resumeOn input 0 ((carried answered).saved "a") none)).mission.entry.id ≠ "a"
    then _ else _) = _
  rw [restore,show LifecycleClick.resumeOn input 0 (some (trainedSave answered)) none =
    LifecycleClick.refresh input (trainedSave answered) from rfl,refresh]
  unfold working
  have inactive : ¬ ((carried answered).costs.seen = ∅ ∧
      (carried answered).preferences.lower.history.isEmpty = true) := fun h => seen h.1
  simp only [if_neg inactive,readout, show (trainedSave answered).mission.entry.id = "a" from rfl,
    ne_self_iff_false,if_false]
  rw [show (carried answered).saved WholeClick.SplitExample.mission.id = some (trainedSave answered) from restore]
  have resumed : LifecycleClick.resumeOn
      (LifecycleStart.fromRow WholeClick.SplitExample.mission
        ((carried answered).text WholeClick.SplitExample.mission.id) (by decide))
      ((carried answered).fact WholeClick.SplitExample.mission.id) (some (trainedSave answered))
      ((carried answered).conditions WholeClick.SplitExample.mission.id) = trainedSave answered :=
    refresh
  rw [resumed]
  rfl

open SituatedFitRow.Example (catalogue)
open SituatedPlanFuel.Example (h4)
open LifecycleClick (Action ViewOn SavedOn)

private def requestState (answered : Bool) (cur : Option LifecyclePreferenceTable.Readout) :
    SavedOn (Fin 3) := {trainedSave answered with current := cur}

private theorem trainedJudgments (answered : Bool) (cur) :
    LifecycleClick.judgments (requestState answered cur).trail = LifecycleClick.judgments mission.trail := by
  cases answered <;> rfl

private theorem trainedHeld (answered : Bool) (cur) :
    LifecycleClick.heldFit requestView (requestState answered cur) "initial" alt "Separate jobs" := by
  refine ⟨⟨rfl,rfl,?_,⟩,⟨alt.judge,.fits,some ∅,?_,⟨rfl,rfl⟩,?_⟩,?_⟩
  · simp [requestView,SituatedFitRow.Example.view,LifecycleClick.key,LifecycleClick.samples]
  · cases answered <;> simp [requestState,trainedSave,mission,SituatedFitRow.Example.mixed]
  · cases answered <;> rfl
  · cases answered <;>
      simp [requestState,trainedSave,mission,SituatedFitRow.Example.mixed,LifecycleClick.refused,
        LifecycleClick.note,LifecycleClick.citation,partialPattern,alt,LifecycleFirstFit.Example.pattern]

private theorem trainedMenu (answered : Bool) (cur) :
    LifecycleClick.actions requestView (requestState answered cur) = {ra,rb,.stop} := by
  let s := requestState answered cur
  let r := LifecycleStart.row input
  have fits : LifecycleClick.fitsInHand requestView s r = [LifecycleClick.key alt] := by
    have old : ∃ p : LifecyclePatternInput.FittedPattern (Fin 3),
        LifecycleClick.note p (LifecycleClick.note alt "Separate jobs").statement
          (LifecycleClick.note alt "Separate jobs").judge
          (LifecycleClick.note alt "Separate jobs").judgment = LifecycleClick.note alt "Separate jobs" ∧
        LifecycleClick.listedPattern requestView r.hole.id p ∧
        p.patternHash ∉ LifecycleClick.refused r.hole.id requestView.textHash s ∧
        LifecycleFirstFit.EligibleIndex requestView.text s.mission (LifecycleClick.judgments s.trail)
          (LifecycleClick.single p) (LifecycleClick.only p) r := by
      have held := trainedHeld answered cur
      refine ⟨alt,rfl,held.1,held.2.2,?_⟩
      rw [trainedJudgments]
      exact LifecycleRequestChoice.OrderedExample.eligible
    have notSecond : ¬ ∃ p : LifecyclePatternInput.FittedPattern (Fin 3),
        LifecycleClick.note p "One fact" partialPattern.judge .fits =
          LifecycleClick.note partialPattern "One fact" ∧
        LifecycleClick.listedPattern requestView r.hole.id p ∧
        p.patternHash ∉ LifecycleClick.refused r.hole.id requestView.textHash s ∧
        LifecycleFirstFit.EligibleIndex requestView.text s.mission (LifecycleClick.judgments s.trail)
          (LifecycleClick.single p) (LifecycleClick.only p) r := by
      rintro ⟨p,eq,listed,_,_⟩
      have row := congrArg (fun n : LifecycleClick.FitNote (Fin 3) => n.cited.row) eq
      change p.rowId = "other" at row
      exact (by decide : "other" ≠ "initial") (row.symm.trans listed.1)
    have allowed : (LifecycleClick.note alt "Separate jobs").positive ∧
        LifecycleClick.mayJudge requestView s alt.patternHash alt.judge := by
      exact ⟨⟨rfl,rfl⟩,by cases answered <;> rfl⟩
    change (LifecycleClick.note alt "Separate jobs").positive ∧ LifecycleClick.mayJudge requestView
      s (LifecycleClick.note alt "Separate jobs").cited.hash (LifecycleClick.note alt "Separate jobs").judge = true
      at allowed
    change ¬ ∃ p : LifecyclePatternInput.FittedPattern (Fin 3),
      LifecycleClick.note p (LifecycleClick.note partialPattern "One fact").statement
        (LifecycleClick.note partialPattern "One fact").judge
        (LifecycleClick.note partialPattern "One fact").judgment = LifecycleClick.note partialPattern "One fact" ∧
      LifecycleClick.listedPattern requestView r.hole.id p ∧
      p.patternHash ∉ LifecycleClick.refused r.hole.id requestView.textHash s ∧
      LifecycleFirstFit.EligibleIndex requestView.text s.mission (LifecycleClick.judgments s.trail)
        (LifecycleClick.single p) (LifecycleClick.only p) r at notSecond
    rw [show LifecycleClick.judgments s.trail = [] from trainedJudgments answered cur] at old notSecond
    rw [LifecycleClick.fitsInHand]
    cases answered
    · rw [show s.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅),
        .rejected (.fitRow "other") .wrongAction .nothing] from rfl]
      simp only [List.filterMap_cons,List.filterMap_nil,LifecycleClick.judgments,if_pos old,if_pos allowed]
      rfl
    · rw [show s.trail = [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅),
        .fitted (LifecycleClick.note partialPattern "One fact") .fits (some {1})] from rfl]
      simp only [List.filterMap_cons,List.filterMap_nil,LifecycleClick.judgments,if_pos old,if_pos allowed,if_neg notSecond]
      rfl

  have full : LifecycleClick.fullInHand requestView s r := by
    refine ⟨LifecycleClick.note alt "Separate jobs",some ∅,?_,?_,rfl,rfl,⟨rfl,rfl⟩,?_⟩
    · cases answered <;> simp [s,requestState,trainedSave,mission,SituatedFitRow.Example.mixed]
    · rw [fits]; exact List.mem_cons_self
    · change (({2} : Finset (Fin 3)) \ LifecycleClick.finish mission) ⊆ {2}
      exact Finset.sdiff_subset
  have noFull : ¬ LifecycleClick.fullInHand requestView s other := by
    rintro ⟨f,comp,mem,_,row,_,_,covers⟩
    have owed : LifecycleClick.owed s other = {0,1} := requestOwed
    rw [owed] at covers
    cases answered
    · simp [s,requestState,trainedSave,mission,SituatedFitRow.Example.mixed] at mem
      obtain ⟨rfl,_⟩ := mem
      exact (by decide : "initial" ≠ "other") row
    · simp [s,requestState,trainedSave,mission,SituatedFitRow.Example.mixed] at mem
      rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact (by decide : "initial" ≠ "other") row
      · exact (by decide : ¬ ({0,1} : Finset (Fin 3)) ⊆ {0}) covers
  have one := LifecycleClick.oneKey _ _ _ _ fits full
  have noKeys := (LifecycleClick.typingKeysEmpty requestView s other).mpr noFull
  have openFirst : ¬ LifecycleClick.settled s r :=
    (allOpen r (by change r ∈ [r,other]; simp)).1
  have openOther : ¬ LifecycleClick.settled s other :=
    (allOpen other (by change other ∈ [r,other]; simp)).1
  have offers : LifecycleClick.offer requestView s r = [ra] ∧
      LifecycleClick.offer requestView s other = [rb] := by
    constructor
    · rw [LifecycleClick.offer,one,if_pos full]; rfl
    · have needs : LifecycleClick.needsWrite other.hole.id requestView.textHash s.trail.reverse = false := by
        cases answered <;> rfl
      have openWrite : ¬ LifecycleClick.closed s other.hole.id requestView.textHash .write := by
        cases answered <;>
          simp [LifecycleClick.closed,s,requestState,trainedSave,mission,SituatedFitRow.Example.mixed]
      rw [LifecycleClick.offer,noKeys,if_neg noFull,if_neg openWrite,needs]; rfl
  change LifecycleClick.actions requestView s = _
  unfold LifecycleClick.actions LifecycleClick.menu
  rw [show s.mission.rows = [r,other] from rfl]
  have work₁ : LifecycleHoleWork.CanWork [r,other] r (.typeHole r.hole.id "") := by
    exact (LifecycleRequestChoice.OrderedExample.eligible).work ""
  have work₂ : LifecycleHoleWork.CanWork [r,other] other (.typeHole other.hole.id "") := by
    simp [LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,r,other,LifecycleStart.row]
  have no₁ : ¬ LifecycleClick.canFill s r r.hole.id := by
    intro h
    obtain ⟨_,h⟩ := h.2.2.2.1
    cases h
  have no₂ : ¬ LifecycleClick.canFill s other other.hole.id := by
    intro h
    obtain ⟨_,h⟩ := h.2.2.2.1
    cases h
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg openFirst,if_neg openOther,if_pos work₁,
    if_pos work₂,if_neg no₁,if_neg no₂,offers.1,offers.2]
  ext act
  simp
  tauto

private theorem trainedCatalogue (answered : Bool) (cur) :
    SituatedMove.catalogue requestView (requestState answered cur) [alt] = .inr catalogue := by
  let s := requestState answered cur
  let k := SituatedMove.name alt
  have membership (j : SituatedMove.Name) : j ∈ SituatedMove.names requestView s ↔ j = k := by
    obtain ⟨i,p⟩ := j
    rw [SituatedMove.needed,trainedMenu]
    simp [ra,rb,k,SituatedMove.name,show alt.rowId = "initial" from rfl]
  have one : SituatedMove.names requestView s = [k] := by
    have nd : (SituatedMove.names requestView s).Nodup := by
      rw [SituatedMove.names,List.nodup_reverse]
      exact List.nodup_dedup _
    have there := (membership k).mpr rfl
    cases e : SituatedMove.names requestView s with
    | nil => simp [e] at there
    | cons j rest =>
      have eq := (membership j).mp (e.symm ▸ List.mem_cons_self)
      subst j
      cases rest with
      | nil => rfl
      | cons j rest =>
        have same := (membership j).mp (e.symm ▸ List.mem_cons_of_mem k List.mem_cons_self)
        subst j
        simp [e] at nd
  have eligible : LifecycleFirstFit.EligibleIndex requestView.text s.mission
      (LifecycleClick.judgments s.trail) (LifecycleClick.single alt) (LifecycleClick.only alt)
      (LifecycleStart.row input) := by
    rw [trainedJudgments]
    exact LifecycleRequestChoice.OrderedExample.eligible
  have covers : LifecycleClick.missing s "initial" alt = ∅ := by
    change (({2} : Finset (Fin 3)) \ LifecycleClick.finish mission) \ {2} = ∅
    exact Finset.sdiff_eq_empty_iff_subset.mpr Finset.sdiff_subset
  have matchFit : SituatedMove.matchesFit requestView s k alt :=
    ⟨rfl,⟨"Separate jobs",trainedHeld answered cur,covers⟩,_,eligible⟩
  change SituatedMove.catalogue requestView s [alt] = _
  rw [SituatedMove.catalogue,one]
  simp only [SituatedMove.scan,List.find?_cons,SituatedMove.test,decide_eq_true matchFit]
  rfl

private theorem trainedPlain (answered : Bool) (cur) :
    SituatedNextMove.extra requestView (requestState answered cur) = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  have untyped := (allOpen r hr).2
  refine ⟨?_,?_⟩
  · cases answered <;> rfl
  · intro h
    obtain ⟨_,bad⟩ := h.1.2.2.2.1
    rw [untyped] at bad
    contradiction

private theorem trainedStarts (answered : Bool) :
    (carried answered).tables.starts = LifecycleStartLearning.initial := by
  obtain ⟨p,h,one⟩ := oneRequest answered
  rw [carryLearning]
  simp only [liveTablesAt,if_true,one,show plannedLength = 4 from rfl,replayLive,startReplay,
    List.take_succ_cons,List.take_nil,List.filterMap_cons,List.filterMap_nil]
  rfl

private theorem trainedWinners (answered : Bool) (t u : LifecycleRequestChoice.Table)
    (law : LifecycleRequestChoice.law t.counts .full = LifecycleRequestChoice.law u.counts .full) :
    LifecycleRequestChoice.winners requestView catalogue (trainedWork answered) h4 t =
      LifecycleRequestChoice.winners requestView catalogue mission h4 u := by
  let s := trainedWork answered
  have form : s = requestState answered (some LifecyclePreferenceTable.startReadout) := rfl
  have menu : LifecycleClick.actions requestView s = LifecycleClick.actions requestView mission :=
    (trainedMenu answered _).trans LifecycleRequestChoice.OrderedExample.menu.symm
  have req : SituatedFitRow.requests requestView s = SituatedFitRow.requests requestView mission := by
    unfold SituatedFitRow.requests
    rw [menu]
  have none₁ : SituatedHandOver.attempts requestView s = ∅ := by
    ext i
    simp [SituatedHandOver.offered,menu,LifecycleRequestChoice.OrderedExample.menu,ra,rb]
  have none₂ : SituatedHandOver.attempts requestView mission = ∅ := by
    ext i
    simp [SituatedHandOver.offered,LifecycleRequestChoice.OrderedExample.menu,ra,rb]
  have typing : LifecycleClick.typingBelief s = LifecycleClick.typingBelief mission := by
    cases answered <;> rfl
  have rate : SituatedHandOver.rate s = SituatedHandOver.rate mission := rfl
  let rs := SituatedFitRow.requests requestView mission
  have pred : LifecycleRequestChoice.prediction requestView catalogue s rs t.counts =
      LifecycleRequestChoice.prediction requestView catalogue mission rs u.counts := by
    have ch : LifecycleRequestChoice.chanceOf catalogue s rs t.counts =
        LifecycleRequestChoice.chanceOf catalogue mission rs u.counts := by
      funext i
      cases i with
      | inl i =>
        unfold LifecycleRequestChoice.chanceOf
        simp only [Sum.elim_inl,SituatedHandOver.requestChance,typing]
      | inr i =>
        simp only [LifecycleRequestChoice.chanceOf,Sum.elim_inr,
          LifecycleRequestChoice.requestFactor,law,SituatedHandOver.requestChance,typing]
    unfold LifecycleRequestChoice.prediction
    simp only [none₁,none₂,rate,ch]
    exact SituatedHandOver.contextEq (s := s) (t := mission) ⟨List.Perm.refl _,rfl,rfl⟩
      (SituatedFitRow.owner catalogue rs) _ _ _ _ _ _
  have allow : SituatedFitRow.allowed requestView catalogue s rs =
      SituatedFitRow.allowed requestView catalogue mission rs := by
    unfold SituatedFitRow.allowed SituatedMissionTrial.eligible
    rw [show LifecycleClick.judgments s.trail = LifecycleClick.judgments mission.trail from
      trainedJudgments answered _]
    rfl
  have expanded : LifecycleRequestChoice.expanded requestView catalogue s rs h4 t.counts =
      LifecycleRequestChoice.expanded requestView catalogue mission rs h4 u.counts := by
    unfold LifecycleRequestChoice.expanded
    rw [pred,allow]
    rfl
  have nonempty : rs ≠ ∅ := by
    change LifecycleRequestChoice.OrderedExample.requests ≠ ∅
    rw [LifecycleRequestChoice.OrderedExample.requestList]; simp
  unfold LifecycleRequestChoice.winners LifecycleRequestChoice.trial
  rw [req,if_neg nonempty,if_neg nonempty,expanded]
  rfl

/-- Two real clicks on the constructed request history. The fifth
partial makes the next click type. Silence leaves it asking. -/
theorem carriedNextAction (answered : Bool) (nextReply : ReplyOn (Fin 3)) :
    ((click (carried answered) nextReply true).moves.head?).map MoveOn.action =
      some (if answered then ra else rb) := by
  let i := carried answered
  let s := trainedWork answered
  let t := i.tables
  let a := if answered then ra else rb
  have starts : t.starts = LifecycleStartLearning.initial := trainedStarts answered
  have law := carriedCover answered
  change LifecycleRequestChoice.law t.requests.counts .full = _ at law
  have nonseed : ¬ (firstPrior t.starts = 1/2 ∧
      LifecycleRequestChoice.law t.requests.counts .full = 1) := by
    rw [law]
    cases answered <;> norm_num
  have legacy : t.reviewer = none := by
    obtain ⟨p,h,run⟩ := requestRun answered
    unfold t i carried carryTo machineAt
    dsimp only
    rw [run]
    rfl
  have projected : ∃ read, reading s (some t) = some read := by
    simp only [reading,Option.bind_some,legacy,Option.isNone_none,true_and,if_neg nonseed]
    exact ⟨_,rfl⟩
  obtain ⟨read,projected⟩ := projected
  let before := attach s (some read)
  have readBefore : reading before (some t) = some read :=
    (readingAttach s (some read) _).trans projected
  have beforeForm : before = requestState answered
      (some {LifecyclePreferenceTable.startReadout with chances := some read}) := rfl
  have same (j : String) : read.attempt j = LifecycleClick.prior s (.attemptFill j) :=
    (projectedSeedAttempt _ _ _ projected starts legacy j).trans
      (LifecycleClick.priorWithoutReading _ _ rfl).symm
  have offered := trainedMenu answered (some {LifecyclePreferenceTable.startReadout with chances := some read})
  have menu : LifecycleClick.actions requestView before = {ra,rb,.stop} := offered
  have requests : SituatedFitRow.requests requestView s ≠ ∅ := by
    have mem : "other" ∈ SituatedFitRow.requests requestView s := by
      rw [SituatedFitRow.offered,show LifecycleClick.actions requestView s = {ra,rb,.stop} from trainedMenu answered _]
      simp
    exact Finset.ne_empty_of_mem mem
  have asks : SituatedFitRow.requests requestView before ≠ ∅ := by
    have mem : "other" ∈ SituatedFitRow.requests requestView before := by
      rw [SituatedFitRow.offered,menu]; simp
    exact Finset.ne_empty_of_mem mem
  have projection := WholeClickLiveReadings.projectedRequests t before catalogue requestView
    read h4 readBefore starts legacy (fun j => (attachedPrior s read j).symm)
    (by rw [beforeForm]; exact trainedPlain _ _) asks
  have original := WholeClickLiveReadings.requestsIgnoreCarrier t.requests s catalogue requestView
    read h4 requests same
  have wins₀ : LifecycleRequestChoice.winners requestView catalogue s h4 t.requests = {some a} := by
    let n := if answered then 5 else 4
    have rate : LifecycleRequestChoice.law t.requests.counts .full =
        LifecycleRequestChoice.law (LifecycleRequestChoice.Example.after n).counts .full := by
      rw [law,LifecycleRequestChoice.Example.reading]
      cases answered <;> norm_num [n]
    rw [trainedWinners answered _ _ rate]
    cases answered
    · exact LifecycleRequestChoice.OrderedExample.near.2.1
    · exact LifecycleRequestChoice.OrderedExample.changes.2.1
  have openRow : LifecycleClick.delivered s = false := by
    change LifecycleClick.delivered mission = false
    unfold LifecycleClick.delivered
    have listed : LifecycleStart.row input ∈ mission.mission.rows := by
      change LifecycleStart.row input ∈ [LifecycleStart.row input,other]; simp
    rw [Bool.eq_false_iff]
    exact fun h => (allOpen _ listed).1 (of_decide_eq_true (List.all_eq_true.mp h _ listed) rfl)
  have unmarked : reviewerNamed (i.activeTables true) = false := by
    change (selectedReviewer t).named = false
    rw [show selectedReviewer t = LifecycleTrustChoice.initial by simp [selectedReviewer,legacy]]
    rfl
  obtain ⟨p,h,picked⟩ := WholeClickLiveReadings.openingWinner i s requestView [alt] catalogue
    read a rfl unmarked projected (show SituatedMove.catalogue requestView before [alt] = _ from trainedCatalogue _ _) openRow
    (projection.trans (original.trans wins₀))
    (by rw [menu]; cases answered <;> simp [a]) (by cases answered <;> decide)
  exact firstLearningMove i nextReply _ _ _ _ s requestView [alt] a p h
    (trainedReady answered) picked

/-- Both training clicks ask. The control receives no answer, so its
following click asks again. The partial makes the following click type. -/
theorem carriedRequestPair (nextReply : ReplyOn (Fin 3)) :
    (((click singleRequest (requestReply true) true).moves.head?).map MoveOn.action = some rb ∧
      ((click (carried true) nextReply true).moves.head?).map MoveOn.action = some ra) ∧
    (((click singleRequest (requestReply false) true).moves.head?).map MoveOn.action = some rb ∧
      ((click (carried false) nextReply true).moves.head?).map MoveOn.action = some rb) :=
  ⟨⟨(carriedRequest true).1,carriedNextAction true nextReply⟩,
    ⟨(carriedRequest false).1,carriedNextAction false nextReply⟩⟩

open LifecycleStartLearning (Counts missSequence)
open LifecycleStartChoice (floor)
open WholeClickTables.ClickExample (firstTryHistory)

private theorem missReplay {V : Type} [Fintype V] [DecidableEq V]
    (n : ℕ) (bounded : n ≤ 13) (m : MoveOn V)
    (lesson : FirstReading) (recorded : readFirst m = some lesson)
    (mismatch : lesson.receipt.verdict = .recordedMismatch)
    (prior : lesson.prior = firstPrior (firstTryHistory n).starts)
    (new : newWhole (firstTryHistory n).starts lesson.receipt) :
    (replayLive (firstTryHistory n) [m]).starts.counts = missSequence (n+1) := by
  have counts : (firstTryHistory n).starts.counts = missSequence n :=
    LifecycleStartChoice.measuredPrefix n (by omega)
  have read : firstPrior (firstTryHistory n).starts = (missSequence n).start := by
    change (firstTryHistory n).starts.counts.start = _
    rw [counts]
  have bounds := LifecycleStartLearning.bounds (missSequence n)
  have lo : 0 ≤ lesson.prior := by rw [prior,read]; exact bounds.1.le
  have hi : lesson.prior ≤ 1 := by rw [prior,read]; exact bounds.2.le
  simp only [replayLive,startReplay,List.filterMap_cons,List.filterMap_nil,
    recorded,List.foldl_cons,List.foldl_nil,readsPrior _ _ prior lo hi new]
  simp only [addFirst,counts,prior,read,mismatch]
  rfl

/-- The real click's first checkpoint replays a recorded first failure
from either of the two constructed histories. The premise specifies the
saved, measured lesson and does not assert which move the click chooses. -/
theorem firstMissAtCheckpoint {V : Type} [Fintype V] [DecidableEq V]
    (i : ClickInputOn V) (reply : ReplyOn V) (n : ℕ) (bounded : n ≤ 13)
    (prepared : i.tables = firstTryHistory n) (m : MoveOn V)
    (executed : (click i reply true).moves.head? = some m)
    (lesson : FirstReading) (recorded : readFirst m = some lesson)
    (mismatch : lesson.receipt.verdict = .recordedMismatch)
    (prior : lesson.prior = firstPrior i.tables.starts)
    (new : newWhole i.tables.starts lesson.receipt) :
    (liveTablesAt i (click i reply true) 1 true).starts.counts = missSequence (n+1) := by
  have first : (click i reply true).moves.take 1 = [m] := by
    cases e : (click i reply true).moves with
    | nil => simp [e] at executed
    | cons h t =>
      simp only [e,List.head?_cons,Option.some.injEq] at executed
      rw [executed]; rfl
  simp only [liveTablesAt,if_true,first,prepared]
  exact missReplay n bounded m lesson recorded mismatch (by simpa only [prepared] using prior)
    (by simpa only [prepared] using new)

/-- At the boundary, a measured thirteenth miss still leaves the new
row above the recorded quarter. A measured fourteenth leaves it below.
This pins the threshold in the table the driver replays. -/
theorem firstMissCrossing {V : Type} [Fintype V] [DecidableEq V]
    (i : ClickInputOn V) (reply : ReplyOn V) (n : ℕ) (bounded : n ≤ 13)
    (prepared : i.tables = firstTryHistory n) (m : MoveOn V)
    (executed : (click i reply true).moves.head? = some m)
    (lesson : FirstReading) (recorded : readFirst m = some lesson)
    (mismatch : lesson.receipt.verdict = .recordedMismatch)
    (prior : lesson.prior = firstPrior i.tables.starts)
    (new : newWhole i.tables.starts lesson.receipt) :
    let b := firstPrior (liveTablesAt i (click i reply true) 1 true).starts
    (n = 12 → 1/4 < b) ∧ (n = 13 → b < 1/4) := by
  dsimp only [firstPrior]
  rw [firstMissAtCheckpoint i reply n bounded prepared m executed lesson recorded mismatch prior new]
  constructor
  · rintro rfl
    exact LifecycleStartChoice.crossings.2.2.1
  · rintro rfl
    exact LifecycleStartChoice.crossings.2.2.2.1

section FirstTries

open SituatedHandOver.Example (typedRow another)
open LifecycleCostLearning (Counts Kind score seed)
open LifecycleTurn (ObservationValue)

private def trainer (b : ℚ) : LifecycleHoleRows.Row :=
  {typedRow b with hole := {(typedRow b).hole with id := "initial", typing := .typed "Training"}}

private def contenders (b : ℚ) (trail : List (LifecycleClick.EntryOn (Fin 3)))
    (cur : Option LifecyclePreferenceTable.Readout) : SavedOn (Fin 3) :=
  {LifecycleStartChoice.twoOffers with
    mission := {LifecycleStartChoice.twoOffers.mission with
      rows := [trainer b,typedRow (1/4),{another with belief := some (1/2)}]}
    trail := trail
    splits := []
    current := cur}

private def startTrials (n : ℕ) : ClickInputOn (Fin 3) :=
  {requestInput n with
    tables := firstTryHistory n
    saved := fun id => if id = "a" then some (contenders (1/2) [] none) else none
    patterns := fun _ => []
    frame := some fun _ _ a =>
      if a = .attemptFill "initial" then ("threshold-first",.whole .low) else ("next",.unknown ["worker"])}

private def trainingReply : ReplyOn (Fin 3) :=
  fun _ _ a => if a = .attemptFill "initial" then
    .fill "Training" (LifecycleClick.evidence .recordedMismatch) else .nothing

private def fallback (n : ℕ) := if n = 12 then Action.attemptFill "another" else .attemptFill "other"

private def missEntry (p : ℚ) : LifecycleClick.EntryOn (Fin 3) :=
  .fill "Training" (LifecycleClick.evidence .recordedMismatch) p
    (LifecycleClick.update p .recordedMismatch) [] none

private theorem attemptMenu (b : ℚ) (trail) (cur) :
    LifecycleClick.delivered (contenders b trail cur) = false ∧
    LifecycleClick.actions requestView (contenders b trail cur) =
      {.attemptFill "initial",.attemptFill "other",.attemptFill "another",.stop} ∧
    (∀ i : SituatedMove.Name, Action.typeHole i.1 i.2 ∉ LifecycleClick.actions requestView (contenders b trail cur)) := by
  have work (i : String) : Action.attemptFill i ∈ LifecycleClick.actions requestView (contenders b trail cur) ↔
      i = "initial" ∨ i = "other" ∨ i = "another" := by
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.canFill,LifecycleClick.settled,
      LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      contenders,trainer,LifecycleStartChoice.twoOffers,SituatedHandOver.Example.twoFailed,
      SituatedHandOver.Example.mixed,typedRow,another,other,LifecycleStart.row,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      Finset.subset_iff]
  have menu : LifecycleClick.actions requestView (contenders b trail cur) =
      {.attemptFill "initial",.attemptFill "other",.attemptFill "another",.stop} := by
    ext a
    cases a <;>
      first | solve
        | simp [work]
        | simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.canFill,LifecycleHoleWork.CanWork,
            contenders,trainer,typedRow,another,other,LifecycleStart.row]
  refine ⟨?_,menu,?_⟩
  · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      contenders,trainer,LifecycleStartChoice.twoOffers,SituatedHandOver.Example.twoFailed,
      SituatedHandOver.Example.mixed,typedRow,another,other,LifecycleStart.row,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      Finset.subset_iff]
  · intro j
    rw [menu]
    cases j
    simp

private theorem trialExtra (b : ℚ) (p : Option ℚ) (cur) :
    SituatedNextMove.extra requestView (contenders b (p.toList.map missEntry) cur) = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  change r ∈ [trainer b,typedRow (1/4),{another with belief := some (1/2)}] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  refine ⟨?_,?_⟩
  · cases p <;> rfl
  · intro ready
    have report := ready.2.2.2.2
    rcases hr with rfl | rfl | rfl <;> cases p <;>
      simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.answerFor,
        contenders,trainer,typedRow,another,missEntry] at report

private theorem onlyHoles (s : SavedOn (Fin 3)) (read : LifecyclePreferenceTable.ChanceReadout)
    (openRow : LifecycleClick.delivered s = false)
    (extra : SituatedNextMove.extra requestView s = [])
    (requests : SituatedFitRow.requests requestView s = ∅)
    (noTyping : ∀ i : SituatedMove.Name, Action.typeHole i.1 i.2 ∉ LifecycleClick.actions requestView s)
    (a : Action) (work : a ≠ .stop)
    (chosen : SituatedNextMove.first (SituatedNextMove.ordered requestView s)
      (SituatedChancesChoice.holeTies requestView [] s (source read [])) = some a) :
    ∃ p h, plan s requestView [] none (some (source read)) = .act a p h := by
  have names : SituatedMove.names requestView s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact noTyping i ((SituatedMove.needed _ _ _).mp hi)
  have noAdds : SituatedChancesChoice.additions
      (SituatedChancesChoice.winners requestView [] s (source read []) h4) = ∅ := by
    ext x
    simp only [Finset.notMem_empty,iff_false,SituatedChancesChoice.additions,Finset.mem_biUnion]
    rintro ⟨entry,has,mem⟩
    cases entry with
    | none => exact Finset.notMem_empty x mem
    | some action =>
      simp only [SituatedChancesChoice.winners,extra,requests,if_true,
        SituatedChancesChoice.ordinaryTrial,SituatedNextMove.winnersFor] at has
      obtain ⟨move,_,eq⟩ := Finset.mem_image.mp has
      cases move with
      | handOver => contradiction
      | addSquare j => exact j.elim0
      | addJoining j => exact j.elim
  have cats : SituatedMove.catalogue requestView s [] = .inr [] := by
    rw [SituatedMove.catalogue,names]; rfl
  have reduceFinish : ∀ (menu : SituatedMove.Name ⊕ LifecycleFirstFit.Catalogue (Fin 3))
      (eq : menu = .inr []) (ok : ∀ l, menu = .inr l → SituatedFitRow.InHand requestView l s),
      SituatedMove.finish requestView s h4 menu ok (some (source read)) =
        SituatedMove.move requestView s h4 (ok [] eq) (some (source read [])) := by
    intro menu eq ok
    cases eq
    rfl
  unfold plan
  simp only [SituatedReplan.compare,SituatedMove.decideMove,openRow,Bool.false_eq_true,if_false]
  change ∃ p h, SituatedMove.finish requestView s h4 (SituatedMove.catalogue requestView s [])
    (SituatedMove.inHand requestView s []) (some (source read)) = .act a p h
  rw [reduceFinish _ cats]
  simp only [SituatedMove.move,Option.map_some,Option.getD_some,SituatedChancesChoice.chooseFrom,
    openRow,Bool.false_eq_true,if_false,noAdds,SituatedChancesChoice.handOver,chosen,work]
  have firstNone : SituatedNextMove.first (SituatedNextMove.ordered requestView s) ∅ = none := by
    unfold SituatedNextMove.first
    simp
  simp only [firstNone,Option.getD_none,work,if_false]
  exact ⟨_,_,rfl⟩

private theorem orderedTrials (b : ℚ) (p : Option ℚ) (cur) :
    SituatedNextMove.ordered requestView (contenders b (p.toList.map missEntry) cur) =
      [.attemptFill "initial",.attemptFill "other",.attemptFill "another"] := by
  have free : ∀ r ∈ (contenders b (p.toList.map missEntry) cur).mission.rows,
      ¬ LifecycleClick.settled (contenders b (p.toList.map missEntry) cur) r := by
    intro r hr
    change r ∈ [trainer b,typedRow (1/4),{another with belief := some (1/2)}] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,contenders,trainer,
        LifecycleStartChoice.twoOffers,SituatedHandOver.Example.twoFailed,SituatedHandOver.Example.mixed,
        typedRow,another,other,LifecycleStart.row,LifecycleFirstFit.Example.two,
        LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,Finset.subset_iff]
  unfold SituatedNextMove.ordered
  rw [trialExtra]
  simp only [List.map_nil,SituatedNextMove.beforeFit_nil]
  have a₁ := free (trainer b) (by change trainer b ∈ [trainer b,_,_]; simp)
  have a₂ := free (typedRow (1/4)) (by change typedRow (1/4) ∈ [_,typedRow (1/4),_]; simp)
  have a₃ := free {another with belief := some (1/2)}
    (by change {another with belief := some (1/2)} ∈ [_,_,{another with belief := some (1/2)}]; simp)
  rw [show (contenders b (p.toList.map missEntry) cur).mission.rows =
    [trainer b,typedRow (1/4),{another with belief := some (1/2)}] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,if_neg a₁,if_neg a₂,if_neg a₃]
  simp [LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,
    LifecycleClick.waitingNeed,contenders,trainer,typedRow,another,other,LifecycleStart.row]

private def cheapCost := LifecycleCostLearning.add seed .attemptFill .low

private theorem scoreOrder (c : LifecycleCostLearning.Counts) {x y : ℚ} (lo : 0 ≤ x) (lt : x < y) (hi : y ≤ 1/2) :
    score c .attemptFill y .attempt < score c .attemptFill x .attempt := by
  have initial := (LifecycleStartLearning.ordered y x).mpr (LifecycleStartLearning.better lo lt hi)
  rw [LifecycleCostLearning.attemptCost,LifecycleCostLearning.attemptCost,
    lt_iff_not_ge,LifecycleCostLearning.shiftOrder] at initial ⊢
  exact initial

private theorem cheapStop (b : ℚ) (bounded : (1/5 : ℚ) ≤ b) :
    score cheapCost .attemptFill b .attempt <
      score cheapCost .stop LifecycleFirstStep.Defaults.provisional.adequacy .returnToOperator := by
  have atSeed : LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) b := by
    rw [LifecycleClick.startWin]
    exact LifecycleClick.monotoneWin
      ((show (1/6 : ℚ) ≤ 1/5 by norm_num).trans bounded)
      ((LifecycleStartLearning.comparison _).mpr LifecycleStartLearning.prices.2.2.2)
  change score seed .attemptFill b .attempt <
    score seed .stop LifecycleFirstStep.Defaults.provisional.adequacy .returnToOperator at atSeed
  have stopCol : LifecycleCostLearning.forecast cheapCost .stop =
      LifecycleCostLearning.forecast seed .stop :=
    LifecycleCostLearning.otherColumn _ _ _ _ (by decide)
  rw [LifecycleCostLearning.stopCost,stopCol,← LifecycleCostLearning.stopCost]
  apply lt_of_le_of_lt _ atSeed
  rw [LifecycleCostLearning.attemptCost,LifecycleCostLearning.attemptCost]
  apply add_le_add_right
  apply EReal.coe_le_coe_iff.mpr
  rw [LifecycleCostLearning.Example.startExtra]
  have sum : ∑ k, cheapCost.conc k .attemptFill = 11 := by
    show (∑ k : LifecycleTurn.CostBucket, (seed.conc k .attemptFill + if k = .low ∧ Kind.attemptFill = .attemptFill then 1 else 0)) = _
    rw [Finset.sum_add_distrib,LifecycleCostLearning.seedTotal]
    norm_num [LifecycleCostLearning.settings]
  unfold LifecycleCostLearning.extra
  have mass (k : LifecycleTurn.CostBucket) (different : k ≠ .low) :
      (LifecycleCostLearning.forecast cheapCost .attemptFill).mass k = (1/84) * (10/11) := by
    change cheapCost.conc k .attemptFill / (∑ j, cheapCost.conc j .attemptFill) = _
    rw [sum]
    have h := LifecycleCostLearning.startLaw .attemptFill k
    change seed.conc k .attemptFill / (∑ j, seed.conc j .attemptFill) = _ at h
    rw [LifecycleCostLearning.seedTotal,if_neg different] at h
    simp [cheapCost,LifecycleCostLearning.add,different]
    norm_num [LifecycleCostLearning.settings] at h
    linarith
  rw [mass .high (by decide),mass .overBudget (by decide)]
  push_cast
  norm_num
  nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

private theorem trialReady (n : ℕ) :
    admittedDecision (startTrials n) true = .work (run WholeClick.SplitExample.freshRaw) 1
      WholeClick.SplitExample.mission input (contenders (1/2) [] none) requestView
      (openingPlan (startTrials n) (contenders (1/2) [] none) requestView [] true) [] := by
  have clean : invalidSavedBelief (startTrials n) = none := by
    have cleanSave : WholeClickBeliefCheck.saved (contenders (1/2) [] none) = true := by
      rw [WholeClickBeliefCheck.saved]
      norm_num [WholeClickBeliefCheck.row,WholeClickBeliefCheck.probability,
        contenders,trainer,typedRow,another,other,LifecycleStart.row]
    unfold invalidSavedBelief
    simp [startTrials,requestInput,WholeClick.SplitExample.freshRaw,
      WholeClick.SplitExample.mission,WholeClick.Example.raw,SelectionMissionField.Example.row,
      a,b,e,SelectionMissionField.Row.id,one_div]
    simpa [one_div] using cleanSave
  rw [admittedDecisionClean _ clean]
  have fed : (startTrials n).fed = WholeClick.SplitExample.freshRaw := by
    change WholeClickDelivered.feedOn (startTrials n).saved WholeClick.SplitExample.freshRaw = _
    unfold WholeClickDelivered.feedOn
    congr 1
    · simp [startTrials,WholeClick.SplitExample.freshRaw,WholeClick.SplitExample.mission,
        WholeClick.Example.raw,SelectionMissionField.Example.row,a,b,e,SelectionMissionField.Row.id,
        WholeClickDelivered.markOn]
      simpa only [one_div] using (attemptMenu (1/2) [] none).1
    · funext id
      dsimp only [startTrials]
      split <;> rfl
    · funext id
      dsimp only [startTrials]
      split <;> rfl
  have found : lookup (startTrials n) 1 = some WholeClick.SplitExample.mission := by
    simp [lookup,fed,WholeClick.SplitExample.disposed]
    rfl
  have refresh : LifecycleClick.refresh input (contenders (1/2) [] none) =
      contenders (1/2) [] none := by
    apply LifecycleClick.refreshSame
    intro r hr
    change r ∈ [trainer (1/2),typedRow (1/4),{another with belief := some (1/2)}] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  unfold WholeClick.decide
  dsimp only
  simp only [fed,WholeClick.SplitExample.pickedFirst,found]
  rw [dif_neg (show WholeClick.SplitExample.mission.kind ≠ .set [] by decide)]
  change (if input.text.source ≠ input.text.source ∨ input.text.contentHash ≠ input.text.source.sha256
    then _ else _) = _
  rw [if_neg (show ¬ (input.text.source ≠ input.text.source ∨
    input.text.contentHash ≠ input.text.source.sha256) from not_or.mpr ⟨not_not_intro rfl,not_not_intro rfl⟩)]
  change (if (LifecycleClick.refresh input (contenders (1/2) [] none)).mission.entry.id ≠ "a"
    then _ else _) = _
  rw [refresh]
  rfl

private theorem seedStartCounts (n : ℕ) (bounded : n ≤ 20) :
    (firstTryHistory n).starts.counts = missSequence n := LifecycleStartChoice.measuredPrefix n bounded

private theorem measureLesson (p : ℚ) (read : LifecyclePreferenceTable.ChanceReadout)
    (prior : read.attempt "initial" = p) :
    let s := {contenders (1/2) [] none with
      current := some {LifecyclePreferenceTable.startReadout with chances := some read}}
    (step s requestView (.attemptFill "initial") (trainingReply s requestView (.attemptFill "initial"))
      [] [] (some read.attempt)).after =
      contenders (LifecycleClick.update p .recordedMismatch) [missEntry p] s.current := by
  intro s
  change LifecycleClick.apply requestView s (.attemptFill "initial")
    (.fill "Training" (LifecycleClick.evidence .recordedMismatch)) (some read.attempt) = _
  simp [LifecycleClick.apply,LifecycleClick.seenFill,LifecycleSplit.repeatedRevision,
    s,contenders,trainer,typedRow,another,other,LifecycleStart.row,LifecycleClick.canFill,
    LifecycleHoleRows.Available,LifecycleClick.waitingNeed,LifecycleClick.validReview,
    LifecycleClick.evidence,LifecycleTurn.Examples.obs,LifecycleTurn.JudgeIndependent,
    LifecycleClick.finalVerdict,LifecycleClick.auditOf,LifecycleClick.writeFill,missEntry,prior]
  rfl

private def startChance (c : LifecycleStartLearning.Counts) := LifecycleStartChoice.start floor c

private theorem trialProjection (s : SavedOn (Fin 3)) (t : Tables) (n : ℕ)
    (lo : 12 ≤ n) (hi : n ≤ 14) (counts : t.starts.counts = missSequence n) (legacy : t.reviewer = none) :
    ∃ read, reading s (some t) = some read ∧
      ∀ j, read.attempt j = LifecycleStartChoice.prior floor (missSequence n) s j := by
  have below : firstPrior t.starts < 1/2 := by
    change startChance t.starts.counts < _
    rw [counts]
    interval_cases n <;> decide +kernel
  have notSeed : ¬ (firstPrior t.starts = 1/2 ∧
      LifecycleRequestChoice.law t.requests.counts .full = 1) := fun h => below.ne h.1
  simp only [reading,Option.bind_some,legacy,Option.isNone_none,true_and,if_neg notSeed]
  refine ⟨_,rfl,fun j => ?_⟩
  change LifecycleStartChoice.prior floor t.starts.counts s j = _
  rw [counts]

private theorem startRange (n : ℕ) (lo : 12 ≤ n) (hi : n ≤ 14) :
    (1/5 : ℚ) ≤ startChance (missSequence n) ∧ startChance (missSequence n) ≤ 1/2 := by
  interval_cases n <;> decide +kernel

private theorem trialTies (c : LifecycleCostLearning.Counts)
    (read : LifecyclePreferenceTable.ChanceReadout) (b : ℚ) (p : Option ℚ)
    (a : Action) :
    let s := contenders b (p.toList.map missEntry) (some ⟨c,none,some read⟩)
    let m := SituatedNextMove.holeMenu requestView s
    let price := fun act => match act with
      | Action.attemptFill i => score c .attemptFill (read.attempt i) .attempt
      | _ => score c .stop LifecycleFirstStep.Defaults.provisional.adequacy .returnToOperator
    a ∈ SituatedNextMove.holeTies requestView s ↔ a ∈ m ∧ ∀ z ∈ m, price a ≤ price z := by
  intro s m price
  have value (a : ↥m) : LifecycleClick.holeScore s m a = price a.val := by
    cases a with
    | mk a mem => cases a <;> rfl
  simp only [SituatedNextMove.holeTies,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.property,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨ha,h⟩
    exact ⟨⟨a,ha⟩,fun z => h z.val z.property,rfl⟩

private theorem trialHoleMenu (b : ℚ) (trail) (cur) :
    SituatedNextMove.holeMenu requestView (contenders b trail cur) =
      {.attemptFill "initial",.attemptFill "other",.attemptFill "another",.stop} := by
  rw [SituatedNextMove.holeMenu,(attemptMenu b trail cur).2.1]
  ext a
  cases a <;> simp

private theorem firstPlanAt (n : ℕ) (n₁ : 12 ≤ n) (n₂ : n ≤ 13)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (ra : ∀ j, read.attempt j = LifecycleStartChoice.prior floor (missSequence n)
      (contenders (1/2) [] none) j) :
    let s := contenders (1/2) [] (some ⟨seed,none,some read⟩)
    ∃ p h, plan s requestView [] none (some (source read)) = .act (.attemptFill "initial") p h := by
  intro s
  have prior₁ : read.attempt "initial" = startChance (missSequence n) := by
    rw [ra,LifecycleStartChoice.prior,if_pos (show LifecycleStartChoice.fresh (contenders (1/2) [] none) "initial" = true by decide +kernel)]
    rfl
  have prior₂ : read.attempt "other" = 1/4 := by
    rw [ra,LifecycleStartChoice.prior,if_neg (show ¬ LifecycleStartChoice.fresh (contenders (1/2) [] none) "other" by decide +kernel)]
    rfl
  have prior₃ : read.attempt "another" = startChance (missSequence n) := by
    rw [ra,LifecycleStartChoice.prior,if_pos (show LifecycleStartChoice.fresh (contenders (1/2) [] none) "another" = true by decide +kernel)]
    rfl
  have bounds := startRange n n₁ (by omega)
  have higher : (1/4 : ℚ) < startChance (missSequence n) := by
    interval_cases n <;> decide +kernel
  have noRequests : SituatedFitRow.requests requestView s = ∅ := by
    ext x
    change x ∈ SituatedFitRow.requests requestView (contenders (1/2) [] _) ↔ _
    simp [SituatedFitRow.offered,(attemptMenu _ _ _).2.1]
  apply onlyHoles s read (attemptMenu _ _ _).1 (trialExtra _ none _) noRequests (attemptMenu _ _ _).2.2 _ (by decide)
  change SituatedNextMove.first (SituatedNextMove.ordered requestView (attach (contenders (1/2) [] none) (some read)))
    (SituatedChancesChoice.holeTies requestView [] (attach (contenders (1/2) [] none) (some read)) (source read [])) = _
  rw [WholeClickLiveReadings.attachedHoleTies (contenders (1/2) [] none)]
  change SituatedNextMove.first (SituatedNextMove.ordered requestView s) (SituatedNextMove.holeTies requestView s) = _
  have order : SituatedNextMove.ordered requestView s = _ := orderedTrials (1/2) none _
  rw [order]
  have min : Action.attemptFill "initial" ∈ SituatedNextMove.holeTies requestView s := by
    rw [show s = contenders (1/2) ((none : Option ℚ).toList.map missEntry)
      (some ⟨seed,none,some read⟩) from rfl]
    have ties := trialTies seed read (1/2) none (.attemptFill "initial")
    dsimp only at ties
    rw [ties,trialHoleMenu]
    constructor
    · simp
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rfl
      · change score seed .attemptFill (read.attempt "initial") .attempt ≤
          score seed .attemptFill (read.attempt "other") .attempt
        rw [prior₁,prior₂]
        exact (scoreOrder _ (by norm_num) higher bounds.2).le
      · change score seed .attemptFill (read.attempt "initial") .attempt ≤
          score seed .attemptFill (read.attempt "another") .attempt
        rw [prior₁,prior₃]
      · rw [prior₁]
        exact (LifecycleStartChoice.floorBeatsStop (missSequence n)).le

  simp [SituatedNextMove.first,min]

private def postMiss (p : ℚ) (cur : Option LifecyclePreferenceTable.Readout) : SavedOn (Fin 3) :=
  contenders (LifecycleClick.update p .recordedMismatch) [missEntry p] cur

private theorem afterPlanAt (n : ℕ) (n₁ : 12 ≤ n) (n₂ : n ≤ 13)
    (p : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (ra : ∀ j, read.attempt j = LifecycleStartChoice.prior floor (missSequence (n+1))
      (postMiss p (some ⟨cheapCost,none,none⟩)) j) :
    let s := postMiss p (some ⟨cheapCost,none,some read⟩)
    ∃ ps hs, plan s requestView [] none (some (source read)) = .act (fallback n) ps hs := by
  intro s
  let value := startChance (missSequence (n+1))
  let failed := LifecycleClick.update p .recordedMismatch
  have mismatch : 0 ≤ failed ∧ failed ≤ 1/10 := by
    have nonneg := (LifecycleStartLearning.estimateBounds p lo (hi.trans (by norm_num)) .recordedMismatch).1
    refine ⟨nonneg,?_⟩
    unfold failed
    have den : 0 < (1/10 : ℚ) * p + (9/10) * (1-p) := by linarith
    have updated : LifecycleClick.update p .recordedMismatch =
        (1/10 : ℚ) * p / (1/10 * p + 9/10 * (1-p)) := by
      norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
        show ObservationValue.recordedMismatch ≠ .passingWitness by decide]
    rw [updated]
    rw [div_le_iff₀ den]
    linarith
  have prior₁ : read.attempt "initial" = failed := by
    rw [ra,LifecycleStartChoice.prior,if_neg (show ¬ LifecycleStartChoice.fresh
      (postMiss p (some ⟨cheapCost,none,none⟩)) "initial" = true from Bool.noConfusion)]
    rfl
  have prior₂ : read.attempt "other" = 1/4 := by
    rw [ra,LifecycleStartChoice.prior,if_neg (show ¬ LifecycleStartChoice.fresh
      (postMiss p (some ⟨cheapCost,none,none⟩)) "other" = true by
        simp [LifecycleStartChoice.fresh,LifecycleStartChoice.hasOwnResult,LifecycleStartChoice.namesResult,
          LifecycleStartLearning.recorded,postMiss,contenders,missEntry,LifecycleClick.evidence,
          trainer,typedRow,other,LifecycleStart.row])]
    rfl
  have prior₃ : read.attempt "another" = value := by
    rw [ra,LifecycleStartChoice.prior,if_pos (show LifecycleStartChoice.fresh
      (postMiss p (some ⟨cheapCost,none,none⟩)) "another" = true by
        simp [LifecycleStartChoice.fresh,LifecycleStartChoice.hasOwnResult,LifecycleStartChoice.namesResult,
          LifecycleStartLearning.recorded,postMiss,contenders,missEntry,LifecycleClick.evidence,
          trainer,typedRow,another,other,LifecycleStart.row])]
    rfl
  have bounds := startRange (n+1) (by omega) (by omega)
  let menu : Finset Action := {.attemptFill "initial",.attemptFill "other",.attemptFill "another",.stop}
  have holes : SituatedNextMove.holeMenu requestView s = menu := trialHoleMenu _ _ _
  have noRequests : SituatedFitRow.requests requestView s = ∅ := by
    ext x
    change x ∈ SituatedFitRow.requests requestView (contenders failed [missEntry p] _) ↔ _
    simp [SituatedFitRow.offered,(attemptMenu _ _ _).2.1]
  have work : fallback n ≠ .stop := by unfold fallback; split <;> decide
  refine onlyHoles s read (attemptMenu _ _ _).1 (trialExtra _ (some p) _) noRequests
    (attemptMenu _ _ _).2.2 (fallback n) work ?_
  change SituatedNextMove.first
    (SituatedNextMove.ordered requestView (attach (postMiss p (some ⟨cheapCost,none,none⟩)) (some read)))
    (SituatedChancesChoice.holeTies requestView []
      (attach (postMiss p (some ⟨cheapCost,none,none⟩)) (some read)) (source read [])) = _
  rw [WholeClickLiveReadings.attachedHoleTies]
  change SituatedNextMove.first (SituatedNextMove.ordered requestView s) (SituatedNextMove.holeTies requestView s) = _
  have order : SituatedNextMove.ordered requestView s = _ := orderedTrials failed (some p) _
  rw [order]
  let price : Action → EReal := fun act => match act with
    | .attemptFill j => score cheapCost .attemptFill (read.attempt j) .attempt
    | _ => score cheapCost .stop LifecycleFirstStep.Defaults.provisional.adequacy .returnToOperator
  have query (a : Action) : a ∈ SituatedNextMove.holeTies requestView s ↔
      a ∈ menu ∧ ∀ z ∈ menu, price a ≤ price z := by
    have ties := trialTies cheapCost read failed (some p) a
    change a ∈ SituatedNextMove.holeTies requestView s ↔
      a ∈ SituatedNextMove.holeMenu requestView s ∧
        ∀ z ∈ SituatedNextMove.holeMenu requestView s, price a ≤ price z at ties
    exact ties.trans (by rw [holes])
  have best : fallback n ∈ menu ∧ ∀ z ∈ menu, z ≠ fallback n → price (fallback n) < price z := by
    have low₁ : failed < value := lt_of_le_of_lt mismatch.2 (lt_of_lt_of_le (by norm_num) bounds.1)
    have low₂ : failed < (1/4 : ℚ) := mismatch.2.trans_lt (by norm_num)
    have q₀ : (1/5 : ℚ) ≤ 1/4 := by norm_num
    rcases (show n = 12 ∨ n = 13 by omega) with rfl | rfl
    · change _ ∈ menu ∧ _
      refine ⟨by simp [menu,fallback],?_⟩
      intro z hz ne
      simp only [menu,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · change score cheapCost .attemptFill (read.attempt "another") .attempt <
          score cheapCost .attemptFill (read.attempt "initial") .attempt
        rw [prior₃,prior₁]
        exact scoreOrder _ mismatch.1 low₁ bounds.2
      · change score cheapCost .attemptFill (read.attempt "another") .attempt <
          score cheapCost .attemptFill (read.attempt "other") .attempt
        rw [prior₃,prior₂]
        exact scoreOrder _ (by norm_num) LifecycleStartChoice.crossings.2.2.1 bounds.2
      · exact (ne rfl).elim
      · change score cheapCost .attemptFill (read.attempt "another") .attempt < _
        rw [prior₃]
        exact cheapStop _ bounds.1
    · refine ⟨by simp [menu,fallback],?_⟩
      intro z hz ne
      simp only [menu,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · change score cheapCost .attemptFill (read.attempt "other") .attempt <
          score cheapCost .attemptFill (read.attempt "initial") .attempt
        rw [prior₂,prior₁]
        exact scoreOrder _ mismatch.1 low₂ (by norm_num)
      · exact (ne rfl).elim
      · change score cheapCost .attemptFill (read.attempt "other") .attempt <
          score cheapCost .attemptFill (read.attempt "another") .attempt
        rw [prior₂,prior₃]
        exact scoreOrder _ (le_trans (by norm_num) bounds.1) LifecycleStartChoice.crossings.2.2.2.1 (by norm_num)
      · change score cheapCost .attemptFill (read.attempt "other") .attempt < _
        rw [prior₂]
        exact cheapStop _ q₀
  have sole : SituatedNextMove.holeTies requestView s = {fallback n} := by
    ext a
    rw [query,Finset.mem_singleton]
    constructor
    · rintro ⟨inMenu,lowest⟩
      by_contra different
      exact (best.2 a inMenu different).not_ge (lowest _ best.1)
    · intro eq
      subst a
      refine ⟨best.1,fun z hz => ?_⟩
      by_cases eq : z = fallback n
      · rw [eq]
      · exact (best.2 z hz eq).le
  rw [sole]
  interval_cases n <;> simp [SituatedNextMove.first,fallback]

/-- Two prefixes of one real click. In each, the training row fails
with a whole low-cost receipt. The thirteenth first miss leaves the
next fresh row ahead of the old one; the fourteenth reverses them. -/
private theorem firstTryExecution (n : ℕ) (n₁ : 12 ≤ n) (n₂ : n ≤ 13) :
    let result := click (startTrials n) trainingReply true
    (result.moves.take 2).map MoveOn.action = [.attemptFill "initial",fallback n] ∧
    (liveTablesAt (startTrials n) result 1 true).starts.counts = missSequence (n+1) := by
  dsimp only
  let i := startTrials n
  let old := contenders (1/2) [] none
  let t := firstTryHistory n
  let b := startChance (missSequence n)
  obtain ⟨read,projected,attempt⟩ := trialProjection old t n n₁ (by omega) (seedStartCounts n (by omega)) rfl
  let before := attach old (some read)
  obtain ⟨p,h,picked⟩ := firstPlanAt n n₁ n₂ read attempt
  have training : read.attempt "initial" = b := by
    rw [attempt,LifecycleStartChoice.prior,if_pos (show LifecycleStartChoice.fresh old "initial" = true by decide +kernel)]
    rfl
  let receipt : LifecycleCostLearning.Receipt := ⟨"threshold-first",.attemptFill,.whole .low⟩
  let m₀ := step before requestView (.attemptFill "initial")
    (trainingReply old requestView (.attemptFill "initial")) p h (some read.attempt)
  let m : MoveOn (Fin 3) := {m₀ with
    after := {m₀.after with current := old.current}
    receipt := some receipt}
  have raw : m₀.after = postMiss b before.current := by
    simpa only [m₀,step,trainingReply] using
      (show (step before requestView (.attemptFill "initial")
          (trainingReply before requestView (.attemptFill "initial")) [] [] (some read.attempt)).after =
          postMiss b before.current from measureLesson b read training)
  have after : m.after = postMiss b old.current :=
    congrArg (fun u : SavedOn (Fin 3) => {u with current := old.current}) raw
  let lesson : FirstReading := ⟨⟨("a","initial"),some receipt,.recordedMismatch⟩,b⟩
  have recorded : readFirst m = some lesson := by
    have first : LifecycleStartChoice.readFirst (startMove m) = some lesson.receipt := by
      unfold LifecycleStartChoice.readFirst startMove
      dsimp only
      rw [show m.action = .attemptFill "initial" from rfl]
      have pickedRow : before.mission.rows.find? (fun r => r.hole.id == "initial") = some (trainer (1/2)) := by
        change ([trainer (1/2),typedRow (1/4),{another with belief := some (1/2)}] : List LifecycleHoleRows.Row).find?
          (fun r => r.hole.id == "initial") = _
        rfl
      have fresh : LifecycleStartChoice.fresh before "initial" = true := by
        change LifecycleStartChoice.fresh (contenders (1/2) [] none) "initial" = true
        decide +kernel
      dsimp only
      rw [show m.before = before from rfl, show m.receipt = some receipt from rfl,
        pickedRow,fresh,after]
      rfl

    unfold readFirst
    rw [first,after]
    rfl
  have new : newWhole t.starts lesson.receipt := by
    refine ⟨?_,receipt,rfl,?_,rfl,rfl⟩
    · change ("a","initial") ∉ (firstTryHistory n).starts.seen
      rcases (show n = 12 ∨ n = 13 by omega) with rfl | rfl <;> decide +kernel
    · change "threshold-first" ∉ (firstTryHistory n).starts.used
      rcases (show n = 12 ∨ n = 13 by omega) with rfl | rfl <;> decide +kernel
  have matched : lesson.prior = firstPrior t.starts := by
    change startChance (missSequence n) = startChance t.starts.counts
    rw [seedStartCounts n (by omega)]
  let t' := replayLive t [m]
  have updated : t'.starts.counts = missSequence (n+1) :=
    missReplay n n₂ m lesson recorded rfl matched new
  let tab := LifecycleCostLearning.update i.costs receipt
  let book := m.learn i.preferences
  have cost : tab.counts = cheapCost := rfl
  have preference : LifecyclePreferenceTable.project tab.counts book = ⟨cheapCost,none,none⟩ := by
    rw [cost]
    have observed : m.outcome = some .recordedMismatch := by
      unfold MoveOn.outcome
      rw [show m.action = .attemptFill "initial" from rfl,after]
      rfl
    unfold book MoveOn.learn
    rw [observed]
    change LifecyclePreferenceTable.project cheapCost
      (LifecyclePreferenceTable.observe i.preferences (some receipt) true false
        (some (some .recordedMismatch,.low))) = _
    simp [receipt,LifecycleCostLearning.Receipt.level,
      LifecyclePreferenceTable.project,LifecyclePreferenceTable.observe,i,startTrials,requestInput,
      LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,LifecycleGuardedPreference.update]
  let next := postMiss b (some ⟨cheapCost,none,none⟩)
  obtain ⟨read',projected',attempt'⟩ := trialProjection next t' (n+1) (by omega) (by omega) updated rfl
  have bounds := startRange n n₁ (by omega)
  obtain ⟨ps,hs,picked'⟩ := afterPlanAt n n₁ n₂ b (le_trans (by norm_num) bounds.1) bounds.2 read' attempt'
  have boundary : afterReceipt m.after tab book = next := by
    unfold afterReceipt
    change {m.after with current := some (LifecyclePreferenceTable.project tab.counts book)} = _
    rw [after,preference]
    rfl
  have executed : ∃ tail, (click i trainingReply true).moves = m :: tail ∧
      (tail.take 1).map MoveOn.action = [fallback n] := by
    rw [click,trialReady,complete]
    change ∃ tail, (drive trainingReply 4 old requestView [] i.frame i.costs i.preferences i.fuel (some t)).moves =
      m :: tail ∧ (tail.take 1).map MoveOn.action = [fallback n]
    rw [drive]
    dsimp only
    have picked₀ : plan before requestView [] none (some (source read)) = .act (.attemptFill "initial") p h := picked
    rw [projected,fromAttach,show i.fuel = none from rfl,Option.map_some,
      show reviewerNamed (some t) = false from rfl,reviewedUnmarked,picked₀]
    change ∃ tail, m :: (drive trainingReply 3
      (afterReceipt m.after tab book) requestView []
      i.frame tab book none (some t')).moves = m :: tail ∧
      (tail.take 1).map MoveOn.action = [fallback n]
    rw [boundary,drive]
    dsimp only
    have picked₁ : plan (attach next (some read')) requestView [] none (some (source read')) =
        .act (fallback n) ps hs := picked'
    rw [projected',fromAttach,Option.map_some,
      show reviewerNamed (some t') = false from rfl,reviewedUnmarked,picked₁]
    have other : fallback n ≠ .attemptFill "initial" := by interval_cases n <;> decide
    have col : LifecycleCostLearning.column (fallback n) = some .attemptFill := by
      unfold fallback
      split <;> rfl
    refine ⟨_,rfl,?_⟩
    simp [i,startTrials,WholeClick.measure,col,other,
      LifecycleCostLearning.Receipt.level,step,performed,unprojectAfter]
  obtain ⟨tail,moves,action⟩ := executed
  constructor
  · change ((click i trainingReply true).moves.take 2).map MoveOn.action = _
    rw [moves]
    change .attemptFill "initial" :: (tail.take 1).map MoveOn.action = _
    rw [action]
  · change (liveTablesAt i (click i trainingReply true) 1 true).starts.counts = _
    simp only [liveTablesAt,if_true,moves]
    exact updated

theorem firstTryNextAction (n : ℕ) (n₁ : 12 ≤ n) (n₂ : n ≤ 13) :
    ((click (startTrials n) trainingReply true).moves.take 2).map MoveOn.action =
      [.attemptFill "initial",fallback n] :=
  (firstTryExecution n n₁ n₂).1


/-- At the near history the second move tries the other fresh row. At
the threshold it tries the row whose own record is a quarter. -/
theorem firstTryPair :
    ((click (startTrials 12) trainingReply true).moves.take 2).map MoveOn.action =
      [.attemptFill "initial",.attemptFill "another"] ∧
    ((click (startTrials 13) trainingReply true).moves.take 2).map MoveOn.action =
      [.attemptFill "initial",.attemptFill "other"] :=
  ⟨firstTryNextAction 12 (by decide) (by decide),firstTryNextAction 13 (by decide) (by decide)⟩

/-- The measured first moves in the pair leave these two next-row readings. -/
theorem firstTryPairReadings :
    firstPrior (liveTablesAt (startTrials 12) (click (startTrials 12) trainingReply true) 1 true).starts = 251/1000 ∧
    firstPrior (liveTablesAt (startTrials 13) (click (startTrials 13) trainingReply true) 1 true).starts = 242/1000 := by
  constructor
  · unfold firstPrior
    rw [(firstTryExecution 12 (by decide) (by decide)).2]
    exact LifecycleStartChoice.quarterReadings.1
  · unfold firstPrior
    rw [(firstTryExecution 13 (by decide) (by decide)).2]
    exact LifecycleStartChoice.quarterReadings.2

end FirstTries

#print axioms requestPicked
#print axioms requestRun
#print axioms oneRequest
#print axioms requestFinish
#print axioms requestOwed
#print axioms answeredAfter
#print axioms answeredReceipt
#print axioms quietReceipt
#print axioms carriedRequest
#print axioms carriedCover
#print axioms carriedOpeningReading
#print axioms carriedState
#print axioms allOpen
#print axioms trainedReady
#print axioms trainedJudgments
#print axioms trainedHeld
#print axioms trainedMenu
#print axioms trainedCatalogue
#print axioms trainedPlain
#print axioms trainedStarts
#print axioms trainedWinners
#print axioms carriedNextAction
#print axioms carriedRequestPair
#print axioms missReplay
#print axioms firstMissAtCheckpoint
#print axioms firstMissCrossing
#print axioms attemptMenu
#print axioms trialExtra
#print axioms onlyHoles
#print axioms orderedTrials
#print axioms scoreOrder
#print axioms cheapStop
#print axioms trialReady
#print axioms seedStartCounts
#print axioms measureLesson
#print axioms trialProjection
#print axioms startRange
#print axioms trialTies
#print axioms trialHoleMenu
#print axioms firstPlanAt
#print axioms afterPlanAt
#print axioms firstTryNextAction
#print axioms firstTryPair

end
end DarkTower.WarMachine.WholeClickLearningExamples
