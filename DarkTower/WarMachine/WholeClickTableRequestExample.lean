import DarkTower.WarMachine.WholeClickTableRequestThreshold
import DarkTower.WarMachine.WholeClickSplit
import DarkTower.WarMachine.WholeClickLearningProofs
import DarkTower.WarMachine.WholeClickLiveReadings
import DarkTower.WarMachine.LifecycleRequestChoice

/-! A constructed request lesson produced by the click itself. -/
namespace DarkTower.WarMachine.WholeClickTables.ClickExample

open WholeClick
open WholeClick.SplitExample (startInput firstClick firstTrace initialMove firstNote fit rowList reply)
open LifecycleSplit.Example.Refusal (listedStart view onList conditions narrowPattern)
open LifecycleRequestTable (Outcome)
open scoped Classical
noncomputable section

section RequestThreshold

open LifecycleRequestTable.Example (mission)
open SituatedFitRow.Example (catalogue)
open SituatedPlanFuel.Example (h4 ra rb)

open LifecycleFirstFit.Example (input alt other)
open SituatedFitRow.Example (mixed)
open SelectionRunRecord (run selected dispose)
open SelectionMissionField.Example (a b e)

def requestInput (n : ℕ) : ClickInputOn (Fin 3) where
  raw := WholeClick.SplitExample.freshRaw
  text _ := input.text
  saved id := if id = "a" then some mission else none
  view _ := requestView
  fact _ := 0
  patterns _ := [alt]
  tables := requestHistory n

private theorem requestOpen : LifecycleClick.delivered mission = false := by
  simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleRequestTable.Example.mission,
    mixed,LifecycleFirstFit.Example.two,other,LifecycleStart.row,
    LifecycleRequestTable.Example.named,LifecycleRequestTable.Example.ask,LifecycleFirstFit.Example.mission,
    LifecycleFirstFit.Example.ctx0,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff]

private theorem requestField (n : ℕ) : (requestInput n).fed = WholeClick.SplitExample.freshRaw := by
  change WholeClickDelivered.feedOn (requestInput n).saved WholeClick.SplitExample.freshRaw = _
  unfold WholeClickDelivered.feedOn
  congr 1
  · simp [requestInput,WholeClick.SplitExample.freshRaw,WholeClick.SplitExample.mission,
      WholeClick.Example.raw,SelectionMissionField.Example.row,a,b,e,SelectionMissionField.Row.id,
      WholeClickDelivered.markOn,requestOpen]
  · funext id
    dsimp only [requestInput]
    split <;> rfl
  · funext id
    dsimp only [requestInput]
    split <;> rfl

theorem requestClean (n : ℕ) : invalidSavedBelief (requestInput n) = none := by
  have invariant : WholeClickBeliefCheck.saved mission = true := by
    rw [WholeClickBeliefCheck.saved]
    norm_num [mission,mixed,LifecycleFirstFit.Example.two,other,LifecycleStart.row,
      LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
      WholeClickBeliefCheck.row,WholeClickBeliefCheck.entry,WholeClickBeliefCheck.probability]
  unfold invalidSavedBelief
  simp [requestInput,WholeClick.SplitExample.freshRaw,
    WholeClick.SplitExample.mission,WholeClick.Example.raw,SelectionMissionField.Example.row,
    a,b,e,SelectionMissionField.Row.id,invariant]

/-- The scored field actually dispatches the constructed request
fixture. Its saved fit and table remain the input of the opening plan. -/
theorem requestReady (n : ℕ) :
    WholeClick.admittedDecision (requestInput n) true = .work (run WholeClick.SplitExample.freshRaw) 1
      WholeClick.SplitExample.mission input mission requestView
      (openingPlan (requestInput n) mission requestView [alt] true) [alt] := by
  have found : lookup (requestInput n) 1 = some WholeClick.SplitExample.mission := by
    simp [lookup,requestField,WholeClick.SplitExample.disposed]
    rfl
  have notSet : a.kind ≠ .set [] := by decide
  have refresh : LifecycleClick.refresh input mission = mission := by
    apply LifecycleClick.refreshSame
    intro r hr
    simp only [LifecycleRequestTable.Example.mission,mixed,LifecycleFirstFit.Example.two,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl,rfl⟩
  rw [admittedDecisionClean _ (requestClean n)]
  unfold WholeClick.decide
  dsimp only
  simp only [requestField,WholeClick.SplitExample.pickedFirst,found]
  rw [dif_neg (show WholeClick.SplitExample.mission.kind ≠ .set [] from notSet)]
  change (if input.text.source ≠ input.text.source ∨ input.text.contentHash ≠ input.text.source.sha256
    then _ else _) = _
  rw [if_neg (show ¬ (input.text.source ≠ input.text.source ∨
    input.text.contentHash ≠ input.text.source.sha256) from not_or.mpr ⟨not_not_intro rfl,not_not_intro rfl⟩)]
  simp only [WholeClick.working,
    show (requestInput n).costs.seen = ∅ from rfl,
    show (requestInput n).preferences.lower.history.isEmpty = true from rfl,true_and,if_true]
  rw [WholeClick.clearChancesClean _ (by rfl)]
  change (if (LifecycleClick.refresh input mission).mission.entry.id ≠ "a" then _ else _) = _
  rw [refresh]
  rfl

private theorem requestCatalogue (read : LifecyclePreferenceTable.ChanceReadout)
    (same : ∀ i, read.attempt i = LifecycleClick.prior mission (.attemptFill i)) :
    SituatedMove.catalogue requestView (attach mission (some read)) [alt] = .inr catalogue := by
  let state := attach mission (some read)
  let k := SituatedMove.name alt
  have menu : LifecycleClick.actions requestView state = {ra,rb,.stop} :=
    (WholeClickLiveReadings.attachedActions _ _ _ same).trans LifecycleRequestChoice.OrderedExample.menu
  have unique (j : SituatedMove.Name) (here : j ∈ SituatedMove.names requestView state) : j = k := by
    rcases j with ⟨id,p⟩
    rw [SituatedMove.needed,menu] at here
    simpa [ra,rb,k,SituatedMove.name,alt,LifecycleFirstFit.Example.pattern] using here
  have there : k ∈ SituatedMove.names requestView state := by
    rw [SituatedMove.needed,WholeClickLiveReadings.attachedActions _ _ _ same]
    exact LifecycleRequestTable.Example.offers.2
  have one : SituatedMove.names requestView state = [k] := by
    have nd : (SituatedMove.names requestView state).Nodup := by
      rw [SituatedMove.names,List.nodup_reverse]
      exact List.nodup_dedup _
    cases e : SituatedMove.names requestView state with
    | nil => simp [e] at there
    | cons h rest =>
      have named : h ∈ SituatedMove.names requestView state := by
        rw [e]
        exact List.mem_cons_self
      have same := unique h named
      subst h
      simp only [e,List.nodup_cons] at nd
      cases rest with
      | nil => rfl
      | cons j js =>
        have same := unique j (e.symm ▸ (List.mem_cons_of_mem k (List.mem_cons_self)))
        exact (nd.1 (by rw [← same]; exact List.mem_cons_self)).elim
  have holds : LifecycleClick.heldFit requestView mission "initial" alt "Separate jobs" := by
    have known : LifecycleClick.listedPattern requestView "initial" alt := by
      exact ⟨rfl,rfl,by simp [requestView,SituatedFitRow.Example.view,LifecycleClick.key,
        LifecycleClick.samples]⟩
    refine ⟨known,⟨alt.judge,.fits,some ∅,?_,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · simp [LifecycleRequestTable.Example.mission,mixed]
    · simp [LifecycleClick.refused,LifecycleRequestTable.Example.mission,mixed]
  have covers : LifecycleClick.missing mission "initial" alt = ∅ := by
    change (({2} : Finset (Fin 3)) \ LifecycleClick.finish mission) \ {2} = ∅
    exact Finset.sdiff_eq_empty_iff_subset.mpr Finset.sdiff_subset
  have matchesFit : SituatedMove.matchesFit requestView state k alt :=
    ⟨rfl,⟨"Separate jobs",holds,covers⟩,LifecycleStart.row input,
      LifecycleRequestChoice.OrderedExample.eligible⟩
  change SituatedMove.catalogue requestView state [alt] = .inr catalogue
  rw [SituatedMove.catalogue,one]
  simp only [SituatedMove.scan,List.find?_cons,SituatedMove.test,decide_eq_true matchesFit]
  rfl

private theorem requestPlain (read : LifecyclePreferenceTable.ChanceReadout) :
    SituatedNextMove.extra requestView (attach mission (some read)) = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  change r ∈ [LifecycleStart.row input,other] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  refine ⟨rfl,?_⟩
  intro worker
  obtain ⟨q,typed⟩ := worker.1.2.2.2.1
  rcases hr with rfl | rfl
  · cases typed
  · cases typed

private theorem openingRequestWinners (n : ℕ) (read : LifecyclePreferenceTable.ChanceReadout)
    (projected : reading mission (some (requestHistory n)) = some read) :
    SituatedChancesChoice.winners requestView catalogue (attach mission (some read)) (source read catalogue) h4 =
      LifecycleRequestChoice.winners requestView catalogue mission h4 (requestHistory n).requests := by
  let before := attach mission (some read)
  have readBefore : reading before (some (requestHistory n)) = some read :=
    (readingAttach mission (some read) _).trans projected
  have nonempty : SituatedFitRow.requests requestView mission ≠ ∅ := by
    change LifecycleRequestChoice.OrderedExample.requests ≠ ∅
    rw [LifecycleRequestChoice.OrderedExample.requestList]
    simp
  have offers : LifecycleClick.actions requestView before = LifecycleClick.actions requestView mission :=
    WholeClickLiveReadings.attachedActions _ _ _ (requestPriorSame n read projected)
  have requested : SituatedFitRow.requests requestView before ≠ ∅ := by
    rw [SituatedFitRow.requests,offers]
    exact nonempty
  have h := WholeClickLiveReadings.projectedRequests (requestHistory n) before catalogue requestView
    read h4 readBefore rfl rfl (fun i => (attachedPrior mission read i).symm) (requestPlain read) requested
  exact h.trans (WholeClickLiveReadings.requestsIgnoreCarrier (requestHistory n).requests
    mission catalogue requestView read h4 nonempty (requestPriorSame n read projected))

private theorem openingRequest (n : ℕ) (reply : ReplyOn (Fin 3)) (chosen : LifecycleClick.Action)
    (read : LifecyclePreferenceTable.ChanceReadout)
    (projection : reading mission (some (requestHistory n)) = some read)
    (wins : LifecycleRequestChoice.winners requestView catalogue mission h4 (requestHistory n).requests =
      {some chosen}) (offered : chosen ∈ LifecycleClick.actions requestView mission)
    (work : chosen ≠ .stop) :
    ((click (requestInput n) reply true).moves.head?).map MoveOn.action = some chosen := by
  have choice := (openingRequestWinners n read projection).trans wins
  obtain ⟨p,h,picked⟩ := WholeClickLiveReadings.openingWinner (requestInput n) mission requestView
    [alt] catalogue read chosen rfl rfl projection (requestCatalogue read (requestPriorSame n read projection)) requestOpen choice
    (by rw [WholeClickLiveReadings.attachedActions _ _ _ (requestPriorSame n read projection)]; exact offered) work
  exact firstLearningMove (requestInput n) reply (run WholeClick.SplitExample.freshRaw)
    1 WholeClick.SplitExample.mission input mission requestView [alt] chosen p h (requestReady n) picked

/-- On the constructed field, the whole click asks after four
prior partial replies and types its saved fit after five. -/
theorem wholeRequestThreshold (reply : ReplyOn (Fin 3)) :
    ((click (requestInput 4) reply true).moves.head?).map MoveOn.action = some rb ∧
    ((click (requestInput 5) reply true).moves.head?).map MoveOn.action = some ra := by
  obtain ⟨four, projectedFour⟩ := requestReading 4 (by decide)
  obtain ⟨five, projectedFive⟩ := requestReading 5 (by decide)
  exact ⟨openingRequest 4 reply rb four projectedFour LifecycleRequestChoice.OrderedExample.near.2.1
    LifecycleRequestTable.Example.offers.1 (by decide),
    openingRequest 5 reply ra five projectedFive LifecycleRequestChoice.OrderedExample.changes.2.1
      LifecycleRequestTable.Example.offers.2 (by decide)⟩

end RequestThreshold

end
end DarkTower.WarMachine.WholeClickTables.ClickExample
