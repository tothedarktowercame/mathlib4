import DarkTower.WarMachine.WholeClickDelivered

/-! A passing click followed by a previously failed mission. The second
mission was waiting for the first one. The example uses its own earlier
failed fill and the first click's actual store and measured receipts.
The optional wait between decisions is a measured stop, not a stand-in
for a verdict. The two comparisons are about preference and cost together. -/
namespace DarkTower.WarMachine.WholeClickLearning
open SelectionRunRecord SelectionSurvivors SelectionGOverCascades SelectionLiveInputs
open SelectionLumped (I)
open WholeClick.Example (x q bad raw input3 replies)
open WholeClickDelivered.Example
open WholeClickDelivered.Example.Measured (label respond runPart)
open SelectionMissionField.Example (a b e)
open LifecyclePreferenceTable
open CTauClassPreference (EndingClass)
open DarkTower.AIF.Carriers CascadeEFE
open scoped Classical
noncomputable section

def failed := LifecycleClick.click (LifecycleClick.seen xd) (LifecycleClick.first xd q) bad

def start : WholeClick.ClickInput :=
  {first4 with
    saved := Function.update first4.saved "d" (some failed)
    frame := some (label "a" (.whole .low))
    clickId := some "first"}

def following := WholeClick.carryTo start (respond x) none (some "second")

theorem failure : SelectionFeasibility.readings failed = [.recordedMismatch] ∧
    LifecycleClick.prior failed (.attemptFill "initial") = 1/10 ∧
    LifecycleClick.delivered failed = false ∧ WholeClickDelivered.pending failed = true := by
  rw [failed,bad,(LifecycleClick.run_failed_fill xd q).1]
  refine ⟨rfl,rfl,?_,rfl⟩
  simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]

theorem beforeAccount : dispose start.fed = .ok before := by
  have rows : start.fed.roster = raw4.roster := by
    simp [start,WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,
      WholeClickDelivered.markOn,first4,WholeClick.Example.i₁,input3,raw4,raw,
      show d.id = "d" from rfl,show a.id = "a" from rfl,show e.id = "e" from rfl,
      show b.id = "b" from rfl,failure.2.2.1]
  unfold dispose
  rw [rows]
  exact waiting

theorem firstChoice : selected (run start.fed) = some 1 := by
  let r := start.fed
  have pair := pairSingle r before (by decide +kernel) rfl rfl
  apply selectSingle r before (SelectionFeasibility.focusWins (3/5) le_rfl (by norm_num))
      beforeAccount (by decide +kernel) ((SelectionFeasibility.stops _).1) rfl rfl rfl
      pair (costBefore _ pair) (List.cons_ne_nil _ _)
  intro j
  simpa only [SelectionMissionReading.priorQ,SelectionExplanation.Example.G,
    SelectionBenefitRequired.Example.G] using scoreSingle r before "a" "x"
    R1ThreeAxesWitness.uniform rfl rfl rfl (by decide +kernel) pair rfl rfl rfl
    (by rw [SelectionMissionReading.priorQ]; norm_num)
    (by rw [SelectionMissionReading.priorQ]; norm_num) j

theorem first : WholeClick.click start (respond x) = .work (run start.fed) "a"
    (.act (.fitRow "initial") [] []) (runPart x LifecycleCostLearning.initial "a" (.whole .low)) := by
  have h := freshAt start a (respond x) firstChoice
    (by simp [WholeClick.lookup,WholeClickDelivered.ready,WholeClickDelivered.readyFed,
      show (WholeClickDelivered.readyOn start).raw = start.fed from rfl,beforeAccount]; rfl)
    (by decide) rfl rfl rfl rfl rfl
  change WholeClick.click (WholeClickDelivered.readyOn start) (respond x) = _ at h
  have eq : WholeClick.decide (WholeClickDelivered.readyOn start) = WholeClick.decide start := by
    unfold WholeClick.decide
    rw [WholeClickDelivered.readyFed]
    simp only [WholeClick.lookup,WholeClickDelivered.readyFed]
    rfl
  unfold WholeClick.click at h
  rw [eq] at h
  exact h

theorem firstSaved : following.saved "a" = some (LifecycleClick.second x q) ∧
    following.saved "d" = some failed := by
  have t := WholeClickDelivered.Example.Measured.twoMoves x LifecycleCostLearning.initial "a" (.whole .low)
  dsimp only at t
  change WholeClick.store' start (respond x) "a" = _ ∧ WholeClick.store' start (respond x) "d" = _
  constructor
  · rw [WholeClick.store',first,WholeClick.storeAt,WholeClick.closeStore,show WholeClick.plannedLength = 4 from rfl,
      List.take_of_length_le (by rw [t.1]; decide),if_pos (by rw [t.1]; decide),t.2.2.2.2]
    have hs := WholeClick.savedLast (respond x) 4 (WholeClickDelivered.Example.Measured.opening x LifecycleCostLearning.initial)
      (LifecycleClick.seen x) start.saved "a" [] (some (label "a" (.whole .low))) LifecycleCostLearning.initial
    change WholeClick.saveMoves start.saved "a" (runPart x LifecycleCostLearning.initial "a" (.whole .low)).moves = _ at hs
    let m := runPart x LifecycleCostLearning.initial "a" (.whole .low)
    have ne : m.moves.isEmpty = false := by cases h : m.moves <;> simp [m,h] at t ⊢
    rw [hs]
    change (if m.moves.isEmpty then start.saved else Function.update start.saved "a"
      (some (WholeClick.persisted m.last))) "a" = _
    rw [if_neg (by simp [ne]),Function.update_self]
    exact congrArg some t.2.2.2.1
  · rw [WholeClick.others_untouched start (respond x) "d" (by intro a; rw [first]; simp [WholeClick.ClickRecordOn.kind])]
    simp [start]

def pass : LifecycleCostLearning.Receipt := ⟨"a/attempt",.attemptFill,.whole .low⟩
def afterPass := closeClick (observe (WholeClickDelivered.Example.Measured.beforeAttempt initial "a") (some pass) true false (some (some .passingWitness,.low)))
  (some "first") (some .focused)

def wait : LifecycleCostLearning.Receipt := ⟨"between",.stop,.whole .low⟩
def pause : WholeClick.Trace :=
  WholeClick.drive replies 1 WholeClick.Example.tried (LifecycleClick.seen x) []
    (some (fun _ _ _ => ("between",.whole .low))) following.costs following.preferences

/-- A measured wait between the decisions, at the end of a separate
hole comparison. The other mission's store is left alone. -/
theorem waitReading : pause.moves = [] ∧ pause.wait = some wait ∧
    pause.ending = .returned WholeClick.Example.reason := by
  rw [pause,WholeClick.drive,WholeClick.Example.failedPlan]
  exact ⟨rfl,rfl,rfl⟩

def withWait := {following with
  preferences := pause.learnWait following.preferences
  costs := pause.costs following.costs}

theorem learned : following.preferences.upper.counts = afterPass.upper.counts ∧
    following.preferences.lower.counts = afterPass.lower.counts ∧
    following.preferences.lower.history = afterPass.lower.history ∧
    following.preferences.upper.history = afterPass.upper.history ∧
    following.preferences.lower.seen = afterPass.lower.seen := by
  unfold following WholeClick.carryTo WholeClick.machineAt
  rw [first]
  have t := WholeClickDelivered.Example.Measured.twoMoves x LifecycleCostLearning.initial "a" (.whole .low)
  dsimp only at t
  rw [WholeClick.finalPreferences _ _ _ (by simp [WholeClick.ClickRecordOn.closedAt,t.1,WholeClick.plannedLength])]
  have h := (LifecycleClick.run_two x q).2.2.2.2.2.2
  have d : LifecycleClick.delivered (runPart x LifecycleCostLearning.initial "a" (.whole .low)).last = true := by
    rw [← show LifecycleClick.delivered (WholeClick.persisted (runPart x LifecycleCostLearning.initial "a" (.whole .low)).last) =
         LifecycleClick.delivered (runPart x LifecycleCostLearning.initial "a" (.whole .low)).last from rfl,t.2.2.2.1,h]
  simp only [WholeClick.ClickRecordOn.endingClass,WholeClick.TraceOn.endingClass,d,if_true,
    WholeClick.TraceOn.learnWait,t.2.2.2.2]
  have moves := WholeClickDelivered.Example.Measured.twoMovesAt x LifecycleCostLearning.initial "a"
    (.whole .low) initial (LifecycleClick.liveHalf _ (by
      simp [project,WholeClickDelivered.Example.Measured.beforeAttempt,WholeClickDelivered.Example.Measured.beforeFit,
        observe,initial,LifecycleGuardedPreference.ready,LifecycleCostLearning.Receipt.level]))
  dsimp only at moves
  rw [show start.preferences = initial from rfl,moves.2.2.2.2.2 .low rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open LifecycleGuardedPreference Provisional
open LifecyclePreferenceLearning (upper)
open SelectionFeasibility (forecast forecastOne forecastNonneg endings)
open WholeClick (ClickInput)

theorem classRead : following.fed.C =
    LifecyclePreferenceLearning.preference (LifecyclePreferenceLearning.add upper .focused) := by
  change selectionC following.preferences = _
  unfold selectionC
  rw [learned.2.2.2.1]
  change upperC following.preferences = _
  unfold upperC
  rw [learned.1]
  have key : .focused ∉ selection.guarded := by simp [selection,settings]
  have h := learnedStep selection (seed selection) ⟨.focused,key⟩
  rw [starting] at h
  change LifecyclePreferenceLearning.preference (weights selection (learn selection (seed selection) .focused)) = _
  exact congrArg LifecyclePreferenceLearning.preference h

/-- One observed delivery raises the focused count. The guarded weight
stays fixed. This is the actual preference supplied to the second click. -/
theorem failedPrice (c : Fin 1 → ProbabilityKernel Unit EndingClass)
    (hc : c = following.fed.C) :
    ∃ g, SelectionFeasibility.score c (2/11) (5/7) .focused true 1 = some (.ok g) ∧
      -Real.log ((c 0).mass () .notYetEvaluated) < g := by
  let P := forecast (2/11) (5/7) .focused true
  let M := (c 0).mass ()
  have pos (x) : 0 < M x := by rw [show M = (c 0).mass () from rfl,hc]; exact (WholeClick.currentPreference following).2 x
  have act (x : EndingClass) : M x =
      (10 * SelectionFeasibility.mass x + if x = .focused then 1 else 0) / 11 := by
    rw [show M = (c 0).mass () from rfl,hc,classRead]
    change LifecyclePreferenceLearning.mass (LifecyclePreferenceLearning.add upper .focused) x = _
    rw [LifecyclePreferenceLearning.mass,LifecyclePreferenceLearning.one,LifecyclePreferenceLearning.next,
      LifecyclePreferenceLearning.upperStart.1]
    norm_num [upper,LifecyclePreferenceLearning.start,LifecyclePreferenceLearning.strength]
  let z := (9/11:ℝ)
  let d := z * Real.log (z / M .stopTheLine) - z + M .stopTheLine
  have lower (x : EndingClass) : P x - M x + (if x = .stopTheLine then d else 0) ≤ klTerm (P x) (M x) := by
    by_cases h : x = .stopTheLine
    · subst x
      have m : P .stopTheLine = z := by
        norm_num [P,forecast,SelectionFeasibility.mix,SelectionLumped.predictMass,z]
        simp
      rw [m,if_pos rfl,klTerm,if_neg (by norm_num [z])]
      unfold d
      linarith
    rw [if_neg h,add_zero,klTerm]
    have v := pos x
    by_cases zero : P x = 0
    · simp [zero,v.le]
    have hp : 0 < P x := lt_of_le_of_ne (forecastNonneg (by norm_num) (by norm_num) _ _ x) (Ne.symm zero)
    have l := Real.log_le_sub_one_of_pos (div_pos v hp)
    rw [Real.log_div v.ne' hp.ne'] at l
    have mul := mul_le_mul_of_nonneg_left l hp.le
    rw [mul_sub (P x) (M x / P x) 1,mul_one,mul_div_cancel₀ _ zero] at mul
    rw [if_neg zero,Real.log_div zero v.ne']
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,show ∑ x, P x = 1 from forecastOne _ _ _ _,
    show ∑ x, M x = 1 from kernel_sum _ _,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  refine ⟨(∑ x, klTerm (P x) (M x)) - 1/4,?_,?_⟩
  · simp only [SelectionFeasibility.score,SelectionLumped.evaluate,SelectionLumped.termsOf,Option.map_some,
      SelectionLumped.assess]
    rw [if_pos (show ∀ x, forecast (2/11) (5/7) .focused true x ≠ 0 → 0 < (c 0).mass () x from fun x _ => pos x)]
    norm_num [P,M]
  change -Real.log (M .notYetEvaluated) < _
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64/(669/10))
  rw [Real.log_div (by norm_num) (by norm_num), show (64:ℝ) = 2^6 by norm_num,Real.log_pow] at a
  have upper := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2453/300)/2^3)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at upper
  rw [act]
  unfold d at H
  rw [act] at H
  norm_num [z,SelectionFeasibility.mass,SelectionFeasibility.nowhere,SelectionFeasibility.scale,
    SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,
    CTauClassPreference.terminalPreference] at H a upper ⊢
  simp at H ⊢
  rw [show (300:ℝ)/223/11 = (2453/300)⁻¹ by norm_num,Real.log_inv]
  rw [show (9:ℝ)/11/(30/223/11) = 669/10 by norm_num] at H
  linarith [Real.log_two_gt_d9]

theorem outside (id : String) (ha : id ≠ "a") (hd : id ≠ "d") :
    following.saved id = none := by
  change WholeClick.store' start (respond x) id = _
  rw [WholeClick.others_untouched start (respond x) id (by
    intro a; rw [first]; simp [WholeClick.ClickRecordOn.kind,Ne.symm ha])]
  simp [start,hd,show first4.saved = fun _ => none from rfl]

theorem secondAccount : dispose following.fed = .ok after := by
  have rows : following.fed.roster = (WholeClickDelivered.ready next).raw.roster := by
    rw [released.1]
    have h := firstSaved
    simp [WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      show following.raw = raw4 from rfl,raw4,raw,show d.id = "d" from rfl,
      show a.id = "a" from rfl,show e.id = "e" from rfl,show b.id = "b" from rfl,
      h.1,h.2,outside "b" (by decide) (by decide),outside "e" (by decide) (by decide),finishedA,failure.2.2.1,(LifecycleClick.run_two x q).2.2.2.2.2.2]
  unfold dispose
  rw [rows]
  exact released.2

theorem secondChoice : selected (run following.fed) = none := by
  let r := following.fed
  let m := menu r after
  have pair := pairSingle r after (by decide +kernel) rfl rfl
  have len : N m = 1 := by simpa [N,m] using congrArg List.length pair
  have stoppage : SelectionRunRecord.stop r after = .ok (-Real.log ((r.C 0).mass () .notYetEvaluated)) := by
    rw [SelectionRunRecord.stop,SelectionLiveInputs.stopOne,if_pos ((WholeClick.currentPreference following).2 _)]
  obtain ⟨g,good,loses⟩ := failedPrice r.C rfl
  have scores (j : I m) : SelectionCascadeTrial.score (expand m) j = some (.ok g) := by
    have pending : obs r "d" = [true] := by
      unfold obs
      rw [show r.roster = [d,e,finishedA,b] from by
        have h := firstSaved
        simp [r,WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
          show following.raw = raw4 from rfl,raw4,raw,show d.id = "d" from rfl,show a.id = "a" from rfl,
          show e.id = "e" from rfl,show b.id = "b" from rfl,finishedA,h.1,h.2,
          outside "b" (by decide) (by decide),outside "e" (by decide) (by decide),
          failure.2.2.1,(LifecycleClick.run_two x q).2.2.2.2.2.2]]
      rw [show [d,e,finishedA,b].find? (·.id == "d") = some d from rfl]
      simp [reports,own,show r.records = [] from rfl,show d.id = "d" from rfl,SelectionRunRecord.names,show d.kind = .single "w" from rfl,
        show r.pending "d" = true from by simp [r,WholeClick.ClickInputOn.fed,WholeClickDelivered.feedOn,firstSaved.2,failure.2.2.2]]
    let v := DarkTower.AIF.SlowUpdate.update R1ThreeAxesWitness.uniform
      R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num)
    have read : m.reading ("d",.inl "w") = some v :=
      SelectionMissionEvidence.singlePending _ _ _ _ _ pending rfl rfl
    rw [singleScoreAt r after "d" "w" v read rfl (by decide +kernel) pair rfl rfl j]
    change SelectionFeasibility.score _ (SelectionFeasibility.fromSave (following.saved "d")).val _ _ _ _ = _
    rw [firstSaved.2,show (SelectionFeasibility.fromSave (some failed)).val = 2/11 from by
      change SelectionFeasibility.chance (SelectionFeasibility.belief (SelectionFeasibility.readings failed)) = _
      rw [failure.1,SelectionFeasibility.mismatch],SelectionMissionReading.pendingQ]
    exact good
  have h := SelectionRunRecord.FeasibilityExample.outcomeAt r after secondAccount
    (by decide +kernel) stoppage (by
      rw [SelectionSurvivors.work,show (pairs (menu r after)).length = 1 from len]
      decide +kernel)
    (List.cons_ne_nil _ _) (by change N m ≠ 0; omega) (fun _ => g) scores
  rcases h with ⟨_,eq⟩|⟨_,lt,_⟩|⟨i,j,ne,_⟩
  · exact eq
  · exact (loses.not_gt lt).elim
  · exact (ne (Fin.ext (by have a := i.isLt; have b := j.isLt; change i.val < N m at a; change j.val < N m at b; omega))).elim

theorem waitFed : withWait.fed = following.fed := by
  have up : withWait.preferences.upper = following.preferences.upper := by
    change (pause.learnWait following.preferences).upper = _
    unfold WholeClick.TraceOn.learnWait
    rw [waitReading.2.2]
    exact moveKeepsUpper _ _ _ _ _
  unfold WholeClick.ClickInputOn.fed selectionC upperC
  rw [up]
  rfl

theorem second : WholeClick.click following replies = .noMission (run following.fed) ∧
    WholeClick.click withWait replies = .noMission (run withWait.fed) := by
  exact ⟨(WholeClick.noMission _ _ secondChoice).1,(WholeClick.noMission _ _ (by rw [waitFed]; exact secondChoice)).1⟩

local instance : Nonempty LifecycleTurnModel.SliceObservation := ⟨(none,.low)⟩

/-- The measured stop goes into the waiting cell. The upper reading
is unchanged. There is no new observation about d's feasibility. -/
theorem waitCount :
    withWait.preferences.lower.history = following.preferences.lower.history ++
      [("between",(none,.low),false,drift B withWait.preferences.lower.counts)] ∧
    withWait.saved = following.saved := by
  refine ⟨?_,rfl⟩
  change (pause.learnWait following.preferences).lower.history = _
  unfold WholeClick.TraceOn.learnWait
  rw [waitReading.2.1,waitReading.2.2]
  have unseen : wait.id ∉ following.preferences.lower.seen := by
    rw [learned.2.2.2.2]
    simp [afterPass,closeClick,observe,pass,wait,WholeClickDelivered.Example.Measured.beforeAttempt,
      WholeClickDelivered.Example.Measured.beforeFit,initial,ready,LifecycleCostLearning.Receipt.level,update]
  have step := observed following.preferences wait .low none false true unseen rfl
  have clear : (none,LifecycleTurn.CostBucket.low) ∉ B.guarded := by simp [B,moves,settings]
  simp only [clear,decide_false] at step
  unfold withWait
  simp only [WholeClick.TraceOn.learnWait,waitReading.2.2,waitReading.2.1]
  exact step.2.1

theorem nextReadings :
    following.fed.C = selectionC following.preferences ∧
    withWait.fed.C = following.fed.C ∧
    (WholeClick.working following failed).current =
      some (project following.costs.counts following.preferences) ∧
    (WholeClick.working withWait failed).current =
      some (project withWait.costs.counts withWait.preferences) := by
  refine ⟨rfl,congrArg SelectionRunRecord.Raw.C waitFed,WholeClick.workingPreference _ _ ?_,WholeClick.workingPreference _ _ ?_⟩
  · rw [learned.2.2.1]
    simp [afterPass,closeClick,observe,pass,WholeClickDelivered.Example.Measured.beforeAttempt,
      WholeClickDelivered.Example.Measured.beforeFit,initial,ready,LifecycleCostLearning.Receipt.level,update]
  · change (pause.learnWait following.preferences).lower.history.all _ = false
    unfold WholeClick.TraceOn.learnWait
    rw [waitReading.2.1,waitReading.2.2]
    have seen := learned.2.2.2.2
    simp [observe,wait,seen,learned.2.2.1,LifecycleGuardedPreference.update,afterPass,closeClick,pass,
      WholeClickDelivered.Example.Measured.beforeAttempt,WholeClickDelivered.Example.Measured.beforeFit,
      initial,ready,LifecycleCostLearning.Receipt.level]

end
end DarkTower.WarMachine.WholeClickLearning
