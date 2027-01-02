import DarkTower.WarMachine.WholeClickDelivered
import DarkTower.WarMachine.WholeClickSplit
import DarkTower.WarMachine.WholeClickSkim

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
  have h := freshAt start a (respond x) rfl firstChoice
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
  rw [pause,WholeClick.driveStepDefault,WholeClick.Example.failedPlan]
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
  dsimp only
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

/-- The measured stop records a guarded wait. The upper reading
is unchanged. There is no new observation about d's feasibility. -/
theorem waitCount :
    withWait.preferences.lower.history = following.preferences.lower.history ++
      [("between",(none,.low),true,drift B withWait.preferences.lower.counts)] ∧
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
  have clear : (none,LifecycleTurn.CostBucket.low) ∈ B.guarded := by simp [B,moves,settings]
  simp only [clear,decide_true] at step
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

namespace DarkTower.WarMachine.WholeClickLearning.Audit
open WholeClick LifecyclePreferenceTable
open LifecycleTurn (ObservationValue)
open LifecycleClick (EntryOn VerdictOn evidence seen)
open WholeClick.Example (x q bad tried attemptFit)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The single-entry case has the same reading as the old last-entry
rule, including a rejected reply following an older fill. -/
theorem singleEntry (m : MoveOn V) (e : EntryOn V)
    (trail : m.after.trail = m.before.trail ++ [e]) :
    m.outcome = match m.action, m.after.trail.getLast? with
      | .attemptFill _, some (.fill _ o ..) => some o.value
      | _, _ => none := by
  simp [MoveOn.outcome,trail]
  rfl

/-- A measured verdict uses its own receipt exactly once, including a
guarded failure. The separate judgment supplies no second observation. -/
theorem counted (m : MoveOn V) (id : String) (o : ObservationValue)
    (action : m.action = .attemptFill id)
    (receipt : m.receipt = some ⟨"trial",.attemptFill,.whole .high⟩)
    (result : m.outcome = some o) :
    let b := m.learn initial
    b.lower.history.map (fun e => (e.1,e.2.1,e.2.2.1)) =
      [("trial",(some o,.high),o == .recordedMismatch)] ∧
    failures b = (if o = .recordedMismatch then 1 else 0) ∧
    passes b = (if o = .passingWitness then 1 else 0) ∧
    "trial" ∈ b.lower.seen ∧ m.learn b = b := by
  let r : LifecycleCostLearning.Receipt := ⟨"trial",.attemptFill,.whole .high⟩
  have eq (b : Book) : m.learn b = observe b (some r) true false (some (some o,.high)) := by
    simp only [MoveOn.learn,action,receipt,result]
    rfl
  dsimp only
  rw [eq,eq,moveOnce]
  cases o <;> simp [observe,r,initial,LifecycleGuardedPreference.ready,
    LifecycleGuardedPreference.update,LifecycleCostLearning.Receipt.level,failures,passes,seenCount,
    LifecycleGuardedPreference.Provisional.B,LifecycleGuardedPreference.Provisional.moves,
    LifecycleGuardedPreference.settings]

def bid : VerdictOn Unit := .withReading bad 0 (evidence .recordedMismatch)

theorem auditMiss :
    let t := drive (fun _ _ _ => bid) 1 (LifecycleClick.first x q) (seen x) []
      (some (fun _ _ _ => ("trial",.whole .high)))
    let b := t.learnAt initial 1
    t.receipts = [⟨"trial",.attemptFill,.whole .high⟩] ∧
    t.last.trail = (LifecycleClick.first x q).trail ++ [.fill q (evidence .recordedMismatch) (1/2) (1/10),
      .partRefuted ⟨0,evidence .recordedMismatch,some .noStandingSplit,none,[],[],[],[],[],[],[],[]⟩] ∧
    b.lower.history.map (fun e => (e.1,e.2.1,e.2.2.1)) =
      [("trial",(some .recordedMismatch,.high),true)] ∧
    failures b = 1 ∧ "trial" ∈ b.lower.seen ∧ t.learnAt b 1 = b := by
  intro t b
  let m : Move := {step (LifecycleClick.first x q) (seen x) (.attemptFill "initial") bid with
    receipt := some ⟨"trial",.attemptFill,.whole .high⟩}
  have ok : m.after = LifecycleSplit.Refuted.recorded tried "initial" 0 (evidence .recordedMismatch) := by
    change LifecycleClick.apply _ _ _ _ = _
    rw [bid,bad,LifecycleClick.apply]
    have h : LifecycleClick.apply (seen x) (LifecycleClick.first x q) (.attemptFill "initial") bad = tried := by
      rw [tried,LifecycleClick.click,(LifecycleClick.run_two x q).2.2.2.2.1.1]
    rw [bad] at h
    rw [h,show LifecycleClick.failedAttempt tried "initial" = true from by
      rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
      rfl]
    rfl
  have trail : m.after.trail = m.before.trail ++ [.fill q (evidence .recordedMismatch) (1/2) (1/10),
      .partRefuted ⟨0,evidence .recordedMismatch,some .noStandingSplit,none,[],[],[],[],[],[],[],[]⟩] := by
    rw [ok,tried,bad,(LifecycleClick.run_failed_fill x q).1,show m.before = LifecycleClick.first x q from rfl,
      (LifecycleClick.run_two x q).2.1]
    rfl
  have result : m.outcome = some .recordedMismatch := by
    simp [MoveOn.outcome,show MoveOn.action m = .attemptFill "initial" from rfl,trail]
    rfl
  have h := counted m "initial" .recordedMismatch rfl rfl result
  dsimp only at h
  have cell : (m.learn initial).lower.history.map (fun e => (e.1,e.2.1,e.2.2.1)) =
      [("trial",(some .recordedMismatch,.high),true)] := h.1
  have one : failures (m.learn initial) = 1 := by simpa using h.2.1
  have facts : t.moves = [m] ∧ t.last.trail = m.after.trail ∧ t.wait = none ∧
      (t.ending = .delivered ∨ t.ending = .lengthReached 1) := by
    unfold t
    rw [driveStepDefault,attemptFit]
    simp only [driveZero,Option.any_some,Option.elim_some,
      show (measure (some (fun _ _ _ => ("trial",.whole .high))) (LifecycleClick.first x q)
        (seen x) (.attemptFill "initial")) = some ⟨"trial",.attemptFill,.whole .high⟩ from rfl,
      LifecycleCostLearning.Receipt.level,Option.isNone_some,Bool.false_eq_true,if_false]
    refine ⟨rfl,rfl,trivial,?_⟩
    split <;> simp [Ending.advance]
  have read (a : Book) : t.learnAt a 1 = m.learn a := by
    rcases facts.2.2.2 with done|done <;> simp [TraceOn.learnAt,TraceOn.learnWait,facts.1,done]
  have first : b = m.learn initial := read initial
  refine ⟨by rw [TraceOn.receipts,facts.1,facts.2.2.1]; rfl, facts.2.1.trans trail,?_,?_,?_,?_⟩
  · rw [first]; exact cell
  · rw [first]; exact one
  · rw [first]; exact h.2.2.2.1
  · rw [read,first]; exact h.2.2.2.2

theorem rejected :
    let m : Move := {step tried (seen x) (.attemptFill "initial") bad with
      receipt := some ⟨"trial",.attemptFill,.whole .high⟩}
    m.before.trail.getLast? = some (.fill q (evidence .recordedMismatch) (1/2) (1/10)) ∧
    m.after.trail = m.before.trail ++ [.rejected (.attemptFill "initial") .reusedRevision
      (.fill q (evidence .recordedMismatch))] ∧
    m.outcome = none ∧ (m.learn initial).lower.history = [] ∧
    "trial" ∈ (m.learn initial).lower.seen := by
  dsimp only
  have r := LifecycleClick.repeatFill (seen x) tried "initial" q (evidence .recordedMismatch) [] rfl (by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl)
  have old : tried.trail.getLast? = some (.fill q (evidence .recordedMismatch) (1/2) (1/10)) := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  simp [step,SituatedMove.step,bad,r,old,MoveOn.outcome,MoveOn.learn,observe,initial,
    LifecycleGuardedPreference.ready,LifecycleCostLearning.Receipt.level]

def review : LifecycleClick.FillReview :=
  ⟨some ("The witness was overlooked",some (evidence .passingWitness)),none⟩

theorem replacement :
    let m : Move := {step (LifecycleClick.first x q) (seen x) (.attemptFill "initial")
      (.fill q (evidence .recordedMismatch) [] (some review)) with
      receipt := some ⟨"trial",.attemptFill,.whole .high⟩}
    m.outcome = some .passingWitness ∧ passes (m.learn initial) = 1 ∧
    failures (m.learn initial) = 0 ∧ m.learn (m.learn initial) = m.learn initial := by
  intro m
  have outcome : m.outcome = some .passingWitness := by
    unfold m MoveOn.outcome step SituatedMove.step
    simp only [(LifecycleClick.run_two x q).2.1,LifecycleClick.apply]
    simp [LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleClick.writeFill,evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleClick.validReview,LifecycleClick.finalVerdict,review,
      LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill]
  have h := counted m "initial" .passingWitness rfl rfl outcome
  exact ⟨outcome,h.2.2.1,h.2.1,h.2.2.2.2⟩

end
end DarkTower.WarMachine.WholeClickLearning.Audit

namespace DarkTower.WarMachine.WholeClickLearning.Audit
open WholeClick LifecyclePreferenceTable
open LifecycleClick hiding answer
open LifecycleSplit LifecycleSplit.Refuted
open LifecycleTurn LifecycleFirstStep.Defaults
open WholeClick.SplitExample (tryB partB partA passedA proofReply endMark proposedTrail)
open WholeClick.SplitExample.Continue
open LifecycleSplit.Example (a b reading)
open LifecycleSplit.Example.Refusal (answer offeredDraft parent)
open scoped Classical
noncomputable section

def mismatch := {evidence .recordedMismatch with holeId := "B",artifactRevision := "worker-B"}
def diagnosis := {evidence .recordedMismatch with holeId := "B",artifactRevision := "judge-B"}
def attempt : VerdictOn Bool := .fill partB.statement mismatch
def written := apply v firstA tryB attempt

theorem failedPart :
    written = writeFill firstA {child proofReply partB with belief := some (2/3)}
      (.fill partB.statement mismatch (18/19) (2/3)) := by
  simp [finalTrail,trails.2,trails.1,proposedTrail,endMark,written,tryB,apply,prior,firstACurrent,writeFill,attempt,
    firstFill.1,firstFill.2.2.2,entriesNow,child,partA,partB,a,b,passedA,LifecycleHoleContext.fill,
    canFill,LifecycleHoleRows.Available,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
    JudgeIndependent,mismatch,evidence,LifecycleTurn.Examples.obs,Part.posterior,reading,update,
    provisional,LifecycleTurn.Examples.instrument,repeatedRevision]
  norm_num

theorem approved :
    let m : MoveOn Bool := {step firstA v tryB (.withReading attempt 0 diagnosis) with
      receipt := some ⟨"trial",.attemptFill,.whole .high⟩}
    let book := m.learn LifecyclePreferenceTable.initial
    (m.after.trail.getLast?.map fun e => match e with
      | .partRefuted n => n.reason.isNone
      | _ => false) = some true ∧
    m.outcome = some .recordedMismatch ∧
    book.lower.history.map (fun e => (e.1,e.2.1,e.2.2.1)) =
      [("trial",(some .recordedMismatch,.high),true)] ∧
    failures book = 1 ∧ "trial" ∈ book.lower.seen ∧ m.learn book = book := by
  intro m book
  have work : failedAttempt written "B" = true := by
    rw [failedPart]
    simp [writeFill,failedAttempt,mismatch]
    rfl
  have next : m.after = recorded written "B" 0 diagnosis := by
    change apply v firstA tryB (.withReading attempt 0 diagnosis) = _
    rw [tryB,attempt,apply]
    change (if failedAttempt written "B" then _ else _) = _
    rw [if_pos work]
    rfl
  have law : written.trail = firstA.trail ++ [.fill partB.statement mismatch (18/19) (2/3)] := by
    rw [failedPart]
    rfl
  have result : m.outcome = some .recordedMismatch := by
    obtain ⟨n,h,_,_⟩ := writtenNote written "B" 0 diagnosis
    simp [MoveOn.outcome,show MoveOn.action m = .attemptFill "B" from rfl, next,h,law,
      show m.before = firstA from rfl,mismatch]
    rfl
  have counts := counted m "B" .recordedMismatch rfl rfl result
  dsimp only at counts
  refine ⟨?_,result,counts.1,counts.2.1,counts.2.2.2.1,counts.2.2.2.2⟩
  let e : LifecycleSplit.Entry Bool := ⟨{shut with current := none},proofReply,true,[partA.posterior,partB.posterior],false⟩
  have splits : written.splits = [e] := by
    rw [failedPart]
    exact firstFill.2.2.2.trans entriesNow
  have ok : refusal written e diagnosis = none := by
    have rows : written.mission.rows = [passedA,{child proofReply partB with belief := some (2/3)}] := by
      rw [failedPart,writeFill,firstFill.1]
      rfl
    have openB : ¬settled written {child proofReply partB with belief := some (2/3)} := by
      simp [settled,rows,show written.mission.wantOf = installedNew.mission.wantOf from by rw [failedPart];exact firstFill.2.1,
        show written.mission.stated.holds = ∅ from by rw [failedPart];exact firstFill.2.2.1,
        readyParts.2.1,readyParts.2.2.1,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecyclePlanBoundary.freeCredit,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,
        passedA,child,partA,partB,a,b,LifecycleHoleContext.fill,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row]
    have openRow : openPart written e "B" :=
      ⟨partB,by simp [e,proofReply,answer,partB],rfl,_,by rw [rows];simp,rfl,rfl,openB⟩
    unfold refusal
    simp only [show diagnosis.holeId = "B" from rfl,openRow,not_true_eq_false,if_false]
    simp [standing,rows,splits,e,absent,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
      passedA,child,partA,partB,a,b,LifecycleHoleContext.fill,diagnosis,JudgeIndependent,usedReading,
      repeatedRevision,law,finalTrail,trails.2,trails.1,proposedTrail,endMark,mismatch,evidence,
      LifecycleSplit.Example.ballot,reading,LifecycleTurn.Examples.obs,provisional]
    rintro _ _ _ _ _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp
  rw [next,recorded,if_neg (by decide : ¬diagnosis.holeId ≠ "B"),splits]
  simp [retire,write,ok]

end
end DarkTower.WarMachine.WholeClickLearning.Audit

namespace DarkTower.WarMachine.WholeClickLearning.Skim
open SelectionRunRecord
open SelectionFeasibility (forecast forecastOne forecastNonneg score nowhere scale)
open CTauClassPreference (EndingClass)
open DarkTower.AIF.Carriers CascadeEFE
open scoped Classical
noncomputable section

/-- The comparison printed with the note uses the same present best as the bid. -/
theorem offerNumbers {V : Type} [Fintype V] [DecidableEq V]
    (i : WholeClick.ClickInputOn V) (a : Account) (ts : Finset R20Step.Target)
    (t : R20Step.Target) (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (read : WholeClickSkim.Reader V) :
    let m := menu i.fed a
    let ask := ((WholeClickSkim.offer i a ts t row pin h).take read).1
    let n := ask.note
    ask.best = SelectionSkim.best (SelectionSkim.cost m m.feasible) (SelectionSkim.stopAt m) ∧
    n.price = SelectionSkim.r n.before * n.ifYes + (1 - SelectionSkim.r n.before) * n.ifNo ∧
    (n.price < ask.best ↔ SelectionSkim.price m m.feasible t < ask.best) := by
  have H := WholeClick.skimNumbers i a t row pin h (read (WholeClickSkim.request i row pin h))
  exact ⟨rfl,H.2.2.2.2.1,H.2.2.2.2.2⟩

/-- Keep the one failed mission and use the book after one focused delivery. -/
def live := {WholeClickSkim.Example.start with preferences := following.preferences}
abbrev current := menu live.fed WholeClickSkim.Example.field

theorem liveMass :
    (current.C 0).mass () .stopTheLine = 30/2453 ∧
    (current.C 0).mass () .notYetEvaluated = 300/2453 := by
  have act (x : EndingClass) : (current.C 0).mass () x =
      (10 * SelectionFeasibility.mass x + if x = .focused then 1 else 0) / 11 := by
    rw [show current.C = following.fed.C from rfl,classRead]
    change LifecyclePreferenceLearning.mass
      (LifecyclePreferenceLearning.add LifecyclePreferenceLearning.upper .focused) x = _
    rw [LifecyclePreferenceLearning.mass,LifecyclePreferenceLearning.one,LifecyclePreferenceLearning.next,
      LifecyclePreferenceLearning.upperStart.1]
    norm_num [LifecyclePreferenceLearning.upper,LifecyclePreferenceLearning.start,LifecyclePreferenceLearning.strength]
  rw [act,act]
  norm_num [SelectionFeasibility.mass,nowhere,scale,SelectionBenefitScore.pref,
    CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,CTauClassPreference.terminalPreference]
  constructor <;> simp <;> norm_num

theorem stopShift : SelectionSkim.stopAt current = Real.log (2453/300) ∧
    SelectionFeasibility.stop < SelectionSkim.stopAt current := by
  unfold SelectionSkim.stopAt
  rw [liveMass.2,← Real.log_inv,show (300/2453:ℝ)⁻¹ = 2453/300 by norm_num]
  refine ⟨rfl,?_⟩
  unfold SelectionFeasibility.stop
  exact Real.log_lt_log (by norm_num [nowhere]) (by norm_num [nowhere])

theorem twicePrice : SelectionSkim.stopAt current <
    SelectionLumped.value (score current.C (2/83) (5/7) .focused true 1) := by
  let P := forecast (2/83) (5/7) .focused true
  let M := (current.C 0).mass ()
  have pos (x) : 0 < M x := (WholeClick.currentPreference live).2 x
  let z := (81/83:ℝ)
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
    rw [if_neg h,add_zero]
    exact klTerm_lower (forecastNonneg (by norm_num) (by norm_num) _ _ x) (pos x).le (fun _ => pos x)
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,show ∑ x, P x = 1 from forecastOne _ _ _ _,
    show ∑ x, M x = 1 from kernel_sum _ _,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  rw [SelectionSkim.admissibleFor current pos,stopShift.1]
  simp only [SelectionLumped.value,Option.bind_some,Except.toOption,Option.getD_some,Nat.cast_one,one_mul]
  change Real.log (2453/300) < (∑ x, klTerm (P x) (M x)) - 1/4
  have lo := Real.log_lt_log (by norm_num : (0:ℝ) < 2^6)
    (by norm_num : (2:ℝ)^6 < (81/83)/(30/2453))
  have hi := Real.log_lt_log (by norm_num : (0:ℝ) < 2453/300)
    (by norm_num : (2453:ℝ)/300 < 2^4)
  rw [Real.log_pow] at lo hi
  unfold d M at H
  rw [liveMass.1] at H
  norm_num [z] at H lo hi
  linarith [Real.log_two_gt_d9]

theorem priceNo :
    SelectionSkim.best (SelectionSkim.cost current (SelectionSkim.step current.feasible 1 .no))
      (SelectionSkim.stopAt current) = SelectionSkim.stopAt current := by
  have prior : (current.feasible 1).val = 2/11 := WholeClickSkim.Example.prior
  have no : (SelectionSkim.step current.feasible 1 .no 1).val = 2/83 := by
    norm_num [SelectionSkim.step,SelectionSkim.move,SelectionSkim.after,prior]
  rw [WholeClickSkim.Example.one current _ WholeClickSkim.Example.first 1
    WholeClickSkim.Example.single WholeClickSkim.Example.point,
    show SelectionLumped.label current WholeClickSkim.Example.first = some (5/7,.focused,true,1) from
      WholeClickSkim.Example.key,no]
  exact min_eq_left twicePrice.le

theorem noteDiff :
    let n := WholeClick.skimNote live WholeClickSkim.Example.field 1 SelectionMissionField.Example.a
      SelectionMissionField.Example.pin (by decide) WholeClick.SkimExample.reply
    n.before = 2/11 ∧ n.ifNo = SelectionSkim.stopAt current ∧ n.ifNo = Real.log (2453/300) ∧
    SelectionFeasibility.stop < n.ifNo := by
  have H := WholeClick.skimNumbers live WholeClickSkim.Example.field 1 SelectionMissionField.Example.a
    SelectionMissionField.Example.pin (by decide) WholeClick.SkimExample.reply
  have e := H.2.2.1.trans priceNo
  exact ⟨H.1.trans WholeClickSkim.Example.prior,e,e.trans stopShift.1,stopShift.2.trans_eq e.symm⟩

end
end DarkTower.WarMachine.WholeClickLearning.Skim

namespace DarkTower.WarMachine.WholeClickLearning.Wait
open WholeClick.Example (x q replies reason typeStep fitStep firstSteps)
open LifecyclePreferenceTable
open LifecycleCostLearning (Receipt)
open scoped Classical
noncomputable section

/-- An actual measured stop on the failed row, with the initial tables. -/
def quiet : WholeClick.Trace :=
  WholeClick.drive replies 1 WholeClick.Example.tried (LifecycleClick.seen x) []
    (some (fun _ _ _ => ("between",.whole .low))) LifecycleCostLearning.initial initial

def book := quiet.learnWait initial
def costs := quiet.costs LifecycleCostLearning.initial
def reading := project costs.counts book

theorem cheapWait :
    quiet.moves = [] ∧ quiet.wait = some wait ∧ quiet.ending = .returned reason ∧
    costs = LifecycleCostLearning.update LifecycleCostLearning.initial wait ∧
    book = observe initial (some wait) false true (some (none,.low)) ∧
    wait.id ∈ book.lower.seen ∧ waits book = 1 ∧ book.lower.counts = initial.lower.counts ∧
    reading = ⟨costs.counts,none,none⟩ := by
  have fresh : wait.id ∉ initial.lower.seen := by simp [initial,LifecycleGuardedPreference.ready]
  have entry := waitEntry initial wait .low fresh rfl
  have only := waitsOnly [some wait] costs.counts
  have eq : quiet.moves = [] ∧ quiet.wait = some wait ∧ quiet.ending = .returned reason := by
    rw [quiet,WholeClick.driveStepDefault,WholeClick.Example.failedPlan]
    exact ⟨rfl,rfl,rfl⟩
  have measured : costs = LifecycleCostLearning.update LifecycleCostLearning.initial wait := by
    simp [costs,WholeClick.TraceOn.costs,WholeClick.TraceOn.receipts,eq.1,eq.2.1,LifecycleCostLearning.carry]
  have saved : book = observe initial (some wait) false true (some (none,.low)) := by
    simp [book,WholeClick.TraceOn.learnWait,eq.2.2,eq.2.1,wait,Receipt.level]
  refine ⟨eq.1,eq.2.1,eq.2.2,measured,saved,?_,?_,?_,?_⟩
  · rw [saved]; exact entry.1
  · rw [saved]; exact entry.2.2.2
  · rw [saved]; exact entry.2.2.1
  · rw [reading,saved]; exact only.2.2.2

theorem costShift :
    LifecycleCostLearning.extra (LifecycleCostLearning.forecast costs.counts .attemptFill) = Real.log 2 / 42 ∧
    LifecycleCostLearning.extra (LifecycleCostLearning.forecast costs.counts .stop) = 5 * Real.log 2 / 231 := by
  rw [cheapWait.2.2.2.1]
  change let c := LifecycleCostLearning.add LifecycleCostLearning.seed .stop .low
         LifecycleCostLearning.extra (LifecycleCostLearning.forecast c .attemptFill) = _ ∧
         LifecycleCostLearning.extra (LifecycleCostLearning.forecast c .stop) = _
  dsimp only
  constructor
  · rw [LifecycleCostLearning.otherColumn _ _ _ _ (by decide)]
    exact LifecycleCostLearning.Example.startExtra _
  · unfold LifecycleCostLearning.extra
    simp [LifecycleCostLearning.forecast,LifecycleCostLearning.add,LifecycleCostLearning.seed,
      LifecycleCostLearning.settings,LifecycleFirstStep.Defaults.provisional,
      LifecycleHoleAttemptCost.lowPoint, show Fintype.card LifecycleTurn.CostBucket = 4 by decide,
      show (Finset.univ : Finset LifecycleTurn.CostBucket) = {.low,.medium,.high,.overBudget} by decide]
    norm_num
    ring

theorem freshScores :
    let s := {LifecycleClick.first x q with current := some reading}
    let m : Finset LifecycleClick.Action := {.attemptFill "initial",.stop}
    LifecycleClick.holeScore s m ⟨.attemptFill "initial",Finset.mem_insert_self _ _⟩ =
      ↑(LifecycleFirstStep.typeG + Real.log 2 / 42) ∧
    LifecycleClick.holeScore s m ⟨.stop,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      ↑(LifecycleFirstStep.stopG + 5 * Real.log 2 / 231) ∧
    WholeClick.plan s (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act (.attemptFill "initial") [] [] := by
  have scores := LifecycleCostLearning.Example.scores costs
  rw [costShift.1,costShift.2] at scores
  have prior : LifecycleClick.prior {LifecycleClick.first x q with current := some reading}
      (.attemptFill "initial") = 1/2 := by rw [(LifecycleClick.run_two x q).2.1]; rfl
  dsimp only [LifecycleClick.holeScore]
  rw [prior,cheapWait.2.2.2.2.2.2.2.2]
  exact ⟨scores.1,scores.2.2,WholeClick.Example.attemptFitAtFor x _ _ rfl rfl⟩

/-- Prepared return after the two real fit and typing steps. This tests
the ending readers on the same trace, without assuming a choice to return. -/
def progress : WholeClick.Trace :=
  ⟨[fitStep,typeStep],typeStep.after,LifecycleClick.seen x,.returned reason,some .noList,[],none,none,false⟩

theorem typedReturn :
    progress.endingClass .focus = none ∧
    SelectionFeasibility.readings progress.saved = [.recordedMismatch] ∧
    SelectionFeasibility.chance (SelectionFeasibility.read progress.saved) = 2/11 := by
  have openRow : LifecycleClick.delivered progress.last = false := by
    change LifecycleClick.delivered typeStep.after = false
    rw [firstSteps.2,(LifecycleClick.run_two x q).2.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  have typed : progress.moves.any WholeClick.MoveOn.typed = true := by
    have step : WholeClick.MoveOn.typed typeStep = true := by
      unfold WholeClick.MoveOn.typed
      rw [show typeStep.action = .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) from rfl,
        firstSteps.2,(LifecycleClick.run_two x q).2.1]
      simp [LifecycleClick.state,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
    simp [progress,step]
  have noResult : progress.moves.any WholeClick.MoveOn.heldResult = false := by
    rfl
  have h := WholeClick.progressReturn progress .focus reason rfl openRow typed noResult
  have silent : SelectionFeasibility.readings progress.last = [] := by
    change SelectionFeasibility.readings typeStep.after = []
    rw [firstSteps.2,(LifecycleClick.run_two x q).2.1]
    rfl
  rw [silent] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [SelectionFeasibility.read,h.2.1]
  exact SelectionFeasibility.mismatch

end
end DarkTower.WarMachine.WholeClickLearning.Wait
