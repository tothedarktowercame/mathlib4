import DarkTower.WarMachine.SelectionFeasibilityCore
import DarkTower.WarMachine.WholeClickDelivered

namespace DarkTower.WarMachine.SelectionFeasibility
open DarkTower.AIF.Carriers DarkTower.AIF.SlowUpdate
open CTauClassPreference CascadeEFE SelectionLumped
open LifecycleTurn (ObservationValue instrumentLikelihood)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

namespace Example
open WholeClick.Example
theorem saved : readings tried = [.recordedMismatch] ∧ chance (read tried) = 2/11 := by
  have h : readings tried = [.recordedMismatch] := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  exact ⟨h,by rw [read,h,mismatch]⟩

theorem failedOnce :
    let s := LifecycleClick.appendReturn tried reason true
    WholeClick.store' i₁ misses "a" = some s ∧ readings s = [.recordedMismatch] ∧ chance (read s) = 2/11 := by
  exact ⟨repeatedReturn.1,by rw [returned,saved.1]; rfl,by rw [afterAttempt]; exact saved.2⟩

theorem reportOnce :
    WholeClick.store' i₁ WorkerReport.reply "a" = some WorkerReport.saved ∧
    readings WorkerReport.saved = [.recordedMismatch] ∧ chance (read WorkerReport.saved) = 2/11 := by
  have h : readings WorkerReport.saved = [.recordedMismatch] := by
    unfold WorkerReport.saved
    unfold WorkerReport.asked
    rw [WorkerReport.report.1,(LifecycleClick.run_two x q).2.1]
    rfl
  exact ⟨WorkerReport.whole.2.2.1,h,by rw [read,h,mismatch]⟩

theorem focusedAfterTyping :
    ∃ g, score preference (chance (read tried)) (5/7) .focused true 1 = some (.ok g) ∧ stop < g := by
  rw [read,saved.1]
  exact failedAny _ (by norm_num) _ (by decide)

/-- The selected policy in the click fixture really has the focused key. -/
theorem focusedKey (pending : String → Bool) (i : I m) :
    let next := SelectionRunRecord.menu {raw with pending := pending} account
    label next i = (next.reading ("a",.inl "x")).map fun b =>
      (SelectionR1.belowMass b,.focused,true,1) := by
  intro next
  have mem := List.get_mem (SelectionSurvivors.pairs m) i
  have h := List.mem_map_of_mem (f := fun z : Fin (SelectionRunRecord.cs account).length × R20Step.Target =>
    (z.1.val,z.2)) mem
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account WholeClick.Example.shape) ((SelectionSurvivors.pairs m).get i).1
  unfold label
  dsimp only
  rw [show next.policies ((SelectionSurvivors.pairs next).get i).1 = SelectionBenefitScore.policy from p,
    show ((SelectionSurvivors.pairs next).get i).2 = 1 from (Prod.mk.inj h).2]
  change (next.reading ("a",.inl "x")).bind (fun b =>
    SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready}
      .focused (SelectionR1.belowMass b)) = _
  cases next.reading ("a",.inl "x") with
  | none => rfl
  | some b => rw [Option.bind_some,SelectionLumped.Example.readyShape]; rfl

/-- The saved typing supplies one pending observation in this fixture. -/
theorem focusedReading (i : I m) :
    let r := {raw with pending := (· == "a")}
    let next := SelectionRunRecord.menu r account
    (LifecycleClick.judgments tried.trail).any (fun b => decide (b.observation.verdict = .adequate)) = true ∧
    label next i = some (5/7,.focused,true,1) := by
  intro r next
  constructor
  · rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  · have os : SelectionRunRecord.obs r "a" = [true] := by decide +kernel
    rw [focusedKey]
    change ((SelectionMissionEvidence.readFor r.store (SelectionRunRecord.obs r) r.A r.promised
      "a" (.single "x")).toOption.bind SelectionMissionReading.Read.belief).map (fun b =>
        (SelectionR1.belowMass b,EndingClass.focused,true,(1:ℕ))) = _
    rw [show r.A = R1ThreeAxesWitness.pendingReading from rfl,
      SelectionMissionEvidence.singlePending _ _ _ _ _ os rfl rfl,Option.map_some,
      SelectionMissionReading.pendingQ]

/-- The click's own final store supplies the feasibility reading. -/
theorem focusedRun (i : I m) :
    let next := SelectionRunRecord.menu {raw with pending := (· == "a")} account
    WholeClick.store' i₁ misses "a" = some (LifecycleClick.appendReturn tried reason true) ∧
    ∃ g, (label next i).bind (fun (q,e,b,n) => score preference (chance (read tried)) q e b n) =
      some (.ok g) ∧ stop < g := by
  intro next
  refine ⟨?_,?_⟩
  · exact repeatedReturn.1
  · rw [(focusedReading i).2,Option.bind_some]
    exact focusedAfterTyping

theorem comparison :
    ∃ a b, one (chance (read (LifecycleClick.resume x none))) = some (.ok a) ∧
      one (chance (read tried)) = some (.ok b) ∧ a < stop ∧ stop < b := by
  obtain ⟨a,ha,lo⟩ := freshWins
  obtain ⟨b,hb,hi⟩ := failedLoses
  exact ⟨a,b,ha,by rw [read,saved.1]; exact hb,lo,hi⟩

def decision (p : ℝ) (a : SelectionDecision.Alternative) :=
  choose (fun _ : Fin 1 => (some (3/5,.notYetEvaluated,true,1) : Key))
    (fun _ => one p) (fun _ => a) false stop none

theorem sole (a : SelectionDecision.Alternative) (p g : ℝ) (h : one p = some (.ok g)) :
    decision p a = if g < stop then .ok (.chosen a {0} {a} none) else .ok .stopEpoch := by
  by_cases lt : g < stop <;>
    simp [decision,SelectionLumped.choose,SelectionLumped.winners,h,classes,fault,value,Except.toOption,lt,SelectionDecision.drawAt,members]

theorem nextChoice (a : SelectionDecision.Alternative) :
    decision (chance (read (LifecycleClick.resume x none))) a = .ok (.chosen a {0} {a} none) ∧
    decision (chance (read tried)) a = .ok .stopEpoch := by
  obtain ⟨g,h,b,c,lo,hi⟩ := comparison
  rw [sole a _ _ b,sole a _ _ c,if_pos lo,if_neg hi.not_gt]
  exact ⟨rfl,rfl⟩
theorem failedNext (s : LifecycleClick.Saved) (h : readings s = [.recordedMismatch])
    (fed : (atSave s).fed = {pendingRaw with feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Unit) none}) (v : WholeClick.Reply) :
    WholeClick.click (atSave s) v = .noMission (SelectionRunRecord.run (atSave s).fed) ∧
    WholeClick.store' (atSave s) v = (atSave s).saved := by
  apply WholeClick.noMission
  rw [fed]
  obtain ⟨g,scoreEq,gt⟩ := focusedAfterTyping
  let r := {pendingRaw with feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Unit) none}
  refine (solePick r (show SelectionRunRecord.dispose r = .ok account from disposed3)
    (show SelectionRunRecord.failure raw account = none by decide +kernel) rfl cost3.le pairs3 g ?_).trans (if_neg gt.not_gt)
  intro j
  have q : chance (read tried) = (fromSave (some s)).val := by
    change chance (read tried) = chance (read s)
    rw [read,read,h,saved.1]
  rw [q] at scoreEq
  rw [← scoreEq,← pendingScore (fromSave (some s)) j]
  have e := List.get_mem (SelectionSurvivors.pairs m) j
  have mem := List.mem_map_of_mem (f := fun z : Fin (SelectionRunRecord.cs account).length × R20Step.Target =>
    (z.1.val,z.2)) e
  rw [pairs3,List.mem_singleton] at mem
  rw [scoredBy,scoredBy,chanceAt,chanceAt]
  have target : ((SelectionSurvivors.pairs m).get j).2 = 1 := (Prod.mk.inj mem).2
  rw [show ((SelectionSurvivors.pairs (SelectionRunRecord.menu {pendingRaw with feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Unit) none} account)).get j).2 = 1 from target,
    show ((SelectionSurvivors.pairs (SelectionRunRecord.menu {pendingRaw with feasible := fun _ => fromSave (some s)} account)).get j).2 = 1 from target]
  rfl

theorem failedAgain :
    let s := LifecycleClick.appendReturn tried reason true
    WholeClick.click (atSave s) misses = .noMission (SelectionRunRecord.run (atSave s).fed) ∧
    WholeClick.store' (atSave s) misses = (atSave s).saved := by
  apply failedNext _ failedOnce.2.1
  have openRow : LifecycleClick.delivered (LifecycleClick.appendReturn tried reason true) = false := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    simp [LifecycleClick.appendReturn,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  unfold atSave WholeClick.ClickInputOn.fed
  simp [input3,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,i₁,raw,pendingRaw,
    show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
    show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]; rfl
  · funext id; by_cases eq : id = "a" <;> simp [eq]

theorem reportAgain :
    WholeClick.click (atSave WorkerReport.saved) WorkerReport.reply = .noMission
      (SelectionRunRecord.run (atSave WorkerReport.saved).fed) ∧
    WholeClick.store' (atSave WorkerReport.saved) WorkerReport.reply = (atSave WorkerReport.saved).saved := by
  apply failedNext _ reportOnce.2.1
  have openRow : LifecycleClick.delivered WorkerReport.saved = false := by
    unfold WorkerReport.saved WorkerReport.asked
    rw [WorkerReport.report.1]
    simp [WholeClick.step,SituatedMove.step,LifecycleClick.apply,WorkerReport.question,WorkerReport.answer,LifecycleClick.appendPassive,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  unfold atSave WholeClick.ClickInputOn.fed
  simp [input3,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,i₁,raw,pendingRaw,
    show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
    show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
    unfold WorkerReport.saved WorkerReport.asked
    rw [WorkerReport.report.1,(LifecycleClick.run_two x q).2.1]; rfl
  · funext id; by_cases eq : id = "a" <;> simp [eq]

end Example
end
end DarkTower.WarMachine.SelectionFeasibility
