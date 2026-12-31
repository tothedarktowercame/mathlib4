import DarkTower.WarMachine.SelectionFeasibilityCore
import DarkTower.WarMachine.WholeClick

/-!
The saved trail supplies one reading per fill. The whole click does not yet
pass this probability to the run. There is no reset on retyping or a text
change, no reading from the split ledger alone and no saved return. Duplicate
fills count twice. The reading must ultimately rest on distinct attempts.
-/
namespace DarkTower.WarMachine.SelectionFeasibility
open DarkTower.AIF.Carriers DarkTower.AIF.SlowUpdate
open CTauClassPreference CascadeEFE SelectionLumped
open LifecycleTurn (ObservationValue instrumentLikelihood)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

def readings {V : Type} [Fintype V] [DecidableEq V] (s : LifecycleClick.SavedOn V) :=
  s.trail.filterMap fun
    | .fill _ o _ _ _ => some o.value
    | _ => none

def read {V : Type} [Fintype V] [DecidableEq V] (s : LifecycleClick.SavedOn V) :=
  belief (readings s)

namespace Example
open WholeClick.Example
theorem saved : readings tried = [.recordedMismatch] ∧ chance (read tried) = 2/11 := by
  have h : readings tried = [.recordedMismatch] := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  exact ⟨h,by rw [read,h,mismatch]⟩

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
end Example
end
end DarkTower.WarMachine.SelectionFeasibility
