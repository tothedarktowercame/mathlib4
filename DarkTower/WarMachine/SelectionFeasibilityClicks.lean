import DarkTower.WarMachine.SelectionFeasibility

/-! Selection and return examples. Each next input uses the preceding
click's store. The two equal candidates use the existing draw at zero. -/
namespace DarkTower.WarMachine.SelectionFeasibility.Clicks
open SelectionRunRecord SelectionSurvivors SelectionLumped SelectionGOverCascades CascadeCoApplyG
open WholeClick WholeClick.Example
open SelectionMissionField.Example (pin)
open LifecycleClick (Saved SavedOn VerdictOn EntryOn Action)
open scoped Classical
noncomputable section

namespace Pair
open SelectionRunRecord.FeasibilityExample
open SelectionCascadeTrial (Admitted)
open DarkTower.AIF (Habit)

def bothFresh := {both with feasible := fun _ => fromSave (V := Unit) none, draw := some ⟨0⟩}
def start : ClickInput := {i₁ with raw := bothFresh}
abbrev m₂ := menu bothFresh pair

theorem length : N m₂ = 2 := by
  have e := congrArg List.length bothPairs
  rw [List.length_map] at e
  exact e
def ix (j : Fin 2) : I m₂ := ⟨j.val,j.isLt.trans_eq length.symm⟩
theorem index (i : I m₂) : ((pairs m₂).get i).2 = i.val + 1 := by
  have pairEq : (pairs m₂).map (fun u => (u.1.val,u.2)) = [(0,1),(0,2)] := bothPairs
  have e := congrArg (fun l => l[i.val]?) pairEq
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt] at e
  have bound : i.val < 2 := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 by omega with h|h <;> simp [h] at e ⊢ <;> exact e.2

theorem labelAt (r : Raw) (i : I m₂)
    (hr : r = {bothFresh with pending := r.pending, feasible := r.feasible})
    (q : ℝ) (read : ((menu r pair).reading (if i.val = 0 then "a" else "b",.inl "x")).map SelectionR1.belowMass = some q) :
    SelectionCascadeTrial.score (expand (menu r pair)) i = SelectionFeasibility.score preference
      (r.feasible (if i.val = 0 then "a" else "b")).val q .notYetEvaluated true 1 := by
  let m := menu r pair
  have pol := congrFun (SelectionRunRecord.Example.polEq pair pairShape) ((pairs m).get i).1
  have p : m.policies ((pairs m).get i).1 = SelectionBenefitScore.policy := by exact pol
  have t : ((pairs m).get i).2 = i.val+1 := by exact index i
  have shape' : SelectionLumped.shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated q =
      some (q,.notYetEvaluated,true,1) := by
    have e : firing SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} = {0} := by
      ext j; fin_cases j; decide
    simp [SelectionLumped.shape,e,SelectionBenefitScore.pat,SelectionBenefitScore.policy,interpret,mkPattern]
  rw [scoredBy,label,chanceAt]
  dsimp only
  rw [p,t,show m.C = preference from by rw [show m.C = r.C from rfl,hr]; rfl]
  have z : i.val < 2 := i.isLt.trans_eq length
  rcases show i.val = 0 ∨ i.val = 1 by omega with h|h
  · rw [h] at read ⊢
    rw [show m.link (0+1) = some ("a",.inl "x") from by rw [show m.link = (menu r pair).link from rfl,hr]; rfl]
    dsimp only
    rw [show initialTokens (m.facts (0+1)) = {SelectionGOverCascades.SelectionToken.ready} from rfl,
      show pickEnding m.focus m.rel (some ⟨0+1,0⟩) = .notYetEvaluated from by
        rw [show m.focus = r.focus from rfl,show m.rel = numbered r pair from rfl,hr]; rfl,
      show m.feasible (0+1) = r.feasible "a" from rfl]
    change evaluate preference ((m.reading ("a",.inl "x")).bind fun v =>
      shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated
        (SelectionR1.belowMass v)) (r.feasible "a").val = _
    cases e : m.reading ("a",.inl "x") with
    | none => simp [m,e] at read
    | some v => simp [m,e] at read; rw [Option.bind_some,read,shape']; rfl
  · rw [h] at read ⊢
    rw [show m.link (1+1) = some ("b",.inl "x") from by rw [show m.link = (menu r pair).link from rfl,hr]; rfl]
    dsimp only
    rw [show initialTokens (m.facts (1+1)) = {SelectionGOverCascades.SelectionToken.ready} from rfl,
      show pickEnding m.focus m.rel (some ⟨1+1,0⟩) = .notYetEvaluated from by
        rw [show m.focus = r.focus from rfl,show m.rel = numbered r pair from rfl,hr]; rfl,
      show m.feasible (1+1) = r.feasible "b" from rfl]
    change evaluate preference ((m.reading ("b",.inl "x")).bind fun v =>
      shape SelectionBenefitScore.policy {SelectionGOverCascades.SelectionToken.ready} .notYetEvaluated
        (SelectionR1.belowMass v)) (r.feasible "b").val = _
    cases e : m.reading ("b",.inl "x") with
    | none => simp [m,e] at read
    | some v => simp [m,e] at read; rw [Option.bind_some,read,shape']; rfl

theorem first : selected (run start.fed) = some 1 := by
  change selected (run bothFresh) = _
  let m := m₂
  letI : NeZero (N m) := ⟨by rw [length]; decide⟩
  have hw : work m (code pair) ≤ bothFresh.budget := by
    rw [work, show (pairs m).length = 2 from length]
    decide +kernel
  have hs : SelectionRunRecord.stop bothFresh pair = .ok SelectionFeasibility.stop := (stops _).1
  rw [(finishValid _ _ (show dispose bothFresh = .ok pair from pairOk) (by decide +kernel) hs).1]
  change SelectionExpandedExplanation.chosen (liveRun m (code pair) bothFresh.β bothFresh.draw bothFresh.budget) = _
  rw [sameWithin _ _ _ _ _ hw hs]
  obtain ⟨g,eq,lo⟩ := freshWins
  rw [initial] at eq
  have scores (i : I m) : SelectionCascadeTrial.score (expand m) i = some (.ok g) := by
    rw [labelAt bothFresh i rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (by split <;> rfl)]
    change SelectionFeasibility.one (fromSave (V := Unit) none).val = _
    rw [noSave]
    exact eq
  have ok : Admitted (expand m) := fun i => ⟨g,scores i⟩
  let E := Habit.uniform (DarkTower.AIF.Policy (Fin (N m)) 1)
  have win (i : I m) : SelectionDecision.eligible (expand m) SelectionFeasibility.stop i := ⟨by rw [forced]; rfl,g,scores i,lo⟩
  have top : Finset.univ.filter (SelectionDecision.best (expand m) ok E bothFresh.β SelectionFeasibility.stop) = Finset.univ := by
    ext i
    refine iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,win i,fun j _ => ?_⟩) (Finset.mem_univ _)
    rw [SelectionCascadeTrial.taskMass _ _ _ _ _ scores,SelectionCascadeTrial.taskMass _ _ _ _ _ scores]
    rfl
  have tie : SelectionDecision.tied (expand m) (keys m) ok E bothFresh.β SelectionFeasibility.stop =
      {SelectionDecision.Example.a,SelectionDecision.Example.b} := by
    rw [SelectionDecision.tied,top]
    have all : (Finset.univ : Finset (I m)) = {ix 0,ix 1} := by
      ext i
      have bound : i.val < 2 := i.isLt.trans_eq length
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,ix]
      change True ↔ i.val = 0 ∨ i.val = 1
      exact iff_of_true trivial (by omega)
    rw [all,Finset.image_insert,Finset.image_singleton]
    have key (j : Fin 2) : SelectionDecision.key (expand m) (keys m) (ix j) =
        if j = 0 then SelectionDecision.Example.a else SelectionDecision.Example.b := by
      unfold SelectionDecision.key
      rw [forced,show ((pairs m).get (ix j)).2 = j.val + 1 from index (ix j)]
      have pol := congrFun (SelectionRunRecord.Example.polEq pair pairShape) ((pairs m).get (ix j)).1
      have patterns : ((expand m).policies (ix j)).patterns = SelectionBenefitScore.policy.patterns := congrArg (·.patterns) pol
      change toLex (some (j.val+1),SelectionDecision.code ((expand m).policies (ix j))) = _
      unfold SelectionDecision.code
      rw [patterns]
      fin_cases j <;> rfl
    rw [key,key]
    rfl
  rw [SelectionDecision.run,dif_neg (NeZero.ne (N m)),dif_pos ok,SelectionDecision.decide,
    if_neg (show (expand m).field ≠ [] from List.cons_ne_nil _ _),if_neg (not_not.mpr ⟨ix 0,win _⟩),tie,
    show bothFresh.draw = some ⟨0⟩ from rfl,SelectionDecision.Example.draws.1]
  rfl

def next (s : Saved) := {start with saved := Function.update start.saved "a" (some s)}
def nextRaw (s : Saved) := {bothFresh with
  pending := fun id => id == "a" && WholeClickDelivered.pending s
  feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Unit) none}

theorem second (s : Saved) (h : (next s).fed = nextRaw s) (obs : readings s = [.recordedMismatch])
    (q : ℝ) (read : ((menu (nextRaw s) pair).reading ("a",.inl "x")).map SelectionR1.belowMass = some q)
    (hq : 0 ≤ q ∧ q ≤ 1) : selected (run (next s).fed) = some 2 := by
  rw [h]
  obtain ⟨g,good,lo⟩ := freshWins
  obtain ⟨b,bad,hi⟩ := failedAny q hq .notYetEvaluated (by decide)
  rw [initial] at good
  rw [mismatch] at bad
  let r := nextRaw s
  let m := menu r pair
  have ok (i : I m) : SelectionCascadeTrial.score (expand m) i = some (.ok (if i.val = 0 then b else g)) := by
    by_cases z : i.val = 0
    · rw [if_pos z,labelAt r i rfl q (by rw [if_pos z]; exact read),if_pos z]
      have p : (r.feasible "a").val = 2/11 := by
        change chance (belief (readings s)) = _
        rw [obs,mismatch]
      rw [p]
      exact bad
    · rw [if_neg z,labelAt r i rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) (by rw [if_neg z]; rfl),if_neg z]
      change SelectionFeasibility.one (fromSave (V := Unit) none).val = _
      rw [noSave]
      exact good
  have hw : work m (code pair) ≤ r.budget := by
    change work m₂ (code pair) ≤ bothFresh.budget
    rw [work, show (pairs m₂).length = 2 from length]
    decide +kernel
  have result := SelectionRunRecord.FeasibilityExample.outcome r pair pairOk (show SelectionRunRecord.failure both pair = none by decide +kernel) rfl hw (List.cons_ne_nil _ _)
    (by rw [show N m = 2 from length]; decide) _ ok
  rcases result with ⟨lo',_⟩ | ⟨j,lt,_,_,eq⟩ | ⟨j,k,ne,eq⟩
  · have hh := lo' (ix 1)
    exact (lo.not_ge hh).elim
  · have z : j.val ≠ 0 := by intro e; rw [if_pos e] at lt; exact hi.not_gt lt
    have bound := j.isLt.trans_eq length
    rw [eq,atPair,show ((pairs (menu r pair)).get j).2 = j.val + 1 from index j,show j.val = 1 by omega]
  · have hj := j.isLt.trans_eq length
    have hk := k.isLt.trans_eq length
    have diff : j.val ≠ k.val := fun e => ne (Fin.ext e)
    split at eq <;> split at eq
    · omega
    · exact ((lo.trans hi).ne eq.symm).elim
    · exact ((lo.trans hi).ne eq).elim
    · omega

theorem startAt (s : Saved) (h : LifecycleClick.resume x (start.saved "a") = s)
    (id : s.mission.entry.id = "a") :
    decide start = .work (run start.fed) 1 (row "a" true) x s (fixtureView "a")
      (plan s (fixtureView "a") []) := by
  have found : lookup start 1 = some (row "a" true) := by
    rw [lookup,show dispose start.fed = .ok pair from pairOk]
    rfl
  unfold WholeClick.decide
  dsimp only
  rw [first]
  dsimp only
  rw [found]
  dsimp only
  change (if (LifecycleClick.resume x (start.saved "a")).mission.entry.id ≠ "a" then Decision.error (run start.fed) (.wrongSavedId "a")
    else Decision.work (run start.fed) 1 (row "a" true) x (LifecycleClick.resume x (start.saved "a"))
      (fixtureView "a") (plan (LifecycleClick.resume x (start.saved "a")) (fixtureView "a") [])) = _
  rw [h,id]
  simp

theorem failedFirst :
    store' start misses "a" = some (LifecycleClick.appendReturn tried reason true) := by
  have d := startAt (LifecycleClick.resume x none) rfl rfl
  have e := handoff (fun _ => none) rfl (LifecycleClick.resume x none) rfl rfl
  have t := repeatedReturn.1
  rw [store',click,i₁,e] at t
  rw [store',click,d]
  change storeAt i₁.saved (WholeClick.complete (Decision.work (run start.fed) 1 (row "a" true) x
    (LifecycleClick.resume x none) (fixtureView "a") (plan (LifecycleClick.resume x none) (fixtureView "a") []))
    misses (startIssue i₁)) plannedLength "a" = _
  rw [WholeClick.complete] at t
  exact t

theorem afterFailure :
    let s := LifecycleClick.appendReturn tried reason true
    store' start misses "a" = some s ∧ selected (run (next s).fed) = some 2 := by
  refine ⟨failedFirst,second _ ?_ SelectionFeasibility.Example.failedOnce.2.1 (5/7) ?_ (by norm_num)⟩
  · have openRow : LifecycleClick.delivered (LifecycleClick.appendReturn tried reason true) = false := by
      rw [tried,WholeClick.Example.bad,(LifecycleClick.run_failed_fill x q).1]
      simp [LifecycleClick.appendReturn,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
    simp [next,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      start,i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
      row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,nextRaw,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq]
    · funext id; by_cases eq : id = "a" <;> simp [eq]
  · let r := nextRaw (LifecycleClick.appendReturn tried reason true)
    change ((SelectionMissionEvidence.readFor r.store (obs r) r.A
      r.promised "a" (.single "x")).toOption.bind SelectionMissionReading.Read.belief).map SelectionR1.belowMass = _
    have pending : WholeClickDelivered.pending (LifecycleClick.appendReturn tried reason true) = true := by
      rw [tried,WholeClick.Example.bad,(LifecycleClick.run_failed_fill x q).1]
      rfl
    have os : obs r "a" = [true] := by
      simp [r,nextRaw,obs,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,reports,own,pending,SelectionRunRecord.names]
    rw [show r.A = R1ThreeAxesWitness.pendingReading from rfl,
      SelectionMissionEvidence.singlePending _ _ _ _ _ os rfl rfl]
    simp [SelectionMissionReading.pendingQ]

def operator := SituatedMove.Example.operator x
def causes : LifecycleClick.ReturnReasons := [("initial",[.operator])]
def blocked := {start with saved := Function.update start.saved "a" (some operator)}
def closed := LifecycleClick.appendReturn operator causes false

theorem afterOperator :
    store' blocked replies "a" = some closed ∧ selected (run (next closed).fed) = some 2 := by
  have d : decide blocked = .work (run bothFresh) 1 (row "a" true) x operator (fixtureView "a")
      (.returned causes) := by
    have fed : blocked.fed = start.fed := by
      have openRow : LifecycleClick.delivered operator = false := by
        simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
          LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,
          LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,blocked,start,
        i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq] <;> rfl
    have found : lookup blocked 1 = some (row "a" true) := by
      rw [lookup,fed,show dispose start.fed = .ok pair from pairOk]; rfl
    have h : LifecycleClick.refresh x operator = operator := by
      apply LifecycleClick.refreshSame
      simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
        LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start]
    unfold WholeClick.decide
    dsimp only
    rw [fed,first]
    dsimp only
    rw [found]
    dsimp only
    change (if (LifecycleClick.refresh x operator).mission.entry.id ≠ "a" then Decision.error (run bothFresh) (.wrongSavedId "a")
      else Decision.work (run bothFresh) 1 (row "a" true) x (LifecycleClick.refresh x operator)
        (fixtureView "a") (plan (LifecycleClick.refresh x operator) (fixtureView "a") [])) = _
    rw [h,show plan operator (fixtureView "a") [] = .returned causes from
      SituatedMove.Example.onlyOperator x (by decide)]
    rfl
  refine ⟨by rw [store',click,d,WholeClick.complete]; simp only [show plannedLength = 4 from rfl,drive,show plan operator (fixtureView "a") [] = .returned causes from SituatedMove.Example.onlyOperator x (by decide)]; rfl,?_⟩
  apply second closed ?_ rfl (SelectionR1.belowMass R1ThreeAxesWitness.uniform) rfl (by rw [SelectionMissionReading.priorQ]; norm_num)
  have openRow : LifecycleClick.delivered operator = false := by
    simp [operator,SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,
      LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,
      LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  simp [next,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    start,i₁,input3,bothFresh,both,single,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
    row,SelectionMissionField.Example.row,SelectionMissionField.Row.id,nextRaw,show LifecycleClick.delivered closed = false from openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq]
  · funext id; by_cases eq : id = "a" <;> simp [eq]

end Pair

namespace OpenRow
open WholeClick.Example.TwoFacts (view other)
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def op := {row x with hole := {(row x).hole with resolver := .operator}}
def start : SavedOn Bool := {WholeClick.Example.TwoFacts.initial with mission := {WholeClick.Example.TwoFacts.initial.mission with rows := [op,other]}}
def action := Action.attemptFill "other"
def pass := WholeClick.Example.TwoFacts.reply start view action
def rejection : EntryOn Bool := .rejected action .wrongAction .nothing
def before (n : ℕ) := {start with trail := List.replicate n rejection}
def reply : ReplyOn Bool := fun s _ _ => if s.trail.length < 3 then .nothing else pass
def finish := (step (before 3) view action pass).after
def ds : LifecycleClick.ReturnReasons := [("initial",[.operator])]
def immediate := LifecycleClick.appendReturn finish ds false
def worked := LifecycleClick.appendReturn finish ds true
def input (s : SavedOn Bool) : ClickInputOn Bool :=
  {WholeClick.Example.TwoFacts.input with saved := fun id => if id = "a" then some s else none}

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission Bool (SelectionMissionReading.Key String))
    (r : LifecycleHoleRows.Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem choose (n : ℕ) : plan (before n) view [] = .act action [] [] := by
  apply fillPlan _ _ _ _ _ _ rfl
  · simp [delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · simp [actions,LifecycleClick.menu,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons]
    exact Finset.pair_comm _ _

theorem done : delivered finish = false ∧ plan finish view [] = .returned ds := by
  let b := {LifecycleHoleContext.fill other with belief := some (9/10)}
  have eq : finish.mission = {start.mission with rows := [op,b]} := by
    simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,canFill,Available,
      LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleClick.update,LifecycleTurn.Examples.instrument,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    norm_num
  have openRow : delivered finish = false := by
    simp [delivered,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  have menu : actions view finish = {.stop} := by
    simp [actions,LifecycleClick.menu,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleHoleWork.CanWork,canFill,Available]
  have no : SituatedMove.names view finish = [] := by
    cases e : SituatedMove.names view finish with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [e]; simp)
      rcases k with ⟨i,k⟩
      simp [menu] at m
  have table : SituatedMove.catalogue view finish [] = .inr [] := by rw [SituatedMove.catalogue,no]; rfl
  refine ⟨openRow,?_⟩
  rw [plan,SituatedMove.resolved _ _ _ _ openRow table,SituatedMove.returning _ _ _ _ openRow (.inl menu) (by simp [menu])]
  have lack : ¬ SituatedMove.lackingList finish op := by
    rintro ⟨_,c,h⟩
    apply h.2.2.2.2
    simp [LifecycleClick.narrow,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,
      LifecycleClick.apply,LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision,rejection]
  simp [SituatedMove.reasons,SituatedMove.why,ds,settled,eq,op,start,WholeClick.Example.TwoFacts.initial,other,row,b,LifecycleHoleContext.fill,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,waitingNeed,canFill]
  simpa [op,row,div_eq_mul_inv] using lack

theorem pick (s : SavedOn Bool) (chosen : selected (run (input s).fed) = some 1)
    (accountOk : dispose (input s).fed = .ok account) (same : LifecycleClick.refresh x s = s)
    (id : s.mission.entry.id = "a") :
    decide (input s) = .work (run (input s).fed) 1 SelectionMissionField.Example.a x s view (plan s view []) := by
  have found : lookup (input s) 1 = some SelectionMissionField.Example.a := by rw [lookup,accountOk]; rfl
  unfold WholeClick.decide
  dsimp only
  rw [chosen]
  dsimp only
  rw [found]
  dsimp only
  change (if (LifecycleClick.refresh x s).mission.entry.id ≠ "a" then _
    else DecisionOn.work (run (input s).fed) 1 SelectionMissionField.Example.a x (LifecycleClick.refresh x s)
      view (plan (LifecycleClick.refresh x s) view [])) = _
  rw [same,id]
  simp

theorem starts (n : ℕ) :
    decide (input (before n)) = .work (run (input (before n)).fed) 1 SelectionMissionField.Example.a x
      (before n) view (.act action [] []) := by
  have fed : (input (before n)).fed = raw := by
    have quiet : WholeClickDelivered.pending (before n) = false := by
      simp [WholeClickDelivered.pending,before,LifecycleClick.judgments,rejection]
    have openRow : delivered (before n) = false := by
      simp [delivered,settled,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,WholeClick.Example.TwoFacts.input,
      raw,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
      show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,quiet]
    · funext id; by_cases eq : id = "a" <;> simp [eq]
      all_goals apply Subtype.ext
      · rw [noSave]; exact (empty (before n) (by simp [before,rejection,observation])).2
      · rfl
  rw [pick _ (by rw [fed]; exact result3.1.1) (by rw [fed]; exact disposed3)
    (LifecycleClick.refreshSame _ _ (by simp [before,start,op,WholeClick.Example.TwoFacts.initial,other,row])) rfl,choose]

theorem rejected (n : ℕ) (h : n < 3) (k : ℕ) :
    let t := drive reply k (before (n+1)) view
    drive reply (k+1) (before n) view =
      {t with moves := step (before n) view action .nothing :: t.moves, ending := t.ending.advance} := by
  have a : reply (before n) view action = .nothing := by simp [reply,before,h]
  have next : (step (before n) view action .nothing).after = before (n+1) := by
    simp [step,SituatedMove.step,LifecycleClick.unanswered,action,before,rejection,List.replicate_succ']
  rw [drive,choose]
  simp only [a,next,show (SituatedMove.step view (before n) action .nothing).2 = view from rfl,
    show extend [] (before n) view action .nothing = [] from rfl]

theorem passStep (k : ℕ) :
    let t := drive reply k finish view
    drive reply (k+1) (before 3) view =
      {t with moves := step (before 3) view action pass :: t.moves, ending := t.ending.advance} := by
  rw [drive,choose]
  simp only [show reply (before 3) view action = pass from rfl,show (step (before 3) view action pass).after = finish from rfl,
    show (SituatedMove.step view (before 3) action pass).2 = view from rfl,
    show extend [] (before 3) view action pass = [] from rfl]

theorem outcome :
    let t := drive reply 4 (before 0) view
    t.ending = .lengthReached 4 ∧ t.last = finish ∧
    store' (input (before 0)) reply "a" = some finish ∧
    store' (input (before 3)) reply "a" = some worked := by
  rw [store',click,starts,store',click,starts]
  have holds : (step (before 3) view action pass).heldResult = true := by
    unfold MoveOn.heldResult
    simp [step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,
      LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs,LifecycleSplit.repeatedRevision,rejection,List.replicate_succ]
  simp only [WholeClick.complete,show plannedLength = 4 from rfl]
  rw [rejected 0 (by decide) 3,rejected 1 (by decide) 2,rejected 2 (by decide) 1,passStep 0,passStep 3]
  simp only [drive,done.1,done.2]
  refine ⟨rfl,trivial,rfl,?_⟩
  simp [storeAt,closeStore,TraceOn.saved,Ending.advance,holds,worked,show SelectionMissionField.Example.a.id = "a" from rfl]

theorem values :
    readings finish = [.passingWitness] ∧ readings worked = [.passingWitness] ∧
    readings immediate = [.passingWitness,.recordedMismatch] ∧
    chance (read worked) = 18/19 ∧ chance (read immediate) = 2/3 ∧ worked ≠ immediate := by
  have h : readings finish = [.passingWitness] := by
    simp [readings,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,scan,observation,rejection,List.replicate_succ]
  have a : readings worked = [.passingWitness] := by rw [worked,returned,h]; rfl
  have b : readings immediate = [.passingWitness,.recordedMismatch] := by rw [immediate,returned,h]; rfl
  refine ⟨h,a,b,?_,?_,fun e => by rw [e,b] at a; cases a⟩
  · rw [read,a,change,SelectionFeasibility.initial]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  · rw [read,b,change,mismatch]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]

def scorePass :=
  SelectionFeasibility.stop + ((18/19)*(3/5)*Real.log ((18/19)*(3/5)*(3/11)) +
    (18/19)*(2/5)*Real.log ((18/19)*(2/5)*3) +
    (1/19)*Real.log (10/19) - 1/4)

theorem passScore : SelectionFeasibility.score preference (18/19) (3/5) .focused true 1 =
    some (.ok scorePass) ∧ scorePass < SelectionFeasibility.stop := by
  constructor
  · rw [admissible,endings]
    simp (disch := decide) [forecast,mix,predictMass,CascadeEFE.klTerm,mass,scale,nowhere,SelectionBenefitScore.pref,
      CascadeCoApplyG.classKernel,CTauClassPreference.classPreference,CTauClassPreference.terminalPreference]
    norm_num
    unfold scorePass SelectionFeasibility.stop
    have t : 0 < (22 + nowhere)/3 := by norm_num [nowhere]
    rw [show (6021:ℝ)/5225 = (18/19)*(3/5)*(3/11)*((22 + nowhere)/3) by norm_num [nowhere],
      show (4014:ℝ)/475 = (18/19)*(2/5)*3*((22 + nowhere)/3) by norm_num [nowhere],
      show (223:ℝ)/57 = (10/19)*((22 + nowhere)/3) by norm_num [nowhere],
      Real.log_mul (by norm_num) t.ne',Real.log_mul (by norm_num) t.ne',Real.log_mul (by norm_num) t.ne']
    ring
  · unfold scorePass
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (18/19)*(3/5)*(3/11)),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (18/19)*(2/5)*3),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/19)]

def withChance (s : SavedOn Bool) := {raw with feasible := fun id => if id = "a" then fromSave (some s) else fromSave (V := Bool) none}

theorem fed (s : SavedOn Bool) (quiet : WholeClickDelivered.pending s = false)
    (openRow : delivered s = false) : (input s).fed = withChance s := by
  simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,WholeClick.Example.TwoFacts.input,
    raw,withChance,show SelectionMissionField.Example.a.id = "a" from rfl,show SelectionMissionField.Example.b.id = "b" from rfl,
    show SelectionMissionField.Example.e.id = "e" from rfl,openRow]
  constructor
  · funext id; by_cases eq : id = "a" <;> simp [eq,quiet]
  · funext id; by_cases eq : id = "a" <;> simp [eq]

theorem selectedAt (s : SavedOn Bool) (quiet : WholeClickDelivered.pending s = false)
    (openRow : delivered s = false) (g : ℝ)
    (e : SelectionFeasibility.score preference (chance (read s)) (3/5) .focused true 1 = some (.ok g)) :
    selected (run (input s).fed) = if g < SelectionFeasibility.stop then some 1 else none := by
  rw [fed s quiet openRow]
  apply solePick (withChance s) (show dispose (withChance s) = .ok account from disposed3) (show SelectionRunRecord.failure raw account = none by decide +kernel) rfl cost3.le pairs3
  intro i
  rw [scoredBy,label,chanceAt]
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × R20Step.Target => (z.1.val,z.2)) (List.get_mem (pairs m) i)
  rw [pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get i).1
  dsimp only
  let u := menu (withChance s) account
  rw [show u.policies ((pairs u).get i).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get i).2 = 1 from (Prod.mk.inj h).2]
  change SelectionFeasibility.score preference (chance (read s)) (SelectionR1.belowMass R1ThreeAxesWitness.uniform)
    .focused true 1 = _
  rw [SelectionMissionReading.priorQ]
  exact e

theorem quiet : WholeClickDelivered.pending finish = false := by
  simp [WholeClickDelivered.pending,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,
    LifecycleClick.apply,LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
    LifecycleSplit.repeatedRevision,LifecycleClick.judgments,rejection,List.replicate_succ]

theorem returnClick (s : SavedOn Bool) (openRow : delivered s = false) (pending : WholeClickDelivered.pending s = false)
    (choice : selected (run (input s).fed) = some 1) (same : LifecycleClick.refresh x s = s)
    (id : s.mission.entry.id = "a") (planEq : plan s view [] = .returned ds) :
    store' (input s) reply "a" = some (LifecycleClick.appendReturn s ds false) := by
  rw [store',click,pick _ choice (by rw [fed s pending openRow]; exact disposed3) same id,planEq,WholeClick.complete]
  simp only [show plannedLength = 4 from rfl,drive,planEq]
  rfl

theorem histories :
    store' (input finish) reply "a" = some immediate ∧
    store' (input (before 3)) reply "a" = some worked ∧
    chance (read immediate) = 2/3 ∧ chance (read worked) = 18/19 := by
  have pick : selected (run (input finish).fed) = some 1 := by
    apply Eq.trans (selectedAt _ quiet done.1 scorePass ?_) (if_pos passScore.2)
    rw [show chance (read finish) = 18/19 by rw [← afterAttempt finish ds]; exact values.2.2.2.1]
    exact passScore.1
  refine ⟨returnClick _ done.1 quiet pick ?_ ?_ done.2,outcome.2.2.2,values.2.2.2.2.1,values.2.2.2.1⟩
  · apply LifecycleClick.refreshSame
    simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
  · simp [finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    rfl

def next := LifecycleClick.appendReturn immediate ds false

theorem again :
    store' (input immediate) reply "a" = some next ∧ chance (read next) = 2/11 ∧
    click (input next) reply = .noMission (run (input next).fed) := by
  have q : WholeClickDelivered.pending immediate = false := by
    unfold immediate; rw [WholeClickDelivered.pending,LifecycleClick.returnJudgments]; exact quiet
  have p : selected (run (input immediate).fed) = some 1 := by
    apply Eq.trans (selectedAt _ q done.1 _ ?_) (if_pos (focusWins (3/5) le_rfl (by norm_num)))
    rw [values.2.2.2.2.1]
    exact focusValue _ (by norm_num) (by norm_num)
  have last : chance (read next) = 2/11 := by
    rw [read,next,returned,values.2.2.1]
    change chance (belief [.passingWitness,.recordedMismatch,.recordedMismatch]) = _
    rw [change,twice]
    norm_num [channel,CascadeEFE.finiteKernel,likelihood,show State.part ≠ State.nothing by decide,LifecycleTurn.instrumentLikelihood,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  have same : LifecycleClick.refresh x immediate = immediate := by
    apply LifecycleClick.refreshSame
    simp [LifecycleClick.appendReturn,immediate,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
  refine ⟨returnClick _ done.1 q p same ?_ ((returnPlan finish _ _ _ _).trans done.2),last,?_⟩
  · simp [LifecycleClick.appendReturn,immediate,finish,step,pass,action,WholeClick.Example.TwoFacts.reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,before,start,op,WholeClick.Example.TwoFacts.initial,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleSplit.repeatedRevision,LifecycleSplit.restoreCompleted]
    rfl
  · apply (noMission _ _ ?_).1
    obtain ⟨g,h,hi⟩ := failedAny (3/5) (by norm_num) .focused (by decide)
    have quietNext : WholeClickDelivered.pending next = false := by unfold next; rw [WholeClickDelivered.pending,LifecycleClick.returnJudgments]; exact q
    rw [selectedAt _ quietNext done.1 g (by rw [last,← mismatch]; exact h),if_neg hi.not_gt]

end OpenRow
end
end DarkTower.WarMachine.SelectionFeasibility.Clicks
