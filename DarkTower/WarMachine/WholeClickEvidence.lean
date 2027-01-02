import DarkTower.WarMachine.WholeClickDelivered
import DarkTower.WarMachine.SelectionLumped
import DarkTower.WarMachine.LifecycleAnswerRule

/-!
Complete WholeClickDelivered.feed and its Peers example in a separate file
so WholeClickDelivered's importers need no rebuild. The provisional pending
interpretation uses the existing reader and score. SavedOn has no operator
answer entry. A receipt can change the answer ledger independently of the store.
-/
namespace DarkTower.WarMachine.WholeClickEvidence
open WholeClickDelivered SelectionRunRecord LifecycleClick LifecycleFirstFit
open WholeClick (Store)
open SelectionMissionField (Row)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The two old feedback channels, which do not use the attempt reading. -/
def benefitFeed (st : WholeClick.StoreOn V) (r : Raw) :=
  ((feedOn st r).roster,(feedOn st r).pending)

theorem sameFeed (st : WholeClick.StoreOn V) (r : Raw) (id : String) (s t : SavedOn V)
    (hd : delivered t = delivered s) (hp : pending t = pending s) :
    benefitFeed (Function.update st id (some t)) r = benefitFeed (Function.update st id (some s)) r := by
  simp [benefitFeed,feedOn,markOn,Function.update_apply]
  constructor
  · intro a _; split <;> simp [hd]
  · funext k; split <;> simp [hp]

theorem refusedTyping (st : WholeClick.StoreOn V) (r : Raw) (id : String) (s : SavedOn V)
    {c : ViewOn V} {p : LifecyclePatternInput.FittedPattern V} {t : LifecycleHoleRows.Row}
    (ok : EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) t)
    (statement note : String) (named : heldFit c s t.hole.id p statement)
    (_chosen : WholeClick.plan s c [p] = .act (.typeHole t.hole.id (key p)) [] []) :
    benefitFeed (Function.update st id (some (LifecycleClick.apply c s (.typeHole t.hole.id (key p)) (.typing p statement note .inadequate)))) r =
      benefitFeed (Function.update st id (some s)) r := by
  rw [LifecycleClick.applyTypingWith _ statement note .inadequate ∅ named ok,
    if_pos (Finset.empty_subset _)]
  rw [show (LifecycleClick.typingRead .inadequate (∅ ∪ LifecycleClick.missing s t.hole.id p)).1 =
    .inadequate from by simp [LifecycleClick.typingRead]]
  apply sameFeed
  · rw [(rejectedWrite ok (fun _ => statement) note).1]; rfl
  · simp [pending,judgments,write,breadcrumb,entryFor,LifecycleFirstFit.proposal]

theorem failedFill (st : WholeClick.StoreOn V) (r : Raw) (id : String) (c : ViewOn V) (s : SavedOn V) (a : Action) (q : String)
    (o : LifecycleTurn.HoleObservation) (bad : o.value = .recordedMismatch)
    (unique : ∀ t ∈ s.mission.rows, ∀ u ∈ s.mission.rows, t.hole.id = u.hole.id → t = u)
    (free : ∀ t ∈ s.mission.rows, t.needs.getD [] = []) :
    benefitFeed (Function.update st id (some (LifecycleClick.apply c s a (.fill q o)))) r =
      benefitFeed (Function.update st id (some s)) r := by
  apply sameFeed <;> cases a <;>
    simp only [LifecycleClick.apply] <;> try rfl
  · split
    · rfl
    split
    · rfl
    · split
      · rename_i t _ good
        simp only [good.1.2.2.1]
        simp [writeFill,bad,delivered,Function.comp_def]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        refine forall_congr' fun u => imp_congr_ctx Iff.rfl fun hu => ?_
        let next := update (prior s (.attemptFill t.hole.id)) .recordedMismatch
        let changeRow := fun x : LifecycleHoleRows.Row =>
          if x.hole.id = t.hole.id then {t with belief := some next} else x
        have same (x : LifecycleHoleRows.Row) (hx : x ∈ s.mission.rows) :
            (changeRow x).hole = x.hole ∧ (changeRow x).scope = x.scope := by
          by_cases h : x.hole.id = t.hole.id
          · cases unique x hx t good.1.1.1 h
            simp [changeRow]
          · simp [changeRow,h]
        have free' : ∀ v ∈ s.mission.rows.map changeRow, v.needs.getD [] = [] := by
          intro v hv
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          unfold changeRow
          split
          · exact free t good.1.1.1
          · exact free x hx
        let m := {s.mission with rows := s.mission.rows.map changeRow}
        have unchanged : (facts m).holds = (facts s.mission).holds := by
          unfold facts
          rw [LifecyclePlanBoundary.freeFacts m free',LifecyclePlanBoundary.freeFacts _ free]
          ext v
          simp only [LifecycleHoleContext.held]
          apply or_congr Iff.rfl
          constructor
          · rintro ⟨y,hy,f,w⟩
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
            rw [(same x hx).1] at w
            unfold LifecycleHoleContext.Filled at f
            rw [(same x hx).1,(same x hx).2] at f
            exact ⟨x,hx,f,w⟩
          · rintro ⟨x,hx,f,w⟩
            refine ⟨changeRow x,List.mem_map_of_mem hx,?_,?_⟩
            · unfold LifecycleHoleContext.Filled
              rw [(same x hx).1,(same x hx).2]
              exact f
            · rw [(same x hx).1]
              exact w
        simp only [settled,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
        change (¬ (changeRow u).scope = .inScope ∨
          (LifecyclePlanBoundary.credited m (changeRow u) ∨
            (m.wantOf (changeRow u).hole.id).Nonempty ∧ m.wantOf (changeRow u).hole.id ⊆ (facts m).holds)) ↔ _
        rw [LifecyclePlanBoundary.freeCredit m _ (free' _ (List.mem_map_of_mem hu)),unchanged,
          LifecyclePlanBoundary.freeCredit _ _ (free u hu)]
        unfold LifecycleHoleContext.Filled
        rw [(same u hu).1,(same u hu).2]
      · rfl
  all_goals try simp [pending,judgments]
  all_goals split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> try simp [writeFill]

theorem partialFill (st : WholeClick.StoreOn V) (r : Raw) (id : String) (c : ViewOn V) (s : SavedOn V) (a : Action) (q : String)
    (o : LifecycleTurn.HoleObservation) (before : delivered s = false)
    (after : delivered (LifecycleClick.apply c s a (.fill q o)) = false) :
    benefitFeed (Function.update st id (some (LifecycleClick.apply c s a (.fill q o)))) r =
      benefitFeed (Function.update st id (some s)) r := by
  apply sameFeed _ _ _ _ _ (after.trans before.symm)
  cases a <;> simp [LifecycleClick.apply,pending,judgments]
  all_goals split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> try simp
  all_goals split <;> try simp [writeFill]

theorem operatorAnswer {ι : Type} (st : WholeClick.StoreOn V) (r : Raw) (event : LifecycleAnswerRule.Event ι)
    (n : ℕ) (step : Fin 2) (before after : LifecycleAnswerRule.Ledger)
    (advanced : LifecycleAnswerRule.advance n step event before = some after) :
    (LifecycleAnswerRule.advance n step event before).map (fun ledger => feedOn (st,ledger).1 r) =
      some (feedOn (st,before).1 r) := by rw [advanced]; rfl

theorem dated (st : WholeClick.StoreOn V) (r : Raw) (x : Row String) (h : own r x ≠ []) :
    reports (feedOn st r) x = reports r x := by
  have e : (own r x).isEmpty ≠ true := fun he => h (List.isEmpty_iff.mp he)
  exact (if_neg e).trans (if_neg e).symm

theorem undated (st : WholeClick.StoreOn V) (r : Raw) (x : Row String) (h : own r x = []) (named : names x.kind ≠ [])
    (quiet : r.pending x.id = false) (typed : (st x.id).any pending = true) :
    reports r x = [] ∧ reports (feedOn st r) x = [true] := by
  simp only [reports,show own (feedOn st r) x = [] from h,h]
  simp [quiet,named,feedOn,typed]

namespace Peers
open WholeClickDelivered.Example (peerBefore peersBefore)
open WholeClickDelivered.Example.Peers (base changed nextInput)
open SelectionSurvivors SelectionCascadeTrial SelectionLumped SelectionGOverCascades
open SelectionR1 CTauClassPreference CascadeCoApplyG CascadeEFE DarkTower.AIF
open SelectionBenefitScore (policy pref)
open SelectionExpandedExplanation.Example (temp)
abbrev stop := SelectionFeasibility.stop

def value (q : ℝ) :=
  stop + ((2/3)*q * Real.log ((2/3)*q) +
    (2/3)*(1-q)*Real.log ((2/3)*(1-q)*3) + (1/3)*Real.log (10/3) - 1/4)

theorem evaluated (q : ℝ) (lo : 0 < q) (hi : q < 1) :
    evaluate SelectionFeasibility.preference (some (q,.notYetEvaluated,true,1)) (2/3) = some (.ok (value q)) := by
  change SelectionFeasibility.score _ _ _ _ _ _ = _
  rw [SelectionFeasibility.admissible,SelectionFeasibility.endings]
  have t : 0 < (22 + SelectionFeasibility.nowhere)/3 := by norm_num [SelectionFeasibility.nowhere]
  simp (disch := decide) [SelectionFeasibility.forecast,SelectionFeasibility.mix,predictMass,klTerm,
    SelectionFeasibility.mass,SelectionFeasibility.scale,SelectionFeasibility.nowhere,SelectionBenefitScore.pref,
    classKernel,classPreference,terminalPreference,lo.ne',(sub_pos.mpr hi).ne']
  norm_num
  unfold value stop SelectionFeasibility.stop
  rw [show (2/3)*q / (30/223) = (2/3)*q*((22 + SelectionFeasibility.nowhere)/3) by norm_num [SelectionFeasibility.nowhere]; ring,
    show (2/3)*(1-q) / (10/223) = (2/3)*(1-q)*3*((22 + SelectionFeasibility.nowhere)/3) by norm_num [SelectionFeasibility.nowhere]; ring,
    show (223:ℝ)/9 = (10/3)*((22 + SelectionFeasibility.nowhere)/3) by norm_num [SelectionFeasibility.nowhere],
    Real.log_mul (mul_pos (by norm_num) lo).ne' t.ne',Real.log_mul (by positivity) t.ne',Real.log_mul (by norm_num) t.ne']
  ring

theorem lower : value (5/7) < value (3/5) := by
  unfold value
  have h := (SelectionMissionScore.tangent (2/3 * (3/5)) (2/3 * (5/7)) (by norm_num) (by norm_num)).1
  have k := (SelectionMissionScore.tangent (2/3 * (1-3/5)) (2/3 * (1-5/7)) (by norm_num) (by norm_num)).1
  rw [Real.log_div (by norm_num) (by norm_num)] at h k
  rw [Real.log_mul (by norm_num : (2/3)*(1-5/7:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),Real.log_mul (by norm_num : (2/3)*(1-3/5:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
  have t := Real.log_lt_log (by norm_num : 0 < (2/3)*(5/7 : ℝ)) (by norm_num : (2/3)*(5/7 : ℝ) < (2/3)*(1-5/7)*3)
  rw [Real.log_mul (by norm_num : (2/3)*(1-5/7:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)] at t
  linarith

theorem below : value (3/5) < stop := by
  obtain ⟨g,h,lo⟩ := SelectionFeasibility.freshWins
  rw [SelectionFeasibility.initial,SelectionFeasibility.one,SelectionMissionReading.priorQ] at h
  have eq := Except.ok.inj (Option.some.inj ((evaluated (3/5) (by norm_num) (by norm_num)).symm.trans h))
  exact eq.trans_lt lo

abbrev m (r : Raw) := menu r peerBefore
def zero : Index peerBefore := ⟨0,by decide +kernel⟩
theorem pairList (r : Raw) : pairs (m r) = [(zero,1),(zero,2)] := by
  have e : (m r).policies zero = policy :=
    congrFun (SelectionRunRecord.Example.polEq peerBefore (by decide +kernel)) zero
  have s : survivors (m r) zero = [⟨1,1⟩,⟨2,1⟩] := by unfold survivors; rw [e]; rfl
  have k : lastKey (m r) zero = fun _ _ => True := by unfold lastKey; rw [e]; rfl
  have h : bestTied (m r) zero = [1,2] := by simp [bestTied,s,k,Finset.sort_insert,Finset.sort_singleton]
  unfold pairs
  rw [show List.finRange (cs peerBefore).length = [zero] by decide +kernel]
  simp [h]

def ix (r : Raw) (i : Fin 2) : I (m r) :=
  ⟨i.val,by rw [show N (m r) = 2 from congrArg List.length (pairList r)]; exact i.isLt⟩
theorem allIx (r : Raw) (i : I (m r)) : i = ix r 0 ∨ i = ix r 1 := by
  have h : i.val < 2 := i.isLt.trans_eq (congrArg List.length (pairList r))
  exact (show i.val = 0 ∨ i.val = 1 by omega).imp Fin.ext Fin.ext
theorem atPair (r : Raw) (i : Fin 2) : (pairs (m r)).get (ix r i) = (zero,i.val+1) := by
  change (pairs (m r))[i.val]'(ix r i).isLt = _
  fin_cases i <;> simp [pairList]
theorem scoreAt (r : Raw) (i : Fin 2) (id : String)
    (link : (m r).link (i.val+1) = some (id,.inl "x"))
    (v : R1ThreeAxes.Belief R1ThreeAxes.BenefitState)
    (read : (m r).reading (id,.inl "x") = some v)
    (ending : pickEnding (m r).focus (m r).rel (some ⟨i.val+1,0⟩) = .notYetEvaluated)
    (hc : (m r).C = SelectionFeasibility.preference)
    (fresh : (m r).feasible (i.val+1) = SelectionFeasibility.fromSave (V := Unit) none)
    (lo : 0 < belowMass v) (hi : belowMass v < 1) :
    score (expand (m r)) (ix r i) = some (.ok (value (belowMass v))) := by
  rw [scoredBy,hc,label,chanceAt,atPair,fresh,SelectionFeasibility.noSave]
  dsimp only
  rw [link]
  dsimp only
  rw [read,Option.bind_some,ending,show (m r).policies zero = policy from
    congrFun (SelectionRunRecord.Example.polEq peerBefore (by decide +kernel)) zero]
  have tok : initialTokens ((m r).facts (i.val+1)) = {SelectionToken.ready} := by fin_cases i <;> rfl
  rw [tok]
  have shape' : shape policy {SelectionToken.ready} .notYetEvaluated (belowMass v) =
      some (belowMass v,.notYetEvaluated,true,1) := by
    have e : firing policy {SelectionToken.ready} = {0} := by ext j; fin_cases j; decide
    simp [shape,e,SelectionBenefitScore.pat,policy,interpret,mkPattern]
  rw [shape']
  exact evaluated _ lo hi

theorem scores :
    (∀ i : Fin 2, score (expand (m base)) (ix base i) = some (.ok (value (3/5)))) ∧
    score (expand (m changed)) (ix changed 0) = some (.ok (value (5/7))) ∧
    score (expand (m changed)) (ix changed 1) = some (.ok (value (3/5))) := by
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [← SelectionMissionReading.priorQ]
    fin_cases i
    · exact scoreAt _ _ "a" rfl _ rfl rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num)
    · exact scoreAt _ _ "f" rfl _ rfl rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num)
  · rw [← SelectionMissionReading.pendingQ]
    exact scoreAt _ _ "a" rfl _ (SelectionMissionEvidence.singlePending _ _ _ _ _ (by decide +kernel) rfl rfl) rfl rfl rfl (by rw [SelectionMissionReading.pendingQ]; norm_num) (by rw [SelectionMissionReading.pendingQ]; norm_num)
  · rw [← SelectionMissionReading.priorQ]
    exact scoreAt _ _ "f" rfl _ rfl rfl rfl rfl (by rw [SelectionMissionReading.priorQ]; norm_num) (by rw [SelectionMissionReading.priorQ]; norm_num)

theorem tiedMass (ok : Admitted (expand (m base))) :
    letI : NeZero (N (m base)) := ⟨by rw [show N (m base) = 2 from congrArg List.length (pairList base)]; decide⟩
    mass (expand (m base)) ok (Habit.uniform _) temp (ix base 0) =
      mass (expand (m base)) ok (Habit.uniform _) temp (ix base 1) := by
  have gs (i : I (m base)) : score (expand (m base)) i = some (.ok (value (3/5))) :=
    (allIx base i).elim (fun h => h ▸ scores.1 0) (fun h => h ▸ scores.1 1)
  letI : NeZero (N (m base)) := ⟨by rw [show N (m base) = 2 from congrArg List.length (pairList base)]; decide⟩
  rw [taskMass _ _ _ _ (fun _ => value (3/5)) gs,taskMass _ _ _ _ (fun _ => value (3/5)) gs]
  rfl

theorem winner :
    SelectionDecision.run (expand (m changed)) (keys (m changed)) (Habit.uniform _) temp stop none =
      .ok (.chosen (SelectionDecision.key _ (keys (m changed)) (ix changed 0)) {ix changed 0}
        {SelectionDecision.key _ (keys (m changed)) (ix changed 0)} none) := by
  let u := m changed
  letI : NeZero (N u) := ⟨by rw [show N u = 2 from congrArg List.length (pairList changed)]; decide⟩
  let a := ix changed 0
  let f := ix changed 1
  have ne : f ≠ a := fun e => (by decide : 1 ≠ 0) (congrArg Fin.val e)
  have cases' (i : I u) : i = a ∨ i = f := allIx changed i
  let g (i : I u) := if i = a then value (5/7) else value (3/5)
  have gs (i : I u) : score (expand u) i = some (.ok (g i)) := by
    rcases cases' i with rfl|rfl
    · exact (scores.2.1).trans (by simp [g])
    · exact (scores.2.2).trans (by simp [g,ne])
  have ok : Admitted (expand u) := fun i => ⟨_,gs i⟩
  have win : SelectionDecision.eligible (expand u) stop a :=
    ⟨by rw [forced]; rfl,_,scores.2.1,lower.trans below⟩
  have lt : mass (expand u) ok (Habit.uniform _) temp f < mass (expand u) ok (Habit.uniform _) temp a :=
    massLt _ _ _ _ _ gs (fun _ => rfl) one_pos (by simpa [g,ne] using lower)
  have top : Finset.univ.filter (SelectionDecision.best (expand u) ok (Habit.uniform _) temp stop) = {a} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rcases cases' i with rfl|rfl
    · exact iff_of_true ⟨win,fun j _ => (cases' j).elim (fun h => h ▸ le_rfl) (fun h => h ▸ lt.le)⟩ rfl
    · exact iff_of_false (fun h => lt.not_ge (h.2 a win)) ne
  have group : SelectionDecision.group (expand u) (keys u) (SelectionDecision.key _ (keys u) a) = {a} := by
    ext i
    rw [SelectionDecision.members,Finset.mem_singleton]
    rcases cases' i with rfl|rfl
    · exact iff_of_true ⟨rfl,rfl⟩ rfl
    · exact iff_of_false (fun h => by rw [forced,forced,atPair,atPair] at h; cases h.1)
        ne
  rw [SelectionDecision.run,dif_neg (NeZero.ne (N u)),dif_pos ok,SelectionDecision.decide,
    if_neg (show (expand u).field ≠ [] from List.cons_ne_nil _ _),if_neg (not_not.mpr ⟨a,win⟩)]
  unfold SelectionDecision.tied
  rw [top, Finset.image_singleton]
  simp [SelectionDecision.drawAt,group,a,u]

theorem nextChoice :
    let r := (WholeClickDelivered.ready {WholeClick.Example.i₂ with raw := base}).raw
    selected (run r) = some 1 ∧ WholeClick.Example.used (run r) = none := by
  dsimp only
  rw [nextInput]
  have hs : SelectionRunRecord.stop changed peerBefore = .ok stop := (SelectionFeasibility.stops _).1
  rw [(finishValid _ _ (show dispose changed = .ok peerBefore from peersBefore) (by decide +kernel) hs).1]
  have cost : work (m changed) (code peerBefore) = 92 := by
    rw [SelectionRunRecord.Example.workEq,work,pairList]
    decide +kernel
  change SelectionExpandedExplanation.chosen (liveRun (m changed) (code peerBefore) temp none 92) = _ ∧
    SelectionExpandedExplanation.used (liveRun (m changed) (code peerBefore) temp none 92) = _
  rw [sameWithin _ _ _ _ _ cost.le hs,winner]
  simp [receipt,SelectionExpandedExplanation.chosen,SelectionExpandedExplanation.used,SelectionDecision.key,forced]
  exact (Prod.mk.inj (atPair changed 0)).2
end Peers
end
end DarkTower.WarMachine.WholeClickEvidence
