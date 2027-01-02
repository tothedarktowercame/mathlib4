import DarkTower.WarMachine.SituatedChancesChoice
import DarkTower.WarMachine.PartRefutedClick
import DarkTower.WarMachine.LifecycleRetype
import DarkTower.WarMachine.LifecycleStartTable
import DarkTower.WarMachine.SituatedNoReturn

/-!
# A learned starting belief at the hole

The starting table can replace the prior on an unjudged row. An ordinary
fill or worker report belongs to its named row. An accepted split records
its judgments in the split ledger, even when it adds no fill to the trail.

Only an absent belief or the birth half can be fresh. A half imported
without a record is indistinguishable from the birth half.
-/

namespace DarkTower.WarMachine.LifecycleStartChoice

open LifecycleClick (Action EntryOn SavedOn)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstStep (stopG)
open LifecycleStartLearning (Counts price seed)
open LifecycleTurn (CostBucket)
open SituatedTypingChoice.Forecast (chance adequateValue passing)
open scoped Classical
noncomputable section

/-- Provisional lower bound, ruled by claude-67 in item 112. -/
def floor : ℚ := 1/5

def start (lower : ℚ) (c : Counts) : ℚ := max lower c.raw

theorem seedStart : start floor seed = 1/2 := by
  rw [start,LifecycleStartLearning.initialValue.2.1,floor]
  norm_num

theorem floorBeatsStop (c : Counts) :
    LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) (start floor c) := by
  rw [LifecycleClick.startWin]
  exact LifecycleClick.monotoneWin
    (le_trans (show (1/6 : ℚ) ≤ floor by norm_num [floor]) (le_max_left _ _))
    ((LifecycleStartLearning.comparison _).mpr LifecycleStartLearning.prices.2.2.2)

variable {V : Type} [Fintype V] [DecidableEq V]

def namesResult (i : String) : EntryOn V → Bool
  | .fill _ o .. => o.holeId == i
  | .notDone id .. => id == i
  | .partRefuted n => n.parent.isSome && n.reading.holeId == i
  | _ => false

/-- An accepted split supplies beliefs to its children and to its parent
if the parent comes back. An ended split still records both. -/
def hasOwnResult (s : SavedOn V) (i : String) : Bool :=
  s.trail.any (namesResult i) ||
    s.splits.any (fun e => e.accepted &&
      (e.proposal.parent.hole.id == i || e.proposal.parts.any (fun p => p.id == i)))

def fresh (s : SavedOn V) (i : String) : Bool :=
  !hasOwnResult s i && match LifecycleStartLearning.recorded s i with
  | none => true
  | some b => b == 1/2

theorem freshAfterRejectedSplit (s : SavedOn V) (e : LifecycleClick.SplitEntry V)
    (rejected : e.accepted = false) (i : String) :
    fresh {s with splits := s.splits ++ [e]} i = fresh s i := by
  simp [fresh,hasOwnResult,LifecycleStartLearning.recorded,List.any_append,rejected]

def prior (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) : ℚ :=
  if fresh s i then start lower c else LifecycleClick.prior s (.attemptFill i)

def holeScore (lower : ℚ) (c : Counts) (s : SavedOn V) (m : Finset Action) (a : ↥m) :=
  let t := s.current.getD LifecyclePreferenceTable.startReadout
  match a.val with
  | .attemptFill i => LifecycleCostLearning.score t.costs .attemptFill (prior lower c s i) .attempt t.preference
  | _ => LifecycleClick.holeScore s m a

def beats (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) :=
  LifecycleClick.liveWins s.current (prior lower c s i)

theorem reads (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String)
    (new : fresh s i = true) (m : Finset Action)
    (a : ↥m) (ha : a.val = .attemptFill i) :
    holeScore lower c s m a =
      let t := s.current.getD LifecyclePreferenceTable.startReadout
      LifecycleCostLearning.score t.costs .attemptFill (start lower c) .attempt t.preference := by
  simp [holeScore,prior,ha,new]

theorem beatsComparison (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String)
    (m : Finset Action) (a b : ↥m) (ha : a.val = .attemptFill i) (hb : b.val = .stop) :
    beats lower c s i ↔ holeScore lower c s m a < holeScore lower c s m b := by
  simp only [beats,holeScore,ha,hb,LifecycleClick.holeScore]
  cases h : s.current with
  | none => exact (LifecycleCostLearning.startWins _).symm
  | some _ => exact Iff.rfl

theorem priorAtSeed (s : SavedOn V) (i : String) :
    prior floor seed s i = LifecycleClick.prior s (.attemptFill i) := by
  by_cases h : fresh s i = true
  · rw [prior,if_pos h,seedStart]
    change (1/2 : ℚ) = (LifecycleStartLearning.recorded s i).getD (1/2)
    cases e : LifecycleStartLearning.recorded s i with
    | none => rfl
    | some b =>
      have hb : b = 1/2 := by
        unfold fresh at h
        rw [e] at h
        simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
        exact h.2
      simp [hb]
  · simp [prior,h]

theorem asToday (s : SavedOn V) (m : Finset Action) (a : ↥m) :
    holeScore floor seed s m a = LifecycleClick.holeScore s m a := by
  cases h : a.val <;> simp [holeScore,LifecycleClick.holeScore,h,priorAtSeed]

/-- The stored quarter is preserved even though both histories are empty. -/
theorem storedQuarter (lower : ℚ) (c : Counts) :
    let s := SituatedHandOver.Example.mixed (1/4)
    fresh s "other" = false ∧ prior lower c s "other" = 1/4 := by
  have hn : fresh (SituatedHandOver.Example.mixed (1/4)) "other" = false := by decide +kernel
  exact ⟨hn,by rw [prior,if_neg (by rw [hn]; decide),SituatedHandOver.Example.scalar]⟩

/-- The ordinary plan's fresh addition uses the same fill belief. -/
def requestChance (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) : ℝ :=
  chance 1 (SituatedHandOver.bound (LifecycleClick.typingBelief s i))
    (if fresh s i then start lower c else provisional.adequacy)

theorem requestAtSeed (s : SavedOn V) (i : String) :
    requestChance floor seed s i = SituatedHandOver.requestChance s i := by
  rw [requestChance,seedStart,show provisional.adequacy = (1/2 : ℚ) from rfl,ite_self]
  rfl

theorem chanceAtFloor (c : Counts) (s : SavedOn V) (i : String)
    (low : c.raw ≤ floor) (new : fresh s i = true) (half : LifecycleClick.typingBelief s i = 1/2) :
    requestChance floor c s i = 13/100 := by
  rw [requestChance,half,if_pos new,start,max_eq_left low]
  norm_num [floor,chance,SituatedHandOver.bound,adequateValue,passing,provisional]

section Plan

theorem startBounds (lower : ℚ) (c : Counts) (hi : lower ≤ 1) :
    0 ≤ start lower c ∧ start lower c ≤ 1 :=
  ⟨le_trans (LifecycleStartLearning.rawBounds c).1.le (le_max_right _ _),
    max_le hi (LifecycleStartLearning.rawBounds c).2.le⟩

private theorem chanceBounds (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (s : SavedOn V) (i : String) :
    0 ≤ requestChance lower c s i ∧ requestChance lower c s i ≤ 1 := by
  let b := LifecycleClick.typingBelief s i
  have blo : (0 : ℝ) ≤ SituatedHandOver.bound b := by
    exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have bhi : (SituatedHandOver.bound b : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  let fill := if fresh s i then start lower c else provisional.adequacy
  have within : 0 ≤ fill ∧ fill ≤ 1 := by
    unfold fill
    split
    · exact startBounds lower c hi
    · norm_num [provisional]
  have lo : (0 : ℝ) ≤ fill := by exact_mod_cast within.1
  have up : (fill : ℝ) ≤ 1 := by exact_mod_cast within.2
  change 0 ≤ chance 1 (SituatedHandOver.bound b) fill ∧
    chance 1 (SituatedHandOver.bound b) fill ≤ 1
  rw [chance,adequateValue,passing]
  norm_num
  constructor <;> nlinarith [mul_nonneg blo lo, mul_nonneg (sub_nonneg.mpr bhi) (sub_nonneg.mpr up),
    mul_nonneg blo (sub_nonneg.mpr up)]

def attempts (lower : ℚ) (c : Counts) (v : LifecycleClick.ViewOn V) (s : SavedOn V) :=
  ((LifecycleClick.actions v s).biUnion fun a => match a with
    | .attemptFill i => {i}
    | _ => ∅).filter (beats lower c s)

def rate (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) :=
  SituatedTypingChoice.Forecast.pass (SituatedHandOver.bound (prior lower c s i))

private theorem rateBounds (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) :
    0 ≤ rate lower c s i ∧ rate lower c s i ≤ 1 := by
  let b := prior lower c s i
  have a : (0 : ℝ) ≤ SituatedHandOver.bound b := by
    exact_mod_cast le_max_left (0:ℚ) (min 1 b)
  have b' : (SituatedHandOver.bound b : ℝ) ≤ 1 := by
    exact_mod_cast max_le (by norm_num : (0:ℚ) ≤ 1) (min_le_left 1 b)
  change 0 ≤ SituatedTypingChoice.Forecast.pass (SituatedHandOver.bound b) ∧
    SituatedTypingChoice.Forecast.pass (SituatedHandOver.bound b) ≤ 1
  rw [passing]
  constructor <;> linarith

def prediction (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (v : LifecycleClick.ViewOn V)
    (fits : LifecycleFirstFit.Catalogue V) (s : SavedOn V) :=
  SituatedHandOver.predict (attempts lower c v s) s.mission.wantOf (rate lower c s)
    (SituatedHandOver.yields fits s)
    (fun i => requestChance lower c s (fits.get i).1.rowId)
    (rateBounds lower c s) (fun _ => chanceBounds lower c hi s _)
    (SituatedHandOver.context s (fun i => (fits.get i).1.rowId))

/-- The named-fit branch of the ordinary planner. The eligibility test,
credits, endpoint context and translation of winners are the existing ones. -/
def namedPlan (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (v : LifecycleClick.ViewOn V)
    (fits : LifecycleFirstFit.Catalogue V) (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T) :=
  SituatedNextMove.winnersFor fits s ht ∅
    (.inl (SituatedMissionTrial.trial v fits s (prediction lower c hi v fits s) ht))

theorem namedPlanAtSeed (v : LifecycleClick.ViewOn V) (fits : LifecycleFirstFit.Catalogue V)
    (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T) :
    namedPlan floor seed (by norm_num [floor]) v fits s ht =
      SituatedNextMove.winnersFor fits s ht ∅
        (.inl (SituatedMissionTrial.trial v fits s (SituatedHandOver.forecast v fits s) ht)) := by
  have work : attempts floor seed v s = SituatedHandOver.attempts v s := by
    ext i
    simp only [attempts,SituatedHandOver.attempts,Finset.mem_filter,beats,LifecycleClick.beats,priorAtSeed]
    rfl
  have pass : rate floor seed s = SituatedHandOver.rate s := by
    funext i
    simp [rate,SituatedHandOver.rate,priorAtSeed]
  have same : prediction floor seed (by norm_num [floor]) v fits s = SituatedHandOver.forecast v fits s := by
    unfold prediction SituatedHandOver.forecast
    simp [work,pass,requestAtSeed]
  simp [namedPlan,same]

/-- The extra question starts with the same adequacy as today. The
fill component is learned only for a fresh parent. -/
def questionChance (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) : ℝ :=
  if fresh s i then chance 1 provisional.adequacy (start lower c) else SituatedHandOver.added

private theorem questionBounds (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (s : SavedOn V) (i : String) :
    0 ≤ questionChance lower c s i ∧ questionChance lower c s i ≤ 1 := by
  unfold questionChance
  split
  · have h₀ : (0 : ℝ) ≤ start lower c := by exact_mod_cast (startBounds lower c hi).1
    have h₁ : (start lower c : ℝ) ≤ 1 := by exact_mod_cast (startBounds lower c hi).2
    rw [chance,adequateValue,passing]
    norm_num [provisional]
    constructor <;> linarith
  · exact SituatedSplitRow.successBounds (.inl "" : SituatedSplitRow.Candidate V)

/-- Named typings and requests share the same fill component. Proposal
approval and the reviewer law come from the original comparison. -/
def chances (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (fits : LifecycleFirstFit.Catalogue V)
    (s : SavedOn V) : SituatedChancesChoice.Chances fits :=
  { SituatedChancesChoice.today fits s with
    request := fun i => ⟨requestChance lower c s i, chanceBounds lower c hi s i⟩
    typing := fun i => ⟨requestChance lower c s (fits.get i).1.rowId, chanceBounds lower c hi s _⟩
    fill := prior lower c s
    question := fun i => ⟨questionChance lower c s i,questionBounds lower c hi s i⟩ }

theorem chancesAtSeed (fits : LifecycleFirstFit.Catalogue V) (s : SavedOn V) :
    chances floor seed (by norm_num [floor]) fits s = SituatedChancesChoice.today fits s := by
  apply SituatedChancesChoice.Chances.ext
  · funext i; exact Subtype.ext (requestAtSeed s i)
  · funext i; exact Subtype.ext (requestAtSeed s (fits.get i).1.rowId)
  · exact funext (priorAtSeed s)
  · funext i
    apply Subtype.ext
    change questionChance floor seed s i = SituatedHandOver.added
    rw [questionChance,seedStart]
    split <;> rfl
  · rfl

theorem wholePlanAsToday (v : LifecycleClick.ViewOn V) (fits : LifecycleFirstFit.Catalogue V)
    (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T) (hand : SituatedFitRow.InHand v fits s) :
    let ch := chances floor seed (by norm_num [floor]) fits s
    SituatedChancesChoice.winners v fits s ch ht = SituatedNextMove.winners v fits s ht hand ∧
    SituatedChancesChoice.holeTies v fits s ch = SituatedNextMove.holeTies v s ∧
    SituatedChancesChoice.handOver v fits s ch = SituatedNextMove.handOver v s ∧
    SituatedChancesChoice.choose v fits s ch ht = SituatedNextMove.choose v fits s ht hand := by
  dsimp only
  rw [chancesAtSeed]
  exact SituatedChancesChoice.asToday v fits s ht hand

end Plan

section FirstAttempt

open LifecycleStartLearning (Move Receipt Table)

/-- Use the same freshness check for reading and teaching. A move supplies
an observation only when its first new entry is an accepted fill of that row. -/
def readFirst (m : Move V) : Option Receipt := do
  let .attemptFill i := m.action | none
  let _ ← m.before.mission.rows.find? fun r => r.hole.id == i
  if !fresh m.before i then none else
    let .fill _ o .. ← m.after.trail[m.before.trail.length]? | none
    if o.holeId == i then some ⟨(m.before.mission.entry.id,i),m.receipt,o.value⟩ else none

def replayFirst (t : Table) (moves : List (Move V)) :=
  LifecycleStartLearning.carry t (moves.filterMap readFirst)

private abbrev firstTyping := LifecycleRetype.Example.firstTyping
private abbrev firstFailure := LifecycleRetype.Example.failed
private abbrev typedAgain := LifecycleRetype.Example.result .adequate
private abbrev laterFill := LifecycleRetype.Example.completed
private def firstMeasure : LifecycleCostLearning.Receipt := ⟨"first",.attemptFill,.whole .low⟩
private def secondMeasure : LifecycleCostLearning.Receipt := ⟨"second",.attemptFill,.whole .low⟩
private def firstMove : Move Unit := ⟨.attemptFill "initial",firstTyping,firstFailure,some firstMeasure⟩
private def secondMove : Move Unit := ⟨.attemptFill "initial",typedAgain,laterFill,some secondMeasure⟩
private def firstReading : Receipt :=
  ⟨(firstTyping.mission.entry.id,"initial"),some firstMeasure,.recordedMismatch⟩

/-- The ordinary birth half teaches on the first measured judgment. The
same row still has its history after its statement is replaced. -/
theorem firstAttemptOnce :
    LifecycleStartLearning.recorded firstTyping "initial" = some (1/2) ∧
    LifecycleStartLearning.recorded typedAgain "initial" = some (1/2) ∧
    readFirst firstMove = some firstReading ∧ readFirst secondMove = none ∧
    replayFirst LifecycleStartLearning.initial [firstMove,firstMove,secondMove] =
      replayFirst LifecycleStartLearning.initial [firstMove,secondMove] ∧
    (replayFirst LifecycleStartLearning.initial [firstMove,secondMove]).counts.total = 11 := by
  have one : readFirst firstMove = some firstReading := by
    unfold firstMove firstReading firstTyping firstFailure
    rw [LifecycleRetype.Example.typed,LifecycleRetype.Example.failed,LifecycleRetype.Example.diagnosed]
    simp [readFirst,LifecycleClick.state,LifecycleStart.row, fresh,hasOwnResult,namesResult,
      LifecycleStartLearning.recorded,LifecycleRetype.Example.oldTrail,LifecycleRetype.Example.faultEntry,
      LifecycleRetype.Example.fail,LifecycleClick.evidence,LifecycleClick.altNote]
  have two : readFirst secondMove = none := by
    have old : fresh typedAgain "initial" = false := by
      rw [show typedAgain = LifecycleRetype.Example.result .adequate from rfl,LifecycleRetype.Example.written]
      rfl
    simp [readFirst,secondMove,old]
  refine ⟨?_,?_,one,two,?_,?_⟩
  · unfold firstTyping
    rw [LifecycleRetype.Example.typed]
    rfl
  · unfold typedAgain
    rw [LifecycleRetype.Example.written]
    rfl
  · simp only [replayFirst,List.filterMap_cons,List.filterMap_nil,one,two,
      LifecycleStartLearning.carry,List.foldl_cons,List.foldl_nil,LifecycleStartLearning.once]
  · simp only [replayFirst,List.filterMap_cons,List.filterMap_nil,one,two]
    rw [show LifecycleStartLearning.carry LifecycleStartLearning.initial [firstReading] =
      LifecycleStartLearning.update LifecycleStartLearning.initial firstReading from rfl,
      show (LifecycleStartLearning.update LifecycleStartLearning.initial firstReading).counts =
        LifecycleStartLearning.add seed .recordedMismatch from rfl,
      LifecycleStartLearning.addTotal,LifecycleStartLearning.initialValue.1]
    norm_num

end FirstAttempt

section RestoredParent

open WholeClick.SplitExample (partA partB passedA proofReply follow proposedTrail endMark)
open WholeClick.SplitExample.Continue (firstA finalTrail trails)
open WholeClick.SplitExample.Continue.RefutePart (afterReport afterRows diagnosis entry failed partRow)
open LifecycleSplit.Example (a b)
open LifecycleSplit.Example.Refusal (parent answer offeredDraft)
open LifecycleSplit (fromList)
open LifecycleSplit.Refuted (recorded refusal standing openPart lower returned parentBack)
open LifecycleHoleContext (held Filled)
open LifecycleTurn (JudgeIndependent)

private def reviewedPart := {failed with belief := some (122/243)}
private def reviewedReport : EntryOn Bool :=
  .notDone "B" partB.statement "worker" "cannot produce this part" "work-B" (1098/1219) (122/243)
    [] partRow.hole.place.reading.contentHash

private def reviewedSave : SavedOn Bool :=
  {afterReport with
    mission := {afterReport.mission with rows := [passedA,reviewedPart]}
    trail := firstA.trail ++
      [follow.lengthEntry 4,reviewedReport]}

private theorem reviewedRefusal : refusal reviewedSave entry diagnosis = none := by
  have openB : ¬LifecycleClick.settled reviewedSave reviewedPart := by
    simp [LifecycleClick.settled,reviewedSave,reviewedPart,afterRows.2.1,afterRows.2.2.1,
      afterRows.2.2.2.1,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecyclePlanBoundary.freeCredit,held,Filled,Finset.subset_iff,passedA,failed,partRow,
      LifecycleSplit.child,partA,partB,a,b,LifecycleHoleContext.fill,proofReply,answer,
      offeredDraft,fromList,parent,LifecycleStart.row]
  have ok : openPart reviewedSave entry "B" :=
    ⟨partB,by simp [entry,proofReply,answer,partB],rfl,reviewedPart,by simp [reviewedSave],rfl,rfl,openB⟩
  unfold refusal
  simp only [show diagnosis.holeId = "B" from rfl,ok,not_true_eq_false,if_false]
  simp [standing,reviewedSave,reviewedPart,reviewedReport,afterRows.2.2.2.2,entry,LifecycleSplit.absent,
    proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,passedA,failed,partRow,
    LifecycleSplit.child,partA,partB,a,b,LifecycleHoleContext.fill,diagnosis,JudgeIndependent,
    LifecycleSplit.Refuted.usedReading,LifecycleSplit.repeatedRevision,finalTrail,
    trails.2,trails.1,proposedTrail,WholeClick.TraceOn.lengthEntry,endMark,LifecycleClick.evidence,
    LifecycleSplit.Example.ballot,LifecycleSplit.Example.reading,LifecycleTurn.Examples.obs,provisional]

private def restoredHalf := recorded reviewedSave "B" 0 diagnosis

/-- The actual refutation writer restores the parent at the product
(243/244) * (122/243). The ended ledger identifies whose belief it is. -/
theorem restoredParent (lowerBound : ℚ) (c : Counts) :
    LifecycleStartLearning.recorded restoredHalf "initial" = some (1/2) ∧
    fresh restoredHalf "initial" = false ∧ prior lowerBound c restoredHalf "initial" = 1/2 := by
  have entries : reviewedSave.splits = [entry] := afterRows.2.2.2.2
  have index : reviewedSave.splits[0]? = some entry := by rw [entries]; rfl
  have below : lower reviewedSave proofReply = [] := LifecycleSplit.Refuted.flat _ _ (by
    simp [entries,entry,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,a,b])
  have restored : (parentBack reviewedSave proofReply).belief = some (1/2) := by
    unfold parentBack
    rw [below]
    norm_num [List.find?_cons,show ("A" == "B") = false from rfl,
      show ("B" == "B") = true from rfl,LifecycleSplit.returnNeeds,LifecycleSplit.belief,LifecycleClick.prior,
      reviewedSave,reviewedPart,proofReply,answer,offeredDraft,fromList,parent,LifecycleStart.row,
      passedA,failed,partRow,LifecycleSplit.child,partA,partB,a,b,LifecycleHoleContext.fill]
  have rows : restoredHalf.mission.rows = (returned reviewedSave proofReply).mission.rows := by
    unfold restoredHalf recorded
    simp only [show diagnosis.holeId = "B" from rfl,ne_eq,not_true_eq_false,if_false,index,
      LifecycleSplit.Refuted.retire,LifecycleSplit.Refuted.write,reviewedRefusal,
      LifecycleSplit.Refuted.mark,show entry.proposal = proofReply from rfl]
  have ledger : restoredHalf.splits = [{entry with ended := true}] := by
    unfold restoredHalf recorded
    simp only [show diagnosis.holeId = "B" from rfl,ne_eq,not_true_eq_false,if_false,index,
      LifecycleSplit.Refuted.retire,LifecycleSplit.Refuted.write,reviewedRefusal,LifecycleSplit.Refuted.mark,
      show entry.proposal = proofReply from rfl,below]
    change (reviewedSave.splits.map fun e => if e ∈ [entry] then {e with ended := true} else e) = _
    simp [entries,show entry.proposal = proofReply from rfl]
  have belief : LifecycleStartLearning.recorded restoredHalf "initial" = some (1/2) := by
    unfold LifecycleStartLearning.recorded
    rw [rows]
    change ((parentBack reviewedSave proofReply :: _).find? _).bind _ = _
    rw [List.find?_cons]
    change (some (parentBack reviewedSave proofReply)).bind _ = _
    exact restored
  have no : fresh restoredHalf "initial" = false := by
    have split : (restoredHalf.splits.any fun e => e.accepted &&
        (e.proposal.parent.hole.id == "initial" || e.proposal.parts.any (fun p => p.id == "initial"))) = true := by
      rw [ledger]
      rfl
    simp [fresh,hasOwnResult,split]
  refine ⟨belief,no,?_⟩
  rw [prior,if_neg (by rw [no]; decide)]
  change (LifecycleStartLearning.recorded restoredHalf "initial").getD (1/2) = _
  rw [belief]
  rfl

end RestoredParent

section ConstructedHistory

open LifecycleStartLearning (Table Receipt initial carry add betweenClicks)

private def keyName (n : ℕ) := String.ofList (List.replicate n 'x')

private theorem keyName_injective : Function.Injective keyName := by
  intro i j h
  simpa [keyName,String.length_ofList] using congrArg String.length h

/-- Distinct missions and measurement ids. Cheap failures isolate the
effect of the start table from a rise in the price of an attempt. -/
def missReceipt (n : ℕ) : Receipt :=
  ⟨(keyName n,"initial"),some ⟨keyName n,.attemptFill,.whole .low⟩,.recordedMismatch⟩

def misses : ℕ → List Receipt
  | 0 => []
  | n+1 => misses n ++ [missReceipt n]

private theorem carryMisses (n : ℕ) (bound : n ≤ 20) :
    let t := carry initial (misses n)
    t.counts = LifecycleStartLearning.sequence n ∧
    (∀ i, (keyName i,"initial") ∈ t.seen ↔ i < n) ∧
    (∀ i, keyName i ∈ t.used ↔ i < n) := by
  induction n with
  | zero => simp [misses,carry,initial,LifecycleStartLearning.sequence]
  | succ n ih =>
    obtain ⟨counts,seen,used⟩ := ih (by omega)
    rw [misses,betweenClicks]
    have new : (keyName n,"initial") ∉ (carry initial (misses n)).seen := by simp [seen]
    have unused : keyName n ∉ (carry initial (misses n)).used := by simp [used]
    have moved : add (LifecycleStartLearning.sequence n) .recordedMismatch = LifecycleStartLearning.sequence (n+1) := by
      simp only [LifecycleStartLearning.sequence,add,LifecycleStartLearning.failed,
        LifecycleStartLearning.followsRaw n (by omega)]
    rw [show carry (carry initial (misses n)) [missReceipt n] =
      LifecycleStartLearning.update (carry initial (misses n)) (missReceipt n) from rfl]
    simp only [missReceipt,LifecycleStartLearning.update,if_neg new,if_neg unused,
      LifecycleCostLearning.Receipt.level,Option.isSome_some,and_self,if_true]
    refine ⟨by simpa only [counts] using moved,?_,?_⟩
    · intro i
      simp only [Finset.mem_insert,Prod.mk.injEq,and_true,seen]
      rw [keyName_injective.eq_iff]
      omega
    · intro i
      simp only [Finset.mem_insert,used]
      rw [keyName_injective.eq_iff]
      omega

theorem measuredPrefix (n : ℕ) (bound : n ≤ 20) :
    (carry initial (misses n)).counts = LifecycleStartLearning.sequence n := (carryMisses n bound).1

end ConstructedHistory

/-- At these prefixes the verified miss recurrence stays within the
interval where the new floor matters only to the next read. -/
theorem crossings :
    start floor (LifecycleStartLearning.sequence 8) > 3/10 ∧ start floor (LifecycleStartLearning.sequence 9) < 3/10 ∧
    start floor (LifecycleStartLearning.sequence 13) > 1/4 ∧ start floor (LifecycleStartLearning.sequence 14) < 1/4 ∧
    start floor (LifecycleStartLearning.sequence 19) > floor ∧ start floor (LifecycleStartLearning.sequence 20) = floor := by
  have l8 := (LifecycleStartLearning.enclosed 8 (by decide +kernel)).1
  have u9 := (LifecycleStartLearning.enclosed 9 (by decide +kernel)).2
  have l13 := (LifecycleStartLearning.enclosed 13 (by decide +kernel)).1
  have u14 := (LifecycleStartLearning.enclosed 14 (by decide +kernel)).2
  have l19 := (LifecycleStartLearning.enclosed 19 (by decide +kernel)).1
  have u20 := (LifecycleStartLearning.enclosed 20 (by decide +kernel)).2
  unfold start
  exact ⟨lt_of_lt_of_le ((by decide +kernel) : (3/10 : ℚ) < LifecycleStartLearning.lo 8)
      (l8.trans (le_max_right _ _)),
    max_lt (by norm_num [floor]) (u9.trans_lt (by decide +kernel)),
    lt_of_lt_of_le ((by decide +kernel) : (1/4 : ℚ) < LifecycleStartLearning.lo 13)
      (l13.trans (le_max_right _ _)),
    max_lt (by norm_num [floor]) (u14.trans_lt (by decide +kernel)),
    lt_of_lt_of_le ((by decide +kernel) : floor < LifecycleStartLearning.lo 19)
      (l19.trans (le_max_right _ _)),
    max_eq_left (u20.trans (by decide +kernel))⟩

theorem neverBelowFloor (c : Counts) : floor ≤ start floor c := le_max_left _ _

theorem firstTurn (n : ℕ) :
    (start floor (LifecycleStartLearning.sequence n) < 3/10 ↔ 9 ≤ n) ∧
    (start floor (LifecycleStartLearning.sequence n) < 1/4 ↔ 14 ≤ n) ∧
    (start floor (LifecycleStartLearning.sequence n) = floor ↔ 20 ≤ n) := by
  have fall : Antitone (fun n => start floor (LifecycleStartLearning.sequence n)) := by
    intro i j h
    exact max_le_max le_rfl (antitone_nat_of_succ_le (f := fun n => (LifecycleStartLearning.sequence n).raw) LifecycleStartLearning.falling h)
  obtain ⟨a,b,c,d,e,f⟩ := crossings
  refine ⟨⟨?_,fun h => (fall h).trans_lt b⟩,⟨?_,fun h => (fall h).trans_lt d⟩,
    ⟨?_,fun h => le_antisymm ((fall h).trans f.le) (neverBelowFloor _)⟩⟩
  · intro hn
    by_contra h
    exact (not_lt_of_ge ((fall (show n ≤ 8 by omega)).trans' a.le)) hn
  · intro hn
    by_contra h
    exact (not_lt_of_ge ((fall (show n ≤ 13 by omega)).trans' c.le)) hn
  · intro hn
    by_contra h
    exact e.not_ge ((fall (show n ≤ 19 by omega)).trans hn.le)

/-- Two attempt columns with the same current costs and starting
preference. Stopping is the third entry in the comparison. -/
def seedAttemptScore (b : ℚ) := LifecycleCostLearning.score LifecycleCostLearning.seed .attemptFill b .attempt

def seedStopScore :=
  LifecycleCostLearning.score LifecycleCostLearning.seed .stop provisional.adequacy .returnToOperator

theorem todayScores :
    seedAttemptScore (start floor seed) < seedAttemptScore (1/4) ∧
    seedAttemptScore (start floor seed) < seedStopScore := by
  refine ⟨?_,floorBeatsStop seed⟩
  rw [seedStart]
  exact (LifecycleStartLearning.ordered _ _).mpr
    (LifecycleStartLearning.better (by norm_num) (by norm_num) (by norm_num))

theorem nearScores :
    let b := start floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 13)).counts
    seedAttemptScore b < seedAttemptScore (1/4) ∧ seedAttemptScore b < seedStopScore := by
  dsimp only
  rw [measuredPrefix 13 (by decide +kernel)]
  refine ⟨(LifecycleStartLearning.ordered _ _).mpr
    (LifecycleStartLearning.better (by norm_num) crossings.2.2.1 ?_),floorBeatsStop _⟩
  exact max_le (by norm_num [floor]) (((LifecycleStartLearning.enclosed 13 (by decide +kernel)).2).trans (by decide +kernel))

theorem changedScores :
    let b := start floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 14)).counts
    seedAttemptScore (1/4) < seedAttemptScore b ∧ seedAttemptScore (1/4) < seedStopScore := by
  dsimp only
  rw [measuredPrefix 14 (by decide +kernel)]
  have score := (LifecycleStartLearning.ordered _ _).mpr
    (LifecycleStartLearning.better (le_trans (by norm_num [floor]) (neverBelowFloor _))
      crossings.2.2.2.1 (by norm_num))
  exact ⟨score,score.trans (floorBeatsStop _)⟩

private theorem menuAttempt (v : LifecycleClick.ViewOn V) (s : SavedOn V) (i : String) :
    Action.attemptFill i ∈ LifecycleClick.actions v s ↔
      ∃ r ∈ s.mission.rows, ¬ LifecycleClick.settled s r ∧ LifecycleClick.canFill s r i := by
  simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
  simp only [reduceCtorEq,false_or]
  apply exists_congr
  intro r
  by_cases done : LifecycleClick.settled s r
  · simp [done]
  by_cases work : LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "")
  · simp [done,work,LifecycleClick.noAttemptOffer,LifecycleClick.canFill]
    grind
  · simp [done,work,LifecycleClick.canFill]
    grind

section Hole

/-- All typed work offers and stop, with the click's own minimization. -/
def holeTies (lower : ℚ) (c : Counts) (v : LifecycleClick.ViewOn V) (s : SavedOn V) :=
  let m := SituatedNextMove.holeMenu v s
  (Finset.univ.filter fun a : ↥m => ∀ b : ↥m, holeScore lower c s m a ≤
    holeScore lower c s m b).image Subtype.val

theorem holeAsToday (v : LifecycleClick.ViewOn V) (s : SavedOn V) :
    holeTies floor seed v s = SituatedNextMove.holeTies v s := by
  simp [holeTies,SituatedNextMove.holeTies,asToday]

private theorem soleHole (lower : ℚ) (c : Counts) (v : LifecycleClick.ViewOn V) (s : SavedOn V)
    (a : ↥(SituatedNextMove.holeMenu v s))
    (least : ∀ b : ↥(SituatedNextMove.holeMenu v s), b ≠ a →
      holeScore lower c s _ a < holeScore lower c s _ b) :
    holeTies lower c v s = {a.val} := by
  classical
  ext x
  simp only [holeTies,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨b,h,rfl⟩
    by_cases same : b = a
    · exact congrArg Subtype.val same
    · exact (not_lt_of_ge (h a) (least b same)).elim
  · intro h
    subst x
    refine ⟨a,?_,rfl⟩
    intro b
    by_cases same : b = a
    · simp [same]
    · exact (least b same).le

open SituatedHandOver.Example (another typedRow twoFailed twoView)
open LifecycleFirstFit.Example (two other mission ctx0 input)
open LifecycleStart (row)
open LifecycleHoleContext (held Filled)

/-- Constructed save with two typed rows. The stored quarter is the older
row and the new row has the birth half. -/
def twoOffers : SavedOn (Fin 3) :=
  {twoFailed with mission := {twoFailed.mission with
    rows := [row input,typedRow (1/4),{another with belief := some (1/2)}]}}

theorem twoMenu :
    SituatedNextMove.holeMenu twoView twoOffers =
      {.attemptFill "other",.attemptFill "another",.stop} := by
  have work (i : String) : Action.attemptFill i ∈ LifecycleClick.actions twoView twoOffers ↔
      i = "other" ∨ i = "another" := by
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,twoOffers,twoFailed,another,SituatedHandOver.Example.mixed,typedRow,other,row,
      two,mission,ctx0,Finset.subset_iff]
    grind
  ext a
  cases a <;> simp [SituatedNextMove.holeMenu,work,
    show Action.stop ∈ LifecycleClick.actions twoView twoOffers by simp [LifecycleClick.actions,LifecycleClick.menu]]

private theorem twoScores (c : Counts) (a : ↥(SituatedNextMove.holeMenu twoView twoOffers)) :
    holeScore floor c twoOffers _ a =
      if a.val = .attemptFill "other" then seedAttemptScore (1/4)
      else if a.val = .attemptFill "another" then seedAttemptScore (start floor c)
      else seedStopScore := by
  have h := (congrArg (fun m : Finset Action => a.val ∈ m) (twoMenu)).mp a.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  have old : fresh twoOffers "other" = false := by decide +kernel
  have new : fresh twoOffers "another" = true := by decide +kernel
  rcases h with h | h | h <;> simp [holeScore,LifecycleClick.holeScore,prior,old,new,h,
    seedAttemptScore,seedStopScore,LifecyclePreferenceTable.startReadout,LifecyclePreferenceTable.Readout.preference,
    show twoOffers.current = none from rfl,show LifecycleClick.prior twoOffers (.attemptFill "other") = 1/4 from rfl]

private theorem newWins (c : Counts)
    (older : seedAttemptScore (start floor c) < seedAttemptScore (1/4))
    (stop : seedAttemptScore (start floor c) < seedStopScore) :
    holeTies floor c twoView twoOffers = {.attemptFill "another"} := by
  let a : ↥(SituatedNextMove.holeMenu twoView twoOffers) := ⟨.attemptFill "another",by rw [twoMenu]; simp⟩
  apply soleHole floor c twoView twoOffers a
  intro b ne
  have h := (congrArg (fun m : Finset Action => b.val ∈ m) (twoMenu)).mp b.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h
  · simpa [twoScores,a,h] using older
  · exact (ne (Subtype.ext h)).elim
  · simpa [twoScores,a,h] using stop

private theorem oldWins (c : Counts)
    (newer : seedAttemptScore (1/4) < seedAttemptScore (start floor c))
    (stop : seedAttemptScore (1/4) < seedStopScore) :
    holeTies floor c twoView twoOffers = {.attemptFill "other"} := by
  let a : ↥(SituatedNextMove.holeMenu twoView twoOffers) := ⟨.attemptFill "other",by rw [twoMenu]; simp⟩
  apply soleHole floor c twoView twoOffers a
  intro b ne
  have h := (congrArg (fun m : Finset Action => b.val ∈ m) (twoMenu)).mp b.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact (ne (Subtype.ext h)).elim
  · simpa [twoScores,a,h] using newer
  · simpa [twoScores,a,h] using stop

/-- All typed rows and stop. Fourteen distinct first failures change
the unique winner from the fresh row to the row at a quarter. -/
theorem changes :
    SituatedNextMove.holeTies twoView twoOffers = {.attemptFill "another"} ∧
    holeTies floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 14)).counts
      twoView twoOffers = {.attemptFill "other"} :=
  ⟨(holeAsToday _ _).symm.trans (newWins _ todayScores.1 todayScores.2),
    oldWins _ changedScores.1 changedScores.2⟩

theorem near :
    holeTies floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 13)).counts
      twoView twoOffers = {.attemptFill "another"} :=
  newWins _ nearScores.1 nearScores.2

end Hole

section Alarm
open LifecycleCostLearning (wins attemptCost stopCost fixedDirect)
open LifecycleCostLearning.Example (after high charged)

/-- Bound the logarithms in the score at the new floor by the same
five-term series and remainder as LifecycleStartLearning.prices. -/
private theorem bracket (x u : ℝ) (j : ℤ) (v : ℝ)
    (hx : x = 2^j * ((1+u)/(1-u))) (hu : |u| < 1)
    (hj : |(j:ℝ)| ≤ 9)
    (hv : |j * (0.6931471805:ℝ) + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v| +
      2 * (|u|^11/(1-u^2)) < 0.00000008) :
    |Real.log x - v| < 0.00000009 := by
  have hz : (1+u)/(1-u) ≠ 0 := div_ne_zero (by linarith [(abs_lt.mp hu).1])
    (by linarith [(abs_lt.mp hu).2])
  rw [hx,Real.log_mul (by positivity) hz,Real.log_zpow]
  have h := Real.sum_range_sub_log_div_le hu 5
  have b : |Real.log 2 - 0.6931471805| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have d := mul_le_mul hj b (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at d
  rw [abs_le] at d h
  rw [abs_lt]
  have e := le_abs_self ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  have f := neg_le_abs ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  norm_num only [show 2*5+1 = 11 from rfl] at h
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
theorem floorMargin : -0.096 < price floor - stopG ∧ price floor - stopG < -0.095 := by
  have a := bracket (9/10) (-1/19) 0 (-0.105360516)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have b := bracket (1/10) (-1/9) (-3) (-2.302585093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have c := bracket (33/2) (1/65) 4 2.803360381
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have d := bracket (429/400) (29/829) 0 0.069992372
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have e := bracket (1221/50) (-379/2821) 5 3.195402469
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at a b c d e
  norm_num [price,floor,stopG,LifecycleClick.attemptChance,LifecycleClick.clampBelief,passing] at *
  constructor <;> linarith only [a,b,c,d,e]

private theorem costScores (ids : List String) (n : ℕ)
    (h : ∀ k : CostBucket, (LifecycleCostLearning.fresh LifecycleCostLearning.initial.seen
        (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    LifecycleCostLearning.score (after ids).counts .attemptFill floor .attempt =
        ↑(price floor + (((5/21 : ℝ) + n) / (10+n)) * Real.log 2) ∧
    LifecycleCostLearning.score (after ids).counts .stop provisional.adequacy .returnToOperator =
        ↑(stopG + Real.log 2 / 42) := by
  have shifts := charged ids n h
  rw [attemptCost,stopCost,shifts.1,shifts.2,
    show fixedDirect floor = LifecycleClick.direct floor from rfl,LifecycleClick.attemptScore,
    show fixedDirect provisional.adequacy = LifecycleFirstStep.base provisional from
      LifecycleCostLearning.fixedHalf]
  have s := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
  rw [LifecycleFirstStep.projection] at s
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy LifecycleFirstStep.obs
    LifecycleTurnEFE.returnPolicy 0 = _ at s
  rw [s,← EReal.coe_add,← EReal.coe_add]
  exact ⟨rfl,rfl⟩

private def floorCounts := (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 20)).counts
private abbrev alarmView := SituatedMissionTrial.Example.view
private def alarmSave (ids : List String) : SavedOn (Fin 3) :=
  {SituatedHandOver.Example.mixed (1/2) with current := some ⟨(after ids).counts,none⟩}

set_option maxHeartbeats 600000 in
private theorem alarmMenu (ids : List String) :
    SituatedNextMove.holeMenu alarmView (alarmSave ids) = {.attemptFill "other",.stop} := by
  have work (i : String) : Action.attemptFill i ∈ LifecycleClick.actions alarmView (alarmSave ids) ↔
      i = "other" := by
    simp [menuAttempt,alarmSave,SituatedHandOver.Example.mixed,SituatedHandOver.Example.typedRow,
      LifecycleFirstFit.Example.two,LifecycleFirstFit.Example.other,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,LifecycleStart.row,LifecycleClick.canFill,LifecycleClick.settled,
      LifecycleClick.waitingNeed,LifecycleHoleRows.Available,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
  ext a
  cases a <;> simp [SituatedNextMove.holeMenu,work,
    show Action.stop ∈ LifecycleClick.actions alarmView (alarmSave ids) by simp [LifecycleClick.actions,LifecycleClick.menu]]

private theorem alarmScore (ids : List String) (a : ↥(SituatedNextMove.holeMenu alarmView (alarmSave ids))) :
    holeScore floor floorCounts (alarmSave ids) _ a =
      if a.val = .attemptFill "other" then
        LifecycleCostLearning.score (after ids).counts .attemptFill floor .attempt
      else LifecycleCostLearning.score (after ids).counts .stop provisional.adequacy .returnToOperator := by
  have h := (congrArg (fun m : Finset Action => a.val ∈ m) (alarmMenu ids)).mp a.property
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  have f : fresh (alarmSave ids) "other" = true := by
    change fresh (SituatedHandOver.Example.mixed (1/2)) "other" = true
    decide +kernel
  have atFloor : start floor floorCounts = floor := by
    rw [floorCounts,measuredPrefix 20 (by decide)]
    exact crossings.2.2.2.2.2
  rcases h with h | h
  · rw [reads floor floorCounts _ _ f _ _ h,atFloor,if_pos h]
    rfl
  · simp only [holeScore,h,LifecycleClick.holeScore,reduceCtorEq,ite_false]
    rfl

/-- At the learned floor, the full hole menu contains one fresh row and
stop. The second distinct high receipt makes stop the sole winner. -/
theorem alarm :
    holeTies floor floorCounts alarmView (alarmSave ["one"]) = {.attemptFill "other"} ∧
    holeTies floor floorCounts alarmView (alarmSave ["one","two"]) = {.stop} := by
  have h₁ := costScores ["one"] 1 (by intro k; cases k <;> decide)
  have h₂ := costScores ["one","two"] 2 (by intro k; cases k <;> decide)
  constructor
  · let a : ↥(SituatedNextMove.holeMenu alarmView (alarmSave ["one"])) :=
      ⟨.attemptFill "other",by rw [alarmMenu]; simp⟩
    apply soleHole floor floorCounts alarmView (alarmSave ["one"]) a
    intro b ne
    have h := (congrArg (fun m : Finset Action => b.val ∈ m) (alarmMenu ["one"])).mp b.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · exact (ne (Subtype.ext h)).elim
    · have ha : a.val = .attemptFill "other" := rfl
      have strict : LifecycleCostLearning.score (after ["one"]).counts .attemptFill floor .attempt <
          LifecycleCostLearning.score (after ["one"]).counts .stop provisional.adequacy .returnToOperator := by
        rw [h₁.1,h₁.2,EReal.coe_lt_coe_iff]
        norm_num
        linarith [floorMargin.2,Real.log_two_lt_d9]
      simpa only [alarmScore,ha,h,reduceCtorEq,ite_false,ite_true] using strict
  · let a : ↥(SituatedNextMove.holeMenu alarmView (alarmSave ["one","two"])) :=
      ⟨.stop,by rw [alarmMenu]; simp⟩
    apply soleHole floor floorCounts alarmView (alarmSave ["one","two"]) a
    intro b ne
    have h := (congrArg (fun m : Finset Action => b.val ∈ m) (alarmMenu ["one","two"])).mp b.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · have ha : a.val = .stop := rfl
      have strict : LifecycleCostLearning.score (after ["one","two"]).counts .stop
          provisional.adequacy .returnToOperator <
          LifecycleCostLearning.score (after ["one","two"]).counts .attemptFill floor .attempt := by
        rw [h₂.1,h₂.2,EReal.coe_lt_coe_iff]
        norm_num
        linarith [floorMargin.1,Real.log_two_gt_d9]
      simpa only [alarmScore,ha,h,reduceCtorEq,ite_false,ite_true] using strict
    · exact (ne (Subtype.ext h)).elim

end Alarm

section PlanExample

open DarkTower.AIF.CascadeBuild (step factWeight factBase)
open SituatedNoReturn (singleOrder visibleCost)
open SituatedTypingChoice (entropy)
open SituatedHandOver.Example (mixed typedRow oneFit k)
open LifecycleFirstFit.Example (two other mission ctx0 input alt)
open LifecycleStart (row)
open LifecycleHoleContext (held Filled)

private abbrev planView := SituatedHandOver.Example.twoView
private def planSave : SavedOn (Fin 3) :=
  let s := mixed (1/2)
  let want : String → Finset (Fin 3) := fun i => if i = "initial" then {2} else {0,1}
  { s with
    mission := {s.mission with wantOf := want}
    trail := [.fitted (LifecycleClick.note alt "Separate jobs") .fits (some ∅),
      .fill "Jobs clash."
        {(LifecycleClick.evidence .recordedMismatch) with holeId := "other"} (1/2) (1/10)]}

private theorem planFinish : LifecycleClick.finish planSave = ∅ := by
  ext i
  simp [LifecycleClick.finish,planSave,mixed,two,mission,ctx0,row,typedRow,other,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled]

private theorem planWants : SituatedMissionTrial.wanted planSave = ({0,1,2} : Finset (Fin 3)) := by
  ext i
  fin_cases i <;> simp [SituatedMissionTrial.wanted,planSave,mixed,two,typedRow,other,row,Finset.mem_insert]

private theorem planFree : SituatedHandOver.free planSave :=
  SituatedHandOver.noNeeds _ (by simp [planSave,mixed,typedRow,other,row])

private theorem planAllowed :
    SituatedMissionTrial.allowed planView oneFit planSave {k} ∅ := by
  have original := SituatedHandOver.Example.openRow
  have ok : SituatedMissionTrial.eligible planView oneFit planSave k (row input) := by
    refine ⟨by simp [planSave,mixed],?_,rfl,
      ⟨original.fit.1,original.fit.2.1,original.fit.2.2.1,rfl,?_,original.fit.2.2.2.2.2⟩,
      fun _ => ⟨⟨by simp [planSave,mixed],rfl⟩,by simp [row],rfl,rfl⟩,?_,original.fresh,?_⟩
    · simp [planSave,mixed,typedRow,other,row]
    · simp [planSave,mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    · simp [planSave,oneFit,mixed,two,mission,ctx0,typedRow,other,row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,alt,LifecycleFirstFit.Example.pattern,k]
    · simp [planSave,mixed,typedRow,other,row,oneFit,k,alt,LifecycleFirstFit.Example.pattern]
      decide +kernel
  simpa [SituatedMissionTrial.allowed] using
    (show ∃ r, SituatedMissionTrial.eligible planView oneFit planSave k r from ⟨_,ok⟩)

private theorem planNamedOffer :
    SituatedNextMove.typing oneFit k ∈ LifecycleClick.actions planView planSave := by
  have work : LifecycleHoleWork.CanWork planSave.mission.rows (row input)
      (.typeHole (row input).hole.id "") :=
    ⟨⟨by simp [planSave,mixed],rfl⟩,by simp [row],rfl,rfl⟩
  have unfilled : ¬ LifecycleClick.settled planSave (row input) := by
    simp [LifecycleClick.settled,planSave,mixed,two,mission,ctx0,row,typedRow,other,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  have unique : (planSave.mission.rows.map (·.hole.id)).Nodup := by
    simp [planSave,mixed,typedRow,other,row]
  have named : LifecycleClick.heldFit planView planSave (row input).hole.id alt "Separate jobs" :=
    ⟨⟨rfl,rfl,by simp [planView,SituatedHandOver.Example.twoView,LifecycleClick.key]⟩,
      ⟨alt.judge,.fits,some ∅,by simp [planSave],⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,planSave]⟩
  have full : LifecycleClick.missing planSave (row input).hole.id alt = ∅ := by
    simp [LifecycleClick.missing,planSave,mixed,row,alt,LifecycleFirstFit.Example.pattern]
  have ok : SituatedMissionTrial.eligible planView oneFit planSave k (row input) := by
    obtain ⟨r,e⟩ := planAllowed.1 k (by simp)
    have mem := e.listed
    simp only [planSave,mixed,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact e
    · cases e.untyped
  exact ((LifecycleClick.offers _ _ _ work unfilled unique).1 _).mpr
    ((LifecycleClick.offersTyping _ _ _ _ _).mp
      (LifecycleClick.restoredTyping _ named (LifecycleFirstFit.transfer ok rfl) full)).2

private theorem soleFit (j : SituatedMissionTrial.I oneFit) : j = k := by
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)

private theorem planAttempts (c : Counts) : attempts floor c planView planSave = {"other"} := by
  have f : fresh planSave "other" = false := by decide +kernel
  have old : prior floor c planSave "other" = 1/2 := by
    rw [prior,if_neg (by rw [f]; decide)]
    rfl
  have offered (i : String) : LifecycleClick.Action.attemptFill i ∈ LifecycleClick.actions planView planSave ↔
      i = "other" := by
    simp [menuAttempt,LifecycleClick.canFill,LifecycleClick.waitingNeed,LifecycleHoleRows.Available,
      LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      planSave,mixed,typedRow,other,row,two,mission,ctx0,Finset.subset_iff]
  ext i
  have eq : i ∈ (LifecycleClick.actions planView planSave).biUnion (fun a =>
      match a with | .attemptFill j => {j} | _ => ∅) ↔
      LifecycleClick.Action.attemptFill i ∈ LifecycleClick.actions planView planSave := by
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a,ha,hm⟩
      cases a <;> simp_all
    · exact fun h => ⟨_,h,by simp⟩
  rw [attempts,Finset.mem_filter,eq,offered,Finset.mem_singleton]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  subst i
  simp [beats,old,show planSave.current = none from rfl]

private theorem planRate (c : Counts) : rate floor c planSave "other" = 1/2 := by
  have f : fresh planSave "other" = false := by decide +kernel
  rw [rate,prior,if_neg (by rw [f]; decide),show LifecycleClick.prior planSave (.attemptFill "other") = 1/2 from rfl]
  norm_num [passing,SituatedHandOver.bound]

private abbrev qPlan (c : Counts) := prediction floor c (by norm_num [floor]) planView oneFit planSave
private abbrev pPlan (c : Counts) := requestChance floor c planSave ((oneFit.get k).1.rowId)

private theorem planHandMass (c : Counts) (z : Finset (Fin 3)) :
    (qPlan c).mass (step .handOver DarkTower.AIF.CascadeBuild.start) ∅ z =
      (if z = ∅ then 1/2 else 0) + (if z = {0,1} then 1/2 else 0) := by
  simp only [prediction,SituatedHandOver.predict,SituatedHandOver.contextFree _ _ planFree,
    if_pos (show (step .handOver (DarkTower.AIF.CascadeBuild.start (ι := SituatedMissionTrial.I oneFit) (J := Empty))).phase =
      .justHanded from rfl),SituatedHandOver.units,planAttempts,
    show (step .handOver (DarkTower.AIF.CascadeBuild.start (ι := SituatedMissionTrial.I oneFit) (J := Empty))).squares = ∅ from rfl,
    Finset.image_singleton,Finset.image_empty,Finset.union_empty,SituatedHandOver.one,Sum.elim_inl,
    planRate,show planSave.mission.wantOf "other" = {0,1} from rfl]
  norm_num [SituatedTypingChoice.Forecast.mix]

private theorem planJointMass (c : Counts) (z : Finset (Fin 3)) :
    (qPlan c).mass (step .handOver (step (.addSquare k) DarkTower.AIF.CascadeBuild.start)) ∅ z =
      (if z = ∅ then (1-pPlan c)/2 else 0) +
      (if z = {0,1} then (1-pPlan c)/2 else 0) +
      (if z = {2} then pPlan c/2 else 0) +
      (if z = {0,1,2} then pPlan c/2 else 0) := by
  simp only [prediction,SituatedHandOver.predict,SituatedHandOver.contextFree _ _ planFree,
    if_pos (show (step .handOver (step (.addSquare k) DarkTower.AIF.CascadeBuild.start)).phase = .justHanded from rfl),
    SituatedHandOver.units,planAttempts,
    show (step .handOver (step (.addSquare k) DarkTower.AIF.CascadeBuild.start)).squares = {k} from rfl,
    Finset.image_singleton,Finset.singleton_union,
    SituatedHandOver.pairMass _ _ _ _ (Sum.inl "other") (Sum.inr k) (by simp),
    Sum.elim_inl,Sum.elim_inr,planRate,show planSave.mission.wantOf "other" = {0,1} from rfl,
    Finset.empty_union]
  have yields : SituatedHandOver.yields oneFit planSave k = {2} := by
    rw [SituatedHandOver.yields,SituatedMissionTrial.full]
    · rfl
    · simp [LifecycleClick.missing,planSave,mixed,k,oneFit,alt,LifecycleFirstFit.Example.pattern]
  rw [yields,show ({0,1} : Finset (Fin 3)) ∪ {2} = {0,1,2} by decide]
  simp only [pPlan]
  ring

private theorem planCosts (c : Counts) :
    let p := pPlan c
    let x := LifecycleClick.finish planSave
    let w := SituatedMissionTrial.wanted planSave
    let u := (qPlan c).mass (step .handOver (step (.addSquare k) DarkTower.AIF.CascadeBuild.start)) x
    let v := (qPlan c).mass (step .handOver DarkTower.AIF.CascadeBuild.start) x
    (2 * visibleCost w u + entropy - Real.log 2 - Real.log (factWeight w x) =
      2 * (((1-p)/2) * Real.log ((1-p)/2) + ((1-p)/2) * Real.log ((1-p)/18) +
        (p/2) * Real.log (p/6) + (p/2) * Real.log (p/54)) + entropy - Real.log 2) ∧
    (3 * visibleCost w v = 3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18))) := by
  dsimp only
  rw [planFinish,planWants]
  let pairs : Finset (Finset (Fin 3)) := {∅,{0,1},{2},{0,1,2}}
  let hand : Finset (Finset (Fin 3)) := {∅,{0,1}}
  have weights : factWeight ({0,1,2} : Finset (Fin 3)) ∅ = 1 ∧
      factWeight ({0,1,2} : Finset (Fin 3)) {0,1} = 9 ∧
      factWeight ({0,1,2} : Finset (Fin 3)) {2} = 3 ∧
      factWeight ({0,1,2} : Finset (Fin 3)) {0,1,2} = 27 := by
    rw [show ({0,1,2} : Finset (Fin 3)) = Finset.univ by decide +kernel]
    norm_num [factWeight,factBase,show ({0,1,2} : Finset (Fin 3)).card = 3 by decide,
      show ({0,1} : Finset (Fin 3)).card = 2 by decide]
  constructor
  · rw [visibleCost,← Finset.sum_subset (Finset.subset_univ pairs)]
    · simp [pairs,Finset.sum_insert,planJointMass,weights.1,weights.2.1,weights.2.2.1,weights.2.2.2,
        show (∅ : Finset (Fin 3)) ≠ {0,1} by decide,
        show (∅ : Finset (Fin 3)) ≠ {2} by decide,
        show (∅ : Finset (Fin 3)) ≠ {0,1,2} by decide,
        show ({0,1} : Finset (Fin 3)) ≠ {2} by decide,
        show ({2} : Finset (Fin 3)) ≠ {0,1} by decide,
        show ({0,1} : Finset (Fin 3)) ≠ {0,1,2} by decide,
        show ({0,1,2} : Finset (Fin 3)) ≠ {0,1} by decide,
        show ({2} : Finset (Fin 3)) ≠ {0,1,2} by decide,
        show ({0,1,2} : Finset (Fin 3)) ≠ {2} by decide]
      ring
    · intro z _ h
      simp only [pairs,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [planJointMass,h.1,h.2.1,h.2.2.1,h.2.2.2]
  · rw [visibleCost,← Finset.sum_subset (Finset.subset_univ hand)]
    · simp [hand,Finset.sum_insert,planHandMass,weights.1,weights.2.1,
        show (∅ : Finset (Fin 3)) ≠ {0,1} by decide]
      rw [show (2⁻¹ / 9 : ℝ) = 18⁻¹ by norm_num,Real.log_inv]
      ring
    · intro z _ h
      simp only [hand,Finset.mem_insert,Finset.mem_singleton,not_or] at h
      simp [planHandMass,h.1,h.2]

private theorem planOrder (c : Counts) :
    let p := pPlan c
    let a := 2 * (((1-p)/2) * Real.log ((1-p)/2) + ((1-p)/2) * Real.log ((1-p)/18) +
      (p/2) * Real.log (p/6) + (p/2) * Real.log (p/54)) + entropy - Real.log 2
    let b := 3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18))
    let result := namedPlan floor c (by norm_num [floor]) planView oneFit planSave (T := 4) (by decide)
    (a < b → result = {some (SituatedNextMove.typing oneFit k)}) ∧ (b < a → result = {none}) := by
  dsimp only
  have pair := singleOrder (qPlan c) planSave (SituatedMissionTrial.allowed planView oneFit planSave)
    k (by simp [SituatedMissionTrial.allowed]) planAllowed soleFit
    (by intro p y z h; simp [qPlan,prediction,SituatedHandOver.predict,h])
  dsimp only at pair
  rw [(planCosts c).1,(planCosts c).2] at pair
  unfold namedPlan
  change (_ → (SituatedNextMove.tied planSave (show 2 ≤ 4 by decide)
    (SituatedFitRow.buildTrial planSave (qPlan c) (SituatedMissionTrial.allowed planView oneFit planSave) (by decide))).image _ = _) ∧
    (_ → (SituatedNextMove.tied planSave (show 2 ≤ 4 by decide)
    (SituatedFitRow.buildTrial planSave (qPlan c) (SituatedMissionTrial.allowed planView oneFit planSave) (by decide))).image _ = _)
  exact ⟨fun h => by rw [pair.1 h]; simp [SituatedNextMove.translate],
    fun h => by rw [pair.2 h]; simp [SituatedNextMove.translate]⟩

set_option maxHeartbeats 2000000 in
private theorem planSign0 :
    2 * (((1-(1/4:ℝ))/2) * Real.log ((1-1/4)/2) + ((1-1/4)/2) * Real.log ((1-1/4)/18) +
        (1/4/2) * Real.log (1/4/6) + (1/4/2) * Real.log (1/4/54)) + entropy - Real.log 2 <
      3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18)) := by
  have h0 := bracket (3/8) (-1/7) (-1) (-0.980829253)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h1 := bracket (1/24) (1/7) (-5) (-3.178053830)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h2 := bracket (1/24) (1/7) (-5) (-3.178053830)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h3 := bracket (1/216) (5/59) (-8) (-5.375278408)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h4 := bracket (9/10) (-1/19) (0) (-0.105360516)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h5 := bracket (1/10) (-1/9) (-3) (-2.302585093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h6 := bracket (1/2) (0) (-1) (-0.693147181)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h7 := bracket (1/18) (-1/17) (-4) (-2.890371758)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num [entropy] at *
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

set_option maxHeartbeats 2000000 in
private theorem planSign1 :
    2 * (((1-(13/100:ℝ))/2) * Real.log ((1-13/100)/2) + ((1-13/100)/2) * Real.log ((1-13/100)/18) +
        (13/100/2) * Real.log (13/100/6) + (13/100/2) * Real.log (13/100/54)) + entropy - Real.log 2 >
      3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18)) := by
  have h0 := bracket (87/200) (-13/187) (-1) (-0.832409248)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h1 := bracket (29/600) (-17/133) (-4) (-3.029633825)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h2 := bracket (13/600) (29/179) (-6) (-3.831980298)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h3 := bracket (13/5400) (157/1507) (-9) (-6.029204875)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h4 := bracket (9/10) (-1/19) (0) (-0.105360516)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h5 := bracket (1/10) (-1/9) (-3) (-2.302585093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h6 := bracket (1/2) (0) (-1) (-0.693147181)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h7 := bracket (1/18) (-1/17) (-4) (-2.890371758)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num [entropy] at *
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

/-- The named-fit plan compares its solitary typing continuation with
bare hand-over at horizon four. The fresh fill forecast reverses it. -/
theorem planChanges :
    namedPlan floor seed (by norm_num [floor]) planView oneFit planSave (T := 4) (by decide) =
      {some (SituatedNextMove.typing oneFit k)} ∧
    namedPlan floor floorCounts (by norm_num [floor]) planView oneFit planSave (T := 4) (by decide) = {none} := by
  have seedChance : pPlan seed = 1/4 := by
    change requestChance floor seed planSave ((oneFit.get k).1.rowId) = _
    rw [requestAtSeed]
    change chance 1 (SituatedHandOver.bound (LifecycleClick.typingBelief planSave ((oneFit.get k).1.rowId))) (1/2) = _
    rw [show LifecycleClick.typingBelief planSave ((oneFit.get k).1.rowId) = 1/2 from rfl]
    norm_num [SituatedHandOver.bound,chance,adequateValue,passing]
  have lowChance : pPlan floorCounts = 13/100 := by
    apply chanceAtFloor
    · rw [floorCounts,measuredPrefix 20 (by decide)]
      exact (LifecycleStartLearning.enclosed 20 (by decide)).2.trans (by decide +kernel)
    · decide +kernel
    · rfl
  refine ⟨(planOrder seed).1 ?_,(planOrder floorCounts).2 ?_⟩
  · rw [seedChance]; exact planSign0
  · rw [lowChance]; exact planSign1

private def chance4 : ℚ := 4636325677109741/22900393954296100

private theorem measuredChance4 :
    pPlan (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 4)).counts = chance4 := by
  change requestChance floor _ planSave ((oneFit.get k).1.rowId) = _
  rw [requestChance,if_pos (show fresh planSave ((oneFit.get k).1.rowId) = true by decide +kernel),
    measuredPrefix 4 (by decide),start,
    show (LifecycleStartLearning.sequence 4).raw = (436413247424367/1145019697714805 : ℚ) by decide +kernel,
    max_eq_right (by norm_num [floor]),
    show LifecycleClick.typingBelief planSave ((oneFit.get k).1.rowId) = 1/2 from rfl]
  norm_num [chance4,chance,SituatedHandOver.bound,adequateValue,passing]

set_option maxHeartbeats 2000000 in
private theorem planSign4 :
    2 * (((1-(chance4 : ℝ))/2) * Real.log ((1-(chance4 : ℝ))/2) + ((1-(chance4 : ℝ))/2) * Real.log ((1-(chance4 : ℝ))/18) +
        ((chance4 : ℝ)/2) * Real.log ((chance4 : ℝ)/6) + ((chance4 : ℝ)/2) * Real.log ((chance4 : ℝ)/54)) + entropy - Real.log 2 <
      3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18)) := by
  have h0 := bracket (18264068277186359/45800787908592200) (-4636325677109741/41164462231482459) (-1) (-0.919365647)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h1 := bracket (18264068277186359/412207091177329800) (-14997749842793507/88054022951538943) (-4) (-3.116590224)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h2 := bracket (4636325677109741/137402363725776600) (1370007242716889/35720598174161039) (-5) (-3.388991410)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h3 := bracket (4636325677109741/1236621273531989400) (-6215237523986963/302940080859010387) (-8) (-5.586215988)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h4 := bracket (9/10) (-1/19) (0) (-0.105360516)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h5 := bracket (1/10) (-1/9) (-3) (-2.302585093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h6 := bracket (1/2) (0) (-1) (-0.693147181)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h7 := bracket (1/18) (-1/17) (-4) (-2.890371758)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num [entropy,chance4] at *
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

private def chance5 : ℚ := 151359400512612182958873268214597/780201685623744993419625646474500

private theorem measuredChance5 :
    pPlan (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 5)).counts = chance5 := by
  change requestChance floor _ planSave ((oneFit.get k).1.rowId) = _
  rw [requestChance,if_pos (show fresh planSave ((oneFit.get k).1.rowId) = true by decide +kernel),
    measuredPrefix 5 (by decide),start,
    show (LifecycleStartLearning.sequence 5).raw = (14043664528928116660986498236359/39010084281187249670981282323725 : ℚ) by decide +kernel,
    max_eq_right (by norm_num [floor]),
    show LifecycleClick.typingBelief planSave ((oneFit.get k).1.rowId) = 1/2 from rfl]
  norm_num [chance5,chance,SituatedHandOver.bound,adequateValue,passing]

set_option maxHeartbeats 2000000 in
private theorem planSign5 :
    2 * (((1-(chance5 : ℝ))/2) * Real.log ((1-(chance5 : ℝ))/2) + ((1-(chance5 : ℝ))/2) * Real.log ((1-(chance5 : ℝ))/18) +
        ((chance5 : ℝ)/2) * Real.log ((chance5 : ℝ)/6) + ((chance5 : ℝ)/2) * Real.log ((chance5 : ℝ)/54)) + entropy - Real.log 2 >
      3 * ((1/2) * Real.log (1/2) + (1/2) * Real.log (1/18)) := by
  have h0 := bracket (628842285111132810460752378259903/1560403371247489986839251292949000) (-151359400512612182958873268214597/1409043970734877803880378024734403) (-1) (-0.908819152)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h1 := bracket (628842285111132810460752378259903/14043630341227409881553261636541000) (-497769222431160614272652948047819/3013138362875691856115662461087431) (-4) (-3.106043729)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h2 := bracket (151359400512612182958873268214597/4681210113742469960517753878847000) (20286337832639986770773838002513/1190588866268257476900212307714263) (-5) (-3.431654782)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h3 := bracket (151359400512612182958873268214597/42130891023682229644659784909623000) (-422860561556688850898528530835771/10109862194363868560266417696569979) (-8) (-5.628879360)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h4 := bracket (9/10) (-1/19) (0) (-0.105360516)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h5 := bracket (1/10) (-1/9) (-3) (-2.302585093)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h6 := bracket (1/2) (0) (-1) (-0.693147181)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have h7 := bracket (1/18) (-1/17) (-4) (-2.890371758)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num [entropy,chance5] at *
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

/-- The same two-plan comparison on adjacent histories. After four
first failures the named typing still wins. After five, hand-over wins. -/
theorem planNear :
    namedPlan floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 4)).counts
      (by norm_num [floor]) planView oneFit planSave (T := 4) (by decide) =
      {some (SituatedNextMove.typing oneFit k)} ∧
    namedPlan floor (LifecycleStartLearning.carry LifecycleStartLearning.initial (misses 5)).counts
      (by norm_num [floor]) planView oneFit planSave (T := 4) (by decide) = {none} := by
  refine ⟨(planOrder _).1 ?_,(planOrder _).2 ?_⟩
  · rw [measuredChance4]; exact planSign4
  · rw [measuredChance5]; exact planSign5

end PlanExample

end

end DarkTower.WarMachine.LifecycleStartChoice
