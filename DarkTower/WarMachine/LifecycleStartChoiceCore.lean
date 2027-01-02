import DarkTower.WarMachine.LifecycleStartTable
import DarkTower.WarMachine.SituatedChancesChoiceCore

/-! First-try readings and receipts, below the click that records them. -/
namespace DarkTower.WarMachine.LifecycleStartChoice
open LifecycleClick (Action EntryOn SavedOn)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleFirstStep (stopG)
open LifecycleStartLearning (Counts price seed Move Receipt Table)
open LifecycleTurn (CostBucket)
open SituatedTypingChoice.Forecast (chance adequateValue passing)
open scoped Classical
noncomputable section

/-- Provisional lower bound, ruled by claude-67 in item 112. -/
def floor : ℚ := LifecycleStartLearning.startFloor

def start (lower : ℚ) (c : Counts) : ℚ := c.startWith lower

theorem seedStart : start floor seed = 1/2 := LifecycleStartLearning.initialValue.2.2

theorem floorBeatsStop (c : Counts) :
    LifecycleClick.liveWins (some LifecyclePreferenceTable.startReadout) (start floor c) := by
  rw [LifecycleClick.startWin]
  exact LifecycleClick.monotoneWin
    (le_trans (show (1/6 : ℚ) ≤ floor by norm_num [floor,LifecycleStartLearning.startFloor]) (le_max_left _ _))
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
  if fresh s i then start lower c else LifecycleClick.storedPrior s i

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

theorem priorAtSeedStored (s : SavedOn V) (i : String) :
    prior floor seed s i = LifecycleClick.storedPrior s i := by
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

theorem priorAtSeed (s : SavedOn V) (i : String) (plain : LifecycleClick.chanceReading s = none) :
    prior floor seed s i = LifecycleClick.prior s (.attemptFill i) :=
  (priorAtSeedStored s i).trans (LifecycleClick.priorWithoutReading s i plain).symm

theorem asToday (s : SavedOn V) (m : Finset Action) (a : ↥m)
    (plain : LifecycleClick.chanceReading s = none) :
    holeScore floor seed s m a = LifecycleClick.holeScore s m a := by
  cases h : a.val <;> simp only [holeScore,LifecycleClick.holeScore,h]
  rw [priorAtSeed s _ plain]

/-- The ordinary plan's fresh addition uses the same fill belief. -/
def requestChance (lower : ℚ) (c : Counts) (s : SavedOn V) (i : String) : ℝ :=
  chance 1 (SituatedHandOver.bound (LifecycleClick.typingBelief s i))
    (if fresh s i then start lower c else provisional.adequacy)

theorem requestAtSeed (s : SavedOn V) (i : String) :
    requestChance floor seed s i = SituatedHandOver.requestChance s i := by
  rw [requestChance,seedStart,show provisional.adequacy = (1/2 : ℚ) from rfl,ite_self]
  rfl

theorem startBounds (lower : ℚ) (c : Counts) (hi : lower ≤ 1) :
    0 ≤ start lower c ∧ start lower c ≤ 1 :=
  ⟨le_trans (by
      rw [← ChanceReading.zero]
      exact ChanceReading.monotone (LifecycleStartLearning.rawBounds c).1.le)
      (le_max_right _ _),
    max_le hi ((ChanceReading.error c.raw).1.trans (LifecycleStartLearning.rawBounds c).2.le)⟩

theorem chanceBounds (lower : ℚ) (c : Counts) (hi : lower ≤ 1) (s : SavedOn V) (i : String) :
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

theorem chancesAtSeed (fits : LifecycleFirstFit.Catalogue V) (s : SavedOn V)
    (plain : LifecycleClick.chanceReading s = none) :
    chances floor seed (by norm_num [floor,LifecycleStartLearning.startFloor]) fits s = SituatedChancesChoice.today fits s := by
  apply SituatedChancesChoice.Chances.ext
  · funext i; exact Subtype.ext (requestAtSeed s i)
  · funext i; exact Subtype.ext (requestAtSeed s (fits.get i).1.rowId)
  · exact funext (fun i => priorAtSeed s i plain)
  · funext i
    apply Subtype.ext
    change questionChance floor seed s i = SituatedHandOver.added
    rw [questionChance,seedStart]
    split <;> rfl
  · rfl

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

theorem menuAttempt (v : LifecycleClick.ViewOn V) (s : SavedOn V) (i : String) :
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

/-- All typed work offers and stop, with the click's own minimization. -/
def holeTies (lower : ℚ) (c : Counts) (v : LifecycleClick.ViewOn V) (s : SavedOn V) :=
  let m := SituatedNextMove.holeMenu v s
  (Finset.univ.filter fun a : ↥m => ∀ b : ↥m, holeScore lower c s m a ≤
    holeScore lower c s m b).image Subtype.val

end
end DarkTower.WarMachine.LifecycleStartChoice
