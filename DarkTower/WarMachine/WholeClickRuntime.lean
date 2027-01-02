import DarkTower.WarMachine.WholeClickTablesCore
import DarkTower.WarMachine.LifecycleCostLearning
import DarkTower.WarMachine.LifecyclePreferenceTable
import DarkTower.WarMachine.WholeClickBeliefCheck
import DarkTower.WarMachine.SelectionFeasibilityTrail
import DarkTower.WarMachine.SelectionRunRecord
import DarkTower.WarMachine.SituatedMove
import DarkTower.WarMachine.SituatedReplan
import DarkTower.WarMachine.SituatedNoReturn

/-!
A new mission takes its open facts from a usable judged list, or starts
with one fact. The list is judged outside the click. A later list leaves
the saved goals alone. On a changed hash a typed row keeps its statement
and reading. An untyped row starts from the new reading. The store saves
that change only with a move or a return. A missing pattern before any
move leaves the prior save intact.
Run selection with the saved chance and its preference before asking for a
verdict. Only the selected row can supply
the starting mission and only its saved entry can change. The provisional
planned length limits one run and does not guarantee delivery. A mission
returned without work supplies a mismatch. A length ending supplies one mismatch unless this click typed a row,
installed a split, recorded an attempt result or left new usable work for the first time in a row. A missing pattern contributes nothing.
Each move reads the plan's first choice at full length. Only hand-over
uses the hole trial. A row needing a new pattern waits while other work
goes on. LifecycleClick.choose, click and next are standalone comparisons,
not part of this run. The view and pattern supply change with the action.
The frame reports the step's uncached input plus output tokens,
including a batch of fits or all jobs of a reviewed attempt. Its receipt
alone is the cost. The fill and typing fields retain the old observation
and proposal labels, never a second measurement. Only a return is a wait.
No mission, delivery, missing pattern and length add no stop receipt.
A partial reading ends the run like an unknown one. Both retain the
missing job ids supplied by the frame. The click trusts a whole mark.
A return appends its own entry even if the same reason recurs.
-/
namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading)
open LifecycleClick (Saved Action Verdict SavedOn ViewOn VerdictOn)
open R20Step (Target)
noncomputable section

abbrev MissionId := String
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev StoreOn (V : Type) [Fintype V] [DecidableEq V] := MissionId → Option (SavedOn V)

open LifecyclePatternInput (FittedPattern)
open SituatedMove (Result decideMove)
open scoped Classical
abbrev Supply (V : Type) [Fintype V] [DecidableEq V] := List (FittedPattern V)


def plan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ := none)
    (chances : Option (SituatedChancesChoice.Source V) := none) :=
  (SituatedReplan.compare (show 2 ≤ plannedLength by decide) c s ps fuel chances).1

def compared (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ)
    (chances : Option (SituatedChancesChoice.Source V) := none) :=
  (SituatedReplan.compare (show 2 ≤ plannedLength by decide) c s ps fuel chances).2

theorem planAtToday (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ) :
    plan s c ps fuel (some (fun l => SituatedChancesChoice.today l s)) = plan s c ps fuel ∧
    compared s c ps fuel (some (fun l => SituatedChancesChoice.today l s)) = compared s c ps fuel := by
  simp only [plan, compared, SituatedReplan.compareAtToday, and_self]

theorem planDelivered (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (fuel : Option ℕ) (read : Option (SituatedChancesChoice.Source V))
    (done : LifecycleClick.delivered s = true) :
    plan s c ps fuel read = .heldAlready := by
  cases fuel with
  | none => exact if_pos done
  | some fuel =>
    unfold plan SituatedReplan.compare
    dsimp only
    unfold SituatedReplan.decideMove
    split <;> simp only [SituatedRetyping.resolve,SituatedPlanFuel.decideMove,done,if_true,
      SituatedPlanFuel.Decision.move]

open LifecycleCostLearning (Table Receipt Measurement carry initial column)

/-- Step identifiers are machine-wide. A missing frame is the legacy
unmarked record, distinct from a frame recording an unknown cost. -/
abbrev Frame (V : Type) [Fintype V] [DecidableEq V] :=
  SavedOn V → ViewOn V → Action → String × Measurement

def measure (frame : Option (Frame V)) (s : SavedOn V) (c : ViewOn V) (a : Action) :=
  frame.bind fun read => (column a).map fun kind =>
    let observed := read s c a
    Receipt.mk observed.1 kind observed.2

structure ClickInputOn (V : Type) [Fintype V] [DecidableEq V] where
  raw : Raw
  text : MissionId → MissionReading
  saved : (StoreOn V)
  view : MissionId → (ViewOn V)
  fact : MissionId → V
  conditions : MissionId → Option (LifecycleClick.JudgedList V) := fun _ => none
  patterns : MissionId → Supply V := fun _ => []
  costs : Table := initial
  frame : Option (Frame V) := none
  preferences : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial
  clickId : Option String := none
  /-- The caller supplies the finite allowance afresh for each decision.
  The previous unbounded comparison, used for the old examples, has no
  finite allowance. -/
  fuel : Option ℕ := none
  tables : WholeClickTables.Tables := WholeClickTables.initial

end
end DarkTower.WarMachine.WholeClick

namespace DarkTower.WarMachine.WholeClickDelivered
open SelectionRunRecord
open SelectionMissionField (Row)
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def markOn (st : WholeClick.StoreOn V) (r : Row String) : Row String :=
  { r with mission := { r.mission with
      delivered := r.mission.delivered || (st r.id).any LifecycleClick.delivered } }

def pending (s : LifecycleClick.SavedOn V) :=
  (LifecycleClick.judgments s.trail).any fun b => decide (b.observation.verdict = .adequate)

def feedOn (st : WholeClick.StoreOn V) (r : Raw) : Raw :=
  { r with
    roster := r.roster.map (markOn st)
    C := SelectionFeasibility.preference
    feasible := fun id => SelectionFeasibility.fromSave (st id)
    pending := fun id => r.pending id || (st id).any pending }

end
end DarkTower.WarMachine.WholeClickDelivered

namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord
open SelectionMissionField (Row atTarget)
open SelectionBenefitUnrealised (intake)
open LifecycleStart (StartInput fromRow)
open LifecycleTurn (MissionReading)
open LifecycleClick (Saved Action Verdict SavedOn ViewOn VerdictOn)
open R20Step (Target)
open SituatedMove (Result decideMove)
open LifecyclePatternInput (FittedPattern)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def ClickInputOn.fed (i : ClickInputOn V) :=
  {WholeClickDelivered.feedOn i.saved i.raw with C := LifecyclePreferenceTable.selectionC i.preferences}

@[simp] theorem startingPreference :
    LifecyclePreferenceTable.selectionC LifecyclePreferenceTable.initial = SelectionFeasibility.preference := rfl

theorem currentPreference (i : ClickInputOn V) :
    i.fed.C = LifecyclePreferenceTable.selectionC i.preferences ∧
    ∀ x, 0 < (i.fed.C 0).mass () x := ⟨rfl,LifecyclePreferenceTable.selectionPositive _⟩

def startIssue (i : ClickInputOn V) (id : MissionId) : Option LifecycleClick.ListIssue :=
  match i.conditions id with
  | none => some .noList
  | some l => if LifecycleClick.begun (i.saved id) then some .alreadySaved else l.issue (i.text id).contentHash

inductive Failure where
  | missingTarget (t : Target)
  | emptySet (id : MissionId)
  | missingPin (id : MissionId)
  | staleReading (id : MissionId)
  | wrongSavedId (id : MissionId)
  | invalidSavedBelief (id : MissionId)
  deriving DecidableEq

inductive DecisionOn (V : Type) [Fintype V] [DecidableEq V] where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (t : Target) (row : Row String) (start : StartInput)
      (before : (SavedOn V)) (view : (ViewOn V)) (action : Result) (patterns : Supply V := [])

def lookup (i : (ClickInputOn V)) (t : Target) : Option (Row String) :=
  (dispose i.fed).toOption.bind fun a => atTarget (intake a) t

/-- A click reads its own chances. Preserve the cost and preference readout. -/
def clearChances (s : SavedOn V) : SavedOn V :=
  {s with current := s.current.map fun r => {r with chances := none}}

@[simp] theorem clearChancesClean (s : SavedOn V) (h : LifecycleClick.chanceReading s = none) :
    clearChances s = s := by
  cases s with
  | mk mission trail splits current =>
    cases current with
    | none => rfl
    | some r =>
      cases r
      simp_all [clearChances]

@[simp] theorem chanceReadingClear (s : SavedOn V) :
    LifecycleClick.chanceReading (clearChances s) = none := by
  cases s.current <;> simp_all [LifecycleClick.chanceReading,clearChances]

/-- The click's own projected chances overwrite either form of the input. -/
theorem attachClearChances (s : SavedOn V) (r : LifecyclePreferenceTable.ChanceReadout) :
    WholeClickTables.attach (clearChances s) (some r) = WholeClickTables.attach s (some r) := by
  cases h : s.current <;> simp [clearChances,WholeClickTables.attach,h]

/-- The extra field exists only while a move is being decided. An
unmarked old click uses the seed. A frame uses the shared machine table. -/
def working (i : ClickInputOn V) (s : SavedOn V) :=
  if i.costs.seen = ∅ ∧ i.preferences.lower.history.isEmpty then clearChances s
  else {s with current := some (LifecyclePreferenceTable.project i.costs.counts i.preferences)}

def afterReceipt (s : SavedOn V) (tab : LifecycleCostLearning.Table)
    (b : LifecyclePreferenceTable.Book := LifecyclePreferenceTable.initial) :=
  {s with current := some (LifecyclePreferenceTable.project tab.counts b)}

theorem workingPreference (i : ClickInputOn V) (s : SavedOn V)
    (live : i.preferences.lower.history.all (fun e => e.2.1.1 != some .passingWitness) = false) :
    (working i s).current =
      some (LifecyclePreferenceTable.project i.costs.counts i.preferences) := by
  unfold working
  rw [if_neg]
  intro bad
  have empty : i.preferences.lower.history = [] := List.isEmpty_iff.mp bad.2
  simp [empty] at live

def ClickInputOn.activeTables (i : ClickInputOn V) (learnTables : Bool) : Option WholeClickTables.Tables :=
  if learnTables then some i.tables else none

@[simp] theorem activeTablesOff (i : ClickInputOn V) : i.activeTables false = none := rfl

/-- The scan is retained as run. The mark can remove approvals, while
an exhausted scan keeps its existing attempt or ordinary return. -/
def reviewedPlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ)
    (read : Option (SituatedChancesChoice.Source V)) (named : Bool) : Result × Bool :=
  if named then
    if LifecycleClick.delivered s then (.heldAlready,false)
    else
      match compared s c ps fuel read with
      | some (.exhausted _ _ exit) =>
        match exit with
        | .attempt id ties => (.act (.attemptFill id) [] ties,false)
        | .returned rows => (.returned rows, !(decide (LifecycleTrustChoice.writeMenu c s).Nonempty))
      | _ =>
        match LifecycleTrustChoice.afterMark c s with
        | .delivered => (.heldAlready,false)
        | .attempt id => (.act (.attemptFill id) []
            (SituatedMove.ties (SituatedNextMove.ordered c s ++ [.stop]) (SituatedNextMove.holeTies c s)),false)
        | .write id => (.act (.writePattern id) [] [],false)
        | .stop => (.returned (SituatedMove.reasons s),false)
        | .fault _ => (.returned (SituatedMove.reasons s),true)
  else (plan s c ps fuel read,false)

theorem reviewedDelivered (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (fuel : Option ℕ) (read : Option (SituatedChancesChoice.Source V)) (named : Bool)
    (done : LifecycleClick.delivered s = true) :
    reviewedPlan s c ps fuel read named = (.heldAlready,false) := by
  cases named <;> simp [reviewedPlan,done,planDelivered _ _ _ _ _ done]

@[simp] theorem reviewedUnmarked (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (fuel : Option ℕ) (read : Option (SituatedChancesChoice.Source V)) :
    reviewedPlan s c ps fuel read false = (plan s c ps fuel read,false) := rfl

theorem reviewedAtAllowance (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (fuel : Option ℕ) (read : Option (SituatedChancesChoice.Source V))
    (openMission : LifecycleClick.delivered s = false)
    (r : SituatedPlanFuel.Record plannedLength) (left : r.result.scan.left ≠ [])
    (exit : SituatedPlanFuel.Exit)
    (used : compared s c ps fuel read = some (.exhausted r left exit)) :
    reviewedPlan s c ps fuel read true =
      (exit.move, match exit with
        | .attempt .. => false
        | .returned _ => !(decide (LifecycleTrustChoice.writeMenu c s).Nonempty)) := by
  simp only [reviewedPlan,if_true,openMission,Bool.false_eq_true,if_false,used]
  cases exit <;> rfl

/-- This is the same comparison used by the drive for its first move. -/
def openingPlan (i : ClickInputOn V) (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (learnTables : Bool := false) :=
  let projected := WholeClickTables.reading s (i.activeTables learnTables)
  let before := WholeClickTables.attach s projected
  let read := WholeClickTables.fromCarrier before projected
  (reviewedPlan before c ps i.fuel (read.map WholeClickTables.source)
    (WholeClickTables.reviewerNamed (i.activeTables learnTables))).1

@[simp] theorem openingPlanOff (i : ClickInputOn V) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) :
    openingPlan i s c ps = plan s c ps i.fuel := rfl

def decide (i : ClickInputOn V) (learnTables : Bool := false) : DecisionOn V :=
  let r := run i.fed
  match selected r with
  | none => .noMission r
  | some t => match lookup i t with
    | none => .error r (.missingTarget t)
    | some row =>
      let text := i.text row.id
      if h : row.kind = .set [] then .error r (.emptySet row.id)
      else match row.pin with
        | none => .error r (.missingPin row.id)
        | some pin =>
          if text.source ≠ pin ∨ text.contentHash ≠ pin.sha256 then .error r (.staleReading row.id)
          else
            let x := fromRow row text h
            let s := working i (LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id))
            if s.mission.entry.id ≠ row.id then .error r (.wrongSavedId row.id)
            else .work r t row x s (i.view row.id) (openingPlan i s (i.view row.id) (i.patterns row.id) learnTables) (i.patterns row.id)

/-- The store is a lookup function. The finite input roster supplies its
mission ids, including those that the selection run would skip. -/
def invalidSavedBelief (i : ClickInputOn V) : Option MissionId :=
  (i.raw.roster.find? fun row =>
    (i.saved row.id).any (fun s => !WholeClickBeliefCheck.saved s)).map (·.id)

@[reducible] def admittedDecision (i : ClickInputOn V) (learnTables : Bool) : DecisionOn V :=
  if learnTables then
    match invalidSavedBelief i with
    | some id => .error (.savedBeliefRefusal (SelectionRunRecord.evidence i.raw) id)
        (.invalidSavedBelief id)
    | none => decide i true
  else decide i

@[simp] theorem admittedDecisionOff (i : ClickInputOn V) :
    admittedDecision i false = decide i := rfl

theorem admittedDecisionClean (i : ClickInputOn V) (clean : invalidSavedBelief i = none) :
    admittedDecision i true = decide i true := by
  simp [admittedDecision,clean]

theorem refusesInvalidSavedBelief (i : ClickInputOn V) (id : MissionId)
    (bad : invalidSavedBelief i = some id) :
    admittedDecision i true =
      .error (.savedBeliefRefusal (SelectionRunRecord.evidence i.raw) id) (.invalidSavedBelief id) := by
  simp [admittedDecision,bad]

abbrev ReplyOn (V : Type) [Fintype V] [DecidableEq V] := SavedOn V → ViewOn V → Action → VerdictOn V

open LifecycleCostLearning (Table Receipt Measurement carry initial column)

/-- Tied, taken in listed order. In planTies, none means hand-over. -/
def step (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (p : List (Option Action) := []) (b : List Action := [])
    (attempt : Option (String → ℚ) := none) : MoveOn V :=
  ⟨a,v,s,(SituatedMove.step c s a v attempt).1,p,b,none,none,none,none⟩

def resultOf (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (w : Option LifecycleRetype.Withdrawal) (bounded : Bool)
    (attempt : Option (String → ℚ) := none) (stamp : Bool := false) :=
  let after := if bounded then SituatedRetyping.remember c s a v (SituatedRetyping.write c s w a v attempt)
    else (SituatedMove.step c s a v attempt).1
  match stamp with
  | false => after
  | true => WholeClickTables.reviewedTyping a v s after

def performed (m : MoveOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ)
    (read : Option LifecyclePreferenceTable.ChanceReadout := none) :=
  match fuel with
  | none =>
    match read with
    | none => m
    | some _ => {m with after := WholeClickTables.reviewedTyping m.action m.verdict m.before m.after}
  | some n =>
    let w := SituatedRetyping.withdrawal c m.before ps m.action
    {m with
      after := resultOf m.before c m.action m.verdict w true (read.map LifecyclePreferenceTable.ChanceReadout.attempt) read.isSome
      comparison := compared m.before c ps (some n) (read.map WholeClickTables.source)
      withdrawal := w
      convention := SituatedRetyping.byConvention w m.planTies}

def TraceStep (m : MoveOn V) := (m.withdrawal,m.comparison.isSome)

/-- Only the caller keeps the full pattern across clicks. A fitted note
cannot reconstruct the predicates. Keep the reply's patterns in this run. -/
def extend (ps : Supply V) (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V) :=
  match v with
  | .fit fs => ps ++ fs.map Prod.fst
  | _ => ps ++ LifecycleClick.proposed c s a v

@[simp] theorem performedAction (m : MoveOn V) (c : ViewOn V) (ps : Supply V)
    (fuel : Option ℕ) (read : Option LifecyclePreferenceTable.ChanceReadout) :
    (performed m c ps fuel read).action = m.action := by
  cases fuel <;> cases read <;> rfl

inductive Ending where
  | delivered
  | missingPattern (row : String) (key : String × String)
  | returned (reasons : LifecycleClick.ReturnReasons)
  | lengthReached (n : ℕ)
  /-- Keep the reasons read by the plan even after the working readout is discarded. -/
  | reviewerInstructions (reasons : LifecycleClick.ReturnReasons)
  /-- The cost cut takes precedence over the next delivery check.
  Read delivery from the save: a passing last fill may have closed it. -/
  | unmeasured (mark : Measurement)
  deriving DecidableEq

def Ending.advance : Ending → Ending
  | .lengthReached n => .lengthReached (n+1)
  | other => other

structure TraceOn (V : Type) [Fintype V] [DecidableEq V] where
  moves : List (MoveOn V)
  last : SavedOn V
  view : ViewOn V
  ending : Ending
  listIssue : Option LifecycleClick.ListIssue := some .noList
  patterns : Supply V := []
  wait : Option Receipt := none
  terminal : Option Comparison := none
  reviewerNamed : Bool := false

def TraceOn.receipts (t : TraceOn V) := t.moves.filterMap MoveOn.receipt ++ t.wait.toList

def TraceOn.costs (t : TraceOn V) (start : Table) := carry start t.receipts

def TraceOn.costIssue (t : TraceOn V) : Option Measurement :=
  match t.ending with
  | .unmeasured m => some m
  | .returned _ | .reviewerInstructions _ => t.wait.bind fun r => if r.level.isNone then some r.mark else none
  | _ => none

def TraceOn.planTies (t : TraceOn V) := (t.moves.filter fun m => !m.planTies.isEmpty).length
def TraceOn.conventions (t : TraceOn V) := (t.moves.filterMap MoveOn.convention).length
def TraceOn.holeTies (t : TraceOn V) := (t.moves.filter fun m => !m.holeTies.isEmpty).length

/-- An attempt always appends an entry. Inspect the saved outcome, since
a worker report or fill in the reply may have been rejected. -/
def MoveOn.heldResult (m : MoveOn V) : Bool :=
  match m.action, m.after.trail.getLast? with
  | .attemptFill _, some (.fill ..) | .attemptFill _, some (.notDone ..) | .attemptFill _, some (.partRefuted _) => true
  | _, _ => false

open LifecycleClick (EntryOn LengthWork oneLengthGrace needsWrite settled answered actions appendPassive)

/-- A review counts only if it appended an accepted split. A refusal
can append a ledger entry too, but never installs the parts. -/
def MoveOn.typed (m : MoveOn V) : Bool :=
  match m.action with
  | .typeHole .. => match m.after.trail.getLast? with
    | some (.typing b ..) => b.observation.verdict == .adequate
    | _ => false
  | .splitBy .. => m.before.splits.length < m.after.splits.length &&
      m.after.splits.getLast?.any (·.accepted)
  | _ => false

/-- Only the preceding ending matters. A positive answer starts again.
A checkpoint or a missing pattern contributes no ending. -/
def previousBare : List (EntryOn V) → Bool
  | [] => false
  | .lengthReached _ typed result .. :: _ => !typed && !result
  | .returned .. :: _ | .operatorAnswer _ _ _ true _ :: _ => false
  | _ :: es => previousBare es

/-- Inspect new entries only, using the final view and save for usability.
A batch can leave several fits or drafts. An old entry is never a new
contribution merely because it remains on offer. -/
def remaining (s : SavedOn V) (v : ViewOn V) : EntryOn V → List LengthWork
  | .naming (.judged a true _ _) =>
    if a.passage.reading.contentHash = v.textHash ∧ s.mission.entry.link = some (.inl a.benefit)
    then [.naming v.textHash a.benefit] else []
  | .written i h ks =>
    if h = v.textHash ∧ !needsWrite i h s.trail.reverse ∧
        ∃ r ∈ s.mission.rows, r.hole.id = i ∧ r.hole.place.reading.contentHash = h ∧
          ¬ settled s r ∧ (r.hole.typing = .untyped ∨ LifecycleSplit.canAsk v s r) then
      (ks.filter fun k => Decidable.decide (k.1 ∈ v.library ∧ k.1.2 ∉ answered i h s)).map
        fun k => .written i h k.1
    else []
  | .fitted f .fits _ =>
    let k := (f.cited.name,f.cited.hash)
    if f.cited.hash ∈ LifecycleClick.refused f.cited.row v.textHash s then []
    else if f.positive ∧ f.cited.textHash = v.textHash ∧
        LifecycleClick.mayJudge v s f.cited.hash f.judge ∧
        Action.typeHole f.cited.row k ∈ actions v s then
      [.fitted f.cited.row f.cited.textHash k]
    else []
  | .proposals i h ds =>
    if h = v.textHash then
      (ds.filter fun d => (LifecycleSplit.pending v s i).any (·.name == d.name)).map
        fun d => .draft i h d.name
    else []
  | _ => []

def MoveOn.created (m : MoveOn V) : List (EntryOn V) :=
  match m.action, m.verdict with
  | .fitRow _, .fit _ | .writePattern _, .supply _ | .askSplit _, .proposals _ =>
    m.after.trail.drop m.before.trail.length
  | _, _ => []

def TraceOn.left (t : TraceOn V) :=
  (t.moves.flatMap MoveOn.created).flatMap (remaining t.last t.view)

def TraceOn.lengthEntry (t : TraceOn V) (n : ℕ) : EntryOn V :=
  .lengthReached n (t.moves.any MoveOn.typed) (t.moves.any MoveOn.heldResult)
    t.left (previousBare t.last.trail.reverse)

/-- Only the final store includes an ending. -/
def TraceOn.saved (t : TraceOn V) :=
  match t.ending with
  | .returned ds => LifecycleClick.appendReturn t.last ds (t.moves.any MoveOn.heldResult)
  | .reviewerInstructions ds => LifecycleClick.appendReturn t.last ds (t.moves.any MoveOn.heldResult)
  | .lengthReached n => LifecycleClick.appendPassive t.last
      (t.lengthEntry n)
  | _ => t.last

/-- A trace keeps the working copy so the decision can be checked.
Remove the temporary counts when updating the mission store. -/
def persisted (s : SavedOn V) := {s with current := none}

@[simp] theorem persistedEq (s : SavedOn V) (h : s.current = none) : persisted s = s := by
  cases s
  simp [persisted] at h ⊢
  exact h.symm

@[simp] theorem persistedPassive (s : SavedOn V) (e : EntryOn V) (h : s.current = none) :
    persisted (appendPassive s e) = appendPassive s e := persistedEq _ h

@[simp] theorem persistedReturn (s : SavedOn V) (ds : LifecycleClick.ReturnReasons) (b : Bool)
    (h : s.current = none) : persisted (LifecycleClick.appendReturn s ds b) =
      LifecycleClick.appendReturn s ds b := persistedEq _ h

theorem restoreCurrent (s : SavedOn V) : (LifecycleSplit.restoreCompleted s).current = s.current :=
  LifecycleSplit.restoreReadout s

@[simp] theorem applyCurrent (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V) :
    (LifecycleClick.apply c s a v).current = s.current := by
  have batch (id : String) (xs : List (FittedPattern V × String × LifecycleClick.FitReply)) (t : SavedOn V) :
      (xs.foldl (LifecycleClick.recordFit c id) t).current = t.current := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; rfl
  have extra (t : SavedOn V) (id : String) (i : ℕ) (o : LifecycleTurn.HoleObservation) :
      (LifecycleSplit.Refuted.recorded t id i o).current = t.current := by
    unfold LifecycleSplit.Refuted.recorded
    split
    · rfl
    split
    · rfl
    · unfold LifecycleSplit.Refuted.retire LifecycleSplit.Refuted.write
      split <;> rfl
  cases a <;> induction v <;> dsimp only [LifecycleClick.apply] <;> try rfl
  case attemptFill.withReading reply i o ih =>
    cases reply <;> dsimp only <;> try rfl
    all_goals split
    all_goals first | exact (extra _ _ _ _).trans ih | exact ih
  all_goals try (unfold LifecycleSplit.reviewReply; split_ifs <;> simp only [LifecycleSplit.split]; split_ifs <;> first | rfl | exact restoreCurrent _)
  all_goals repeat' first | rfl | exact batch _ _ _ | exact restoreCurrent _ | split

@[simp] theorem stepCurrent (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (p : List (Option Action)) (b : List Action) :
    (step s c a v p b).after.current = s.current := applyCurrent _ _ _ _

@[simp] theorem currentFirst (x : StartInput) (q : String) : (LifecycleClick.first x q).current = none := by
  rw [(LifecycleClick.run_two x q).2.1]; rfl

@[simp] theorem currentSecond (x : StartInput) (q : String) : (LifecycleClick.second x q).current = none := by
  rw [LifecycleClick.second,LifecycleClick.click,applyCurrent,currentFirst]

@[simp] theorem currentFitted (x : StartInput) (q : String) : (LifecycleClick.fitted x q).current = none := by
  rw [LifecycleClick.fittedOne]; rfl

open LifecyclePreferenceTable (Book)
open CTauClassPreference (EndingClass)
open LifecycleTurn (ObservationValue)

/-- The first new entry of an attempt is its accepted fill, worker
report or rejection. Read the final verdict on that fill even when
a separate part judgment follows. Restoration preserves the trail.
The old label on the fill is not its cost. -/
def MoveOn.outcome (m : MoveOn V) : Option ObservationValue :=
  match m.action, m.after.trail[m.before.trail.length]? with
  | .attemptFill _, some (.fill _ o ..) => some o.value
  | _, _ => none

def MoveOn.learn (b : Book) (m : MoveOn V) :=
  let attempt := match m.action with | .attemptFill _ => true | _ => false
  let value := do
    let x ← m.outcome
    let k ← m.receipt.bind Receipt.level
    return (some x,k)
  LifecyclePreferenceTable.observe b m.receipt attempt false value

/-- A move may record its working input. Its output keeps the original
readout, including absence, before the next receipt updates it. -/
def unprojectAfter (s : SavedOn V) (read : Option LifecyclePreferenceTable.ChanceReadout)
    (after : SavedOn V) : SavedOn V :=
  read.elim after (fun _ => {after with current := s.current})

@[simp] theorem persistedUnprojectAfter (s after : SavedOn V)
    (read : Option LifecyclePreferenceTable.ChanceReadout) :
    persisted (unprojectAfter s read after) = persisted after := by
  cases read <;> rfl

/-- Only the comparison and writer receive the projected save. The
reply and both measurements receive the original save verbatim. -/
def drive (reply : ReplyOn V) : ℕ → SavedOn V → ViewOn V → (ps : Supply V := []) →
    (frame : Option (Frame V) := none) → (tab : Table := initial) →
    (book : Book := LifecyclePreferenceTable.initial) → (fuel : Option ℕ := none) →
    (tables : Option WholeClickTables.Tables := none) → (updateTables : Bool := true) → TraceOn V
  | 0,s,c,ps,_,_,_,_,tables,_ => ⟨[],s,c,if LifecycleClick.delivered s then .delivered else .lengthReached 0,
    some .noList,ps,none,none,WholeClickTables.reviewerNamed tables⟩
  | n+1,s,c,ps,frame,tab,book,fuel,tables,updateTables =>
    let projected := WholeClickTables.reading s tables
    let before := WholeClickTables.attach s projected
    let read := WholeClickTables.fromCarrier before projected
    let source := read.map WholeClickTables.source
    let named := WholeClickTables.reviewerNamed tables
    let choice := reviewedPlan before c ps fuel source named
    match choice.1 with
    | .heldAlready => ⟨[],s,c,.delivered,some .noList,ps,none,compared before c ps fuel source,named⟩
    | .missingPattern id k => ⟨[],s,c,.missingPattern id k,some .noList,ps,none,compared before c ps fuel source,named⟩
    | .returned ds => ⟨[],s,c,(if choice.2 then .reviewerInstructions (SituatedMove.reasons before) else .returned ds),some .noList,ps,measure frame s c .stop,compared before c ps fuel source,named⟩
    | .act a p b =>
      let v := reply s c a
      let written := performed (step before c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
      let m := {written with after := unprojectAfter s read written.after}
      let next := (SituatedMove.step c before a v).2
      let supply := extend ps before c a v
      match frame with
      | none =>
        let tables' := if updateTables then WholeClickTables.nextTables tables m else tables
        let rest := drive reply n m.after next supply none tab book fuel tables' updateTables
        {rest with moves := m :: rest.moves, ending := rest.ending.advance}
      | some _ =>
        let recorded := {m with receipt := measure frame s c a}
        let tables' := if updateTables then WholeClickTables.nextTables tables recorded else tables
        if recorded.receipt.any (fun r => r.level.isNone) then
          ⟨[recorded],m.after,next,.unmeasured (recorded.receipt.map Receipt.mark |>.getD (.unknown [])),some .noList,supply,none,none,WholeClickTables.reviewerNamed tables'⟩
        else
          let costs := recorded.receipt.elim tab (LifecycleCostLearning.update tab)
          let learned := recorded.learn book
          let rest := drive reply n (afterReceipt m.after costs learned) next supply frame costs learned fuel tables' updateTables
          {rest with moves := recorded :: rest.moves, ending := rest.ending.advance}

theorem driveZero (reply : ReplyOn V) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ)
    (tables : Option WholeClickTables.Tables) :
    drive reply 0 s c ps frame tab book fuel tables =
      ⟨[],s,c,if LifecycleClick.delivered s then .delivered else .lengthReached 0,some .noList,ps,none,none,WholeClickTables.reviewerNamed tables⟩ :=
  rfl

theorem driveAlreadyDelivered (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ)
    (tables : Option WholeClickTables.Tables) (done : LifecycleClick.delivered s = true) :
    let t := drive reply n s c ps frame tab book fuel tables
    t.moves = [] ∧ t.ending = .delivered := by
  cases n
  · rw [drive,done]
    exact ⟨rfl,rfl⟩
  · rw [drive]
    dsimp only
    have stays := (WholeClickTables.attachedDelivered s (WholeClickTables.reading s tables)).trans done
    rw [reviewedDelivered _ _ _ _ _ _ stays]
    exact ⟨rfl,rfl⟩

/-- The equation used in the earlier click proofs, with both learners off. -/
theorem driveStepDefault (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ) :
    drive reply (n+1) s c ps frame tab book fuel =
      match plan s c ps fuel with
      | .heldAlready => ⟨[],s,c,.delivered,some .noList,ps,none,compared s c ps fuel,false⟩
      | .missingPattern id k => ⟨[],s,c,.missingPattern id k,some .noList,ps,none,compared s c ps fuel,false⟩
      | .returned ds => ⟨[],s,c,.returned ds,some .noList,ps,measure frame s c .stop,compared s c ps fuel,false⟩
      | .act a p b =>
        let v := reply s c a
        let m := performed (step s c a v p b) c ps fuel
        let next := (SituatedMove.step c s a v).2
        let supply := extend ps s c a v
        match frame with
        | none =>
          let rest := drive reply n m.after next supply none tab book fuel
          {rest with moves := m :: rest.moves, ending := rest.ending.advance}
        | some _ =>
          let recorded := {m with receipt := measure frame s c a}
          if recorded.receipt.any (fun r => r.level.isNone) then
            ⟨[recorded],m.after,next,.unmeasured (recorded.receipt.map Receipt.mark |>.getD (.unknown [])),some .noList,supply,none,none,false⟩
          else
            let costs := recorded.receipt.elim tab (LifecycleCostLearning.update tab)
            let learned := recorded.learn book
            let rest := drive reply n (afterReceipt m.after costs learned) next supply frame costs learned fuel
            {rest with moves := recorded :: rest.moves, ending := rest.ending.advance} := rfl

/-- Count up to and including the first move that changes either table.
A receipt spent without changing a rate still counts as a table change. -/
def beforeFirstLesson : List (MoveOn V) → ℕ
  | [] => 0
  | m :: ms =>
    if WholeClickTables.replayLive WholeClickTables.initial [m] = WholeClickTables.initial
    then beforeFirstLesson ms + 1
    else 1

/-- The state for the next move is the result of the action and the
machine table after the first receipt. No seat can supply those counts. -/
theorem nextMoveCosts (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (f : Frame V) (tab : Table) (a : Action) (p : List (Option Action))
    (b : List Action) (pick : plan s c ps = .act a p b)
    (r : Receipt) (mark : measure (some f) s c a = some r) (whole : r.level.isSome)
    (startBook : Book := LifecyclePreferenceTable.initial) :
    let m := step s c a (reply s c a) p b
    let book := ({m with receipt := some r} : MoveOn V).learn startBook
    let next := afterReceipt m.after (LifecycleCostLearning.update tab r) book
    let rest := drive reply n next (SituatedMove.step c s a (reply s c a)).2
      (extend ps s c a (reply s c a)) (some f) (LifecycleCostLearning.update tab r) book
    (drive reply (n+1) s c ps (some f) tab startBook).moves = {m with receipt := some r} :: rest.moves ∧
    next.current = some (LifecyclePreferenceTable.project (carry tab [r]).counts book) := by
  have known : r.level.isNone = false := by cases h : r.level <;> simp [h] at whole ⊢
  simp only [driveStepDefault,performed,pick,mark,Option.any_some,Option.elim_some,known,Bool.false_eq_true,if_false]
  exact ⟨trivial,rfl⟩

@[simp] theorem driveIssue (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V := []) :
    (drive reply n s c ps).listIssue = some .noList := by
  induction n generalizing s c ps with
  | zero => rfl
  | succ n ih => rw [driveStepDefault]; split <;> first | rfl | exact ih _ _ _

def saveMoves (st : StoreOn V) (id : MissionId) (ms : List (MoveOn V)) :=
  ms.foldl (fun saved m => Function.update saved id (some (persisted m.after))) st

/-- Replay the actual actions and verdicts. There is no second choice. -/
def replay (id : MissionId) : List (Action × VerdictOn V) → StoreOn V → SavedOn V → ViewOn V →
    (reads : List (Option LifecyclePreferenceTable.Readout) := []) →
    (changes : List (Option LifecycleRetype.Withdrawal × Bool) := []) →
    (attempts : List (Option (String → ℚ)) := []) → StoreOn V × SavedOn V × ViewOn V
  | [],st,s,c,_,_,_ => (st,s,c)
  | (a,v)::vs,st,s,c,reads,changes,attempts =>
    let before := match reads with
      | [] => s
      | t :: _ => {s with current := t}
    let op := changes.head?.getD (none,false)
    let attempted := attempts.head?.getD none
    let z := resultOf before c a v op.1 op.2 attempted attempted.isSome
    replay id vs (Function.update st id (some (persisted z))) z (SituatedMove.step c before a v).2
      reads.tail changes.tail attempts.tail

/-- A replay checks a reused work revision just as a live step does.
The rejected answer is kept, and a resumed caller sees the same entry. -/
theorem reusedStep (s : SavedOn V) (c : ViewOn V) (i q : String)
    (o : LifecycleTurn.HoleObservation) (ids : List String) (p : List (Option Action)) (b : List Action)
    (id : o.holeId = i) (same : LifecycleSplit.repeatedRevision s i o) :
    let v := VerdictOn.fill q o ids
    let a := Action.attemptFill i
    let t := {s with trail := s.trail ++ [.rejected a .reusedRevision (.fill q o ids)]}
    (SituatedMove.step c s a v).1 = t ∧ (step s c a v p b).after = t := by
  exact ⟨LifecycleClick.refuseRevision c s i q o ids id same,LifecycleClick.refuseRevision c s i q o ids id same⟩

/-- A duplicate is a saved rejection, so it is absent from both held
results and the set of newly usable work at the end of a click. -/
theorem duplicateFill (s : SavedOn V) (c : ViewOn V) (i q : String)
    (o : LifecycleTurn.HoleObservation) (ids : List String) (p : List (Option Action)) (b : List Action)
    (id : o.holeId = i) (same : LifecycleClick.seenFill s i q o.artifactRevision = true) :
    let m := step s c (.attemptFill i) (.fill q o ids) p b
    m.after.mission = s.mission ∧ m.after.splits = s.splits ∧
    m.heldResult = false ∧ m.created = [] := by
  dsimp only [step,SituatedMove.step]
  rw [LifecycleClick.repeatFill _ _ _ _ _ _ id same]
  simp [MoveOn.heldResult,MoveOn.created]

theorem duplicateReport (s : SavedOn V) (c : ViewOn V) (i q worker words receipt : String)
    (ids : List String) (p : List (Option Action)) (b : List Action)
    (same : LifecycleClick.seenReport s i worker receipt = true) :
    let m := step s c (.attemptFill i) (.notDone i q worker words receipt ids) p b
    m.after.mission = s.mission ∧ m.after.splits = s.splits ∧
    m.heldResult = false ∧ m.created = [] := by
  dsimp only [step,SituatedMove.step]
  rw [LifecycleClick.repeatReport _ _ _ _ _ _ _ _ same]
  simp [MoveOn.heldResult,MoveOn.created]

theorem reusedReplay (s : SavedOn V) (c : ViewOn V) (st : StoreOn V) (key i q : String)
    (o : LifecycleTurn.HoleObservation) (ids : List String)
    (id : o.holeId = i) (same : LifecycleSplit.repeatedRevision s i o) :
    let v := VerdictOn.fill q o ids
    let a := Action.attemptFill i
    let t := {s with trail := s.trail ++ [.rejected a .reusedRevision (.fill q o ids)]}
    (replay key [(a,v)] st s c).1 key = some (persisted t) ∧ (replay key [(a,v)] st s c).2.1 = t := by
  simp only [replay,resultOf,List.head?_nil,Option.getD_none,Bool.false_eq_true,if_false]
  rw [(reusedStep s c i q o ids [] [] id same).1,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem reusedDrive (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (reply : ReplyOn V)
    (n : ℕ) (i q : String) (o : LifecycleTurn.HoleObservation) (ids : List String)
    (p : List (Option Action)) (b : List Action) (chosen : plan s c ps = .act (.attemptFill i) p b)
    (answer : reply s c (.attemptFill i) = .fill q o ids)
    (id : o.holeId = i) (same : LifecycleSplit.repeatedRevision s i o) :
    let t := {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedRevision (.fill q o ids)]}
    ((drive reply (n+1) s c ps).moves.head?).map MoveOn.after = some t := by
  rw [driveStepDefault,chosen]
  dsimp only
  rw [answer]
  exact congrArg some (reusedStep s c i q o ids p b id same).2

/-- Every checkpoint extends the saved history. Only a review can append a split. -/
theorem driveSplits (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) :
    let t := drive reply n s c ps
    LifecycleClick.ledgerHistory s <+: LifecycleClick.ledgerHistory t.last ∧
    ∀ m ∈ t.moves, LifecycleClick.ledgerHistory s <+: LifecycleClick.ledgerHistory m.before ∧ LifecycleClick.ledgerHistory m.before <+: LifecycleClick.ledgerHistory m.after ∧
      (¬ LifecycleClick.reviewMove m.action m.verdict → m.after.splits = m.before.splits) := by
  induction n generalizing s c ps with
  | zero => exact ⟨List.prefix_rfl,by simp [drive]⟩
  | succ n ih =>
    rw [driveStepDefault]
    split <;> try exact ⟨List.prefix_rfl,by simp⟩
    rename_i a p b _
    let m := step s c a (reply s c a) p b
    have same : LifecycleClick.ledgerHistory s <+: LifecycleClick.ledgerHistory m.after := LifecycleClick.applyHistory _ _ _ _
    have rest := ih m.after (SituatedMove.step c s a m.verdict).2 (extend ps s c a m.verdict)
    refine ⟨same.trans rest.1,fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨List.prefix_rfl,same,fun h => LifecycleClick.applySplits _ _ _ _ h⟩
    have ids := rest.2 u hu
    exact ⟨same.trans ids.1,ids.2⟩

theorem replay_prefix (reply : ReplyOn V) (id : MissionId) (n k : ℕ) (s : SavedOn V)
    (c : ViewOn V) (st : StoreOn V) (ps : Supply V := []) (frame : Option (Frame V) := none) (tab : Table := initial)
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) :
    let ms := (drive reply n s c ps frame tab book fuel).moves.take k
    (replay id (ms.map fun m => (m.action,m.verdict)) st s c (ms.map fun m => m.before.current) (ms.map TraceStep)).1 = saveMoves st id ms := by
  suffices ∀ (start : SavedOn V), {start with current := s.current} = s →
      let ms := (drive reply n s c ps frame tab book fuel).moves.take k
      (replay id (ms.map fun m => (m.action,m.verdict)) st start c (ms.map fun m => m.before.current) (ms.map TraceStep)).1 =
        saveMoves st id ms from this s (by cases s; rfl)
  induction n generalizing k s c st ps tab book with
  | zero => simp [driveZero,replay,saveMoves]
  | succ n ih =>
    intro start active
    cases k with
    | zero => simp [replay,saveMoves]
    | succ k =>
      rw [driveStepDefault]
      cases h : plan s c ps fuel <;> try rfl
      rename_i a p b
      dsimp only
      cases fuel <;> simp only [performed,Option.isSome_none]
      all_goals cases frame <;> dsimp only
      all_goals try split
      all_goals simp only [List.take_succ_cons,List.map_cons,saveMoves,List.foldl_cons,replay,List.tail_cons,step,active,
        TraceStep,List.head?_cons,List.head?_nil,Option.getD_none,Option.getD_some,Option.map_none,compared,SituatedReplan.compare,Option.isSome_some,Option.isSome_none,resultOf,if_true,Bool.false_eq_true,if_false]
      all_goals rw [← saveMoves]
      all_goals try (simp only [List.take_nil,List.map_nil,replay,saveMoves,List.foldl_nil])
      all_goals first | rfl | apply ih
      all_goals
        first | rfl | (generalize (SituatedMove.step c s a (reply s c a)).1 = z; cases z; rfl) |
          (generalize SituatedRetyping.remember c s a (reply s c a)
            (SituatedRetyping.write c s (SituatedRetyping.withdrawal c s ps a) a (reply s c a)) = z; cases z; rfl)

theorem untouched (st : StoreOn V) (id other : MissionId) (ne : other ≠ id) (ms : List (MoveOn V)) :
    saveMoves st id ms other = st other := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih => rw [saveMoves,List.foldl_cons,← saveMoves,ih,Function.update_of_ne ne]

theorem boundedWithFuel (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ) :
    let t := drive reply n s c ps none initial LifecyclePreferenceTable.initial fuel
    t.moves.length ≤ n ∧
    (t.ending = .delivered ↔ LifecycleClick.delivered t.last = true) ∧
    (∀ ds, t.ending = .returned ds ↔ t.moves.length < n ∧ plan t.last t.view t.patterns fuel = .returned ds) ∧
    (t.ending = .lengthReached n ↔ LifecycleClick.delivered t.last = false ∧ t.moves.length = n) := by
  induction n generalizing s c ps with
  | zero => cases h : LifecycleClick.delivered s <;> simp [driveZero,h]
  | succ n ih =>
    rw [driveStepDefault]
    cases h : plan s c ps fuel with
    | heldAlready =>
      have d : LifecycleClick.delivered s = true := by
        cases e : LifecycleClick.delivered s
        · cases fuel with
          | none =>
            simp only [plan,SituatedReplan.compare,decideMove] at h
            simp only [e, Bool.false_eq_true, if_false] at h
            unfold SituatedMove.finish at h
            split at h
            · contradiction
            simp only [Option.map_none,SituatedMove.moveDefault] at h
            split at h <;> contradiction
          | some f =>
            exact e.symm.trans (SituatedReplan.heldOnly _ _ _ _ f h)
        · rfl
      simp [d,h]
    | missingPattern | returned =>
      have d : LifecycleClick.delivered s = false := by
        cases e : LifecycleClick.delivered s
        · rfl
        · cases fuel <;> simp [plan,SituatedReplan.compare,SituatedReplan.decideMove,
            SituatedRetyping.resolve,SituatedPlanFuel.decideMove,SituatedPlanFuel.Decision.move,decideMove,e] at h
      simp [d,h]
    | act a p b =>
      dsimp only
      generalize h' : drive reply n _ _ _ none initial LifecyclePreferenceTable.initial fuel = t
      have z := ih (performed (step s c a (reply s c a) p b) c ps fuel).after (SituatedMove.step c s a (reply s c a)).2
        (extend ps s c a (reply s c a))
      rw [h'] at z
      cases he : t.ending <;> simp [Ending.advance,he] at z ⊢
      all_goals exact z

/-- The scan is kept even when the first decision of the run returns.
It is not a last-action lookup in the store. -/
theorem terminalReturn (reply : ReplyOn V) (n fuel : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (ds : LifecycleClick.ReturnReasons)
    (h : (drive reply n s c ps frame tab book (some fuel)).ending = .returned ds) :
    let t := drive reply n s c ps frame tab book (some fuel)
    t.terminal = some (SituatedReplan.decideMove (show 2 ≤ plannedLength by decide)
      t.view t.last t.patterns fuel) ∧
    (SituatedReplan.decideMove (show 2 ≤ plannedLength by decide)
      t.view t.last t.patterns fuel).move = .returned ds := by
  induction n generalizing s c ps tab book with
  | zero => simp [drive] at h; split at h <;> contradiction
  | succ n ih =>
    rw [driveStepDefault] at h ⊢
    cases pick : plan s c ps (some fuel) with
    | heldAlready | missingPattern => simp [pick] at h
    | returned rs =>
      simp only [pick] at h ⊢
      cases h
      exact ⟨rfl,pick⟩
    | act a p b =>
      simp only [pick] at h ⊢
      cases frame <;> dsimp only at h ⊢
      case' some =>
        split at h
        · contradiction
        rename_i e
        rw [if_neg e]
      all_goals
        generalize he : (drive reply n _ _ _ _ _ _ _).ending = endState at h
        cases endState <;> simp [Ending.advance] at h
        exact ih _ _ _ _ _ (he.trans (congrArg Ending.returned h))

/-- A partial return names all open rows, including those without an
ordinary obstruction. The comparison remains available to the operator. -/
theorem namedReturn (reply : ReplyOn V) (n fuel : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (ds : LifecycleClick.ReturnReasons)
    (h : (drive reply n s c ps frame tab book (some fuel)).ending = .returned ds) :
    let t := drive reply n s c ps frame tab book (some fuel)
    (t.terminal.bind SituatedPlanFuel.Decision.record).isSome = true ∧
    ds = SituatedMove.reasons t.last ∧
    ∀ r ∈ t.last.mission.rows, r.scope = .inScope → ¬ LifecycleClick.settled t.last r →
      (r.hole.id, SituatedMove.why t.last r) ∈ ds := by
  let t := drive reply n s c ps frame tab book (some fuel)
  have last := terminalReturn reply n fuel s c ps frame tab book ds h
  have named := SituatedReplan.namedReturn _ _ _ _ _ _ last.2
  refine ⟨?_,named.1,fun r hr scope openR => ?_⟩
  · rw [last.1]
    exact named.2
  · rw [named.1]
    exact (SituatedMove.openRows _ _ _).mpr ⟨r,hr,scope,openR,rfl,rfl⟩

theorem bounded (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V := []) :
    let t := drive reply n s c ps
    t.moves.length ≤ n ∧
    (t.ending = .delivered ↔ LifecycleClick.delivered t.last = true) ∧
    (∀ ds, t.ending = .returned ds ↔ t.moves.length < n ∧ plan t.last t.view t.patterns = .returned ds) ∧
    (t.ending = .lengthReached n ↔ LifecycleClick.delivered t.last = false ∧ t.moves.length = n) :=
  boundedWithFuel reply n s c ps none

/-- The caller may use the same fuel at every decision. The bound is
tested on each fresh state, including the state after a cost receipt. -/
def sufficientRun (reply : ReplyOn V) (fuel : ℕ) :
    ℕ → SavedOn V → ViewOn V → Supply V → Option (Frame V) → Table → Book → Prop
  | 0,_,_,_,_,_,_ => True
  | n+1,s,c,ps,frame,tab,book =>
    (SituatedReplan.Enough (T := plannedLength) c s ps fuel ∧
      ∀ a, SituatedRetyping.remember c s a (reply s c a) (SituatedMove.step c s a (reply s c a)).1 =
        (SituatedMove.step c s a (reply s c a)).1) ∧
    match plan s c ps with
    | .act a p b =>
      let v := reply s c a
      let m := step s c a v p b
      let next := (SituatedMove.step c s a v).2
      let supply := extend ps s c a v
      match frame with
      | none => sufficientRun reply fuel n m.after next supply none tab book
      | some _ =>
        let cost := measure frame s c a
        if cost.any (fun r => r.level.isNone) then True else
        let costs := cost.elim tab (LifecycleCostLearning.update tab)
        let learned := ({m with receipt := cost} : MoveOn V).learn book
        sufficientRun reply fuel n (afterReceipt m.after costs learned) next supply frame costs learned
    | _ => True

def TraceOn.unlabelled (t : TraceOn V) :=
  {t with moves := t.moves.map (fun (m : MoveOn V) => {m with comparison := none}), terminal := none}

theorem enoughRun (reply : ReplyOn V) (fuel n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book)
    (ok : sufficientRun reply fuel n s c ps frame tab book) :
    (drive reply n s c ps frame tab book (some fuel)).unlabelled = drive reply n s c ps frame tab book := by
  induction n generalizing s c ps frame tab book with
  | zero => rfl
  | succ n ih =>
    rw [sufficientRun] at ok
    rw [driveStepDefault,driveStepDefault,show plan s c ps (some fuel) = plan s c ps from
      SituatedReplan.sufficient (by decide : 2 ≤ plannedLength) c s ps fuel ok.1.1]
    have ordinary := ok.1.1.1
    have rest := ok.2
    cases e : plan s c ps with
    | heldAlready | missingPattern | returned => rfl
    | act a p b =>
      simp only [e] at rest
      have unchanged : SituatedRetyping.withdrawal c s ps a = none := by
        apply List.find?_eq_none.mpr
        intro w mem
        obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp mem
        obtain ⟨⟨f,q⟩,_,eq⟩ := List.mem_filterMap.mp hw
        exfalso
        by_cases hit : SituatedRetyping.usable c s r f q
        · obtain ⟨old,i,h',_⟩ := hit.1.1.1
          exact ordinary (.inl ⟨r,hr,old,i,h'⟩)
        · simp [SituatedRetyping.replacement,hit] at eq
      simp only [performed,step,if_true,unchanged,resultOf,Option.isSome_none,
        SituatedRetyping.write,Option.map_none,ok.1.2,SituatedRetyping.byConvention,Option.bind_none] at rest ⊢
      cases frame <;> dsimp only at rest ⊢
      case' some =>
        split
        · rfl
        rename_i h
        rw [if_neg h] at rest
      all_goals
        have eq := ih _ _ _ _ _ _ rest
        unfold TraceOn.unlabelled at eq ⊢
        rw [List.map_cons,← eq]
      all_goals rfl

theorem sameSave (t : TraceOn V) : t.unlabelled.saved = t.saved := by
  cases h : t.ending <;>
    simp only [TraceOn.saved,TraceOn.unlabelled,TraceOn.lengthEntry,TraceOn.left,h,List.any_map,
      List.flatMap_map,Function.comp_def,MoveOn.heldResult,MoveOn.typed,MoveOn.created] <;> rfl

theorem sameSteps (st : StoreOn V) (id : MissionId) (ms : List (MoveOn V)) :
    saveMoves st id (ms.map (fun m => {m with comparison := none})) = saveMoves st id ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih => exact ih _

theorem movesOfferedWithFuel (reply : ReplyOn V) (n fuel : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) :
    ∀ m ∈ (drive reply n s c ps frame tab book (some fuel)).moves,
      m.action ≠ .stop ∧ ∃ v ps, m.action ∈ SituatedRetyping.menu v m.before ps ∨ m.action ∈ SituatedNextMove.planMenu v m.before := by
  induction n generalizing s c ps frame tab book with
  | zero => simp [drive]
  | succ n ih =>
    rw [driveStepDefault]
    cases e : plan s c ps (some fuel) with
    | heldAlready | missingPattern | returned => simp
    | act a p b =>
      have h := SituatedReplan.offered (by decide : 2 ≤ plannedLength) c s ps fuel a p b e
      dsimp only
      cases frame <;> dsimp only
      case' some => split
      all_goals
        intro m mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact ⟨h.1,c,ps,h.2⟩
        · first | exact ih _ _ _ _ _ _ m mem | contradiction

theorem movesOffered (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) :
    ∀ m ∈ (drive reply n s c ps).moves, m.action ≠ .stop ∧ ∃ v, m.action ∈ SituatedNextMove.planMenu v m.before := by
  induction n generalizing s c ps with
  | zero => simp [drive]
  | succ n ih =>
    rw [driveStepDefault]
    cases e : plan s c ps with
    | heldAlready | missingPattern | returned => simp
    | act a p b =>
      intro m mem
      rcases List.mem_cons.mp mem with rfl|mem
      · have ok := SituatedMove.offered _ _ _ _ _ _ _ e
        exact ⟨ok.1,c,ok.2⟩
      · exact ih _ _ _ m mem

theorem plannedOffered (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (a : Action) (p : List (Option Action)) (b : List Action) (h : plan s c ps = .act a p b) :
    a ≠ .stop ∧ a ∈ SituatedNextMove.planMenu c s :=
  SituatedMove.offered _ _ _ _ _ _ _ h

theorem returnedReasonFull (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (ds : LifecycleClick.ReturnReasons) (h : (drive reply n s c ps).ending = .returned ds) :
    let t := drive reply n s c ps
    SituatedMove.names t.view t.last = [] ∧ SituatedFitRow.requests t.view t.last = ∅ ∧
    SituatedHandOver.attempts t.view t.last = ∅ ∧ ds = SituatedMove.reasons t.last ∧
    ∀ r ∈ t.last.mission.rows, r.scope = .inScope → ¬ LifecycleClick.settled t.last r →
      (r.hole.id,SituatedMove.why t.last r) ∈ ds ∧ SituatedMove.why t.last r ≠ [] ∧
      ∀ d ∈ SituatedMove.why t.last r, SituatedMove.trueOf t.last r d :=
  SituatedMove.returned _ _ _ _ _ (((bounded reply n s c ps).2.2.1 ds).mp h).2

/-- Only a complete comparison excludes all questions and gives a
nonempty explanation for each open row. An unfinished comparison can
return while a question is available. -/
theorem returnedReason (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (ds : LifecycleClick.ReturnReasons) (fuel : ℕ)
    (h : (drive reply n s c ps none initial LifecyclePreferenceTable.initial (some fuel)).ending = .returned ds)
    (done : let t := drive reply n s c ps none initial LifecyclePreferenceTable.initial (some fuel)
            SituatedReplan.Enough (T := plannedLength) t.view t.last t.patterns fuel) :
    let t := drive reply n s c ps none initial LifecyclePreferenceTable.initial (some fuel)
    SituatedMove.names t.view t.last = [] ∧ SituatedFitRow.requests t.view t.last = ∅ ∧
    SituatedHandOver.attempts t.view t.last = ∅ ∧ ds = SituatedMove.reasons t.last ∧
    ∀ r ∈ t.last.mission.rows, r.scope = .inScope → ¬ LifecycleClick.settled t.last r →
      (r.hole.id,SituatedMove.why t.last r) ∈ ds ∧ SituatedMove.why t.last r ≠ [] ∧
      ∀ d ∈ SituatedMove.why t.last r, SituatedMove.trueOf t.last r d := by
  let t := drive reply n s c ps none initial LifecyclePreferenceTable.initial (some fuel)
  have last : plan t.last t.view t.patterns (some fuel) = .returned ds :=
    (((boundedWithFuel reply n s c ps (some fuel)).2.2.1 ds).mp h).2
  exact SituatedMove.returned _ _ _ _ _ ((SituatedReplan.sufficient (by decide : 2 ≤ plannedLength)
    t.view t.last t.patterns fuel done).symm.trans last)

theorem lengthExact (reply : ReplyOn V) (n m : ℕ) (s : SavedOn V) (c : ViewOn V)
    (h : (drive reply n s c).ending = .lengthReached m) : m = n := by
  suffices ∀ ps, (drive reply n s c ps).ending = .lengthReached m → m = n from this _ h
  clear h
  induction n generalizing m s c with
  | zero => intro ps h; simp [drive] at h; split at h <;> simp_all
  | succ n ih =>
    intro ps h
    rw [driveStepDefault] at h
    split at h <;> try contradiction
    dsimp only at h
    generalize he : (drive reply n _ _ _).ending = e at h
    cases e <;> simp [Ending.advance] at h
    exact h.symm.trans (congrArg Nat.succ (ih _ _ _ _ he))

theorem legacyEnd (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (m : Measurement) : (drive reply n s c ps).ending ≠ .unmeasured m := by
  induction n generalizing s c ps with
  | zero => simp [drive]; split <;> simp
  | succ n ih =>
    rw [driveStepDefault]
    cases h : plan s c ps <;> try simp
    rename_i a p b
    have old := ih (step s c a (reply s c a) p b).after (SituatedMove.step c s a (reply s c a)).2
      (extend ps s c a (reply s c a))
    simp only [performed] at ⊢
    generalize he : (drive reply n _ _ _).ending = e at old ⊢
    cases e <;> simp_all [Ending.advance]

theorem legacyReviewerEnd (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (ds : LifecycleClick.ReturnReasons) :
    (drive reply n s c ps).ending ≠ .reviewerInstructions ds := by
  induction n generalizing s c ps with
  | zero => simp [drive]; split <;> simp
  | succ n ih =>
    rw [driveStepDefault]
    cases h : plan s c ps <;> try simp
    rename_i a p b
    have old := ih (step s c a (reply s c a) p b).after (SituatedMove.step c s a (reply s c a)).2
      (extend ps s c a (reply s c a))
    simp only [performed]
    generalize he : (drive reply n _ _ _).ending = e at old ⊢
    cases e <;> simp_all [Ending.advance]

theorem shortStop (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (short : (drive reply n s c).moves.length < n)
    (openRow : LifecycleClick.delivered (drive reply n s c).last = false) :
    let t := drive reply n s c
    (∃ id k, t.ending = .missingPattern id k) ∨
      ∃ ds, t.ending = .returned ds ∧ plan t.last t.view t.patterns = .returned ds := by
  have b := bounded reply n s c
  cases h : (drive reply n s c).ending with
  | delivered => exact (Bool.false_ne_true (openRow.symm.trans (b.2.1.mp h))).elim
  | missingPattern => exact .inl ⟨_,_,h⟩
  | returned ds => exact .inr ⟨ds,h,((b.2.2.1 ds).mp h).2⟩
  | unmeasured m => exact (legacyEnd reply n s c [] m h).elim
  | reviewerInstructions ds => exact (legacyReviewerEnd reply n s c [] ds h).elim
  | lengthReached m =>
    rw [lengthExact reply n m s c h] at h
    exact (short.ne (b.2.2.2.mp h).2).elim

/-- An interrupted move still counts toward the length. Delivery can
only be declared if the last save has every goal held. -/
theorem runBounds (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table := initial)
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) :
    let t := drive reply n s c ps frame tab book fuel
    t.moves.length ≤ n ∧ (t.ending = .delivered → LifecycleClick.delivered t.last = true) := by
  induction n generalizing s c ps tab book with
  | zero => cases h : LifecycleClick.delivered s <;> simp [driveZero,h]
  | succ n ih =>
    rw [driveStepDefault]
    cases h : plan s c ps fuel with
    | heldAlready =>
      have d : LifecycleClick.delivered s = true := by
        cases e : LifecycleClick.delivered s
        · cases fuel with
          | none =>
            simp only [plan,SituatedReplan.compare,decideMove] at h
            simp only [e, Bool.false_eq_true, if_false] at h
            unfold SituatedMove.finish at h
            split at h
            · contradiction
            simp only [Option.map_none,SituatedMove.moveDefault] at h
            split at h <;> contradiction
          | some f =>
            exact e.symm.trans (SituatedReplan.heldOnly _ _ _ _ f h)
        · rfl
      simp [d]
    | missingPattern | returned => simp
    | act a p b =>
      dsimp only
      cases frame <;> dsimp only
      case' some =>
        split
        · simp
      all_goals
        refine ⟨Nat.succ_le_succ (ih _ _ _ _ _).1,?_⟩
        intro delivered
        apply (ih _ _ _ _ _).2
        generalize e : (drive reply n _ _ _ _ _ _ fuel).ending = endState at delivered ⊢
        cases endState <;> simp [Ending.advance] at delivered ⊢

theorem emptyLast (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V := []) (frame : Option (Frame V) := none) (tab : Table := initial)
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) :
    (drive reply n s c ps frame tab book fuel).moves.isEmpty → (drive reply n s c ps frame tab book fuel).last = s := by
  intro e
  cases n with
  | zero => rfl
  | succ n =>
    rw [driveStepDefault] at e ⊢
    cases a : plan s c ps fuel <;> simp [a] at e ⊢
    cases frame <;> dsimp only at e
    · contradiction
    · split at e <;> contradiction

theorem savedLast (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (st : StoreOn V) (id : MissionId) (ps : Supply V := []) (frame : Option (Frame V) := none) (tab : Table := initial)
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) :
    let t := drive reply n s c ps frame tab book fuel
    saveMoves st id t.moves = if t.moves.isEmpty then st else Function.update st id (some (persisted t.last)) := by
  induction n generalizing s c st ps tab book with
  | zero => rfl
  | succ n ih =>
    rw [driveStepDefault]
    cases h : plan s c ps fuel <;> try rfl
    dsimp only
    cases frame <;> dsimp only
    case' some =>
      split
      · rfl
    all_goals simp only [saveMoves,List.foldl_cons,List.isEmpty_cons,if_false,Bool.false_eq_true]
    all_goals rw [← saveMoves,ih]
    all_goals split
    all_goals first | rename_i h; rw [emptyLast _ _ _ _ _ _ _ _ _ h] | simp
    all_goals try rfl

inductive ClickRecordOn (V : Type) [Fintype V] [DecidableEq V] where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (id : MissionId) (action : Result) (trace : (TraceOn V))

def complete (d : (DecisionOn V)) (reply : (ReplyOn V))
    (issue : MissionId → Option LifecycleClick.ListIssue := fun _ => some .noList)
    (frame : Option (Frame V) := none) (tab : Table := initial)
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none)
    (tables : Option WholeClickTables.Tables := none) (updateTables : Bool := true) : (ClickRecordOn V) :=
  match d with
  | .noMission r => .noMission r
  | .error r e => .error r e
  | .work r _ row _ s view a ps =>
    let trace := drive reply plannedLength s view ps frame tab book fuel tables updateTables
    .work r row.id a {trace with listIssue := issue row.id}

def click (i : ClickInputOn V) (reply : ReplyOn V) : (learnTables : Bool := false) → ClickRecordOn V
  | false => complete (decide i) reply (startIssue i) i.frame i.costs i.preferences i.fuel (i.activeTables false)
  | true => complete (admittedDecision i true) reply (startIssue i) i.frame i.costs i.preferences i.fuel
      (i.activeTables true)


theorem clickRefusesInvalidBelief (i : ClickInputOn V) (reply : ReplyOn V) (id : MissionId)
    (bad : invalidSavedBelief i = some id) :
    click i reply true =
      .error (.savedBeliefRefusal (SelectionRunRecord.evidence i.raw) id) (.invalidSavedBelief id) := by
  rw [click, refusesInvalidSavedBelief _ _ bad]
  rfl

/-- Comparison with an input whose external store already has clean chances. -/
abbrev ClickInputOn.clearChances (i : ClickInputOn V) : ClickInputOn V :=
  {i with saved := fun id => (i.saved id).map WholeClick.clearChances}

private theorem resumeClearChances (x : StartInput) (fact : V) (saved : Option (SavedOn V))
    (list : Option (LifecycleClick.JudgedList V)) :
    LifecycleClick.resumeOn x fact (saved.map clearChances) list =
      clearChances (LifecycleClick.resumeOn x fact saved list) := by
  cases saved <;> cases list
  all_goals unfold LifecycleClick.resumeOn
  all_goals simp only [Option.map_none,Option.map_some, show ∀ v : SavedOn V,
    LifecycleClick.skimOnly (clearChances v) = LifecycleClick.skimOnly v from fun _ => rfl]
  all_goals first | rfl | (split <;> rfl)

private theorem fedClearChances (i : ClickInputOn V) : i.clearChances.fed = i.fed := by
  have mark : WholeClickDelivered.markOn i.clearChances.saved = WholeClickDelivered.markOn i.saved := by
    funext row
    unfold WholeClickDelivered.markOn
    dsimp only [ClickInputOn.clearChances]
    cases i.saved row.id <;> rfl
  have feas : (fun id => SelectionFeasibility.fromSave (i.clearChances.saved id)) =
      (fun id => SelectionFeasibility.fromSave (i.saved id)) := by
    funext id
    dsimp only [ClickInputOn.clearChances]
    cases i.saved id <;> rfl
  have pend : (fun id => i.raw.pending id || (i.clearChances.saved id).any WholeClickDelivered.pending) =
      (fun id => i.raw.pending id || (i.saved id).any WholeClickDelivered.pending) := by
    funext id
    dsimp only [ClickInputOn.clearChances]
    cases i.saved id <;> rfl
  simp only [ClickInputOn.fed,WholeClickDelivered.feedOn,mark,feas]
  rw [pend]

private theorem issueClearChances (i : ClickInputOn V) : startIssue i.clearChances = startIssue i := by
  funext id
  have begun : LifecycleClick.begun (i.clearChances.saved id) = LifecycleClick.begun (i.saved id) := by
    dsimp only [ClickInputOn.clearChances]
    cases i.saved id <;> rfl
  simp only [startIssue,begun]

private theorem workingClearChances (i : ClickInputOn V) (s : SavedOn V) :
    working i.clearChances (clearChances s) = working i s := by
  change working i (clearChances s) = working i s
  unfold working
  split
  · exact clearChancesClean _ (chanceReadingClear s)
  · rfl

private theorem decideClearChances (i : ClickInputOn V) (enabled : Bool) :
    decide i.clearChances enabled = decide i enabled := by
  have lookupSame : lookup i.clearChances = lookup i := by
    funext t
    simp only [lookup,fedClearChances]
  unfold decide
  simp only [fedClearChances,lookupSame,resumeClearChances,workingClearChances]
  rfl

private theorem invalidBeliefClearChances (i : ClickInputOn V) :
    invalidSavedBelief i.clearChances = invalidSavedBelief i := by
  have same (s : SavedOn V) :
      WholeClickBeliefCheck.saved (clearChances s) = WholeClickBeliefCheck.saved s := by
    exact WholeClickBeliefCheck.setCurrentInRange s _
  unfold invalidSavedBelief
  simp only [Option.any_map,same]

private theorem admittedClearChances (i : ClickInputOn V) (enabled : Bool) :
    admittedDecision i.clearChances enabled = admittedDecision i enabled := by
  simp only [admittedDecision,invalidBeliefClearChances,decideClearChances]

/-- Neither the ordinary nor the learned click uses chances supplied in the store. -/
theorem clickClearChances (i : ClickInputOn V) (reply : ReplyOn V) (enabled : Bool) :
    click i.clearChances reply enabled = click i reply enabled := by
  cases enabled
  · rw [click,click,decideClearChances,issueClearChances]
    rfl
  · rw [click,click,admittedClearChances,issueClearChances]
    rfl

theorem openingAtSeed (i : ClickInputOn V) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (enabled : Bool) :
    openingPlan {i with tables := WholeClickTables.initial} s c ps enabled =
      plan s c ps i.fuel := by
  cases enabled with
  | false => rfl
  | true =>
    simp only [openingPlan,ClickInputOn.activeTables,if_true,WholeClickTables.readingInitial,
      WholeClickTables.fromCarrier,WholeClickTables.attachNone,Option.bind_none,Option.map_none,
      WholeClickTables.reviewerNamedInitial,reviewedUnmarked]

theorem decideAtSeed (i : ClickInputOn V) :
    decide {i with tables := WholeClickTables.initial} true =
      decide {i with tables := WholeClickTables.initial} := by
  unfold decide
  simp only [openingAtSeed]

/-- Use the same driver and readers, but keep the starting tables for
each move regardless of the receipts. -/
theorem driveFrozen (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ) :
    drive reply n s c ps frame tab book fuel (some WholeClickTables.initial) false =
      drive reply n s c ps frame tab book fuel := by
  induction n generalizing s c ps tab book with
  | zero => rfl
  | succ n ih =>
    rw [driveStepDefault,drive]
    simp only [WholeClickTables.readingInitial,WholeClickTables.attachNone,
      WholeClickTables.fromCarrier,Option.bind_none,Option.map_none,Option.elim_none,unprojectAfter,
      WholeClickTables.reviewerNamedInitial,reviewedUnmarked,
      Bool.false_eq_true,if_false]
    cases choice : plan s c ps fuel <;> try rfl
    rename_i a p b
    dsimp only
    cases frame with
    | none => rw [ih]
    | some f =>
      let marked := (measure (some f) s c a).any (fun r => r.level.isNone)
      by_cases unknown : marked = true
      · simp only [show (measure (some f) s c a).any (fun r => r.level.isNone) = true from unknown,
          if_true]
      · simp only [show ¬ (measure (some f) s c a).any (fun r => r.level.isNone) = true from unknown,
          ih]

/-- Hold updating off, retaining the starting tables in the actual reader. -/
def clickFrozen (i : ClickInputOn V) (reply : ReplyOn V) : ClickRecordOn V :=
  complete (decide {i with tables := WholeClickTables.initial} true) reply
    (startIssue i) i.frame i.costs i.preferences i.fuel (some WholeClickTables.initial) false

/-- At the starting tables a frozen learning click has the old record,
including its saves and its comparison at every supplied fuel. -/
theorem frozenClick (i : ClickInputOn V) (reply : ReplyOn V) :
    clickFrozen i reply = click i reply := by
  unfold clickFrozen click
  rw [decideAtSeed]
  have same : decide {i with tables := WholeClickTables.initial} = decide i := rfl
  rw [same]
  unfold complete
  split <;> try rfl
  simp only [ClickInputOn.activeTables,Bool.false_eq_true,if_false,driveFrozen]

def ClickRecordOn.moves : ClickRecordOn V → List (MoveOn V)
  | .work _ _ _ trace => trace.moves
  | _ => []

/-- The optional table state at a checkpoint is read from executed moves. -/
def liveTablesAt (i : ClickInputOn V) (record : ClickRecordOn V) (k : ℕ) (learnTables : Bool) :=
  if learnTables then WholeClickTables.replayLive i.tables (record.moves.take k)
  else i.tables

def liveLessonsAt (i : ClickInputOn V) (record : ClickRecordOn V) (k : ℕ) (learnTables : Bool) :=
  if learnTables then WholeClickTables.firstLessonNotes i.tables.starts (record.moves.take k)
  else []

/-- The caller sets one allowance, renewed at each decision. -/
def clickWithFuel (i : ClickInputOn V) (reply : ReplyOn V) (fuel : ℕ) (learnTables : Bool := false) :=
  click {i with fuel := some fuel} reply learnTables

/-- The checkpoint after k moves, or the final store if the run ended sooner. -/
def closeStore (st : StoreOn V) (id : MissionId) (t : TraceOn V) (k : ℕ) :=
  if t.moves.length ≤ k then
    match t.ending with
    | .returned _ | .reviewerInstructions _ | .lengthReached _ => Function.update st id (some (persisted t.saved))
    | _ => st
  else st

def storeAt (st : (StoreOn V)) (record : (ClickRecordOn V)) (k : ℕ) : (StoreOn V) :=
  match record with
  | .work _ id _ t => closeStore (saveMoves st id (t.moves.take k)) id t k
  | _ => st

theorem sameCheckpoint (st : StoreOn V) (id : MissionId) (t : TraceOn V) (k : ℕ) :
    closeStore (saveMoves st id (t.unlabelled.moves.take k)) id t.unlabelled k =
      closeStore (saveMoves st id (t.moves.take k)) id t k := by
  have work : saveMoves st id (t.unlabelled.moves.take k) = saveMoves st id (t.moves.take k) := by
    rw [TraceOn.unlabelled]
    dsimp only
    rw [← List.map_take,sameSteps]
  rw [work,closeStore,sameSave]
  simp only [TraceOn.unlabelled,List.length_map,closeStore]

def ClickRecordOn.unlabelled : ClickRecordOn V → ClickRecordOn V
  | .work r id a t => .work r id a t.unlabelled
  | other => other

/-- All the same moves and endings, including ties and the closing store,
if each actual comparison can finish within the caller's allowance. -/
theorem enoughClick (i : ClickInputOn V) (v : ReplyOn V) (fuel : ℕ)
    (ok : ∀ r j row x s c a ps, decide {i with fuel := none} = .work r j row x s c a ps →
      sufficientRun v fuel plannedLength s c ps i.frame i.costs i.preferences) :
    (click {i with fuel := some fuel} v).unlabelled = click {i with fuel := none} v ∧
    ∀ k, storeAt i.saved (click {i with fuel := some fuel} v) k =
      storeAt i.saved (click {i with fuel := none} v) k := by
  have eq : (click {i with fuel := some fuel} v).unlabelled = click {i with fuel := none} v := by
    unfold click
    have act : decide {i with fuel := some fuel} = decide {i with fuel := none} := by
      have work : ∀ r j row x s c ps, decide {i with fuel := none} =
          .work r j row x s c (plan s c ps) ps →
          plan s c ps (some fuel) = plan s c ps := by
        intro r j row x s c ps h
        have good := ok _ _ _ _ _ _ _ _ h
        exact SituatedReplan.sufficient (by decide : 2 ≤ plannedLength) _ _ _ fuel good.1.1
      have fed : ({i with fuel := some fuel} : ClickInputOn V).fed = ({i with fuel := none} : ClickInputOn V).fed := rfl
      have loc (t : Target) : lookup {i with fuel := some fuel} t = lookup {i with fuel := none} t := rfl
      have use (s : SavedOn V) : working {i with fuel := some fuel} s = working {i with fuel := none} s := rfl
      simp only [decide,fed,loc,use]
      split
      · rfl
      rename_i t selected
      split
      · rfl
      rename_i row found
      split
      · rfl
      rename_i nonempty
      split
      · rfl
      rename_i pin pinned
      split
      · rfl
      rename_i current
      split
      · rfl
      rename_i sameId
      congr 1
      refine work (run i.fed) t row (fromRow row (i.text row.id) nonempty) _ _ _ ?_
      simp only [decide,selected,found,dif_neg nonempty,pinned,if_neg current,if_neg sameId]
      rfl
    rw [act]
    cases h : decide {i with fuel := none} with
    | noMission | error => rfl
    | work r j row x s c a ps =>
      have same := enoughRun v fuel plannedLength s c ps i.frame i.costs i.preferences (ok _ _ _ _ _ _ _ _ h)
      simp only [complete,ClickRecordOn.unlabelled]
      exact congrArg (fun t => ClickRecordOn.work r row.id a {t with listIssue := startIssue i row.id}) same
  refine ⟨eq,fun k => ?_⟩
  rw [← eq]
  cases click {i with fuel := some fuel} v with
  | noMission | error => rfl
  | work r id a t => exact (sameCheckpoint i.saved id t k).symm

/-- A wait belongs to the final checkpoint, even when there were no
ordinary moves. As for closeStore, k counts completed actions. -/
def TraceOn.receiptsAt (t : TraceOn V) (k : ℕ) :=
  (t.moves.take k).filterMap MoveOn.receipt ++ if t.moves.length ≤ k then t.wait.toList else []

def costAt (start : Table) (record : ClickRecordOn V) (k : ℕ) : Table :=
  match record with
  | .work _ _ _ t => carry start (t.receiptsAt k)
  | _ => start

def TraceOn.learnWait (t : TraceOn V) (b : Book) :=
  match t.ending with
  | .returned _ | .reviewerInstructions _ =>
    let value := (t.wait.bind Receipt.level).map fun k => (none,k)
    LifecyclePreferenceTable.observe b t.wait false true value
  | _ => b

def TraceOn.learnAt (t : TraceOn V) (b : Book) (k : ℕ) :=
  let after := (t.moves.take k).foldl MoveOn.learn b
  if t.moves.length ≤ k then t.learnWait after else after

/-- Use the target class of SelectionRunRecord.ending on delivery.
The acceptance token here is the mission's own delivery. A return or
length ending without a result, adequate typing or accepted split counts
as getting nowhere. Length also allows the existing grace for usable work.
A failure without a pass counts as getting nowhere. Partial progress,
a missing pattern and no pick supply no class. The mission's own return
reading still depends on heldResult alone. -/
def TraceOn.endingClass (t : TraceOn V) (rel : R20Step.TargetRelation) : Option EndingClass :=
  let target := CTauClassPreference.scorerClass rel
  if LifecycleClick.delivered t.last then
    some (target.getD .notYetEvaluated)
  else
    let good := t.moves.any fun m => m.outcome == some .passingWitness
    let failed := t.moves.any fun m =>
      m.heldResult && m.outcome != some .passingWitness
    let empty := match t.ending with
      | .returned _ | .reviewerInstructions _ => !(t.moves.any MoveOn.heldResult) && !(t.moves.any MoveOn.typed)
      | .lengthReached _ => !(t.moves.any MoveOn.heldResult) &&
          !(t.moves.any MoveOn.typed) && !(LifecycleClick.oneLengthGrace t.left (previousBare t.last.trail.reverse))
      | _ => false
    if !good && (failed || empty) then some .stopTheLine else none

/-- The upper preference and the mission's belief ask different questions.
A typing or installed split suffices for progress in the first. The saved
return still supplies a mismatch when no attempt result was held. -/
theorem progressReturn (t : TraceOn V) (rel : R20Step.TargetRelation) (ds : LifecycleClick.ReturnReasons)
    (ending : t.ending = .returned ds) (openRow : LifecycleClick.delivered t.last = false)
    (progress : t.moves.any MoveOn.typed = true) (quiet : t.moves.any MoveOn.heldResult = false) :
    t.endingClass rel = none ∧
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last ++ [.recordedMismatch] ∧
    SelectionFeasibility.chance (SelectionFeasibility.read t.saved) <
      SelectionFeasibility.chance (SelectionFeasibility.read t.last) := by
  have failed : (t.moves.any fun m => m.heldResult && m.outcome != some .passingWitness) = false := by
    apply List.any_eq_false.mpr
    intro m hm
    simp [List.any_eq_false.mp quiet m hm]
  refine ⟨?_,?_,?_⟩
  · simp [TraceOn.endingClass,openRow,failed,ending,quiet,progress]
  · rw [TraceOn.saved,ending,quiet]
    exact SelectionFeasibility.returned _ _ false
  · rw [TraceOn.saved,ending,quiet]
    exact SelectionFeasibility.noAttempt _ _

def ClickRecordOn.endingClass (r : ClickRecordOn V) (raw : Raw) : Option EndingClass :=
  match r with
  | .work _ id _ t => t.endingClass (raw.rel id)
  | _ => none

def ClickRecordOn.closedAt (r : ClickRecordOn V) (k : ℕ) :=
  match r with
  | .work _ _ _ t => Decidable.decide (t.moves.length ≤ k)
  | _ => true

/-- The caller supplies one click receipt, distinct from the step IDs.
No class or missing receipt leaves the upper counts alone. -/
def preferenceAt (i : ClickInputOn V) (r : ClickRecordOn V) (k : ℕ) :=
  let after := match r with
    | .work _ _ _ t => t.learnAt i.preferences k
    | _ => i.preferences
  if r.closedAt k then
    LifecyclePreferenceTable.closeClick after i.clickId (r.endingClass i.raw)
  else after

theorem replayPreferences (i : ClickInputOn V) (r : ClickRecordOn V) (k : ℕ) :
    preferenceAt i r k =
      let moves := match r with
        | .work _ _ _ t => (t.moves.take k).foldl MoveOn.learn i.preferences
        | _ => i.preferences
      let wait := match r with
        | .work _ _ _ t => if t.moves.length ≤ k then t.learnWait moves else moves
        | _ => moves
      if r.closedAt k then LifecyclePreferenceTable.closeClick wait i.clickId (r.endingClass i.raw)
      else wait := by
  cases r <;> rfl

theorem finalPreferences (i : ClickInputOn V) (r : ClickRecordOn V) (k : ℕ)
    (last : r.closedAt k = true) :
    preferenceAt i r k = LifecyclePreferenceTable.closeClick
      (match r with
       | .work _ _ _ t => t.learnWait (t.moves.foldl MoveOn.learn i.preferences)
       | _ => i.preferences) i.clickId (r.endingClass i.raw) := by
  cases r with
  | noMission | error => rfl
  | work _ _ _ t =>
    have h : t.moves.length ≤ k := of_decide_eq_true last
    simp [preferenceAt,ClickRecordOn.closedAt,TraceOn.learnAt,h,List.take_of_length_le h]

section
open LifecycleGuardedPreference Provisional
local instance : Nonempty EndingClass := ⟨.focused⟩
local instance : Nonempty LifecycleTurnModel.SliceObservation := ⟨(none,.low)⟩

/-- The preference term only. Each lower reading leaves the upper counts
alone. Closing the click leaves the lower counts alone. -/
theorem neverHigher (i : ClickInputOn V) (r : ClickRecordOn V) (k : ℕ)
    (x : ↥selection.guarded) (u : Learned selection) (y : ↥B.guarded) (v : Learned B) :
    let b := preferenceAt i r k
    pref selection b.upper.counts x.val / pref selection b.upper.counts u.val ≤
      pref selection i.preferences.upper.counts x.val / pref selection i.preferences.upper.counts u.val ∧
    pref B b.lower.counts y.val / pref B b.lower.counts v.val ≤
      pref B i.preferences.lower.counts y.val / pref B i.preferences.lower.counts v.val := by
  let bound (b c : Book) :=
    pref selection b.upper.counts x.val / pref selection b.upper.counts u.val ≤
      pref selection c.upper.counts x.val / pref selection c.upper.counts u.val ∧
    pref B b.lower.counts y.val / pref B b.lower.counts v.val ≤
      pref B c.lower.counts y.val / pref B c.lower.counts v.val
  have move (b : Book) (m : MoveOn V) : bound (m.learn b) b := by
    refine ⟨le_of_eq ?_,LifecyclePreferenceTable.moveBound _ _ _ _ _ y v⟩
    unfold MoveOn.learn
    rw [LifecyclePreferenceTable.moveKeepsUpper]
  have steps (ms : List (MoveOn V)) (b : Book) : bound (ms.foldl MoveOn.learn b) b := by
    induction ms generalizing b with
    | nil => exact ⟨le_rfl,le_rfl⟩
    | cons m ms ih =>
      have h := ih (m.learn b)
      exact ⟨h.1.trans (move b m).1,h.2.trans (move b m).2⟩
  have wait (t : TraceOn V) (b : Book) : bound (t.learnWait b) b := by
    cases h : t.ending <;> simp only [TraceOn.learnWait,h]
    all_goals first
      | exact ⟨le_rfl,le_rfl⟩
      | refine ⟨le_of_eq ?_,LifecyclePreferenceTable.moveBound _ _ _ _ _ y v⟩
        rw [LifecyclePreferenceTable.moveKeepsUpper]
  have finish (b : Book) : bound (LifecyclePreferenceTable.closeClick b i.clickId (r.endingClass i.raw)) b := by
    refine ⟨LifecyclePreferenceTable.closeBound _ _ _ x u,le_of_eq ?_⟩
    rw [LifecyclePreferenceTable.closeKeepsLower]
  let after := match r with
    | .work _ _ _ t => t.learnAt i.preferences k
    | _ => i.preferences
  have h : bound after i.preferences := by
    cases r with
    | noMission | error => exact ⟨le_rfl,le_rfl⟩
    | work _ _ _ t =>
      simp only [after,TraceOn.learnAt]
      split
      · have d := wait t ((t.moves.take k).foldl MoveOn.learn i.preferences)
        exact ⟨d.1.trans (steps _ _).1,d.2.trans (steps _ _).2⟩
      · exact steps _ _
  change bound (if r.closedAt k then LifecyclePreferenceTable.closeClick after i.clickId (r.endingClass i.raw) else after) _
  split
  · exact ⟨(finish after).1.trans h.1,(finish after).2.trans h.2⟩
  · exact h
end

theorem frozenStore (i : ClickInputOn V) (reply : ReplyOn V) (k : ℕ) :
    storeAt i.saved (clickFrozen i reply) k = storeAt i.saved (click i reply) k := by
  rw [frozenClick]

def machineAt (i : ClickInputOn V) (record : ClickRecordOn V) (k : ℕ) :=
  (storeAt i.saved record k, costAt i.costs record k, preferenceAt i record k)

theorem finalCosts (t : TraceOn V) (start : Table) (k : ℕ) (h : t.moves.length ≤ k) :
    carry start (t.receiptsAt k) = t.costs start := by
  simp [TraceOn.receiptsAt,TraceOn.costs,TraceOn.receipts,h,List.take_of_length_le h]

theorem replayCosts (t : TraceOn V) (start : Table) (k : ℕ) :
    carry start (t.receiptsAt k) =
      let endOfMoves := (t.moves.take k).foldl (fun tab m =>
        m.receipt.elim tab (LifecycleCostLearning.update tab)) start
      if t.moves.length ≤ k then t.wait.elim endOfMoves (LifecycleCostLearning.update endOfMoves)
      else endOfMoves := by
  have work (ms : List (MoveOn V)) (tab : Table) :
      carry tab (ms.filterMap MoveOn.receipt) =
        ms.foldl (fun t m => m.receipt.elim t (LifecycleCostLearning.update t)) tab := by
    induction ms generalizing tab with
    | nil => rfl
    | cons m ms ih =>
      cases h : m.receipt <;> simp only [List.filterMap_cons,h,List.foldl_cons,Option.elim_none,Option.elim_some] <;> exact ih _
  rw [TraceOn.receiptsAt,LifecycleCostLearning.betweenClicks,work]
  split <;> cases t.wait <;> rfl

theorem measuredStep (f : Frame V) (s : SavedOn V) (c : ViewOn V) (a : Action)
    (v : VerdictOn V) (p : List (Option Action)) (b : List Action) :
    let m := {step s c a v p b with receipt := measure (some f) s c a}
    m.action = a ∧ m.verdict = v ∧ m.after = (step s c a v p b).after ∧
    m.after.mission.rows = (step s c a v p b).after.mission.rows := ⟨rfl,rfl,rfl,rfl⟩

theorem initialFeed (i : ClickInputOn V) :
    ({i with preferences := LifecyclePreferenceTable.initial} : ClickInputOn V).fed =
      WholeClickDelivered.feedOn i.saved i.raw := rfl

theorem sameStart (i : ClickInputOn V) (t : Table) :
    ({i with costs := t} : ClickInputOn V).fed = i.fed := rfl

theorem answerChanceReading (s : SavedOn V) (i : ℕ) (words receipt : String)
    (canNow : Bool) :
    LifecycleClick.chanceReading (LifecycleClick.answer s i words receipt canNow) =
      LifecycleClick.chanceReading s := by
  unfold LifecycleClick.answer
  split
  · split
    · rfl
    · cases canNow <;> rfl
  · rfl

/-- Between clicks. Only an existing save may be answered. The trail index
refers to the saved ending, not to the click's position in a briefing. -/
def answerStore (st : StoreOn V) (id : MissionId) (i : ℕ) (words receipt : String)
    (canNow : Bool) : StoreOn V :=
  Function.update st id ((st id).map fun s => LifecycleClick.answer (clearChances s) i words receipt canNow)

/-- Clearing the answered save before submission gives the identical store. -/
theorem answerStoreClearChances (st : StoreOn V) (id : MissionId) (i : ℕ)
    (words receipt : String) (canNow : Bool) :
    answerStore (Function.update st id ((st id).map clearChances)) id i words receipt canNow =
      answerStore st id i words receipt canNow := by
  funext j
  by_cases eq : j = id
  · subst j
    cases h : st id with
    | none => simp [answerStore,h]
    | some s =>
      simp only [answerStore,Function.update_self,h,Option.map_some,
        clearChancesClean _ (chanceReadingClear s)]
  · simp [answerStore,Function.update_of_ne eq]

/-- Use the same context as the next choice when reading which failures
a positive answer may restore. The saved row retains no live counts. -/
def answerMachine (i : ClickInputOn V) (id : MissionId) (j : ℕ) (words receipt : String) (yes : Bool) :=
  {i with saved := Function.update i.saved id ((i.saved id).map fun s =>
    persisted (LifecycleClick.answer (working i s) j words receipt yes))}

theorem resetReads (i : ClickInputOn V) (id : MissionId) (j : ℕ) (words receipt : String) (yes : Bool)
    (s : SavedOn V) (h : i.saved id = some s) :
    (answerMachine i id j words receipt yes).saved id =
      some (persisted (LifecycleClick.answer (working i s) j words receipt yes)) ∧
    (answerMachine i id j words receipt yes).costs = i.costs := by
  simp [answerMachine,h]

theorem noSaveAnswer (st : StoreOn V) (id : MissionId) (i : ℕ) (words receipt : String)
    (canNow : Bool) (h : st id = none) : answerStore st id i words receipt canNow = st := by
  funext j
  by_cases eq : j = id
  · subst j; simp [answerStore,h]
  · simp [answerStore,eq]

theorem otherAnswer (st : StoreOn V) (id j : MissionId) (i : ℕ) (words receipt : String)
    (canNow : Bool) (h : j ≠ id) : answerStore st id i words receipt canNow j = st j :=
  Function.update_of_ne h _ _

theorem repeatedAnswer (st : StoreOn V) (id : MissionId) (i : ℕ) (words receipt : String)
    (canNow : Bool) :
    answerStore (answerStore st id i words receipt canNow) id i words receipt canNow =
      answerStore st id i words receipt canNow := by
  funext j
  by_cases h : j = id
  · subst j
    cases h : st id with
    | none => simp [answerStore,h]
    | some s =>
      have plain : LifecycleClick.chanceReading
          (LifecycleClick.answer (clearChances s) i words receipt canNow) = none :=
        (answerChanceReading _ _ _ _ _).trans (chanceReadingClear s)
      simp only [answerStore,h,Function.update_self,Option.map_some,
        clearChancesClean _ plain,LifecycleClick.answerTwice]
  · exact otherAnswer _ _ _ _ _ _ _ h

def store' (i : (ClickInputOn V)) (reply : (ReplyOn V)) : (StoreOn V) :=
  storeAt i.saved (click i reply) plannedLength

/-- Carry the mission store, costs and both preference tables. The next frame and click identifier are supplied anew. -/
theorem nextMovePreference (v : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (f : Frame V) (tab : Table) (b : Book) (a : Action)
    (p : List (Option Action)) (h : List Action) (pick : plan s c ps = .act a p h)
    (r : Receipt) (mark : measure (some f) s c a = some r) (whole : r.level.isSome) :
    let m := step s c a (v s c a) p h
    let used : MoveOn V := {m with receipt := some r}
    let next := afterReceipt m.after (LifecycleCostLearning.update tab r) (used.learn b)
    let rest := drive v n next (SituatedMove.step c s a (v s c a)).2
      (extend ps s c a (v s c a)) (some f) (LifecycleCostLearning.update tab r) (used.learn b)
    (drive v (n+1) s c ps (some f) tab b).moves = used :: rest.moves ∧
    next.current = some (LifecyclePreferenceTable.project (carry tab [r]).counts (used.learn b)) :=
  nextMoveCosts v n s c ps f tab a p h pick r mark whole b

def carryTo (i : ClickInputOn V) (v : ReplyOn V) (frame : Option (Frame V))
    (clickId : Option String := none) (learnTables : Bool := false) :=
  let record := click i v learnTables
  let after := machineAt i record plannedLength
  {i with
    saved := after.1
    costs := after.2.1
    preferences := after.2.2
    tables := liveTablesAt i record plannedLength learnTables
    frame := frame
    clickId := clickId}

theorem carryLearning (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V))
    (id : Option String) (learnTables : Bool) :
    (carryTo i v f id learnTables).tables =
      liveTablesAt i (click i v learnTables) plannedLength learnTables := rfl

theorem nextClickLearning (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V))
    (id : Option String) :
    (carryTo i v f id true).activeTables true =
      some (liveTablesAt i (click i v true) plannedLength true) := rfl

theorem nextClickCosts (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V))
    (s : SavedOn V)
    (seen : (carryTo i v f).costs.seen ≠ ∅) :
    (working (carryTo i v f) s).current =
      some (LifecyclePreferenceTable.project (costAt i.costs (click i v) plannedLength).counts
        (preferenceAt i (click i v) plannedLength)) := by
  rw [working,if_neg (fun h => seen h.1)]
  rfl

theorem nextClickPreference (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V))
    (id : Option String) :
    (carryTo i v f id).fed.C =
      LifecyclePreferenceTable.selectionC (preferenceAt i (click i v) plannedLength) := rfl

theorem carriedPreferences (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V))
    (id : Option String) :
    (carryTo i v f id).preferences = preferenceAt i (click i v) plannedLength ∧
    (carryTo i v f id).clickId = id := ⟨rfl,rfl⟩

theorem carried (i : ClickInputOn V) (v : ReplyOn V) (f : Option (Frame V)) :
    (carryTo i v f).saved = store' i v ∧
    (carryTo i v f).costs = costAt i.costs (click i v) plannedLength := ⟨rfl,rfl⟩

/-- The selected mission's trail is a prefix of the last save, including
the optional return entry. No step renumbers a citation. -/
theorem drivePrefix (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) :
    s.trail <+: (drive reply n s c ps).last.trail := by
  induction n generalizing s c ps with
  | zero => exact List.prefix_rfl
  | succ n ih =>
    rw [driveStepDefault]
    split <;> try exact List.prefix_rfl
    rename_i a p b _
    apply List.IsPrefix.trans (LifecycleClick.applyPrefix c s a (reply s c a))
    exact ih _ _ _

theorem createdInTrail (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (e : EntryOn V) (h : e ∈ (drive reply n s c ps).moves.flatMap MoveOn.created) :
    e ∈ (drive reply n s c ps).last.trail := by
  induction n generalizing s c ps with
  | zero => simp [drive] at h
  | succ n ih =>
    cases pick : plan s c ps <;> simp only [driveStepDefault,pick] at h ⊢ <;> try solve | simp at h
    rename_i a p b
    rw [List.flatMap_cons,List.mem_append] at h
    rcases h with first|later
    · have mem : e ∈ (step s c a (reply s c a) p b).after.trail := by
        unfold MoveOn.created at first
        split at first <;> try contradiction
        all_goals exact List.mem_of_mem_drop first
      have pre := drivePrefix reply n (step s c a (reply s c a) p b).after
        (SituatedMove.step c s a (reply s c a)).2 (extend ps s c a (reply s c a))
      exact pre.subset mem
    · exact ih _ _ _ later

theorem nothingLeft (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (all : ∀ e ∈ (drive reply n s c ps).last.trail,
      remaining (drive reply n s c ps).last (drive reply n s c ps).view e = []) :
    (drive reply n s c ps).left = [] :=
  List.flatMap_eq_nil_iff.mpr fun e he => all e (createdInTrail _ _ _ _ _ _ he)

theorem savedPrefix (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V) :
    s.trail <+: (drive reply n s c ps).saved.trail := by
  apply (drivePrefix reply n s c ps).trans
  cases h : (drive reply n s c ps).ending <;> simp only [TraceOn.saved,h]
  all_goals first
    | exact LifecycleClick.returnPrefix _ _ _
    | exact List.prefix_append _ _
    | exact List.prefix_rfl

theorem readStored (st : StoreOn V) (id : MissionId) (x : StartInput) (v : V)
    (s : SavedOn V) (l : Option (LifecycleClick.JudgedList V))
    (i : Nat) (e : LifecycleClick.EntryOn V) (old : s.trail[i]? = some e) :
    (LifecycleClick.resumeOn x v (Function.update st id (some s) id) l).trail[i]? = some e := by
  rw [Function.update_self]
  obtain ⟨tail,eq⟩ := LifecycleClick.resumeTrail x v s l
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
  exact old

theorem click_total (i : (ClickInputOn V)) (v : (ReplyOn V)) : ∃ w, click i v = w := ⟨_, rfl⟩

inductive Case where
  | noMission | error (why : Failure) | work (id : MissionId) (a : Result)

def DecisionOn.kind : (DecisionOn V) → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ _ row _ _ _ a _ => .work row.id a

def ClickRecordOn.kind : (ClickRecordOn V) → Case
  | .noMission _ => .noMission
  | .error _ e => .error e
  | .work _ id a _ => .work id a

theorem exactly_one (i : (ClickInputOn V)) (v : (ReplyOn V)) :
    ∃! c, (click i v).kind = c ∧ (decide i).kind = c := by
  have eq : (click i v).kind = (decide i).kind := by
    unfold click
    cases decide i <;> rfl
  exact ⟨_, ⟨eq,rfl⟩, fun _ h => h.2.symm⟩

theorem noMission (i : (ClickInputOn V)) (v : (ReplyOn V)) (h : selected (run i.fed) = none) :
    click i v = .noMission (run i.fed) ∧ store' i v = i.saved := by
  have e : click i v = .noMission (run i.fed) := by simp [click, decide, h, complete]
  exact ⟨e, by rw [store',e]; rfl⟩

theorem failed (i : (ClickInputOn V)) (v : (ReplyOn V)) {r : RunRecord} {why : Failure}
    (h : decide i = .error r why) : click i v = .error r why ∧ store' i v = i.saved := by
  simp [store',click,h,complete,storeAt]

theorem others_untouched (i : (ClickInputOn V)) (v : (ReplyOn V)) (id : MissionId)
    (h : ∀ a, (click i v).kind ≠ .work id a) : store' i v id = i.saved id := by
  unfold store' storeAt
  cases e : click i v with
  | noMission | error => rfl
  | work r j a tr =>
    have ne : id ≠ j := by intro eq; subst j; exact h a (by rw [e]; rfl)
    dsimp only [closeStore]
    split
    · cases tr.ending <;> first | exact untouched _ _ _ ne _ | exact (Function.update_of_ne ne _ _).trans (untouched _ _ _ ne _)
    · exact untouched _ _ _ ne _

theorem checkpoint (i : (ClickInputOn V)) (v : (ReplyOn V)) {r t row x s c a ps}
    (h : decide i = .work r t row x s c a ps) (k : ℕ) :
    let t := drive v plannedLength s c ps i.frame i.costs i.preferences i.fuel
    let ms := t.moves.take k
    storeAt i.saved (click i v) k = closeStore
      (replay row.id (ms.map fun m => (m.action,m.verdict)) i.saved s c (ms.map fun m => m.before.current) (ms.map TraceStep)).1 row.id t k ∧
    ∀ other ≠ row.id, storeAt i.saved (click i v) k other = i.saved other := by
  rw [click,h,complete,storeAt]
  dsimp only
  have eq := replay_prefix v row.id plannedLength k s c i.saved ps i.frame i.costs i.preferences i.fuel
  dsimp only at eq
  rw [eq]
  refine ⟨rfl,fun other ne => ?_⟩
  simp only [closeStore,activeTablesOff]
  split
  · cases (drive v plannedLength s c ps i.frame i.costs i.preferences i.fuel).ending <;> first | exact untouched _ _ _ ne _ | exact (Function.update_of_ne ne _ _).trans (untouched _ _ _ ne _)
  · exact untouched _ _ _ ne _

theorem workingDelivered (i : ClickInputOn V) (s : SavedOn V) :
    LifecycleClick.delivered (working i s) = LifecycleClick.delivered s := by
  unfold working; split <;> rfl

theorem workingId (i : ClickInputOn V) (s : SavedOn V) :
    (working i s).mission.entry.id = s.mission.entry.id := by
  unfold working; split <;> rfl

theorem chosen_is_layer1_forMode (i : ClickInputOn V) (learnTables : Bool) {r t row x s c a ps}
    (h : decide i learnTables = .work r t row x s c a ps) :
    r = run i.fed ∧ selected r = some t ∧ lookup i t = some row ∧
    x.id = row.id ∧ s = working i (LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id)) ∧ a = openingPlan i s (i.view row.id) ps learnTables ∧ c = i.view row.id ∧ ps = i.patterns row.id := by
  unfold decide at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by assumption, by assumption, rfl, rfl, rfl,rfl,rfl⟩

theorem chosen_is_layer1 (i : (ClickInputOn V)) {r t row x s c a ps}
    (h : decide i = .work r t row x s c a ps) :
    r = run i.fed ∧ selected r = some t ∧ lookup i t = some row ∧
    x.id = row.id ∧ s = working i (LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id)) ∧ a = plan s (i.view row.id) ps i.fuel ∧ c = i.view row.id ∧ ps = i.patterns row.id := by
  unfold decide at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by assumption, by assumption, rfl, rfl, rfl,rfl,rfl⟩

theorem worked (i : (ClickInputOn V)) (v : (ReplyOn V)) {r id a u}
    (h : click i v = .work r id a u) :
    r = run i.fed ∧ ∃ t row, selected r = some t ∧ lookup i t = some row ∧ row.id = id := by
  unfold click at h
  cases d : decide i with
  | noMission | error => rw [d] at h; cases h
  | work r' t row x before view act ps =>
    rw [d] at h
    cases h
    have e := chosen_is_layer1 i d
    exact ⟨e.1, t, row, e.2.1, e.2.2.1, rfl⟩

abbrev Store := StoreOn Unit
abbrev ClickInput := ClickInputOn Unit
abbrev Decision := DecisionOn Unit
abbrev Reply := ReplyOn Unit
abbrev Move := MoveOn Unit
abbrev Trace := TraceOn Unit
abbrev ClickRecord := ClickRecordOn Unit
abbrev Decision.work := @DecisionOn.work Unit _ _
abbrev ClickRecord.kind (c : ClickRecord) := ClickRecordOn.kind c
@[simp] theorem ClickRecordOn.kindError (r : RunRecord) (why : Failure) :
    (ClickRecordOn.error r why : ClickRecordOn V).kind = .error why := rfl
abbrev Decision.error := @DecisionOn.error Unit _ _
def ClickRecordOn.planTies : ClickRecordOn V → ℕ
  | .work _ _ _ t => t.planTies
  | _ => 0

def ClickRecordOn.holeTies : ClickRecordOn V → ℕ
  | .work _ _ _ t => t.holeTies
  | _ => 0

abbrev Move.action := @MoveOn.action Unit _ _
abbrev Move.verdict := @MoveOn.verdict Unit _ _

open SituatedNextMove (ordered winners holeTies additions)
open SituatedMove (names ties)
open SituatedFitRow (requests InHand)
open SituatedHandOver (attempts)

theorem noTies {X : Type} [DecidableEq X] (xs : List X) (best : Finset X)
    (one : ∀ a ∈ best, ∀ b ∈ best, a = b) : ties xs best = [] := by
  let ys := (xs.filter fun a => Decidable.decide (a ∈ best)).reverse.dedup.reverse
  have nd : ys.Nodup := by rw [List.nodup_reverse]; exact List.nodup_dedup _
  have mem (a) (ha : a ∈ ys) : a ∈ best := by
    simp [ys] at ha
    exact ha.2
  have small : ¬ 1 < ys.length := by
    cases e : ys with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l =>
        have eq := one a (mem a (by simp [e])) b (mem b (by simp [e]))
        rw [e] at nd
        simp [eq] at nd
  unfold ties
  dsimp only
  exact if_neg small

theorem singlePlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (a : Action)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {a,.stop})
    (full : ∀ k ∈ names c s, ∃ p ∈ ps, SituatedMove.matchesFit c s k p)
    (work : names c s ≠ [] ∨ requests c s ≠ ∅ ∨ attempts c s ≠ ∅)
    (alone : attempts c s = ∅ ∨ (∃ i, a = .attemptFill i ∧ i ∈ attempts c s)) (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act a [] [] := by
  let ht : 2 ≤ plannedLength := by decide
  obtain ⟨p,b,eq⟩ := SituatedMove.singleAction c s ps ht a openRow ((SituatedNextMove.ordinaryMenu _ _ plain).trans one) full work
  cases h : SituatedMove.catalogue c s ps with
  | inl k =>
    obtain ⟨mem,miss⟩ := SituatedMove.absent c s ps _ _ h
    obtain ⟨x,hx,m⟩ := full _ mem
    exact (miss x hx m).elim
  | inr l =>
    let hand := SituatedMove.inHand c s ps l h
    have unique (u : Action) (mem : some u ∈ winners c l s ht hand) : u = a := by
      have m := SituatedNextMove.planOffered _ _ _ _ hand mem
      rw [SituatedNextMove.ordinaryMenu _ _ plain,one] at m
      have ne : u ≠ .stop := by
        rcases SituatedNextMove.planKind _ _ _ _ hand mem plain with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
          simp [SituatedNextMove.typing]
      simpa [ne] using m
    have nonempty : Nonempty (SituatedMissionTrial.I l) ∨ (requests c s).Nonempty ∨ (attempts c s).Nonempty := by
      rcases work with w|w|w
      · have namesEq := (SituatedMove.scanned c s ps _ _ h).1
        left
        cases l with
        | nil => exact (w namesEq.symm).elim
        | cons => exact ⟨⟨0,by simp⟩⟩
      · exact .inr (.inl (Finset.nonempty_iff_ne_empty.mpr w))
      · exact .inr (.inr (Finset.nonempty_iff_ne_empty.mpr w))
    rw [SituatedMove.resolved _ _ _ _ openRow h] at eq
    simp only [SituatedMove.moveDefault] at eq
    split at eq
    · contradiction
    · injection eq with chosen _ _
      rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow h]
      simp only [SituatedMove.moveDefault]
      rw [if_neg (by assumption),chosen]
      rcases alone with empty|⟨i,rfl,win⟩
      · have no := SituatedNoReturn.noHand ht c l s hand empty
          (nonempty.imp id fun z => z.resolve_right (by simp [empty]))
        have left : ∀ u ∈ winners c l s ht hand, u = some a := by
          rintro (_|u) mem
          · contradiction
          · exact congrArg some (unique _ mem)
        have hit : SituatedNextMove.first (ordered c s) (additions c l s ht hand) ≠ none := by
          intro miss
          exact no (by rw [SituatedNextMove.handChosen _ _ _ _ hand miss]; simp)
        rw [if_neg hit,noTies _ _ (fun u hu v hv => (left u hu).trans (left v hv).symm)]
      · have left : ∀ u ∈ winners c l s ht hand, u = none := by
          rintro (_|u) mem
          · rfl
          · have eq := unique _ mem
            subst u
            rcases SituatedNextMove.planKind _ _ _ _ hand mem plain with ⟨j,e⟩|⟨j,e⟩ <;>
              simp [SituatedNextMove.typing] at e
        have right : ∀ u ∈ holeTies c s, u = .attemptFill i := by
          intro u mem
          have ne : u ≠ .stop := fun e => by
            subst u
            exact (Finset.notMem_empty _ (SituatedNextMove.noAttempt c s mem ▸ win))
          obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp mem
          have m := (Finset.mem_filter.mp z.property).1
          rw [one] at m
          simpa [ne] using m
        rw [noTies _ _ (fun u hu v hv => (left u hu).trans (left v hv).symm),
          noTies _ _ (fun u hu v hv => (right u hu).trans (right v hv).symm)]
        split <;> rfl

theorem noAttemptMenu (s : SavedOn V) (c : ViewOn V) (a : Action)
    (one : LifecycleClick.actions c s = {a,.stop}) (no : ∀ i, a ≠ .attemptFill i) :
    attempts c s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  have m := ((SituatedHandOver.offered c s i).mp h).1
  simp [one] at m
  exact no i m.symm

theorem askPlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (i : String)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {.fitRow i,.stop}) (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act (.fitRow i) [] [] := by
  apply singlePlan _ _ _ _ openRow one <;> try exact plain
  · intro k h
    have m := (SituatedMove.needed _ _ _).mp h
    simp [one] at m
  · right; left
    intro h
    have m := (SituatedFitRow.offered c s i).mpr (by simp [one])
    rw [h] at m
    exact Finset.notMem_empty _ m
  · exact .inl (noAttemptMenu _ _ _ one (by simp))

theorem freshPlan (x : StartInput) (f : V) (c : ViewOn V) (ps : Supply V := []) :
    plan (LifecycleClick.fresh x f) c ps = .act (.fitRow "initial") [] [] :=
  askPlan _ _ _ _ (LifecycleClick.freshOpen x f) ((LifecycleClick.freshMenu c x f).trans (Finset.pair_comm _ _))
    (SituatedNextMove.noExtra _ _ (fun _ _ => LifecycleSplit.noEarlyAsk _ _ _ _))

theorem typePlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (p : FittedPattern V)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {.typeHole p.rowId (LifecycleClick.key p),.stop})
    (full : p ∈ ps) (ok : SituatedMove.matchesFit c s (SituatedMove.name p) p) (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act (.typeHole p.rowId (LifecycleClick.key p)) [] [] := by
  apply singlePlan _ _ _ _ openRow one <;> try exact plain
  · rintro ⟨id,k⟩ h
    have m := (SituatedMove.needed _ _ _).mp h
    simp [one] at m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨p,full,ok⟩
  · left
    intro h
    have m := (SituatedMove.needed c s (SituatedMove.name p)).mpr (by simp [one,SituatedMove.name])
    simp [h] at m
  · exact .inl (noAttemptMenu _ _ _ one (by simp))

/-- With two typed rows, only one of the two attempts still beats return. -/
theorem oneLiveAttempt (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (i j : String)
    (openRow : LifecycleClick.delivered s = false)
    (menu : LifecycleClick.actions c s = {.attemptFill i,.attemptFill j,.stop})
    (low : LifecycleClick.prior s (.attemptFill i) = 1/10)
    (base : s.current = none)
    (half : LifecycleClick.prior s (.attemptFill j) = 1/2)
    (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act (.attemptFill j) [] [] := by
  let ht : 2 ≤ plannedLength := by decide
  have work := SituatedHandOver.halfIn c s j (by simp [menu]) half (by rw [base]; rfl)
  have empty : names c s = [] := by
    cases e : names c s with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [e]; simp)
      rcases k with ⟨id,k⟩
      simp [menu] at m
  have table : SituatedMove.catalogue c s ps = .inr [] := by rw [SituatedMove.catalogue,empty]; rfl
  let hand := SituatedMove.inHand c s ps [] table
  have no : additions c [] s ht hand = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a mem
    have win := (SituatedNextMove.addition _ _ _ _ hand a).mp mem
    have offered := SituatedNextMove.planOffered _ _ _ _ hand win
    rw [SituatedNextMove.ordinaryMenu _ _ plain] at offered
    rcases SituatedNextMove.planKind _ _ _ _ hand win plain with ⟨k,rfl⟩|⟨k,rfl⟩
    · simp [menu] at offered
    · exact Fin.elim0 k
  have only (a : Action) (mem : a ∈ holeTies c s) : a = .attemptFill j := by
    have notStop : a ≠ .stop := by
      intro eq
      subst a
      exact (Finset.notMem_empty _ (SituatedNextMove.noAttempt c s mem ▸ work))
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
    have offered := (Finset.mem_filter.mp u.property).1
    rw [menu] at offered
    rcases Finset.mem_insert.mp offered with e|e
    · have h := (Finset.mem_filter.mp hu).2 ⟨.stop,SituatedNextMove.idle c s⟩
      rw [SituatedNextMove.sameScore,SituatedNextMove.sameScore] at h
      simp only [LifecycleClick.holeScore,e,base,low] at h
      exact (not_le_of_gt (LifecycleCostLearning.Example.retryBelow LifecycleCostLearning.initial rfl) h).elim
    · exact (Finset.mem_insert.mp e).resolve_right (fun a => notStop (Finset.mem_singleton.mp a))
  have pick : SituatedNextMove.first (ordered c s) (holeTies c s) = some (.attemptFill j) := by
    cases e : SituatedNextMove.first (ordered c s) (holeTies c s) with
    | some a => exact congrArg some (only a (SituatedNextMove.member e))
    | none =>
      obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty c s
      have m : Action.attemptFill j ∈ ordered c s := SituatedNextMove.covers _ _ (by simp [menu]) (by simp)
      exact (SituatedNextMove.firstMiss e m (only _ ha ▸ ha)).elim
  have miss : SituatedNextMove.first (ordered c s) (additions c [] s ht hand) = none := by simp [no,SituatedNextMove.first]
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow table]
  change SituatedMove.move c s ht hand = _
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,miss,
    SituatedNextMove.handOver,pick,SituatedNextMove.handChosen _ _ _ _ hand miss]
  rw [noTies _ _ (by simp),noTies _ _ (fun u hu v hv => (only u hu).trans (only v hv).symm)]
  rfl


open DarkTower.AIF.CascadeBuild SituatedNoReturn in
theorem onlySplit (s : SavedOn V) (v : ViewOn V) (ps : Supply V) (item : SituatedSplitRow.Candidate V)
    (cat : SituatedMove.catalogue v s ps = .inr []) (openRow : LifecycleClick.delivered s = false)
    (noneLeft : SituatedHandOver.attempts v s = ∅)
    (entriesNow : SituatedNextMove.extra v s = [item])
    (ordinary : SituatedFitRow.requests v s = ∅)
    (ready : SituatedSplitRow.readyEntry s item) :
    WholeClick.plan s v ps = .act (SituatedNextMove.splitAction item) [] [] := by
  let ht : 2 ≤ 4 := by decide
  let h := SituatedMove.inHand v s ps [] cat
  let ps' := ({item} : Finset (SituatedSplitRow.Candidate V))
  let d := SituatedSplitRow.prediction v s [] ∅ ps'
  let g := SituatedSplitRow.allowed v s [] ∅ ps'
  let i : SituatedSplitRow.Entry [] ∅ ps' := .inr ⟨item,by simp [ps']⟩
  let t := SituatedFitRow.buildTrial s d g ht
  have one : g {i} ∅ := by simp [g,i,SituatedSplitRow.allowed,ready]
  have idle (p : B (SituatedSplitRow.Entry [] ∅ ps')) (y z : Finset V)
      (hp : p.phase ≠ .justHanded ∨ p.squares = ∅) : d.mass p y z = if z = y then 1 else 0 := by
    rcases hp with a|a
    · simp [d,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
        SituatedSplitRow.project,a]
    · simp [d,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
        SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,noneLeft,a,
        SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
        SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
      split <;> simp
  have pos (p : B (SituatedSplitRow.Entry [] ∅ ps')) (y z : Finset V)
      (hp : 0 < d.mass p y z) : y ⊆ z := by
    simp only [d,SituatedSplitRow.prediction,SituatedSplitRow.retain] at hp
    split at hp
    · exact preserves _ _ _ _ _ _ _ _ _ _ hp
    · split at hp
      · exact SituatedSplitRow.jointPreserves _ _ _ _ _ _ _ _ hp
      by_contra bad
      apply lt_irrefl (0:ℝ)
      apply hp.trans_le
      apply Finset.sum_nonpos
      intro gains _
      have zero : (SituatedSplitRow.ordinary s [] ∅ (SituatedSplitRow.remaining v s [] ∅ ps' p)).mass
          (SituatedSplitRow.project [] ∅ ps' p) (y ∪ Finset.univ.biUnion gains) z = 0 := by
        apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
        apply le_of_not_gt
        intro hit
        exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
      rw [zero,mul_zero]
  have strict := comparison ht s g d i (by simp [g,SituatedSplitRow.allowed]) one
    (ScoreOrder ht s g d idle pos i)
  have w : SituatedNextMove.winners v [] s ht h = {some (SituatedNextMove.splitAction item)} := by
    rw [SituatedNextMove.winners,if_neg (by simp [entriesNow])]
    unfold SituatedSplitRow.trial
    let take := fun (rs : Finset String) (ps : List (SituatedSplitRow.Candidate V)) =>
      (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s
        (SituatedSplitRow.prediction v s [] rs ps.toFinset)
        (SituatedSplitRow.allowed v s [] rs ps.toFinset) ht)).image
          (SituatedNextMove.translate (SituatedNextMove.extendedAction [] rs ps.toFinset))
    change take (SituatedFitRow.requests v s) (SituatedNextMove.extra v s) = _
    rw [ordinary,entriesNow]
    unfold take
    rw [show [item].toFinset = ps' by simp [ps']]
    change (SituatedNextMove.tied s ht t).image _ = _
    have all (m) (mem : m ∈ SituatedNextMove.tied s ht t) : m = .addSquare i := by
      cases m with
      | handOver => exact (strict mem).elim
      | addJoining j => exact j.elim
      | addSquare k =>
        congr 1
        rcases k with (k|⟨r,hr⟩)|⟨p,hp⟩
        · exact Fin.elim0 k
        · simp at hr
        · simp [ps'] at hp; subst p; rfl
    obtain ⟨m,mem⟩ := SituatedNextMove.someMove s ht t
    rw [all _ mem] at mem
    rw [show SituatedNextMove.tied s ht t = {.addSquare i} from
      Finset.eq_singleton_iff_unique_mem.mpr ⟨mem,all⟩,Finset.image_singleton]
    rfl
  have add : SituatedNextMove.additions v [] s ht h = {SituatedNextMove.splitAction item} := by
    simp [SituatedNextMove.additions,w]
  have hit : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.additions v [] s ht h) =
      some (SituatedNextMove.splitAction item) := by
    cases e : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.additions v [] s ht h) with
    | none =>
      have mem : SituatedNextMove.splitAction item ∈ SituatedNextMove.ordered v s := by
        rw [SituatedNextMove.mem_ordered]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,by simp [entriesNow],rfl⟩)
      exact (SituatedNextMove.firstMiss e mem (by simp [add])).elim
    | some a => exact congrArg some (by simpa [add] using SituatedNextMove.member e)
  rw [WholeClick.plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow cat]
  change SituatedMove.move v s ht h = _
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,hit,Option.getD_some,
    reduceCtorEq,w]
  rw [WholeClick.noTies _ _ (by simp)]
  cases item <;> rfl

section
open DarkTower.AIF.CascadeBuild SituatedNoReturn
open SituatedTypingChoice (entropy)
open SituatedTypingChoice.Forecast (mix)
open SituatedNextMove (ordered holeTies)
open SituatedHandOver (rate)

def questionCost (s : SavedOn V) (row live : String) :=
  let x := LifecycleClick.finish s
  let w := SituatedMissionTrial.wanted s
  let u := if row = live then mix (1/4) x (s.mission.wantOf row) else
    fun z => (3/4) * mix (rate s live) x (s.mission.wantOf live) z +
      (1/4) * mix (rate s live) (x ∪ s.mission.wantOf row) (s.mission.wantOf live) z
  let v := mix (rate s live) x (s.mission.wantOf live)
  (2 * visibleCost w u + entropy - Real.log 2 - Real.log (factWeight w x), 3 * visibleCost w v)

/-- Tight bounds for the second click. Scale by powers of two to
use three terms of the logarithm series near one. -/
theorem logRange (x y : ℝ) (k : ℕ) (eq : (1+y)/(1-y) = x * 2^k)
    (pos : 0 < x) (small : |y| < 1) :
    |1/2 * (Real.log x + k * Real.log 2) - (y + y^3/3 + y^5/5)| ≤
      |y|^7 / (1-y^2) := by
  have h := Real.sum_range_sub_log_div_le small 3
  rw [eq,Real.log_mul pos.ne' (by positivity),Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem mixCost (x w g : Finset V) (ne : x ∪ g ≠ x) (q : ℝ) :
    visibleCost w (mix q x g) =
      (1-q)*Real.log ((1-q)/factWeight w x) + q*Real.log (q/factWeight w (x ∪ g)) := by
  unfold visibleCost
  rw [← Finset.sum_subset (show ({x,x ∪ g} : Finset (Finset V)) ⊆ Finset.univ by simp)]
  · rw [Finset.sum_pair ne.symm]
    simp [mix,ne,ne.symm]
  · intro y _ h
    simp [mix] at h ⊢
    simp [h.1,h.2]

theorem halfChoice (s : SavedOn V) (row live : String)
    (x : LifecycleClick.finish s = ∅)
    (w : SituatedMissionTrial.wanted s = s.mission.wantOf live)
    (goal : row = live)
    (one : (s.mission.wantOf live).card = 1)
    (p : LifecycleClick.prior s (.attemptFill live) = 1/2) :
    (questionCost s row live).2 < (questionCost s row live).1 := by
  have ne : ∅ ∪ s.mission.wantOf live ≠ ∅ := by
    intro h
    rw [Finset.empty_union] at h
    simp [h] at one
  unfold questionCost
  dsimp only
  rw [x,w,goal,if_pos rfl,mixCost _ _ _ ne,mixCost _ _ _ ne,rate,SituatedTypingChoice.Forecast.passing,p]
  norm_num [factWeight,factBase,one,SituatedHandOver.bound,entropy]
  have h0 := (abs_le.mp (logRange (3/4) (-1/7) 0 (by norm_num) (by norm_num) (by norm_num))).1
  have h1 := (abs_le.mp (logRange (1/12) (-1/5) 3 (by norm_num) (by norm_num) (by norm_num))).1
  have h2 := (abs_le.mp (logRange (1/6) (1/7) 3 (by norm_num) (by norm_num) (by norm_num))).2
  have h3 := (abs_le.mp (logRange (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num))).2
  norm_num at h0 h1 h2 h3
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/10)]

theorem otherChoice (s : SavedOn Bool) (x : LifecycleClick.finish s = ∅)
    (w : SituatedMissionTrial.wanted s = Finset.univ)
    (goal : s.mission.wantOf "other" = {false})
    (live : s.mission.wantOf "initial" = {true})
    (p : LifecycleClick.prior s (.attemptFill "initial") = 1/2) :
    (questionCost s "other" "initial").1 < (questionCost s "other" "initial").2 := by
  unfold questionCost
  dsimp only
  rw [x,w,goal,live,if_neg (by decide),mixCost _ _ _ (by decide +kernel),rate,SituatedTypingChoice.Forecast.passing,p]
  have all : (Finset.univ : Finset (Finset Bool)) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold visibleCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),Finset.sum_pair (by decide +kernel)]
  norm_num [mix,factWeight,factBase,SituatedHandOver.bound,entropy,show (∅ : Finset Bool) ≠ {true,false} by decide +kernel,
    show ({true} : Finset Bool) ≠ {true,false} by decide +kernel,show ({false} : Finset Bool) ≠ {true,false} by decide +kernel,
    show ({true,false} : Finset Bool) ≠ {true} by decide +kernel,
    show ({false,true} : Finset Bool) = {true,false} by decide +kernel]
  have h0 := (abs_le.mp (logRange (3/8) (-1/7) 1 (by norm_num) (by norm_num) (by norm_num))).2
  have h1 := (abs_le.mp (logRange (1/8) 0 3 (by norm_num) (by norm_num) (by norm_num))).2
  have h2 := (abs_le.mp (logRange (1/24) (-1/5) 4 (by norm_num) (by norm_num) (by norm_num))).2
  have h3 := (abs_le.mp (logRange (1/72) (-1/17) 6 (by norm_num) (by norm_num) (by norm_num))).2
  have h4 := (abs_le.mp (logRange (1/6) (1/7) 3 (by norm_num) (by norm_num) (by norm_num))).1
  have h5 := (abs_le.mp (logRange (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num))).1
  have h6 := (abs_le.mp (logRange (9/10) (-1/19) 0 (by norm_num) (by norm_num) (by norm_num))).1
  have h7 := (abs_le.mp (logRange (1/10) (-1/9) 3 (by norm_num) (by norm_num) (by norm_num))).1
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem endpointChoice (s : SavedOn Bool) (x : LifecycleClick.finish s = {false})
    (w : SituatedMissionTrial.wanted s = Finset.univ)
    (live : s.mission.wantOf "initial" = {true})
    (p : LifecycleClick.prior s (.attemptFill "initial") = 1) :
    (questionCost s "initial" "initial").2 < (questionCost s "initial" "initial").1 := by
  unfold questionCost
  dsimp only
  rw [x,w,live,if_pos rfl,mixCost _ _ _ (by decide +kernel),mixCost _ _ _ (by decide +kernel),rate,SituatedTypingChoice.Forecast.passing,p]
  norm_num [factWeight,factBase,SituatedHandOver.bound,entropy,show ({false} : Finset Bool) ∪ {true} = {true,false} by decide +kernel]
  have h0 := (abs_le.mp (logRange (1/4) 0 2 (by norm_num) (by norm_num) (by norm_num))).1
  have h1 := (abs_le.mp (logRange (1/36) (-1/17) 5 (by norm_num) (by norm_num) (by norm_num))).1
  have h2 := (abs_le.mp (logRange (1/30) (1/31) 5 (by norm_num) (by norm_num) (by norm_num))).2
  have h3 := (abs_le.mp (logRange (1/10) (-1/9) 3 (by norm_num) (by norm_num) (by norm_num))).2
  have h4 := (abs_le.mp (logRange 3 (1/2) 0 (by norm_num) (by norm_num) (by norm_num))).2
  norm_num at h0 h1 h2 h3 h4
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)]

theorem reportedPlan (s : SavedOn V) (v : ViewOn V) (ps : Supply V) (row live : String)
    (openRow : LifecycleClick.delivered s = false)
    (menu : LifecycleClick.actions v s = {.attemptFill live,.stop} ∨
      ∃ i, LifecycleClick.actions v s = {.attemptFill i,.attemptFill live,.stop})
    (work : SituatedHandOver.attempts v s = {live})
    (entriesNow : SituatedNextMove.extra v s = [.inl row]) (free : SituatedHandOver.free s) :
    let a := questionCost s row live
    (a.1 < a.2 → plan s v ps = .act (.askSplit row) [] []) ∧
    (a.2 < a.1 → plan s v ps = .act (.attemptFill live) [] []) := by
  intro cost
  have cat : SituatedMove.catalogue v s ps = .inr [] := by
    have no : names v s = [] := by
      cases h : names v s with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        rcases menu with h|⟨j,h⟩ <;> simp [h] at m
    rw [SituatedMove.catalogue,no]; rfl
  have ordinary : SituatedFitRow.requests v s = ∅ := by
    ext k
    rcases menu with h|⟨j,h⟩ <;> simp [SituatedFitRow.offered,h]
  let ht : 2 ≤ 4 := by decide
  let h := SituatedMove.inHand v s ps [] cat
  let item : SituatedSplitRow.Candidate V := .inl row
  let ps' := ({item} : Finset (SituatedSplitRow.Candidate V))
  let d := SituatedSplitRow.prediction v s [] ∅ ps'
  let g := SituatedSplitRow.allowed v s [] ∅ ps'
  let i : SituatedSplitRow.Entry [] ∅ ps' := .inr ⟨item,by simp [ps']⟩
  have one : g {i} ∅ := by simp [g,i,SituatedSplitRow.allowed,item,SituatedSplitRow.readyEntry]
  have idle (p : B (SituatedSplitRow.Entry [] ∅ ps')) (y z : Finset V)
      (hp : p.phase ≠ .justHanded) : d.mass p y z = if z = y then 1 else 0 := by
    simp [d,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,hp]
  have only (k : SituatedSplitRow.Entry [] ∅ ps') : k = i := by
    rcases k with (k|⟨r,hr⟩)|⟨p,hp⟩
    · exact Fin.elim0 k
    · simp at hr
    · simp [ps'] at hp; subst p; rfl
  have hand (z : Finset V) : d.mass (DarkTower.AIF.CascadeBuild.step .handOver start) (LifecycleClick.finish s) z =
      mix (rate s live) (LifecycleClick.finish s) (s.mission.wantOf live) z := by
    simp [d,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,work,
      SituatedHandOver.units,DarkTower.AIF.CascadeBuild.step,start,SituatedHandOver.one,SituatedHandOver.contextFree _ _ free]
  have add (z : Finset V) : d.mass (DarkTower.AIF.CascadeBuild.step .handOver (DarkTower.AIF.CascadeBuild.step (.addSquare i) start))
      (LifecycleClick.finish s) z = (if row = live then mix (1/4) (LifecycleClick.finish s) (s.mission.wantOf row) else
        fun z => (3/4) * mix (rate s live) (LifecycleClick.finish s) (s.mission.wantOf live) z +
          (1/4) * mix (rate s live) (LifecycleClick.finish s ∪ s.mission.wantOf row) (s.mission.wantOf live) z) z := by
    let j : ↥ps' := ⟨item,by simp [ps']⟩
    let b : B (SituatedSplitRow.Entry [] ∅ ps') := DarkTower.AIF.CascadeBuild.step .handOver (DarkTower.AIF.CascadeBuild.step (.addSquare i) start)
    let e := SituatedSplitRow.active [] ∅ ps' b
    have mem : j ∈ e := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [b,DarkTower.AIF.CascadeBuild.step,start,i,j]⟩
    have unique (k : ↥e) : k = ⟨j,mem⟩ := by
      apply Subtype.ext
      exact Subtype.ext (Finset.mem_singleton.mp k.val.property)
    letI : Unique ↥e := ⟨⟨⟨j,mem⟩⟩,unique⟩
    have none : SituatedSplitRow.remaining v s [] ∅ ps' b = {live} \ {row} := by
      have names : (SituatedSplitRow.active [] ∅ ps' b).image (fun i => SituatedSplitRow.rowId i.val) = {row} := by
        ext k
        simp only [Finset.mem_image,Finset.mem_singleton]
        exact ⟨fun ⟨i,_,h⟩ => h.symm.trans (congrArg _ (Finset.mem_singleton.mp i.property)),fun h => ⟨j,mem,h.symm⟩⟩
      rw [SituatedSplitRow.remaining,work,names]
    have clear : (SituatedSplitRow.project [] ∅ ps' b).squares = ∅ := by
      simp [SituatedSplitRow.project,b,DarkTower.AIF.CascadeBuild.step,start,i]
    let m := (SituatedSplitRow.ordinary s [] ∅ (SituatedSplitRow.remaining v s [] ∅ ps' b)).mass
      (SituatedSplitRow.project [] ∅ ps' b)
    have shift (x : Finset V) : m x z = if row = live then (if z = x then 1 else 0)
        else mix (rate s live) x (s.mission.wantOf live) z := by
      have phase : (SituatedSplitRow.project [] ∅ ps' b).phase = .justHanded := rfl
      unfold m SituatedSplitRow.ordinary SituatedHandOver.predict
      dsimp only
      rw [if_pos phase,SituatedHandOver.contextFree _ _ free,SituatedHandOver.units,clear,none]
      by_cases h : row = live
      · simp [SituatedHandOver.mass,SituatedHandOver.weight,h]
      · rw [show ({live} : Finset String) \ {row} = {live} by ext; simp; grind]
        simp [SituatedHandOver.one,h]
    change d.mass b _ _ = _
    unfold d SituatedSplitRow.prediction
    simp only [SituatedSplitRow.retain]
    rw [if_neg (not_or.mpr ⟨show e ≠ ∅ from Finset.nonempty_iff_ne_empty.mp ⟨j,mem⟩,by simp [b,DarkTower.AIF.CascadeBuild.step,start]⟩)]
    have simple : SituatedSplitRow.simple s (SituatedSplitRow.choices [] ∅ ps' b) := by
      simp [SituatedSplitRow.simple,free,SituatedSplitRow.choices,SituatedSplitRow.active,b,
        DarkTower.AIF.CascadeBuild.step,start,i,ps',item]
    rw [if_neg (not_not.mpr simple)]
    change ∑ y : ↥e → Finset V, _ = _
    let f := fun y : ↥e → Finset V => (∏ k, SituatedSplitRow.chanceFor v s k.val.val (y k)) *
      m (LifecycleClick.finish s ∪ Finset.univ.biUnion y) z
    change ∑ y, f y = _
    let equiv : (↥e → Finset V) ≃ Finset V := Equiv.funUnique _ _
    rw [← equiv.symm.sum_comp f]
    have factor (y : Finset V) : f (equiv.symm y) =
        mix (1/4) ∅ (s.mission.wantOf row) y * m (LifecycleClick.finish s ∪ y) z := by
      have pt : (default : ↥e).val.val = .inl row := Finset.mem_singleton.mp (default : ↥e).val.property
      simp only [f,Finset.univ_unique,Finset.prod_singleton,Finset.singleton_biUnion]
      rw [pt]
      simp only [SituatedSplitRow.chanceFor,SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]
      rfl
    simp_rw [factor]
    simp only [mix,Finset.empty_union,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    by_cases h : row = live
    · simp [shift,h,mix]
    · simp [shift,h,mix,Finset.union_assoc]
      ring_nf
      simp
  have order := singleOrder d s g i (by simp [g,SituatedSplitRow.allowed]) one only idle
  dsimp only at order
  rw [funext add,funext hand] at order
  have choose (move : DarkTower.AIF.CascadeBuild.Move (SituatedSplitRow.Entry [] ∅ ps') Empty)
      (win : SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht) = {move}) :
      SituatedNextMove.winners v [] s ht h = {SituatedNextMove.translate
        (SituatedNextMove.extendedAction [] ∅ ps') move} := by
    rw [SituatedNextMove.winners,if_neg (by simp [entriesNow])]
    unfold SituatedSplitRow.trial
    let take := fun (rs : Finset String) (ps : List (SituatedSplitRow.Candidate V)) =>
      (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s
        (SituatedSplitRow.prediction v s [] rs ps.toFinset)
        (SituatedSplitRow.allowed v s [] rs ps.toFinset) ht)).image
          (SituatedNextMove.translate (SituatedNextMove.extendedAction [] rs ps.toFinset))
    change take (SituatedFitRow.requests v s) (SituatedNextMove.extra v s) = _
    rw [ordinary,entriesNow]
    change take ∅ [item] = _
    unfold take
    rw [show [item].toFinset = ps' by simp [ps']]
    change (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht)).image _ = _
    rw [win,Finset.image_singleton]
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow cat]
  change (cost.1 < cost.2 → SituatedMove.move v s ht h = _) ∧
    (cost.2 < cost.1 → SituatedMove.move v s ht h = _)
  constructor
  · intro yes
    have w : SituatedNextMove.winners v [] s ht h = {some (.askSplit row)} :=
      choose (.addSquare i) (order.1 yes)
    have hit : SituatedNextMove.first (ordered v s) (SituatedNextMove.additions v [] s ht h) =
        some (.askSplit row) := by
      cases e : SituatedNextMove.first (ordered v s) (SituatedNextMove.additions v [] s ht h) with
      | none =>
        have mem : Action.askSplit row ∈ ordered v s := by
          rw [SituatedNextMove.mem_ordered]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨.inl row,by simp [entriesNow],rfl⟩)
        exact (SituatedNextMove.firstMiss e mem (by simp [SituatedNextMove.additions,w])).elim
      | some a => exact congrArg some (by simpa [SituatedNextMove.additions,w] using SituatedNextMove.member e)
    simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,hit,Option.getD_some,
      reduceCtorEq,w]
    rw [noTies _ _ (by simp)]
  · intro yes
    have w : SituatedNextMove.winners v [] s ht h = {none} := choose .handOver (order.2 yes)
    have miss : SituatedNextMove.first (ordered v s) (SituatedNextMove.additions v [] s ht h) = none := by
      simp [SituatedNextMove.additions,w,SituatedNextMove.first]
    have unique (a : Action) (mem : a ∈ holeTies v s) : a = .attemptFill live := by
      have notStop : a ≠ .stop := by
        intro eq
        subst a
        have no := SituatedNextMove.noAttempt v s mem
        simp [work] at no
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
      have offered := (Finset.mem_filter.mp u.property).1
      rcases menu with one|⟨k,two⟩
      · simpa [one,notStop] using offered
      · simp [two,notStop] at offered
        rcases offered with bad|good
        · have attempt : k ∈ SituatedHandOver.attempts v s := by
            rw [SituatedHandOver.offered]
            exact ⟨by simp [two],by
              have high := (SituatedHandOver.offered v s live).mp (by simp [work])
              by_contra no
              have g := (Finset.mem_filter.mp hu).2 ⟨.attemptFill live,Finset.mem_filter.mpr ⟨high.1,by simp⟩⟩
              rw [SituatedNextMove.sameScore,SituatedNextMove.sameScore] at g
              simp only [LifecycleClick.holeScore,bad] at g
              have better := (SituatedHandOver.comparison _ _ _ high.1).mp high.2
              have low := (SituatedHandOver.comparison v s k (by simp [two])).mpr
              exact no (low (g.trans_lt better))⟩
          simp [work] at attempt
          rw [bad,attempt]
        · exact good
    have hit : SituatedNextMove.first (ordered v s) (holeTies v s) = some (.attemptFill live) := by
      cases e : SituatedNextMove.first (ordered v s) (holeTies v s) with
      | some a => exact congrArg some (unique a (SituatedNextMove.member e))
      | none =>
        obtain ⟨a,ha⟩ := SituatedNextMove.holeNonempty v s
        have m : Action.attemptFill live ∈ ordered v s :=
          SituatedNextMove.covers _ _ ((SituatedHandOver.offered v s live).mp (by simp [work])).1 (by simp)
        exact (SituatedNextMove.firstMiss e m (unique _ ha ▸ ha)).elim
    simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,miss,
      SituatedNextMove.handOver,hit,w]
    rw [noTies _ _ (by simp),noTies _ _ (fun u hu v hv => (unique u hu).trans (unique v hv).symm)]
    rfl
end


theorem oneFactPlan [Subsingleton V] (s : SavedOn V) (c : ViewOn V) (i : String)
    (_one : LifecycleClick.actions c s = {.attemptFill i,.stop})
    (quiet : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.reported c s r)
    (typed : ∀ r ∈ s.mission.rows, r.hole.typing ≠ .untyped ∨ LifecycleSplit.parentStatement s r = none) :
    SituatedNextMove.extra c s = [] := by
  apply SituatedNextMove.noExtra
  intro r hr
  exact SituatedNextMove.singleFact c s r (quiet r hr) (typed r hr)

theorem fillWhen (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (i : String)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {.attemptFill i,.stop})
    (win : LifecycleClick.beats s i)
    (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act (.attemptFill i) [] [] := by
  have mem := (SituatedHandOver.offered c s i).mpr ⟨by simp [one],win⟩
  apply singlePlan _ _ _ _ openRow one <;> try exact plain
  · intro k h
    have m := (SituatedMove.needed _ _ _).mp h
    simp [one] at m
  · exact .inr (.inr (fun h => by simp [h] at mem))
  · exact .inr ⟨_,rfl,mem⟩

theorem fillPlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (i : String)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {.attemptFill i,.stop})
    (half : LifecycleClick.prior s (.attemptFill i) = 1/2)
    (base : (s.current.getD LifecyclePreferenceTable.startReadout).learned = none)
    (plain : SituatedNextMove.extra c s = []) :
    plan s c ps = .act (.attemptFill i) [] [] :=
  fillWhen s c ps i openRow one ((SituatedHandOver.offered c s i).mp
    (SituatedHandOver.halfIn c s i (by simp [one]) half base)).2 plain

theorem writePlan (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (i : String)
    (openRow : LifecycleClick.delivered s = false)
    (one : LifecycleClick.actions c s = {.writePattern i,.stop})
    (clear : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.closed s r.hole.id c.textHash .write) :
    plan s c ps = .act (.writePattern i) [] [] := by
  have plain : SituatedNextMove.extra c s = [] := by
    apply SituatedNextMove.noAttemptEntries _ _ _ _ clear
    · intro a ha
      simp [one] at ha
      rcases ha with rfl|rfl <;> simp
    · simp [one]
  let ht : 2 ≤ plannedLength := by decide
  have table : SituatedMove.catalogue c s ps = .inr [] := by
    have no : names c s = [] := by
      cases h : names c s with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨id,k⟩
        simp [one] at m
    rw [SituatedMove.catalogue,no]; rfl
  let hand := SituatedMove.inHand _ _ _ _ table
  have empty : additions c [] s ht hand = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a mem
    have win := (SituatedNextMove.addition _ _ _ _ hand a).mp mem
    have offered := SituatedNextMove.planOffered _ _ _ _ hand win
    rw [SituatedNextMove.ordinaryMenu _ _ plain] at offered
    rcases SituatedNextMove.planKind _ _ _ _ hand win plain with ⟨j,rfl⟩|⟨j,rfl⟩
    · simp [one] at offered
    · exact Fin.elim0 j
  have miss : SituatedNextMove.first (ordered c s) (additions c [] s ht hand) = none := by
    rw [empty]; exact List.find?_eq_none.mpr (by simp)
  have idle : ∀ u ∈ holeTies c s, u = .stop := by
    intro u mem
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp mem
    have m := Finset.mem_filter.mp v.property
    simp [one] at m
    exact m.1.resolve_left (by rintro h; simp [h] at m)
  have no : SituatedNextMove.first (ordered c s) (holeTies c s) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    have m : a ∈ LifecycleClick.actions c s := by
      rw [ordered,plain,List.map_nil,SituatedNextMove.beforeFit_nil] at ha
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha)
    have ne : a ≠ .stop := by
      rintro rfl
      simp [ordered,plain,LifecycleClick.offer] at ha
      obtain ⟨r,_,m⟩ := ha
      split_ifs at m <;> simp at m
    simp [show a ∉ holeTies c s from fun h => ne (idle a h)]
  have write : SituatedNextMove.first (ordered c s) (SituatedNextMove.writes c s) = some (.writePattern i) := by
    have m : Action.writePattern i ∈ SituatedNextMove.writes c s := by
      simp [SituatedNextMove.writes,one]
    cases e : SituatedNextMove.first (ordered c s) (SituatedNextMove.writes c s) with
    | none => exact (SituatedNextMove.firstMiss e (SituatedNextMove.covers c s (by simp [one]) (by simp)) m).elim
    | some a =>
      have q := SituatedNextMove.member e
      simp [SituatedNextMove.writes,one] at q
      exact congrArg some (q.1.resolve_right (by rintro h; simp [h] at q))
  rw [plan,SituatedReplan.compare,SituatedMove.resolved _ _ _ _ openRow table]
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,miss,
    SituatedNextMove.handOver,no,write,SituatedNextMove.handChosen _ _ _ _ hand miss]
  rw [noTies _ _ (by simp),noTies _ _ (fun u hu v hv => (idle u hu).trans (idle v hv).symm)]
  rfl

section Return
open LifecycleClick (appendReturn ReturnReasons appendPassive Passive EntryOn)
variable (s : SavedOn V) (c : ViewOn V) (e : EntryOn V) (quiet : Passive e)
include quiet

theorem passiveExtra : SituatedNextMove.extra c (appendPassive s e) = SituatedNextMove.extra c s := by
  have pend (id : String) : LifecycleSplit.pending c (appendPassive s e) id = LifecycleSplit.pending c s id := by
    have eq : LifecycleSplit.reviewedName (appendPassive s e) id = LifecycleSplit.reviewedName s id := by
      funext name
      rcases quiet with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [LifecycleSplit.reviewedName,appendPassive]
    have ids : LifecycleSplit.used ⟨appendPassive s e⟩ = LifecycleSplit.used ⟨s⟩ := by
      unfold LifecycleSplit.used
      rw [LifecycleSplit.passiveMentioned s e quiet]
      rfl
    have remain : LifecycleSplit.availableParent (appendPassive s e) = LifecycleSplit.availableParent s := by
      funext parent
      unfold LifecycleSplit.availableParent LifecycleSplit.parentOn
      simp only [LifecycleSplit.passiveParent s e quiet]
      rfl
    simp only [LifecycleSplit.pending,eq,LifecycleSplit.sharesMatch,ids,remain]
    rcases quiet with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive]
  have ask (r : LifecycleHoleRows.Row) : LifecycleSplit.canAsk c (appendPassive s e) r ↔ LifecycleSplit.canAsk c s r := by
    simp only [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.passiveWorker c s e quiet,LifecycleClick.passiveNarrow c s e quiet,LifecycleClick.passiveParts c s e quiet,LifecycleSplit.passiveParent s e quiet,LifecycleSplit.passiveSingleMiss c s e quiet]
    rfl
  unfold SituatedNextMove.extra
  simp only [LifecycleSplit.askNow,ask,pend,LifecycleClick.passiveNeeds s e quiet,LifecycleClick.passiveClosed s e quiet]
  congr 1
  funext r
  split_ifs <;> rfl

theorem passiveOrdered : ordered c (appendPassive s e) = ordered c s := by
  simp only [SituatedNextMove.ordered,LifecycleClick.passiveOffers c s e quiet,passiveExtra s c e quiet]
  rfl

theorem passiveCatalogue (ps : Supply V) :
    SituatedMove.catalogue c (appendPassive s e) ps = SituatedMove.catalogue c s ps := by
  unfold SituatedMove.catalogue SituatedMove.names SituatedMove.test SituatedMove.matchesFit
  simp only [passiveOrdered s c e quiet]
  congr 1
  funext k p
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,LifecycleClick.passiveHeld c s e quiet,LifecycleClick.passiveJudgments s e quiet]
  rfl

theorem passiveWinners (l : LifecycleFirstFit.Catalogue V)
    (h : InHand c l (appendPassive s e)) (h' : InHand c l s) :
    winners c l (appendPassive s e) (show 2 ≤ plannedLength by decide) h =
    winners c l s (show 2 ≤ plannedLength by decide) h' := by
  have req : requests c (appendPassive s e) = requests c s := by
    simp only [requests,LifecycleClick.passiveActions c s e quiet]
  have atts : attempts c (appendPassive s e) = attempts c s := by
    simp only [attempts,LifecycleClick.passiveActions c s e quiet]
    rfl
  have chance (rs : Finset String) :
      SituatedFitRow.chanceOf l (appendPassive s e) rs = SituatedFitRow.chanceOf l s rs := by
    simp only [SituatedFitRow.chanceOf,SituatedFitRow.requestChance,SituatedHandOver.requestChance,LifecycleClick.passiveBelief s e quiet]
  have prediction (rs : Finset String) :
      SituatedFitRow.prediction c l (appendPassive s e) rs = SituatedFitRow.prediction c l s rs := by
    unfold SituatedFitRow.prediction
    generalize hb : SituatedFitRow.chanceBounds l (appendPassive s e) rs = b
    clear hb
    generalize hc : SituatedHandOver.rateBounds (appendPassive s e) = r
    clear hc
    revert b r
    simp only [atts,chance]
    intros
    exact SituatedHandOver.contextEq (s := appendPassive s e) (t := s) ⟨List.Perm.refl _,rfl,rfl⟩ _ _ _ _ _ _ _
  have held : LifecycleClick.finish (appendPassive s e) = LifecycleClick.finish s := rfl
  have allowed (rs : Finset String) : SituatedFitRow.allowed c l (appendPassive s e) rs =
      SituatedFitRow.allowed c l s rs := by
    funext sq j
    unfold SituatedFitRow.allowed
    simp only [SituatedMissionTrial.eligible,LifecycleClick.passiveJudgments s e quiet]
    rfl
  have core : SituatedMissionTrial.allowed c l (appendPassive s e) =
      SituatedMissionTrial.allowed c l s := by
    unfold SituatedMissionTrial.allowed
    simp only [SituatedMissionTrial.eligible,LifecycleClick.passiveJudgments s e quiet]
    rfl
  have q : SituatedHandOver.forecast c l (appendPassive s e) = SituatedHandOver.forecast c l s := by
    unfold SituatedHandOver.forecast
    generalize hb : SituatedHandOver.rateBounds (appendPassive s e) = b
    clear hb
    generalize hd : (fun i : SituatedMissionTrial.I l =>
      SituatedHandOver.requestBounds (appendPassive s e) (l.get i).1.rowId) = d
    clear hd
    revert b d
    simp only [atts,SituatedHandOver.requestChance,LifecycleClick.passiveBelief s e quiet]
    intros
    exact SituatedHandOver.contextEq (s := appendPassive s e) (t := s) ⟨List.Perm.refl _,rfl,rfl⟩ _ _ _ _ _ _ _
  have extraEq (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V)) :
      SituatedFitRow.buildTrial (appendPassive s e)
        (SituatedSplitRow.prediction c (appendPassive s e) l rs ps)
        (SituatedSplitRow.allowed c (appendPassive s e) l rs ps) (show 2 ≤ plannedLength by decide) =
      SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s l rs ps)
        (SituatedSplitRow.allowed c s l rs ps) (show 2 ≤ plannedLength by decide) := by
    have dist : SituatedSplitRow.chanceFor c (appendPassive s e) = SituatedSplitRow.chanceFor c s := by
      funext i z
      cases i <;> simp only [SituatedSplitRow.chanceFor,SituatedSplitRow.forecast,SituatedSplitRow.refused,
        SituatedSplitRow.fallback,atts]
      all_goals rfl
    have good : SituatedSplitRow.allowed c (appendPassive s e) l rs ps =
        SituatedSplitRow.allowed c s l rs ps := by
      funext a b
      apply propext
      simp only [SituatedSplitRow.allowed,SituatedMissionTrial.eligible,LifecycleClick.passiveJudgments s e quiet]
      rfl
    have tab : SituatedHandOver.SameTable (appendPassive s e) s := ⟨List.Perm.refl _,rfl,rfl⟩
    have sameJoint : SituatedSplitRow.joint l rs (appendPassive s e) = SituatedSplitRow.joint l rs s := by
      funext rows o ks x z
      unfold SituatedSplitRow.joint
      apply Finset.sum_congr rfl
      intro yes _
      have ts := SituatedSplitRow.installSame tab yes.toList
      simp only [SituatedSplitRow.branch,SituatedSplitRow.q,SituatedSplitRow.typingChance,
        SituatedFitRow.requestChance,SituatedHandOver.requestChance,LifecycleClick.passiveBelief s e quiet,tab.resultEq ts]
      rfl
    simp only [SituatedFitRow.buildTrial,held,good,SituatedSplitRow.prediction,SituatedSplitRow.retain,SituatedSplitRow.ordinary,sameJoint,
      SituatedSplitRow.remaining,dist,atts,SituatedSplitRow.q,SituatedSplitRow.typingChance,SituatedHandOver.contextEq tab,
      SituatedFitRow.requestChance,SituatedHandOver.requestChance,LifecycleClick.passiveBelief s e quiet]
    rfl
  let ht : 2 ≤ plannedLength := by decide
  let result := fun (t : SavedOn V) (rs : Finset String) (ps : List (SituatedSplitRow.Candidate V)) =>
    if ps = [] then SituatedNextMove.winnersFor l t ht rs (SituatedFitRow.trialFor c l t rs ht)
    else (SituatedNextMove.tied t ht (SituatedFitRow.buildTrial t
      (SituatedSplitRow.prediction c t l rs ps.toFinset) (SituatedSplitRow.allowed c t l rs ps.toFinset) ht)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction l rs ps.toFinset))
  change result (appendPassive s e) (requests c (appendPassive s e))
      (SituatedNextMove.extra c (appendPassive s e)) = result s (requests c s) (SituatedNextMove.extra c s)
  rw [req,passiveExtra s c e quiet]
  unfold result
  simp only [SituatedNextMove.winnersFor,SituatedNextMove.tied,held,SituatedFitRow.trialFor,extraEq,
    SituatedFitRow.expanded,prediction,allowed,SituatedMissionTrial.trial,
    SituatedMissionTrial.Provisional.habit,core,q]
  rfl

theorem passiveMove (l : LifecycleFirstFit.Catalogue V)
    (h : InHand c l (appendPassive s e)) (h' : InHand c l s) :
    SituatedMove.move c (appendPassive s e) (show 2 ≤ plannedLength by decide) h =
      SituatedMove.move c s (show 2 ≤ plannedLength by decide) h' := by
  have hole : holeTies c (appendPassive s e) = holeTies c s := by
    have same : SituatedNextMove.holeMenu c (appendPassive s e) = SituatedNextMove.holeMenu c s := by
      simp only [SituatedNextMove.holeMenu,LifecycleClick.passiveActions c s e quiet]
    unfold holeTies
    rw [same]
    rfl
  simp only [SituatedMove.moveDefault,SituatedNextMove.choose,additions,passiveWinners s c e quiet l h h',
    passiveOrdered s c e quiet,SituatedNextMove.handOver,hole,SituatedNextMove.writes,LifecycleClick.passiveActions c s e quiet]
  have why (r : LifecycleHoleRows.Row) : SituatedMove.why (appendPassive s e) r = SituatedMove.why s r := by
    have lack : SituatedMove.lackingList (appendPassive s e) r ↔ SituatedMove.lackingList s r := by
      simp only [SituatedMove.lackingList,LifecycleSplit.passiveParent s e quiet,LifecycleClick.maySplit,fun d => LifecycleClick.passiveNarrow d s e quiet,fun d => LifecycleClick.passiveParts d s e quiet]
      rfl
    have saved : SituatedMove.given (appendPassive s e) r = SituatedMove.given s r := by
      rcases quiet with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [SituatedMove.given,appendPassive]
    simp only [SituatedMove.why,lack,saved]
    rfl
  simp only [SituatedMove.reasons,why]
  rfl

theorem passivePlan (ps : Supply V) :
    plan (appendPassive s e) c ps = plan s c ps := by
  simp only [plan, SituatedReplan.compare, decideMove]
  have same (x y : _ ⊕ LifecycleFirstFit.Catalogue V) (eq : x = y)
      (f : ∀ l, x = .inr l → InHand c l (appendPassive s e))
      (g : ∀ l, y = .inr l → InHand c l s) :
      SituatedMove.finish c (appendPassive s e) (show 2 ≤ plannedLength by decide) x f =
      SituatedMove.finish c s (show 2 ≤ plannedLength by decide) y g := by
    subst y
    cases x with
    | inl => rfl
    | inr l => exact passiveMove s c e quiet l _ _
  split
  · rw [if_pos (show LifecycleClick.delivered s = true from by assumption)]
  · rw [if_neg (show ¬ LifecycleClick.delivered s = true from by assumption)]
    exact same _ _ (passiveCatalogue s c e quiet ps) _ _

omit quiet
variable (ds : ReturnReasons) (heldResult : Bool)

theorem returnExtra : SituatedNextMove.extra c (appendReturn s ds heldResult) = SituatedNextMove.extra c s :=
  passiveExtra s c _ (.inl ⟨_,_,rfl⟩)

theorem returnOrdered : ordered c (appendReturn s ds heldResult) = ordered c s :=
  passiveOrdered s c _ (.inl ⟨_,_,rfl⟩)

theorem returnCatalogue (ps : Supply V) :
    SituatedMove.catalogue c (appendReturn s ds heldResult) ps = SituatedMove.catalogue c s ps :=
  passiveCatalogue s c _ (.inl ⟨_,_,rfl⟩) ps

theorem returnWinners (l : LifecycleFirstFit.Catalogue V)
    (h : InHand c l (appendReturn s ds heldResult)) (h' : InHand c l s) :
    winners c l (appendReturn s ds heldResult) (show 2 ≤ plannedLength by decide) h =
    winners c l s (show 2 ≤ plannedLength by decide) h' :=
  passiveWinners s c _ (.inl ⟨_,_,rfl⟩) l h h'

theorem returnMove (l : LifecycleFirstFit.Catalogue V)
    (h : InHand c l (appendReturn s ds heldResult)) (h' : InHand c l s) :
    SituatedMove.move c (appendReturn s ds heldResult) (show 2 ≤ plannedLength by decide) h =
      SituatedMove.move c s (show 2 ≤ plannedLength by decide) h' :=
  passiveMove s c _ (.inl ⟨_,_,rfl⟩) l h h'

theorem returnPlan (ps : Supply V) :
    plan (appendReturn s ds heldResult) c ps = plan s c ps :=
  passivePlan s c _ (.inl ⟨_,_,rfl⟩) ps

theorem lengthReads (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last ++
      if t.moves.any MoveOn.typed || t.moves.any MoveOn.heldResult ||
        oneLengthGrace t.left (previousBare t.last.trail.reverse) then [] else [.recordedMismatch] := by
  rw [TraceOn.saved,h]
  exact SelectionFeasibility.lengthReading _ _ _ _ _ _

theorem lengthAfterWork (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n)
    (m : MoveOn V) (hm : m ∈ t.moves) (result : m.typed = true ∨ m.heldResult = true) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last := by
  rw [lengthReads _ _ h,if_pos, List.append_nil]
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (result.imp
    (fun e => List.any_eq_true.mpr ⟨m,hm,e⟩) (fun e => List.any_eq_true.mpr ⟨m,hm,e⟩))))

theorem beforeEnd (st : StoreOn V) (id : MissionId) (t : TraceOn V) (k : ℕ)
    (before : k < t.moves.length) : closeStore st id t k = st := by
  simp [closeStore,before.not_ge]

theorem lengthSplits (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n)
    (only : ∀ m ∈ t.moves, (∃ i, m.action = .askSplit i) ∨ ∃ i name, m.action = .splitBy i name)
    (refused : ∀ m ∈ t.moves, m.typed = false)
    (nothing : LifecycleClick.oneLengthGrace t.left (previousBare t.last.trail.reverse) = false) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last ++ [.recordedMismatch] := by
  have none : t.moves.any MoveOn.heldResult = false := by
    apply List.any_eq_false.mpr
    intro m hm
    rcases only m hm with ⟨i,a⟩|⟨i,k,a⟩ <;> simp [MoveOn.heldResult,a]
  rw [lengthReads _ _ h,show t.moves.any MoveOn.typed = false from by simpa [List.any_eq_false] using refused,none,nothing]
  rfl

theorem secondCounts (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n)
    (empty : t.moves.any MoveOn.typed = false) (quiet : t.moves.any MoveOn.heldResult = false)
    (prior : previousBare t.last.trail.reverse = true) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last ++ [.recordedMismatch] := by
  rw [lengthReads _ _ h,empty,quiet,prior]
  simp [oneLengthGrace]

theorem leftoverFirst (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n)
    (fresh : previousBare t.last.trail.reverse = false) (left : t.left ≠ []) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last := by
  rw [lengthReads _ _ h,fresh]
  simp [oneLengthGrace,left]

theorem nothingCounts (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n)
    (empty : t.moves.any MoveOn.typed = false) (quiet : t.moves.any MoveOn.heldResult = false)
    (left : t.left = []) :
    SelectionFeasibility.readings t.saved = SelectionFeasibility.readings t.last ++ [.recordedMismatch] := by
  rw [lengthReads _ _ h,empty,quiet,left]
  rfl

theorem nextBare (t : TraceOn V) (n : ℕ) (h : t.ending = .lengthReached n) :
    previousBare t.saved.trail.reverse = (!t.moves.any MoveOn.typed && !t.moves.any MoveOn.heldResult) := by
  rw [TraceOn.saved,h]
  simp [appendPassive,TraceOn.lengthEntry,previousBare]

theorem oneInARow {es : List (EntryOn V)} (t u : TraceOn V) (n k : ℕ) (h : t.ending = .lengthReached n)
    (h' : u.ending = .lengthReached k)
    (a : t.moves.any MoveOn.typed = false) (b : t.moves.any MoveOn.heldResult = false)
    (c : u.moves.any MoveOn.typed = false) (d : u.moves.any MoveOn.heldResult = false)
    (trail : u.last.trail = t.saved.trail ++ es)
    (quiet : ∀ e ∈ es, ∀ rest, previousBare (e :: rest) = previousBare rest) :
    SelectionFeasibility.readings u.saved = SelectionFeasibility.readings u.last ++ [.recordedMismatch] := by
  apply secondCounts _ _ h' c d
  rw [trail,List.reverse_append]
  have drop (xs : List (EntryOn V)) (ok : ∀ e ∈ xs, ∀ rest, previousBare (e :: rest) = previousBare rest) :
      previousBare (xs ++ t.saved.trail.reverse) = previousBare t.saved.trail.reverse := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.cons_append,ok e (by simp)]
      exact ih (fun x hx => ok x (by simp [hx]))
  rw [drop _ (fun e he => quiet e (List.mem_reverse.mp he)),nextBare _ _ h,a,b]
  rfl

theorem lengthPlan (s : SavedOn V) (c : ViewOn V) (n : ℕ) (typed held : Bool) (ps : Supply V)
    (left : List LengthWork := []) (prev : Bool := false) :
    plan (appendPassive s (.lengthReached n typed held left prev)) c ps = plan s c ps :=
  passivePlan s c _ (.inr (.inl ⟨_,_,_,_,_,rfl⟩)) ps

end Return

end
end DarkTower.WarMachine.WholeClick
