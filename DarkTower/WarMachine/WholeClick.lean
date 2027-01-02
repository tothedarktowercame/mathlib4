import DarkTower.WarMachine.LifecycleCostLearning
import DarkTower.WarMachine.LifecyclePreferenceTable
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

/-- Every move replans at this full provisional length, even the last one. -/
def plannedLength := 4

abbrev Comparison := SituatedPlanFuel.Decision plannedLength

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
  deriving DecidableEq

inductive DecisionOn (V : Type) [Fintype V] [DecidableEq V] where
  | noMission (r : RunRecord)
  | error (r : RunRecord) (why : Failure)
  | work (r : RunRecord) (t : Target) (row : Row String) (start : StartInput)
      (before : (SavedOn V)) (view : (ViewOn V)) (action : Result) (patterns : Supply V := [])

def lookup (i : (ClickInputOn V)) (t : Target) : Option (Row String) :=
  (dispose i.fed).toOption.bind fun a => atTarget (intake a) t

/-- The extra field exists only while a move is being decided. An
unmarked old click uses the seed. A frame uses the shared machine table. -/
def working (i : ClickInputOn V) (s : SavedOn V) :=
  if i.costs.seen = ∅ ∧ i.preferences.lower.history.isEmpty then s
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

def decide (i : (ClickInputOn V)) : (DecisionOn V) :=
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
            else .work r t row x s (i.view row.id) (plan s (i.view row.id) (i.patterns row.id) i.fuel) (i.patterns row.id)

abbrev ReplyOn (V : Type) [Fintype V] [DecidableEq V] := SavedOn V → ViewOn V → Action → VerdictOn V

open LifecycleCostLearning (Table Receipt Measurement carry initial column)

structure MoveOn (V : Type) [Fintype V] [DecidableEq V] where
  action : Action
  verdict : VerdictOn V
  before : SavedOn V
  after : SavedOn V
  planTies : List (Option Action) := []
  holeTies : List Action := []
  receipt : Option Receipt := none
  comparison : Option Comparison := none
  withdrawal : Option LifecycleRetype.Withdrawal := none
  convention : Option String := none

/-- Tied, taken in listed order. In planTies, none means hand-over. -/
def step (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (p : List (Option Action) := []) (b : List Action := []) : MoveOn V :=
  ⟨a,v,s,(SituatedMove.step c s a v).1,p,b,none,none,none,none⟩

def resultOf (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (w : Option LifecycleRetype.Withdrawal) (bounded : Bool) :=
  if bounded then SituatedRetyping.remember c s a v (SituatedRetyping.write c s w a v)
  else (SituatedMove.step c s a v).1

def performed (m : MoveOn V) (c : ViewOn V) (ps : Supply V) (fuel : Option ℕ) :=
  match fuel with
  | none => m
  | some n =>
    let w := SituatedRetyping.withdrawal c m.before ps m.action
    {m with
      after := resultOf m.before c m.action m.verdict w true
      comparison := compared m.before c ps (some n)
      withdrawal := w
      convention := SituatedRetyping.byConvention w m.planTies}

def TraceStep (m : MoveOn V) := (m.withdrawal,m.comparison.isSome)

/-- Only the caller keeps the full pattern across clicks. A fitted note
cannot reconstruct the predicates. Keep the reply's patterns in this run. -/
def extend (ps : Supply V) (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V) :=
  match v with
  | .fit fs => ps ++ fs.map Prod.fst
  | _ => ps ++ LifecycleClick.proposed c s a v

inductive Ending where
  | delivered
  | missingPattern (row : String) (key : String × String)
  | returned (reasons : LifecycleClick.ReturnReasons)
  | lengthReached (n : ℕ)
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

def TraceOn.receipts (t : TraceOn V) := t.moves.filterMap MoveOn.receipt ++ t.wait.toList

def TraceOn.costs (t : TraceOn V) (start : Table) := carry start t.receipts

def TraceOn.costIssue (t : TraceOn V) : Option Measurement :=
  match t.ending with
  | .unmeasured m => some m
  | .returned _ => t.wait.bind fun r => if r.level.isNone then some r.mark else none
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

def drive (reply : ReplyOn V) : ℕ → SavedOn V → ViewOn V → (ps : Supply V := []) →
    (frame : Option (Frame V) := none) → (tab : Table := initial) → (book : Book := LifecyclePreferenceTable.initial) → (fuel : Option ℕ := none) → TraceOn V
  | 0,s,c,ps,_,_,_,_ => ⟨[],s,c,if LifecycleClick.delivered s then .delivered else .lengthReached 0,some .noList,ps,none,none⟩
  | n+1,s,c,ps,frame,tab,book,fuel =>
    match plan s c ps fuel with
    | .heldAlready => ⟨[],s,c,.delivered,some .noList,ps,none,compared s c ps fuel⟩
    | .missingPattern id k => ⟨[],s,c,.missingPattern id k,some .noList,ps,none,compared s c ps fuel⟩
    | .returned ds => ⟨[],s,c,.returned ds,some .noList,ps,measure frame s c .stop,compared s c ps fuel⟩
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
          ⟨[recorded],m.after,next,.unmeasured (recorded.receipt.map Receipt.mark |>.getD (.unknown [])),some .noList,supply,none,none⟩
        else
          let costs := recorded.receipt.elim tab (LifecycleCostLearning.update tab)
          let learned := recorded.learn book
          let rest := drive reply n (afterReceipt m.after costs learned) next supply frame costs learned fuel
          {rest with moves := recorded :: rest.moves, ending := rest.ending.advance}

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
  simp only [drive,performed,pick,mark,Option.any_some,Option.elim_some,known,Bool.false_eq_true,if_false]
  exact ⟨trivial,rfl⟩

@[simp] theorem driveIssue (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V) (ps : Supply V := []) :
    (drive reply n s c ps).listIssue = some .noList := by
  induction n generalizing s c ps with
  | zero => rfl
  | succ n ih => rw [drive]; split <;> first | rfl | exact ih _ _ _

def saveMoves (st : StoreOn V) (id : MissionId) (ms : List (MoveOn V)) :=
  ms.foldl (fun saved m => Function.update saved id (some (persisted m.after))) st

/-- Replay the actual actions and verdicts. There is no second choice. -/
def replay (id : MissionId) : List (Action × VerdictOn V) → StoreOn V → SavedOn V → ViewOn V →
    (reads : List (Option LifecyclePreferenceTable.Readout) := []) →
    (changes : List (Option LifecycleRetype.Withdrawal × Bool) := []) → StoreOn V × SavedOn V × ViewOn V
  | [],st,s,c,_,_ => (st,s,c)
  | (a,v)::vs,st,s,c,reads,changes =>
    let before := match reads with
      | [] => s
      | t :: _ => {s with current := t}
    let op := changes.head?.getD (none,false)
    let z := resultOf before c a v op.1 op.2
    replay id vs (Function.update st id (some (persisted z))) z (SituatedMove.step c before a v).2
      reads.tail changes.tail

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
  dsimp only [replay,resultOf]
  rw [(reusedStep s c i q o ids [] [] id same).1,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem reusedDrive (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (reply : ReplyOn V)
    (n : ℕ) (i q : String) (o : LifecycleTurn.HoleObservation) (ids : List String)
    (p : List (Option Action)) (b : List Action) (chosen : plan s c ps = .act (.attemptFill i) p b)
    (answer : reply s c (.attemptFill i) = .fill q o ids)
    (id : o.holeId = i) (same : LifecycleSplit.repeatedRevision s i o) :
    let t := {s with trail := s.trail ++ [.rejected (.attemptFill i) .reusedRevision (.fill q o ids)]}
    ((drive reply (n+1) s c ps).moves.head?).map MoveOn.after = some t := by
  rw [drive,chosen]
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
    rw [drive]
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
  | zero => simp [drive,replay,saveMoves]
  | succ n ih =>
    intro start active
    cases k with
    | zero => simp [replay,saveMoves]
    | succ k =>
      rw [drive]
      cases h : plan s c ps fuel <;> try rfl
      rename_i a p b
      dsimp only
      cases fuel <;> simp only [performed]
      all_goals cases frame <;> dsimp only
      all_goals try split
      all_goals simp only [List.take_succ_cons,List.map_cons,saveMoves,List.foldl_cons,replay,List.tail_cons,step,active,
        TraceStep,List.head?_cons,Option.getD_some,compared,SituatedReplan.compare,Option.isSome_some,Option.isSome_none,resultOf,if_true,Bool.false_eq_true,if_false]
      all_goals rw [← saveMoves]
      all_goals try (simp only [List.take_nil,List.map_nil,replay,saveMoves,List.foldl_nil])
      all_goals apply ih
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
  | zero => cases h : LifecycleClick.delivered s <;> simp [drive,h]
  | succ n ih =>
    rw [drive]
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
    rw [drive] at h ⊢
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
    rw [drive,drive,show plan s c ps (some fuel) = plan s c ps from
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
      simp only [performed,step,if_true,unchanged,resultOf,
        SituatedRetyping.write,ok.1.2,SituatedRetyping.byConvention,Option.bind_none] at rest ⊢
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
    rw [drive]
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
    rw [drive]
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
    rw [drive] at h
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
    rw [drive]
    cases h : plan s c ps <;> try simp
    rename_i a p b
    have old := ih (step s c a (reply s c a) p b).after (SituatedMove.step c s a (reply s c a)).2
      (extend ps s c a (reply s c a))
    simp only [performed] at ⊢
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
  | zero => cases h : LifecycleClick.delivered s <;> simp [drive,h]
  | succ n ih =>
    rw [drive]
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
    rw [drive] at e ⊢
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
    rw [drive]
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
    (book : Book := LifecyclePreferenceTable.initial) (fuel : Option ℕ := none) : (ClickRecordOn V) :=
  match d with
  | .noMission r => .noMission r
  | .error r e => .error r e
  | .work r _ row _ s view a ps =>
    let trace := drive reply plannedLength s view ps frame tab book fuel
    .work r row.id a {trace with listIssue := issue row.id}

def click (i : (ClickInputOn V)) (reply : (ReplyOn V)) := complete (decide i) reply (startIssue i) i.frame i.costs i.preferences i.fuel

/-- The caller sets one allowance, renewed at each decision. -/
def clickWithFuel (i : ClickInputOn V) (reply : ReplyOn V) (fuel : ℕ) :=
  click {i with fuel := some fuel} reply

/-- The checkpoint after k moves, or the final store if the run ended sooner. -/
def closeStore (st : StoreOn V) (id : MissionId) (t : TraceOn V) (k : ℕ) :=
  if t.moves.length ≤ k then
    match t.ending with
    | .returned _ | .lengthReached _ => Function.update st id (some (persisted t.saved))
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
  | .returned _ =>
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
      | .returned _ => !(t.moves.any MoveOn.heldResult) && !(t.moves.any MoveOn.typed)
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
    unfold TraceOn.learnWait
    split
    · refine ⟨le_of_eq ?_,LifecyclePreferenceTable.moveBound _ _ _ _ _ y v⟩
      rw [LifecyclePreferenceTable.moveKeepsUpper]
    · exact ⟨le_rfl,le_rfl⟩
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

/-- Between clicks. Only an existing save may be answered. The trail index
refers to the saved ending, not to the click's position in a briefing. -/
def answerStore (st : StoreOn V) (id : MissionId) (i : ℕ) (words receipt : String)
    (canNow : Bool) : StoreOn V :=
  Function.update st id ((st id).map fun s => LifecycleClick.answer s i words receipt canNow)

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
    simp [answerStore,Option.map_map,Function.comp_def,LifecycleClick.answerTwice]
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
    (clickId : Option String := none) :=
  let after := machineAt i (click i v) plannedLength
  {i with saved := after.1, costs := after.2.1, preferences := after.2.2, frame := frame, clickId := clickId}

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
    rw [drive]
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
    cases pick : plan s c ps <;> simp only [drive,pick] at h ⊢ <;> try solve | simp at h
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
  unfold TraceOn.saved
  split
  · exact LifecycleClick.returnPrefix _ _ _
  · exact List.prefix_append _ _
  · exact List.prefix_rfl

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
  dsimp only [closeStore]
  split
  · cases (drive v plannedLength s c ps i.frame i.costs i.preferences i.fuel).ending <;> first | exact untouched _ _ _ ne _ | exact (Function.update_of_ne ne _ _).trans (untouched _ _ _ ne _)
  · exact untouched _ _ _ ne _

theorem workingDelivered (i : ClickInputOn V) (s : SavedOn V) :
    LifecycleClick.delivered (working i s) = LifecycleClick.delivered s := by
  unfold working; split <;> rfl

theorem workingId (i : ClickInputOn V) (s : SavedOn V) :
    (working i s).mission.entry.id = s.mission.entry.id := by
  unfold working; split <;> rfl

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
    rcases quiet with ⟨_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [appendPassive,LifecycleClick.prior]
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

namespace Example
open SelectionMissionField.Example (a b e pin pub)
open SelectionSurvivors SelectionGOverCascades
open SelectionBenefitRequired.Example (G)
open SelectionFeasibility (stop)
open SelectionExpandedExplanation.Example (temp)

def raw : Raw := { SelectionRunRecord.Example.one with
  C := SelectionFeasibility.preference
  feasible := fun _ => SelectionFeasibility.fromSave (V := Unit) none
  pub := { pub with candidates := ["e","a","b"], sources := ["a","b","e"].map (·,pin) }
  roster := [e,a,b]
  draw := none
  budget := 39 }

def account : Account :=
  [⟨a,.old (.old .candidate),["x"]⟩, ⟨b,.old .noBenefitStated,[]⟩, ⟨e,.old (.old .delivered),[]⟩]

theorem disposed3 : dispose raw = .ok account := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw, pub, a,b,e,SelectionMissionField.Example.row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl

abbrev m := menu raw account
abbrev y := expand m

theorem profile3 (d : SelectionStepLists.StepCode SelectionFieldReading.Example.lib)
    (h : d.pattern = (code account).pattern) (ho : d.order = (code account).order) :
    SelectionCandidateReading.profiles d m.facts m.field = [[0]] := by
  rw [SelectionCandidateReading.profiles]
  have e : m.field.map (SelectionCandidateReading.profile d m.facts) =
      m.field.map (SelectionCandidateReading.profile (code account) m.facts) := by
    congr 1
    funext c
    simp [SelectionCandidateReading.profile,SelectionFieldReading.active,h,ho]
  rw [e, show m.field.map (SelectionCandidateReading.profile (code account) m.facts) =
    [[0]] by decide +kernel]
  simp

theorem shape : (cs account).map (fun c => c.units.image (·.pattern)) = [{0}] := by
  have h : cs account = SelectionCandidateReading.rows SelectionFieldReading.Example.code
      SelectionBenefitUnrealised.Example.facts' SelectionBenefitUnrealised.Example.field' := by
    unfold cs SelectionCandidateReading.rows SelectionCandidateReading.raw
    rw [SelectionBenefitUnrealised.Example.profilesNow.2,
      show SelectionCandidateReading.profiles (code account) (SelectionMissionField.facts (intake account))
        (SelectionMissionField.field (intake account)) = [[0]] from profile3 _ rfl rfl]
    rfl
  rw [h, SelectionBenefitUnrealised.Example.shape]
  exact SelectionBenefitRequired.Example.shape

theorem pairs3 : (pairs m).map (fun z => (z.1.val,z.2)) = [(0,1)] := by
  have n : (cs account).length = 1 := by simpa using congrArg List.length shape
  have h : ∀ i, bestTied m i = [1] := by
    intro i
    have p := congrFun (SelectionRunRecord.Example.polEq account shape) i
    have hs : survivors m i = [⟨1,1⟩] := by
      unfold survivors
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    have k : lastKey m i = fun _ _ => True := by
      unfold lastKey
      rw [show m.policies i = SelectionBenefitScore.policy from p]
      rfl
    simp [bestTied,hs,k,Finset.sort_singleton]
  simp only [pairs,h, List.map_flatMap, List.map_cons, List.map_nil]
  change (List.finRange (cs account).length).flatMap (fun i => [(i.val,1)]) = _
  rw [n]
  rfl

theorem cost3 : work m (code account) = 39 := by
  have h : (pairs m).length = 1 := by simpa using congrArg List.length pairs3
  rw [SelectionRunRecord.Example.workEq, work, h]
  have hw : SelectionBoundedChoice.work SelectionFieldReading.Example.code m.facts m.field = 24 := by
    unfold SelectionBoundedChoice.work SelectionCandidateReading.work
    have hc := profile3 SelectionFieldReading.Example.code rfl rfl
    rw [SelectionCandidateReading.constructionWork, hc]
    rw [SelectionCandidateReading.rows, SelectionCandidateReading.raw, hc]
    rw [show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
    exact (by rw [show m.field.length = 1 from rfl]; decide +kernel)
  rw [hw, show SelectionBudget.longest SelectionFieldReading.Example.code = 2 by decide +kernel]
  decide +kernel

theorem score3 (j : Fin (N m)) : SelectionCascadeTrial.score y j =
    some (.ok (SelectionFeasibility.focusScore (3/5))) := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  dsimp only
  rw [show m.policies ((pairs m).get j).1 = SelectionBenefitScore.policy from p, (Prod.mk.inj h).2]
  change SelectionFeasibility.score SelectionFeasibility.preference
    (SelectionFeasibility.fromSave (V := Unit) none).val (SelectionR1.belowMass R1ThreeAxesWitness.uniform)
    .focused true 1 = _
  rw [SelectionFeasibility.noSave,SelectionMissionReading.priorQ]
  exact SelectionFeasibility.focusValue _ (by norm_num) (by norm_num)

def used : RunRecord → Option SelectionDraw.Draw
  | .finished _ _ _ _ rec => SelectionExpandedExplanation.used rec.outcome
  | _ => none

theorem result3 : (selected (run raw) = some 1 ∧ used (run raw) = none) ∧
    SelectionRunRecord.stop raw account = .ok stop := by
  classical
  have hs : SelectionRunRecord.stop raw account = .ok stop :=
    (SelectionFeasibility.stops _).1
  have runEq := (finishValid raw account disposed3 (by decide +kernel) hs).1
  refine ⟨?_,hs⟩
  have chosen : SelectionExpandedExplanation.chosen (liveRun m (code account) temp none 39) = some 1 ∧
      SelectionExpandedExplanation.used (liveRun m (code account) temp none 39) = none := by
    rw [sameWithin _ _ _ _ _ cost3.le hs]
    have n : N m = 1 := by simpa using congrArg List.length pairs3
    letI : NeZero (N m) := ⟨by omega⟩
    let j : Fin (N m) := ⟨0, by omega⟩
    have one (i : Fin (N m)) : i = j := by apply Fin.ext; change i.val = 0; omega
    have ok : SelectionCascadeTrial.Admitted y := fun i => ⟨_,score3 i⟩
    have win : SelectionDecision.eligible y stop j :=
      ⟨by rw [forced]; rfl, _, score3 j, SelectionFeasibility.focusWins _ le_rfl (by norm_num)⟩
    have tie : SelectionDecision.tied y (keys m) ok (DarkTower.AIF.Habit.uniform _) temp stop =
        {SelectionDecision.key y (keys m) j} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩
      · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,win,
          fun i _ => by rw [one i]⟩,rfl⟩
      · intro k hk
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        rw [one i]
    rw [SelectionDecision.run, dif_neg (show N m ≠ 0 by omega), dif_pos ok, SelectionDecision.decide,
      if_neg (show y.field ≠ [] from List.cons_ne_nil _ _),
      if_neg (not_not.mpr (show ∃ i, SelectionDecision.eligible y stop i from ⟨j,win⟩)), tie]
    simp [SelectionDecision.drawAt,receipt,SelectionExpandedExplanation.chosen,SelectionExpandedExplanation.used,SelectionDecision.key,forced]
    have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) (List.get_mem (pairs m) j)
    rw [pairs3, List.mem_singleton] at h
    exact (Prod.mk.inj h).2
  rw [runEq]
  exact chosen

def fixtureView (id : String) : LifecycleClick.View :=
  LifecycleClick.seen ⟨id,⟨pin,pin.sha256,"receipt"⟩,.none,by decide⟩
def input3 (st : Store) : ClickInput := ⟨raw, fun _ => ⟨pin,pin.sha256,"receipt"⟩, st,fixtureView,fun _ => (),fun _ => none,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none⟩
def x := fromRow a ((input3 (fun _ => none)).text "a") (by decide)
def q := "The checker rejects empty names and accepts x"
def v₀ := LifecycleClick.fitReply x q
def v₁ : Verdict := LifecycleClick.proposal x q .adequate
def v₂ : Verdict := .fill q (LifecycleClick.evidence .passingWitness)
def i₁ := input3 (fun _ => none)
def i₂ := input3 (Function.update i₁.saved "a" (some (LifecycleClick.first x q)))
def i₃ := input3 (Function.update i₂.saved "a" (some (LifecycleClick.second x q)))
def replies : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => v₂

theorem solePickAt {z : ℝ} (r : Raw) (h : dispose r = .ok account) (hc : failure r account = none)
    (hs : SelectionRunRecord.stop r account = .ok z)
    (budget : work (menu r account) (code account) ≤ r.budget)
    (pairs : (SelectionSurvivors.pairs (menu r account)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (g : ℝ) (scores : ∀ i, SelectionCascadeTrial.score (expand (menu r account)) i = some (.ok g)) :
    selected (run r) = if g < z then some 1 else none := by
  have n : N (menu r account) = 1 := by simpa using congrArg List.length pairs
  have ev := SelectionRunRecord.FeasibilityExample.outcomeAt r account h hc hs budget
    (List.cons_ne_nil _ _) (by omega) (fun _ => g) scores
  let j : Fin (N (menu r account)) := ⟨0,by omega⟩
  rcases ev with ⟨lo,eq⟩ | ⟨i,lt,_,_,eq⟩ | ⟨i,k,ne,_⟩
  · rw [eq,if_neg (lo j).not_gt]
  · have e := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2))
      (List.get_mem (SelectionSurvivors.pairs (menu r account)) i)
    rw [pairs,List.mem_singleton] at e
    rw [eq,if_pos lt,SelectionRunRecord.FeasibilityExample.atPair,(Prod.mk.inj e).2]
  · exact (ne (Fin.ext (by have a := i.isLt; have b := k.isLt; omega))).elim

theorem solePick (r : Raw) (h : dispose r = .ok account) (hc : failure r account = none)
    (pref : r.C = SelectionFeasibility.preference)
    (budget : work (menu r account) (code account) ≤ r.budget)
    (pairs : (SelectionSurvivors.pairs (menu r account)).map (fun z => (z.1.val,z.2)) = [(0,1)])
    (g : ℝ) (scores : ∀ i, SelectionCascadeTrial.score (expand (menu r account)) i = some (.ok g)) :
    selected (run r) = if g < SelectionFeasibility.stop then some 1 else none := by
  exact solePickAt r h hc (by rw [SelectionRunRecord.stop,pref]; exact (SelectionFeasibility.stops _).1)
    budget pairs g scores

def pendingRaw := {raw with pending := (· == "a")}

theorem pendingScore (p : SelectionLumped.Chance) (j : Fin (N m)) :
    SelectionCascadeTrial.score (expand (menu {pendingRaw with feasible := fun _ => p} account)) j =
      SelectionFeasibility.score SelectionFeasibility.preference p.val (5/7) .focused true 1 := by
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3, List.mem_singleton] at h
  have pol := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  dsimp only
  let n := menu {pendingRaw with feasible := fun _ => p} account
  rw [show n.policies ((pairs n).get j).1 = SelectionBenefitScore.policy from pol,show ((pairs n).get j).2 = 1 from (Prod.mk.inj h).2]
  have read : n.reading ("a",.inl "x") = some (DarkTower.AIF.SlowUpdate.update R1ThreeAxesWitness.uniform
      R1ThreeAxesWitness.pendingReading [true] (by rw [R1ThreeAxesWitness.evid_pending]; norm_num)) :=
    SelectionMissionEvidence.singlePending _ _ _ _ _ (show obs pendingRaw "a" = [true] by decide +kernel) rfl rfl
  change SelectionLumped.evaluate _ ((n.reading ("a",.inl "x")).bind fun v =>
    SelectionLumped.shape SelectionBenefitScore.policy {SelectionToken.ready} .focused (SelectionR1.belowMass v)) p.val = _
  rw [read,Option.bind_some,SelectionMissionReading.pendingQ]
  rfl

theorem typedSelected : selected (run pendingRaw) = some 1 := by
  have h := solePick pendingRaw disposed3 (by decide +kernel) rfl cost3.le pairs3
    (SelectionFeasibility.focusScore (5/7)) (by
      intro i
      change SelectionCascadeTrial.score (expand (menu {pendingRaw with feasible := fun _ => SelectionFeasibility.fromSave (V := Unit) none} account)) i = _
      rw [pendingScore,SelectionFeasibility.noSave]
      exact SelectionFeasibility.focusValue _ (by norm_num) (by norm_num))
  rw [h,if_pos (SelectionFeasibility.focusWins _ (by norm_num) le_rfl)]

theorem found3 (st : Store) (fed : (input3 st).fed = raw) : lookup (input3 st) 1 = some a := by
  simp [lookup, fed, disposed3]
  rfl

theorem handoff (st : Store) (fed : (input3 st).fed = raw) (z : Saved) (h : LifecycleClick.resume x (st "a") = z)
    (id : z.mission.entry.id = "a") :
    decide (input3 st) = .work (run raw) 1 a x z (fixtureView "a") (plan z (fixtureView "a") []) := by
  unfold decide
  dsimp only
  simp only [fed, result3.1.1, found3 _ fed]
  dsimp only [input3]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  change (if (LifecycleClick.resume x (st "a")).mission.entry.id ≠ "a" then _
    else Decision.work (run raw) 1 a x (LifecycleClick.resume x (st "a"))
      (fixtureView "a") (plan (LifecycleClick.resume x (st "a")) (fixtureView "a") [])) = _
  rw [h, id]
  simp

def fitStep := step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀
def typeStep := step (LifecycleClick.fitted x q) (LifecycleClick.seen x)
  (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁

theorem firstSteps : fitStep.after = LifecycleClick.fitted x q ∧ typeStep.after = LifecycleClick.first x q := by
  constructor
  · rw [LifecycleClick.fitted,LifecycleClick.click,(LifecycleClick.run_two x q).1.1]; rfl
  · rw [LifecycleClick.first,LifecycleClick.click,(LifecycleClick.typedChoice x q).1]; rfl

theorem freshFit : plan (LifecycleClick.resume x none) (LifecycleClick.seen x) [] =
    .act (.fitRow "initial") [] [] := freshPlan x () _

theorem typeFitAtFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) : plan {LifecycleClick.fitted x q with current := cost} (LifecycleClick.seen x) [LifecycleClick.pattern x] =
    .act (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) [] [] := by
  let p := LifecycleClick.pattern x
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note p q) .fits (some ∅)]
  rw [LifecycleClick.fittedOne]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (LifecycleClick.seen x) ({LifecycleClick.state x .untyped (1/2) l with current := cost}) "initial" p q :=
    ⟨⟨rfl,rfl,by simp [p,LifecycleClick.seen,LifecycleClick.keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,LifecycleClick.state,l]⟩
  apply typePlan _ _ _ p ?_ _ (by simp [p]) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,LifecycleStart.row x,ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,l])
  · exact LifecycleClick.freshOpen x ()
  have one : LifecycleClick.offer (LifecycleClick.seen x) ({LifecycleClick.state x .untyped (1/2) l with current := cost})
      (LifecycleStart.row x) = [.typeHole "initial" (LifecycleClick.key p)] := by
    have one := LifecycleClick.lastFit (LifecycleClick.seen x) (s := {LifecycleClick.state x .untyped (1/2) l with current := cost})
      (r := LifecycleStart.row x) (p := p) (q := q) named ok [] rfl (by simp)
    have full := LifecycleClick.fullFit _ (s := {LifecycleClick.state x .untyped (1/2) l with current := cost})
      (r := LifecycleStart.row x) named ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
    rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)

theorem attemptWhen (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (win : LifecycleClick.liveWins cost (1/2)) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] := by
  rw [(LifecycleClick.run_two x q).2.1]
  apply fillWhen _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start])
  · exact by simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]; exact Finset.pair_comm _ _
  · exact win
  · exact oneFactPlan _ _ "initial" (by simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
    LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]; exact Finset.pair_comm _ _) (by
      simp [LifecycleClick.state,LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleStart.row,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]) (by simp [LifecycleClick.state])

theorem attemptFitAtFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (base : (cost.getD LifecyclePreferenceTable.startReadout).learned = none) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] :=
  attemptWhen x cost ps (LifecycleClick.liveHalf _ base)

theorem typeFitAt (cost : Option LifecyclePreferenceTable.Readout) :
    plan {LifecycleClick.fitted x q with current := cost} (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act typeStep.action [] [] := typeFitAtFor x cost

theorem attemptFitAt (cost : Option LifecyclePreferenceTable.Readout) (ps : Supply Unit)
    (base : (cost.getD LifecyclePreferenceTable.startReadout).learned = none) :
    plan {LifecycleClick.first x q with current := cost} (LifecycleClick.seen x) ps =
      .act (.attemptFill "initial") [] [] := attemptFitAtFor x cost ps base

theorem typeFit : plan (LifecycleClick.fitted x q) (LifecycleClick.seen x) [LifecycleClick.pattern x] =
    .act typeStep.action [] [] := by
  have h := typeFitAt none
  rw [show {LifecycleClick.fitted x q with current := none} = LifecycleClick.fitted x q from persistedEq _ (currentFitted _ _)] at h
  exact h

theorem attemptFit (ps : Supply Unit) :
    plan (LifecycleClick.first x q) (LifecycleClick.seen x) ps = .act (.attemptFill "initial") [] [] :=
  by
    have h := attemptFitAt none ps rfl
    rw [show {LifecycleClick.first x q with current := none} = LifecycleClick.first x q from persistedEq _ (currentFirst _ _)] at h
    exact h

theorem firstPair (v : Reply) (f : v (LifecycleClick.resume x none) (LifecycleClick.seen x) fitStep.action = v₀)
    (answer : Verdict) (t : v (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action = answer) :
    let second := step (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action answer
    click i₁ v = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (let z := drive v 2 second.after (LifecycleClick.seen x)
        (extend [LifecycleClick.pattern x] (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action answer)
       {z with moves := fitStep :: second :: z.moves, ending := z.ending.advance.advance, listIssue := some .noList}) := by
  rw [click,i₁,handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,freshFit]
  change v (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") = v₀ at f
  change v (LifecycleClick.fitted x q) (LifecycleClick.seen x)
    (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) = answer at t
  dsimp only
  simp only [show plannedLength = 4 from rfl,drive,performed,show (input3 (fun _ => none)).fuel = none from rfl,freshFit,f,t,show (input3 (fun _ => none)).frame = none from rfl,
    show step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ = fitStep from rfl,
    firstSteps.1,show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.resume x none)
      (.fitRow "initial") v₀).2 = LifecycleClick.seen x from rfl,
    show extend [] (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ =
      [LifecycleClick.pattern x] from rfl,typeFit,show typeStep.action =
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) from rfl ]
  rfl

theorem firstMoves (v : Reply) (f : v (LifecycleClick.resume x none) (LifecycleClick.seen x) fitStep.action = v₀)
    (t : v (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action = v₁) :
    click i₁ v = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (let z := drive v 2 (LifecycleClick.first x q) (LifecycleClick.seen x) [LifecycleClick.pattern x]
       {z with moves := fitStep :: typeStep :: z.moves, ending := z.ending.advance.advance, listIssue := some .noList}) := by
  have h := firstPair v f v₁ t
  dsimp only at h
  rw [show step (LifecycleClick.fitted x q) (LifecycleClick.seen x) typeStep.action v₁ = typeStep from rfl,
    firstSteps.2,show extend [LifecycleClick.pattern x] (LifecycleClick.fitted x q) (LifecycleClick.seen x)
      typeStep.action v₁ = [LifecycleClick.pattern x] from rfl] at h
  exact h

theorem fixture_click1 :
    click i₁ replies = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList,[LifecycleClick.pattern x],none,none⟩ ∧
    storeAt i₁.saved (click i₁ replies) 2 = i₂.saved ∧ store' i₁ replies = i₃.saved := by
  have t := LifecycleClick.run_two x q
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂).after =
        LifecycleClick.second x q := by rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  have eq : click i₁ replies = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂],
       LifecycleClick.second x q, LifecycleClick.seen x, .delivered,some .noList,[LifecycleClick.pattern x],none,none⟩ := by
    rw [firstMoves replies rfl rfl]
    simp only [drive,performed,attemptFit,replies,finish,
      show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.first x q) (.attemptFill "initial") v₂).2 = LifecycleClick.seen x from rfl,
      show extend [LifecycleClick.pattern x] (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") v₂ = [LifecycleClick.pattern x] from rfl,
      show plan (LifecycleClick.second x q) (LifecycleClick.seen x) [LifecycleClick.pattern x] = .heldAlready from
        SituatedMove.held _ _ _ _ t.2.2.2.2.2.2]
    rfl
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    simp [storeAt,closeStore,saveMoves,firstSteps.2,i₂,input3]
  · rw [store',eq]
    simp [storeAt,closeStore,saveMoves,show plannedLength = 4 from rfl,finish,i₃,i₂,input3]

theorem fixture_click2 : i₂.saved "a" = some (LifecycleClick.first x q) ∧
    i₃.saved "a" = some (LifecycleClick.second x q) := by
  simp [i₂,i₃,input3]

/-- At the next selection the saved delivery removes this mission. -/
theorem fixture_click3 (v : Reply) (h : selected (run i₃.fed) = none) :
    click i₃ v = .noMission (run i₃.fed) ∧ store' i₃ v = i₃.saved := noMission _ _ h

def bad : Verdict := .fill q (LifecycleClick.evidence .recordedMismatch)
def misses : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => bad
def tried := LifecycleClick.click (LifecycleClick.seen x) (LifecycleClick.first x q) bad

@[simp] theorem triedCurrent : tried.current = none := by rw [tried,LifecycleClick.click,applyCurrent,currentFirst]

def reason : LifecycleClick.ReturnReasons := [("initial",[.notBetter])]

theorem failedPlan (ps : Supply Unit) : plan tried (LifecycleClick.seen x) ps = .returned reason := by
  have fail := SituatedMove.Example.failed x q (show 2 ≤ plannedLength by decide)
  have menu : LifecycleClick.actions (LifecycleClick.seen x) tried = {.attemptFill "initial",.stop} := by
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    exact SituatedMove.Example.typedMenu _ _ _ _
  have none : names (LifecycleClick.seen x) tried = [] := by
    cases h : names (LifecycleClick.seen x) tried with
    | nil => rfl
    | cons k ks =>
      have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
      rcases k with ⟨id,k⟩
      simp [menu] at m
  change plan tried (LifecycleClick.seen x) [LifecycleClick.pattern x] = .returned reason at fail
  unfold plan SituatedReplan.compare decideMove at fail ⊢
  simp only [SituatedMove.catalogue,none,SituatedMove.scan] at fail ⊢
  exact fail

theorem failedRun :
    click i₁ misses = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad],
       tried, LifecycleClick.seen x, .returned reason,some .noList,[LifecycleClick.pattern x],none,none⟩ ∧
    LifecycleClick.prior tried (.attemptFill "initial") = 1/10 ∧
    plan tried (LifecycleClick.seen x) [] = .returned reason := by
  have t := LifecycleClick.run_two x q
  have fail := LifecycleClick.run_failed_fill x q
  have again : LifecycleClick.delivered tried = false := by
    rw [tried,bad,fail.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  have finish : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried := by rw [tried,LifecycleClick.click,t.2.2.2.2.1.1]; rfl
  refine ⟨?_,by rw [tried,bad,fail.1]; rfl,failedPlan _⟩
  rw [firstMoves misses rfl rfl]
  simp only [drive,performed,attemptFit,misses,finish,failedPlan,
    show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.first x q) (.attemptFill "initial") bad).2 = LifecycleClick.seen x from rfl,
    show extend [LifecycleClick.pattern x] (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad = [LifecycleClick.pattern x] from rfl]
  rfl

def atSave (s : Saved) := input3 (Function.update i₁.saved "a" (some s))

theorem stoppedAt (s : Saved) (fed : (atSave s).fed = raw) (id : s.mission.entry.id = "a") (v : Reply)
    (same : LifecycleClick.refresh x s = s)
    (ds : LifecycleClick.ReturnReasons) (h : plan s (fixtureView "a") [] = .returned ds) :
    click (atSave s) v = .work (run raw) "a" (.returned ds)
      ⟨[],s,fixtureView "a",.returned ds,some .noList,[],none,none⟩ ∧
    store' (atSave s) v "a" = some (persisted (LifecycleClick.appendReturn s ds false)) := by
  have eq : click (atSave s) v = .work (run raw) "a" (.returned ds)
      ⟨[],s,fixtureView "a",.returned ds,some .noList,[],none,none⟩ := by
    rw [click,atSave,handoff _ fed s (by rw [Function.update_self]; exact same) id,complete,h]
    simp only [show plannedLength = 4 from rfl,drive,show (input3 (Function.update i₁.saved "a" (some s))).fuel = none from rfl,h]
    rfl
  exact ⟨eq,by rw [store',eq]; rfl⟩

theorem repeatedReturn :
    let s := LifecycleClick.appendReturn tried reason true
    store' i₁ misses "a" = some s ∧
    plan s (fixtureView "a") [] = .returned reason := by
  refine ⟨?_,(returnPlan tried _ _ _ _).trans (failedPlan _)⟩
  rw [store',failedRun.1]
  have result : (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).heldResult = true := by
    unfold MoveOn.heldResult
    rw [show (step (LifecycleClick.first x q) (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      tried by rw [tried,LifecycleClick.click,(LifecycleClick.run_two x q).2.2.2.2.1.1]; rfl]
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    rfl
  simp [storeAt,closeStore,TraceOn.saved,plannedLength,result,show fitStep.heldResult = false from rfl,
    show typeStep.heldResult = false from rfl]

namespace Measured
open LifecycleCostLearning (Measurement Receipt Kind Table)

def read (fill wait : Measurement) : Frame Unit := fun _ _ a =>
  match a with
  | .fitRow _ => ("fit",.whole .medium)
  | .typeHole .. => ("type",.whole .high)
  | .attemptFill _ => ("attempt",fill)
  | _ => ("return",wait)

def input (fill wait : Measurement) := {i₁ with frame := some (read fill wait)}
def fitCost := LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩
def typeCost := LifecycleCostLearning.update fitCost ⟨"type",.typeHole,.whole .high⟩
def attemptCost (fill : Measurement) := LifecycleCostLearning.update typeCost ⟨"attempt",.attemptFill,fill⟩
def secondState := afterReceipt (LifecycleClick.fitted x q) fitCost
def thirdState := afterReceipt (LifecycleClick.first x q) typeCost

def failedTrace (fill wait : Measurement) : Trace :=
  let work := step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad
  let receipt : Receipt := ⟨"attempt",.attemptFill,fill⟩
  ⟨[{fitStep with receipt := some ⟨"fit",.fitRow,.whole .medium⟩},
     {typeStep with before := secondState,after := {LifecycleClick.first x q with current := secondState.current},receipt := some ⟨"type",.typeHole,.whole .high⟩},
     {work with receipt := some receipt}],
   (if receipt.level.isNone then {tried with current := thirdState.current}
    else afterReceipt tried (attemptCost fill)), LifecycleClick.seen x,
   if receipt.level.isNone then .unmeasured fill else .returned reason,
   some .noList,[LifecycleClick.pattern x],
   if receipt.level.isNone then none else some ⟨"return",.stop,wait⟩,none⟩

theorem typeStepFor (x : StartInput) (cost : Option LifecyclePreferenceTable.Readout) :
    let start := {LifecycleClick.fitted x q with current := cost}
    (step start (LifecycleClick.seen x) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)))
      (LifecycleClick.proposal x q .adequate)).after = {LifecycleClick.first x q with current := start.current} := by
  intro start
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note (LifecycleClick.pattern x) q) .fits (some ∅)]
  let u := {LifecycleClick.state x .untyped (1/2) l with current := start.current}
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (LifecycleClick.seen x) u "initial" (LifecycleClick.pattern x) q :=
    ⟨⟨rfl,rfl,by simp [LifecycleClick.seen,LifecycleClick.keys]⟩,
      ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [u,LifecycleClick.refused,LifecycleClick.state,l]⟩
  have h : start = u := by unfold start u; rw [LifecycleClick.fittedOne]
  unfold step SituatedMove.step
  rw [h, (LifecycleClick.run_two x q).2.1,LifecycleClick.proposal]
  have wr := LifecycleClick.applyTyping (LifecycleClick.seen x) (s := u) (p := LifecycleClick.pattern x) (r := LifecycleStart.row x) q "adequacy-review" .adequate named ok (LifecycleClick.oneComparison ok)
  dsimp only at wr
  change LifecycleClick.apply (LifecycleClick.seen x) u (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) (.typing (LifecycleClick.pattern x) q "adequacy-review" .adequate) = _ at wr
  rw [wr]
  rfl

theorem measuredRun (fill wait : Measurement) :
    click (input fill wait) misses = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (failedTrace fill wait) := by
  have t := LifecycleClick.run_two x q
  have finish : (step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad).after =
      {tried with current := thirdState.current} := by
    unfold thirdState afterReceipt step SituatedMove.step
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,t.2.1]
    simp [LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill]
    norm_num [LifecycleTurn.Examples.instrument]
  let one := LifecyclePreferenceTable.observe LifecyclePreferenceTable.initial
    (some ⟨"fit",.fitRow,.whole .medium⟩) false false none
  let two := LifecyclePreferenceTable.observe one (some ⟨"type",.typeHole,.whole .high⟩) false false none
  have onFit : ({fitStep with after := LifecycleClick.fitted x q, receipt := some ⟨"fit",.fitRow,.whole .medium⟩} : Move).learn
      LifecyclePreferenceTable.initial = one := rfl
  have onType : ({typeStep with action := .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)), before := secondState,after := {LifecycleClick.first x q with current := secondState.current}, receipt := some ⟨"type",.typeHole,.whole .high⟩} : Move).learn one = two := rfl
  have typed : plan secondState (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act typeStep.action [] [] := typeFitAt _
  have triedPlan : plan thirdState (LifecycleClick.seen x) [LifecycleClick.pattern x] =
      .act (.attemptFill "initial") [] [] := attemptFitAt _ _ rfl
  have next (level : LifecycleTurn.CostBucket) :
      plan (afterReceipt tried (attemptCost (.whole level))) (LifecycleClick.seen x) [LifecycleClick.pattern x] =
        .returned reason := by
    unfold afterReceipt
    rw [tried,bad,(LifecycleClick.run_failed_fill x q).1]
    apply SituatedMove.Example.lowPlanAt
    · exact LifecycleCostLearning.Example.retryBelow (attemptCost (.whole level))
        (by unfold attemptCost typeCost fitCost; simp [LifecycleCostLearning.update,LifecycleCostLearning.add,LifecycleCostLearning.forecast,LifecycleCostLearning.initial])
    · rfl
    · simp [LifecycleClick.state,LifecycleClick.workerHistory,LifecycleClick.reported,LifecycleStart.row,LifecycleStart.start,
        LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  rw [click,show decide (input fill wait) = decide i₁ from rfl, i₁,
    handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
    show fixtureView "a" = LifecycleClick.seen x from rfl,freshFit]
  simp only [show plannedLength = 4 from rfl,drive,performed,show (input fill wait).fuel = none from rfl,freshFit,misses,show (input fill wait).frame = some (read fill wait) from rfl,measure,Option.bind_some,column,Option.map_some,Option.elim_some,Option.any_some,Receipt.level,Option.isNone_some,if_false,Bool.false_eq_true,show read fill wait (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") = ("fit",.whole .medium) from rfl,
    show step (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ = fitStep from rfl,
    firstSteps.1,show (SituatedMove.step (LifecycleClick.seen x) (LifecycleClick.resume x none)
      (.fitRow "initial") v₀).2 = LifecycleClick.seen x from rfl,
    show extend [] (LifecycleClick.resume x none) (LifecycleClick.seen x) (.fitRow "initial") v₀ =
      [LifecycleClick.pattern x] from rfl,show (input fill wait).costs = LifecycleCostLearning.initial from rfl,
    show (input fill wait).preferences = LifecyclePreferenceTable.initial from rfl,onFit,show afterReceipt (LifecycleClick.fitted x q) (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) one = secondState from rfl,typed,show typeStep.action =
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x)) from rfl,
    show step secondState (LifecycleClick.seen x) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁ = {typeStep with before := secondState,after := {LifecycleClick.first x q with current := secondState.current}} from by
      have h := typeStepFor x secondState.current
      dsimp only at h
      exact congrArg (fun t => {typeStep with before := secondState,after := t}) h,
    show (SituatedMove.step (LifecycleClick.seen x) secondState
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁).2 =
        LifecycleClick.seen x from rfl,show read fill wait secondState (LifecycleClick.seen x)
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) = ("type",.whole .high) from rfl,
    show extend [LifecycleClick.pattern x] secondState (LifecycleClick.seen x)
      (.typeHole "initial" (LifecycleClick.key (LifecycleClick.pattern x))) v₁ = [LifecycleClick.pattern x] from rfl,onType]
  rw [show afterReceipt {LifecycleClick.first x q with current := secondState.current} (LifecycleCostLearning.update (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) ⟨"type",.typeHole,.whole .high⟩) two = thirdState from rfl,show plan thirdState (LifecycleClick.seen x) [LifecycleClick.pattern x] = .act (.attemptFill "initial") [] [] from triedPlan]
  simp only [Option.map_some,Option.elim_some,Option.any_some,show read fill wait thirdState (LifecycleClick.seen x) (.attemptFill "initial") = ("attempt",fill) from rfl,finish,
    show (SituatedMove.step (LifecycleClick.seen x) thirdState (.attemptFill "initial") bad).2 =
      LifecycleClick.seen x from rfl,
    show extend [LifecycleClick.pattern x] thirdState (LifecycleClick.seen x)
      (.attemptFill "initial") bad = [LifecycleClick.pattern x] from rfl]
  cases fill <;> simp only [Option.isNone_some,Option.isNone_none,Bool.false_eq_true,if_false,if_true]
  case whole k =>
    have onAttempt : ({step thirdState (LifecycleClick.seen x) (.attemptFill "initial") bad with after := {tried with current := thirdState.current}, receipt := some ⟨"attempt",.attemptFill,.whole k⟩} : Move).learn two =
          LifecyclePreferenceTable.observe two (some ⟨"attempt",.attemptFill,.whole k⟩) true false
            (some (some .recordedMismatch,k)) := by
      unfold MoveOn.learn MoveOn.outcome
      rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,thirdState,(LifecycleClick.run_two x q).2.1]
      rfl
    rw [onAttempt]
    rw [show afterReceipt {tried with current := thirdState.current} (LifecycleCostLearning.update (LifecycleCostLearning.update (LifecycleCostLearning.update LifecycleCostLearning.initial ⟨"fit",.fitRow,.whole .medium⟩) ⟨"type",.typeHole,.whole .high⟩) ⟨"attempt",.attemptFill,.whole k⟩)
      (LifecyclePreferenceTable.observe two (some ⟨"attempt",.attemptFill,.whole k⟩) true false
        (some (some .recordedMismatch,k))) = afterReceipt tried (attemptCost (.whole k)) from by
          simp [afterReceipt,LifecyclePreferenceTable.project,LifecyclePreferenceTable.observe,
            LifecyclePreferenceTable.initial,LifecycleGuardedPreference.ready,LifecycleGuardedPreference.update,
            two,one,Receipt.level,attemptCost,typeCost,fitCost],next k]
    simp only [failedTrace,Ending.advance,show a.id = "a" from rfl,Receipt.level,Option.isNone_some,Bool.false_eq_true,if_false,firstSteps.1,finish]
    rfl
  all_goals simp [input,failedTrace,Receipt.level,Ending.advance,show a.id = "a" from rfl]
  all_goals repeat' first | exact firstSteps.1.symm | exact firstSteps.2.symm | exact finish.symm | constructor

/-- The frame's missing jobs survive in both the receipt and the reason
for the cut. In particular two lists cannot give the same cost issue. -/
theorem partialIssue (jobs : List String) :
    let t := failedTrace (.incomplete .medium jobs) (.whole .low)
    t.receipts[2]? = some ⟨"attempt",.attemptFill,.incomplete .medium jobs⟩ ∧
    t.costIssue = some (.incomplete .medium jobs) := ⟨rfl,rfl⟩

theorem interruption :
    store' (input (.unknown ["worker"]) (.whole .low)) misses "a" = some tried ∧
    (carryTo (input (.unknown ["worker"]) (.whole .low)) misses none).costs.unknown = 1 ∧
    store' (input (.incomplete .medium ["judge"]) (.whole .low)) misses "a" = some tried ∧
    (carryTo (input (.incomplete .medium ["judge"]) (.whole .low)) misses none).costs.partialCount = 1 := by
  simp only [store',carryTo,machineAt,measuredRun]
  simp [storeAt,closeStore,saveMoves,costAt,TraceOn.receiptsAt,failedTrace,Receipt.level,plannedLength,input,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,show i₁.costs = LifecycleCostLearning.initial from rfl]
  unfold thirdState afterReceipt step SituatedMove.step
  rw [tried,bad,(LifecycleClick.run_failed_fill x q).1,(LifecycleClick.run_two x q).2.1]
  simp [persisted,LifecycleClick.apply,LifecycleClick.state,LifecycleStart.row,LifecycleClick.canFill,
    LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.evidence,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
    LifecycleClick.update,LifecycleSplit.repeatedRevision,LifecycleClick.seenFill]
  norm_num [LifecycleTurn.Examples.instrument]

theorem waiting :
    (carryTo (input (.whole .high) (.whole .low)) misses none).costs.counts.conc .low .stop =
      LifecycleCostLearning.seed.conc .low .stop + 1 ∧
    (carryTo (input (.whole .high) (.unknown ["wait"])) misses none).costs.unknown = 1 ∧
    (failedTrace (.whole .high) (.unknown ["wait"])).costIssue = some (.unknown ["wait"]) := by
  simp only [carryTo,machineAt,measuredRun]
  simp [costAt,TraceOn.receiptsAt,TraceOn.costIssue,failedTrace,plannedLength,input,LifecycleCostLearning.carry,LifecycleCostLearning.update,LifecycleCostLearning.initial,Receipt.level,LifecycleCostLearning.add,show i₁.costs = LifecycleCostLearning.initial from rfl]

open LifecycleCostLearning (extra forecast)
open LifecycleCostLearning.Example (charged high after ten)
open LifecycleFirstStep.Defaults (provisional)

theorem prices (ids : List String) (n : ℕ)
    (h : ∀ k : LifecycleTurn.CostBucket,
      (LifecycleCostLearning.fresh ∅ (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    let s := afterReceipt (LifecycleClick.first x q) (after ids)
    let m : Finset Action := {.attemptFill "initial",.stop}
    LifecycleClick.holeScore s m ⟨.attemptFill "initial",by exact Finset.mem_insert_self _ _⟩ =
      ↑(LifecycleFirstStep.typeG + ((5/21 + n) / (10+n)) * Real.log 2) ∧
    LifecycleClick.holeScore s m ⟨.stop,by exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      ↑(LifecycleFirstStep.stopG + Real.log 2 / 42) := by
  have shift := charged ids n h
  have both := LifecycleCostLearning.Example.scores (after ids)
  rw [shift.1] at both
  rw [shift.2] at both
  have same : LifecycleClick.prior (afterReceipt (LifecycleClick.first x q) (after ids)) (.attemptFill "initial") = 1/2 := by
    rw [(LifecycleClick.run_two x q).2.1]; rfl
  dsimp only [LifecycleClick.holeScore]
  rw [same]
  exact ⟨both.1,both.2.2⟩

def priced (ids : List String) (n : ℕ) :=
  let s := afterReceipt (LifecycleClick.first x q) (after ids)
  let m : Finset Action := {.attemptFill "initial",.stop}
  LifecycleClick.holeScore s m ⟨.attemptFill "initial",Finset.mem_insert_self _ _⟩ =
    ↑(LifecycleFirstStep.typeG + ((5/21 + n) / (10+n)) * Real.log 2) ∧
  LifecycleClick.holeScore s m ⟨.stop,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
    ↑(LifecycleFirstStep.stopG + Real.log 2 / 42)

theorem starting : priced [] 0 := prices [] 0 (by intro k; cases k <;> decide)
theorem onceHigh : priced ["1"] 1 := prices ["1"] 1 (by intro k; cases k <;> decide)
theorem tenHigh : priced ten 10 := prices ten 10 (by intro k; cases k <;> decide +kernel)

end Measured

namespace WorkerReport
open LifecycleClick (workerHistory prior state seen first pattern note judge Entry)
open LifecycleStart (row)

def answer : Verdict := .notDone "initial" q "worker" "The checker could not start." "worker receipt"
def reply : Reply := fun _ _ a => match a with
  | .fitRow _ => v₀
  | .typeHole .. => v₁
  | _ => answer

def entry : Entry := .notDone "initial" q "worker" "The checker could not start." "worker receipt" (1/2) (1/10) [] (row x).hole.place.reading.contentHash
def attempt := step (first x q) (seen x) (.attemptFill "initial") answer
@[simp] theorem attemptCurrent : attempt.after.current = none := by simp [attempt]
def question := Action.askSplit "initial"
def asked := step attempt.after (seen x) question answer
@[simp] theorem askedCurrent : asked.after.current = none := by simp [asked]
def saved := LifecycleClick.appendPassive asked.after (.lengthReached 4 true true)

theorem report :
    attempt.after = state x (.typed q) (1/10) ((first x q).trail ++ [entry]) ∧
    prior attempt.after (.attemptFill "initial") = 1/10 ∧
    workerHistory attempt.after {row x with hole := {(row x).hole with typing := .typed q}} = [entry] := by
  have eq : attempt.after = state x (.typed q) (1/10) ((first x q).trail ++ [entry]) := by
    unfold attempt
    rw [(LifecycleClick.run_two x q).2.1]
    simp [step,SituatedMove.step,LifecycleClick.apply,answer,entry,state,row,
      LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleStart.start,LifecycleClick.update,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
    norm_num
  rw [eq]
  refine ⟨rfl,rfl,?_⟩
  rw [(LifecycleClick.run_two x q).2.1]
  simp [workerHistory,state,entry,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal]

theorem pending (s : Saved) (eq : s.mission = attempt.after.mission)
    (log : s.trail = attempt.after.trail ∨ s.trail = attempt.after.trail ++
      [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt"),
        .lengthReached 4 true true]) :
    SituatedNextMove.extra (seen x) s = [.inl "initial"] := by
  rw [report.1,(LifecycleClick.run_two x q).2.1] at eq log
  unfold SituatedNextMove.extra
  rw [eq]
  rcases log with l|l <;>
    simp [LifecycleHoleRows.Available,LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,
      LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.canFill,
      LifecycleClick.waitingNeed,LifecycleClick.settled,LifecycleClick.finish,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,Finset.subset_iff,
      state,row,LifecycleStart.start,entry,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal,LifecycleSplit.pending,LifecycleClick.needsWrite,l,question,seen,eq,LifecycleHoleContext.contextOf]

theorem nextPlan (ps : Supply Unit) : plan attempt.after (seen x) ps = .act question [] [] := by
  have menu : LifecycleClick.actions (seen x) attempt.after = {.attemptFill "initial",.stop} := by
    rw [report.1]; exact SituatedMove.Example.typedMenu _ _ _ _
  apply onlySplit _ _ _ (.inl "initial") _ _ _ (pending _ rfl (.inl rfl)) _ trivial
  · have no : names (seen x) attempt.after = [] := by
      cases h : names (seen x) attempt.after with
      | nil => rfl
      | cons k ks =>
        have m := (SituatedMove.needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨i,k⟩
        simp [menu] at m
    rw [SituatedMove.catalogue,no]; rfl
  · rw [report.1]
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
  · ext i
    rw [SituatedHandOver.offered]
    simp [menu]
    intro h
    subst i
    exact fun win => SituatedHandOver.retryOut _ _ (by simp [attempt]) _ report.2.1
      ((SituatedHandOver.offered _ _ _).mpr ⟨by rw [menu]; simp,win⟩)
  · ext i
    rw [SituatedFitRow.offered,menu]
    simp

/-- The scripted caller repeats the worker report instead of answering the new split question. -/
theorem whole :
    click i₁ reply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt,asked],asked.after,seen x,.lengthReached 4,some .noList,[pattern x],none,none⟩ ∧
    storeAt i₁.saved (click i₁ reply) 3 "a" = some attempt.after ∧
    store' i₁ reply "a" = some saved ∧
    (replay "a" [(fitStep.action,v₀),(typeStep.action,v₁),(.attemptFill "initial",answer)]
      i₁.saved (LifecycleClick.resume x none) (seen x)).1 "a" = some attempt.after := by
  have eq : click i₁ reply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      ⟨[fitStep,typeStep,attempt,asked],asked.after,seen x,.lengthReached 4,some .noList,[pattern x],none,none⟩ := by
    rw [firstMoves reply rfl rfl]
    simp only [drive,performed,attemptFit,reply,show step (first x q) (seen x) (.attemptFill "initial") answer = attempt from rfl,
      show (SituatedMove.step (seen x) (first x q) (.attemptFill "initial") answer).2 = seen x from rfl,
      show extend [pattern x] (first x q) (seen x) (.attemptFill "initial") answer = [pattern x] from rfl,
      nextPlan]
    rw [show (match question with | .fitRow _ => v₀ | .typeHole .. => v₁ | _ => answer) = answer from rfl]
    have openRow : LifecycleClick.delivered asked.after = false := by
      rw [show asked.after = {attempt.after with trail := attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")]} from rfl,report.1]
      simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start]
    rw [show step attempt.after (seen x) question answer = asked from rfl,openRow]
    rfl
  rw [eq,store',eq]
  have result : attempt.heldResult = true := by
    unfold MoveOn.heldResult
    rw [report.1]
    simp [state]
    rfl
  have typed : typeStep.typed = true := by
    unfold MoveOn.typed
    rw [firstSteps.2,(LifecycleClick.run_two x q).2.1]
    rfl
  refine ⟨rfl,?_,?_,?_⟩
  · simp [storeAt,closeStore,saveMoves,firstSteps.2,i₁,input3]
  · simp only [storeAt,closeStore,TraceOn.saved,TraceOn.lengthEntry,plannedLength, List.length_cons,List.length_nil,
      List.any_cons,List.any_nil,result,show fitStep.heldResult = false from rfl, show typeStep.heldResult = false from rfl,
      typed, show fitStep.typed = false from rfl, Function.update_self, Bool.or_true,
      Bool.true_or,show 0 + 1 + 1 + 1 + 1 ≤ 4 by decide,if_true]
    have after : asked.after.trail = attempt.after.trail ++ [.rejected question .wrongAction
        (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] := rfl
    have old : previousBare asked.after.trail.reverse = false := by
      rw [after,report.1,(LifecycleClick.run_two x q).2.1]
      rfl
    have firstCreated : fitStep.created = [.fitted (note (pattern x) q) .fits (some ∅)] := by
      change fitStep.after.trail.drop (LifecycleClick.resume x none).trail.length = _
      rw [firstSteps.1,LifecycleClick.fittedOne]
      rfl
    have gone : remaining asked.after (seen x) (.fitted (note (pattern x) q) .fits (some ∅)) = [] := by
      have m : actions (seen x) asked.after = {.attemptFill "initial",.stop} := by
        rw [show asked.after = {attempt.after with trail := attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")]} from rfl,report.1]
        simp [actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
          LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
          Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]
        exact Finset.pair_comm _ _
      rw [remaining]
      split <;> try rfl
      rw [if_neg]
      exact fun h => by simp [m] at h
    simp only [TraceOn.left,old,List.flatMap_cons,List.flatMap_nil,firstCreated,
      show typeStep.created = [] from rfl,show attempt.created = [] from rfl,show asked.created = [] from rfl,
      List.append_nil,gone]
    rw [persistedPassive _ _ askedCurrent]
    rfl
  simp only [replay,List.tail_nil,List.head?_nil,Option.getD_none,resultOf,Bool.false_eq_true,if_false,show (SituatedMove.step (seen x) (LifecycleClick.resume x none) fitStep.action v₀).1 =
      LifecycleClick.fitted x q from firstSteps.1,
    show (SituatedMove.step (seen x) (LifecycleClick.resume x none) fitStep.action v₀).2 = seen x from rfl,
    show (SituatedMove.step (seen x) (LifecycleClick.fitted x q) typeStep.action v₁).1 =
      first x q from firstSteps.2,
    show (SituatedMove.step (seen x) (LifecycleClick.fitted x q) typeStep.action v₁).2 = seen x from rfl,
    Function.update_self, persistedEq _ (currentFirst x q)]
  exact congrArg some (persistedEq attempt.after attemptCurrent)

theorem resumed :
    SituatedNextMove.extra (fixtureView "a") saved = [.inl "initial"] ∧
    workerHistory saved {row x with hole := {(row x).hole with typing := .typed q}} = [entry] := by
  refine ⟨pending _ rfl (.inr ?_),?_⟩
  · unfold saved LifecycleClick.appendPassive
    rw [show asked.after.trail = attempt.after.trail ++ [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] from rfl,List.append_assoc]; rfl
  unfold saved
  rw [LifecycleClick.appendPassive,show asked.after.trail = attempt.after.trail ++
    [.rejected question .wrongAction (.notDone "initial" q "worker" "The checker could not start." "worker receipt")] from rfl]
  rw [report.1,(LifecycleClick.run_two x q).2.1]
  simp [workerHistory,LifecycleClick.answerFor,state,entry,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
    LifecycleFirstFit.proposal]

theorem retryAtHalf :
    let start := state x (.typed q) (9/10) (first x q).trail
    let t := (step start (seen x) (.attemptFill "initial") answer).after
    prior t (.attemptFill "initial") = 1/2 ∧
    plan t (seen x) [] = .act (.attemptFill "initial") [] [] ∧
    workerHistory t {row x with hole := {(row x).hole with typing := .typed q}} =
      [.notDone "initial" q "worker" "The checker could not start." "worker receipt" (9/10) (1/2) [] (row x).hole.place.reading.contentHash] := by
  dsimp only
  have eq : (step (state x (.typed q) (9/10) (first x q).trail) (seen x) (.attemptFill "initial") answer).after =
      state x (.typed q) (1/2) ((first x q).trail ++
        [.notDone "initial" q "worker" "The checker could not start." "worker receipt" (9/10) (1/2) [] (row x).hole.place.reading.contentHash]) := by
    simp [step,SituatedMove.step,LifecycleClick.apply,answer,state,row,(LifecycleClick.run_two x q).2.1,
      LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.writeFill,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleStart.start,LifecycleClick.update,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
    norm_num
  rw [eq]
  refine ⟨rfl,?_,?_⟩
  · refine (reportedPlan _ _ _ "initial" "initial" ?_ (.inl (SituatedMove.Example.typedMenu _ _ _ _)) ?_ ?_ (by simp [SituatedHandOver.free,state,row])).2 ?_
    · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,state,row,LifecycleStart.start]
    · ext i
      rw [SituatedHandOver.offered]
      rw [SituatedMove.Example.typedMenu]
      simp [LifecycleClick.beats,LifecycleClick.prior,state,row]
      rintro rfl; simp
    · rw [(LifecycleClick.run_two x q).2.1]
      simp [SituatedNextMove.extra,LifecycleHoleRows.Available,LifecycleSplit.askNow,LifecycleSplit.canAsk,
        LifecycleSplit.listedAsk,LifecycleClick.workerReady,LifecycleClick.reported,
        LifecycleClick.workerHistory,LifecycleClick.canFill,LifecycleClick.waitingNeed,LifecycleClick.settled,
        LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,judge,LifecycleFirstFit.breadcrumb,
        LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,LifecycleSplit.pending,LifecycleClick.needsWrite,SituatedMove.Example.v,seen,LifecycleHoleContext.contextOf]
    · apply halfChoice _ _ _ _ _ rfl _ rfl
      · simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
          LifecycleHoleContext.Filled,state,row,LifecycleStart.start,LifecycleHoleContext.contextOf]
      · simp [SituatedMissionTrial.wanted,state,row]
      · rfl
  · rw [(LifecycleClick.run_two x q).2.1]
    simp [workerHistory,state,row,judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,
      LifecycleFirstFit.proposal]

end WorkerReport


theorem operatorReturn :
    let s := SituatedMove.Example.operator x
    let ds : LifecycleClick.ReturnReasons := [("initial",[.operator])]
    click (atSave s) replies = .work (run raw) "a" (.returned ds)
      ⟨[],s,fixtureView "a",.returned ds,some .noList,[],none,none⟩ ∧
    store' (atSave s) replies "a" = some (LifecycleClick.appendReturn s ds false) :=
  stoppedAt _ (by simp [atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
    input3,i₁,raw,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
    SituatedMove.Example.operator,SituatedMove.Example.initial,LifecycleClick.resume,LifecycleClick.resumeOn,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start,LifecycleClick.delivered,
    LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff]; constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan]) rfl _ (LifecycleClick.refreshSame _ _ (by simp [SituatedMove.Example.operator,
    SituatedMove.Example.initial,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh,
    LifecycleClick.freshFor,LifecycleStart.row,LifecycleStart.start])) _ (SituatedMove.Example.onlyOperator x (show 2 ≤ plannedLength by decide))

theorem missingFit :
    let s := LifecycleClick.fitted x q
    let k := LifecycleClick.key (LifecycleClick.pattern x)
    click (atSave s) replies = .work (run raw) "a" (.missingPattern "initial" k)
      ⟨[],s,fixtureView "a",.missingPattern "initial" k,some .noList,[],none,none⟩ ∧
    store' (atSave s) replies = (atSave s).saved := by
  let s := LifecycleClick.fitted x q
  have id : s.mission.entry.id = "a" := by rw [show s = _ from LifecycleClick.fittedOne x q]; rfl
  have h : plan s (fixtureView "a") [] = .missingPattern "initial" (LifecycleClick.key (LifecycleClick.pattern x)) :=
    SituatedMove.Example.noPattern x q (show 2 ≤ plannedLength by decide)
  have same : LifecycleClick.refresh x s = s := by
    apply LifecycleClick.refreshSame
    rw [show s = _ from LifecycleClick.fittedOne x q]
    simp [LifecycleClick.state,LifecycleStart.row]
  dsimp only
  have fed : (atSave s).fed = raw := by
    rw [show s = _ from LifecycleClick.fittedOne x q]
    simp [atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,raw,
      show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]
  rw [store',click,atSave,handoff _ fed s (by rw [Function.update_self]; exact same) id,complete,h]
  simp only [show plannedLength = 4 from rfl,drive,show (input3 (Function.update i₁.saved "a" (some (LifecycleClick.fitted x q)))).fuel = none from rfl,h]
  exact ⟨rfl,rfl⟩

theorem noSaveOnMissing (i : ClickInputOn V) (v : ReplyOn V) {r t row x s c id k ps}
    (h : decide i = .work r t row x s c (.missingPattern id k) ps)
    (missing : plan s c ps i.fuel = .missingPattern id k) :
    store' i v = i.saved := by
  rw [store',click,h,complete]
  simp only [show plannedLength = 4 from rfl,drive,missing]
  rfl

def emptyView : LifecycleClick.View := ⟨"",x.text.contentHash,[]⟩
def emptyReply : Reply := fun _ _ _ => .supply []

theorem emptySupply (n : ℕ) (l : List LifecycleClick.Entry)
    (asked : LifecycleClick.needsWrite "initial" emptyView.textHash l.reverse = true)
    (clear : ¬ LifecycleClick.closed (LifecycleClick.state x .untyped (1/2) l) "initial" emptyView.textHash .write) :
    let t := drive emptyReply n (LifecycleClick.state x .untyped (1/2) l) emptyView
    t.moves.map Move.action = List.replicate n (.writePattern "initial") ∧
    t.ending = .lengthReached n ∧ t.last.trail.length = l.length + n ∧
    t.last.trail = l ++ List.replicate n (.rejected (.writePattern "initial") .noUsablePattern (.supply [])) := by
  have openRow (l : List LifecycleClick.Entry) : LifecycleClick.delivered (LifecycleClick.state x .untyped (1/2) l) = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start]
  induction n generalizing l with
  | zero => rw [drive,if_neg (fun h => Bool.false_ne_true ((openRow l).symm.trans h))]; exact ⟨rfl,rfl,rfl,by simp [LifecycleClick.state]⟩
  | succ n ih =>
    have choose : plan (LifecycleClick.state x .untyped (1/2) l) emptyView [] =
        .act (.writePattern "initial") [] [] := by
      apply writePlan _ _ _ _ (openRow l) _ (by
        intro r hr
        simp [LifecycleClick.state,LifecycleStart.start] at hr
        subst r
        exact clear)
      have offer : LifecycleClick.offer emptyView (LifecycleClick.state x .untyped (1/2) l) (LifecycleStart.row x) = [.writePattern "initial"] := by
        have empty : LifecycleClick.fitsInHand emptyView (LifecycleClick.state x .untyped (1/2) l)
            (LifecycleStart.row x) = [] := by
          apply List.filterMap_eq_nil_iff.mpr
          intro e he
          cases e <;> try rfl
          rename_i f d comparison
          cases d <;> try rfl
          simp [LifecycleClick.listedPattern,emptyView]
        rw [LifecycleClick.emptyOffer _ _ _ empty]
        simpa [LifecycleClick.state,LifecycleStart.row,asked] using clear
      simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
        LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at offer ⊢
      exact (congrArg (fun z => insert Action.stop z.toFinset) offer).trans (Finset.pair_comm _ _)
    simp only [drive,performed,choose,emptyReply,step,SituatedMove.step,extend,LifecycleClick.apply,LifecycleClick.additions,LifecycleClick.publish,LifecycleClick.drafts,LifecycleClick.supplyTrail,LifecycleClick.copies,
      List.filterMap_nil,if_true,LifecycleClick.proposed,List.map_nil,List.nil_append,List.append_nil]
    have t := ih (l ++ [.rejected (.writePattern "initial") .noUsablePattern (.supply [])])
      (by simpa [LifecycleClick.needsWrite] using asked)
      (by simpa [LifecycleClick.closed,LifecycleClick.state] using clear)
    dsimp only at t
    rw [List.length_append,List.length_singleton] at t
    refine ⟨by rw [List.map_cons,List.replicate_succ]; exact congrArg (List.cons _) t.1,congrArg Ending.advance t.2.1,?_⟩
    exact ⟨t.2.2.1.trans (by omega),t.2.2.2.trans (by rw [List.replicate_succ,List.append_assoc]; rfl)⟩

def offered (n : ℕ) := {LifecycleClick.pattern x with patternId := toString n, patternHash := toString n}
def four := [offered 0,offered 1,offered 2,offered 3]
def fourView : LifecycleClick.View := ⟨LifecycleClick.passage,x.text.contentHash,LifecycleClick.samples (LifecycleClick.keys four)⟩
def decline (n : ℕ) : Verdict := .fit [(offered n,q,.doesNot)]
def declines : Reply := fun s _ _ => decline s.trail.length
def declined (n : ℕ) : LifecycleClick.Entry := .fitted (LifecycleClick.note (offered n) q (offered n).judge .doesNot) .doesNot (some ∅)
def declinedState (n : ℕ) := LifecycleClick.state x .untyped (1/2) ((List.range n).map declined)

theorem declineStep (n : ℕ) (h : n < 4) (ps : Supply Unit := []) :
    let s := declinedState n
    LifecycleClick.delivered s = false ∧ plan s fourView ps = .act (.fitRow "initial") [] [] ∧
    LifecycleClick.apply fourView s (.fitRow "initial") (declines s fourView (.fitRow "initial")) =
      declinedState (n+1) := by
  dsimp only
  constructor
  · simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  constructor
  · apply askPlan _ _ _ _ (by simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start])
    have offer : LifecycleClick.offer fourView (declinedState n) (LifecycleStart.row x) = [.fitRow "initial"] := by
      have noFit : LifecycleClick.fitsInHand fourView (declinedState n) (LifecycleStart.row x) = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        intro e he
        simp [declinedState,LifecycleClick.state] at he
        obtain ⟨i,_,rfl⟩ := he
        rfl
      have noWrite : LifecycleClick.needsWrite "initial" fourView.textHash ((List.range n).map declined).reverse = false := by
        clear noFit h
        induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ,List.map_append,List.reverse_append]; exact ih
      rw [LifecycleClick.emptyOffer _ _ _ noFit]
      simp [declinedState,LifecycleClick.state,LifecycleStart.row,noWrite,declined]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,declinedState,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available] at offer ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) offer).trans (Finset.pair_comm _ _)
    apply SituatedNextMove.noTextList
    cases hp : List.range n <;> simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,declinedState,declined,hp]
  · have old : (offered n).patternHash ∉ LifecycleClick.answered "initial" fourView.textHash (declinedState n) := by
      simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
        List.filterMap_map,declined,LifecycleClick.note,LifecycleClick.citation,
        offered,LifecycleClick.pattern,LifecycleClick.patternOn,fourView]
    have listed : LifecycleClick.listedPattern fourView "initial" (offered n) := by
      refine ⟨rfl,rfl,?_⟩
      simp only [fourView,LifecycleClick.ViewOn.library,LifecycleClick.sampleKeys,LifecycleClick.keys]
      refine List.mem_map.mpr ⟨offered n,?_,rfl⟩
      interval_cases n <;> simp [four]
    have len : (declinedState n).trail.length = n := by simp [declinedState,LifecycleClick.state]
    have proper : LifecycleClick.mayJudge fourView (declinedState n) (offered n).patternHash (offered n).judge := by
      simp [fourView,LifecycleClick.samples,declinedState,LifecycleClick.state,declined]
    rw [declines,len]
    simp only [
      decline,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,
      LifecycleClick.recordFit,if_neg old,if_neg (not_not.mpr listed),if_pos proper]
    simp only [declinedState,List.range_succ,List.map_append,List.map_singleton]
    rw [show LifecycleClick.missing (LifecycleClick.state x .untyped (1/2) (List.map declined (List.range n))) "initial" (offered n) = ∅ from LifecycleClick.freshMissing x ()]
    rfl

theorem refusedRun :
    let t := drive declines plannedLength (LifecycleClick.resume x none) fourView
    t.moves.map Move.action = List.replicate 4 (.fitRow "initial") ∧
    t.moves.map Move.verdict = (List.range 4).map decline ∧
    LifecycleClick.answered "initial" x.text.contentHash t.last = ["0","1","2","3"] ∧
    t.ending = .lengthReached plannedLength ∧ t.last = declinedState 4 := by
  change (drive declines 4 (declinedState 0) fourView).moves.map Move.action = _ ∧
    (drive declines 4 (declinedState 0) fourView).moves.map Move.verdict = _ ∧
    LifecycleClick.answered "initial" x.text.contentHash (drive declines 4 (declinedState 0) fourView).last = _ ∧
    (drive declines 4 (declinedState 0) fourView).ending = _ ∧ (drive declines 4 (declinedState 0) fourView).last = _
  have stepAt (n k : ℕ) (ps : Supply Unit) (h : n < 4) :
      drive declines (k+1) (declinedState n) fourView ps =
        let v := decline n
        let z := drive declines k (declinedState (n+1)) fourView (ps ++ [offered n])
        {z with moves := step (declinedState n) fourView (.fitRow "initial") v :: z.moves,
                ending := z.ending.advance} := by
    have d := declineStep n h ps
    rw [drive,d.2.1]
    dsimp only [performed]
    rw [show (step (declinedState n) fourView (.fitRow "initial")
      (declines (declinedState n) fourView (.fitRow "initial"))).after = declinedState (n+1) from d.2.2]
    rw [show declines (declinedState n) fourView (.fitRow "initial") = decline n from by
      simp [declines,declinedState,LifecycleClick.state]]
    rfl
  rw [stepAt 0 3 [] (by decide),stepAt 1 2 _ (by decide),stepAt 2 1 _ (by decide),stepAt 3 0 _ (by decide)]
  have out : LifecycleClick.delivered (declinedState 4) = false := by
    simp [declinedState,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      LifecycleStart.row,LifecycleStart.start]
  simp only [drive,show 3 + 1 = 4 from rfl,out,Bool.false_eq_true,if_false,Ending.advance]
  exact ⟨rfl,rfl,by simp [LifecycleClick.answered,LifecycleClick.refused,declinedState,LifecycleClick.state,
    declined,LifecycleClick.note,LifecycleClick.citation,offered,LifecycleClick.pattern,LifecycleClick.patternOn,
    show List.range 4 = [0,1,2,3] from rfl]; decide +kernel,rfl,trivial⟩

def writtenRun : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then LifecycleClick.noneAnswer x else LifecycleClick.altReply x q
  | .writePattern _ => LifecycleClick.supply x
  | .typeHole .. => LifecycleClick.retry x q
  | _ => v₂

theorem writtenThenDelivered :
    let t := drive writtenRun plannedLength (LifecycleClick.resume x none) (LifecycleClick.seen x)
    let u := drive writtenRun plannedLength t.last t.view
    t.moves.map Move.action = [.fitRow "initial",.writePattern "initial",.fitRow "initial",
      .typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x))] ∧
    t.ending = .lengthReached 4 ∧ t.view = LifecycleClick.enlarged x ∧
    plan t.last t.view [] = .act (.attemptFill "initial") [] [] ∧
    u.moves.map Move.action = [.attemptFill "initial"] ∧ u.ending = .delivered := by
  let c := LifecycleClick.seen x
  let s := LifecycleClick.resume x none
  let a := LifecycleClick.click c s (LifecycleClick.noneAnswer x)
  let b := LifecycleClick.click c a (LifecycleClick.supply x)
  let d := LifecycleClick.next c a (LifecycleClick.supply x)
  let f := LifecycleClick.click d b (LifecycleClick.altReply x q)
  let e := LifecycleClick.click d f (LifecycleClick.retry x q)
  have h := LifecycleClick.writtenFit x q
  have openS : LifecycleClick.delivered s = false := LifecycleClick.freshOpen x ()
  have openA : LifecycleClick.delivered a = false := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp only [LifecycleClick.noneAnswer,LifecycleClick.apply]
    split <;> exact openS
  have openB : LifecycleClick.delivered b = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    exact openA
  have openF : LifecycleClick.delivered f = false := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,h.2.2.2.1]
    simp only [LifecycleClick.altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false]
    unfold LifecycleClick.delivered
    rw [LifecycleClick.fitKeeps]
    exact openB
  have notEmpty : b.trail.isEmpty = false := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,h.2.1]
    simp [LifecycleClick.supply,LifecycleClick.apply,LifecycleClick.supplyTrail]
    split_ifs <;> simp_all
  have first := freshFit
  have write := h.2.1
  have fit := h.2.2.2.1
  have typ := h.2.2.2.2.1
  have attempt := h.2.2.2.2.2.1
  have done := h.2.2.2.2.2.2.2
  have proposed : LifecycleClick.additions c a "initial" [.newPattern (LifecycleClick.draft x)] =
      [LifecycleClick.draft x] := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp [LifecycleClick.additions,LifecycleClick.usable,LifecycleClick.copied,LifecycleClick.samples,LifecycleClick.sampleParts,LifecycleClick.keys,LifecycleClick.draft,LifecycleClick.answered,LifecycleClick.refused,
      c,s,LifecycleClick.apply,LifecycleClick.resumeOn,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleClick.noneAnswer,LifecycleClick.alternative,LifecycleClick.pattern,
      LifecycleClick.patternOn,LifecycleStart.row,LifecycleStart.start,LifecycleClick.seen]
  let l : List LifecycleClick.Entry := [.noneFits "initial" x.text.contentHash "author" "no matching tension"]
  let m := l ++ [.written "initial" x.text.contentHash (LifecycleClick.authors [LifecycleClick.draft x])]
  let n := m ++ [LifecycleClick.altNote x q]
  have aa : a = LifecycleClick.state x .untyped (1/2) l := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]
    simp [LifecycleClick.apply,LifecycleClick.noneAnswer,c,s,LifecycleClick.seen,l,LifecycleClick.state,
      LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleStart.start,LifecycleStart.row]
  have bb : b = LifecycleClick.state x .untyped (1/2) m := by
    have result := LifecycleClick.writes c a "initial" [.newPattern (LifecycleClick.draft x)] write
    have diff : ¬ LifecycleClick.copied c (LifecycleClick.draft x) := by
      simp [c,LifecycleClick.copied,LifecycleClick.seen,LifecycleClick.samples,LifecycleClick.sampleParts,
        LifecycleClick.keys,LifecycleClick.draft]
    simp [LifecycleClick.supplyTrail,proposed,LifecycleClick.copies,diff] at result
    rw [aa] at result
    rw [show b = LifecycleClick.click c a _ from rfl,aa]
    exact result.2
  have ff : f = LifecycleClick.state x .untyped (1/2) n := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,fit,bb,show d = LifecycleClick.enlarged x from h.2.2.1]
    simp only [LifecycleClick.altReply,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [LifecycleClick.acceptedFit _ _ _ _ _ (by
      simp [LifecycleClick.askable,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.answered,LifecycleClick.refused,m,l,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn]
      rfl) ⟨rfl,rfl⟩]
    rw [show LifecycleClick.missing (LifecycleClick.state x .untyped (1/2) m) "initial" (LifecycleClick.alternative x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl
  have writeP : plan a c [] = .act (.writePattern "initial") [] [] := by
    apply writePlan _ _ _ _ openA _ (by rw [aa]; simp [LifecycleClick.state,l])
    rw [aa]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer,
      LifecycleClick.typingKeys,LifecycleClick.fullInHand,l,LifecycleClick.needsWrite,c,LifecycleClick.seen,LifecycleClick.fitsInHand]
    exact Finset.pair_comm _ _
  have fitP : plan b d [LifecycleClick.alternative x] = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ openB
    rw [bb,show d = LifecycleClick.enlarged x from h.2.2.1]
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer,
      LifecycleClick.typingKeys,LifecycleClick.fullInHand,m,l,LifecycleClick.needsWrite,LifecycleClick.enlarged,LifecycleClick.seen,LifecycleClick.fitsInHand]
    exact Finset.pair_comm _ _
    apply SituatedNextMove.noTextList
    rw [bb]
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,m,l]
  have typedP : plan f d [LifecycleClick.alternative x,LifecycleClick.alternative x] =
      .act (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x))) [] [] := by
    rw [ff,show d = LifecycleClick.enlarged x from h.2.2.1]
    have named : LifecycleClick.heldFit (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        "initial" (LifecycleClick.alternative x) q := by
      simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.refused,n,m,l,LifecycleClick.altNote,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.key,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.authors,LifecycleClick.samples]
    have ok : LifecycleFirstFit.openQuestion (LifecycleClick.alternative x) (LifecycleClick.judgments n) := by
      simp [LifecycleClick.judgments,n,m,l,LifecycleClick.altNote,LifecycleFirstFit.openQuestion]
    have one : LifecycleClick.fitsInHand (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        (LifecycleStart.row x) = [LifecycleClick.key (LifecycleClick.alternative x)] :=
      LifecycleClick.lastFit _ named (LifecycleClick.alternate x n ok) m rfl (by simp [m,l])
    apply typePlan _ _ _ (LifecycleClick.alternative x) ?_ _ (by simp)
      ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,LifecycleStart.row x,LifecycleClick.alternate x n ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,n,m,l])
    · exact LifecycleClick.freshOpen x ()
    have full := LifecycleClick.fullFit _ (s := LifecycleClick.state x .untyped (1/2) n)
      (r := LifecycleStart.row x) named (LifecycleClick.alternate x n ok)
        (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
    have keys := LifecycleClick.oneKey _ _ _ _ one full
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,LifecycleClick.offer] at keys ⊢
    simp [LifecycleClick.state,LifecycleStart.row,LifecycleStart.start] at full
    rw [keys,if_pos full]
    exact Finset.pair_comm (Action.stop) (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)))
  have attemptP : plan e d [] = .act (.attemptFill "initial") [] [] := by
    rw [show e = LifecycleClick.click d f _ from rfl,ff,show d = LifecycleClick.enlarged x from h.2.2.1]
    have named : LifecycleClick.heldFit (LifecycleClick.enlarged x) (LifecycleClick.state x .untyped (1/2) n)
        "initial" (LifecycleClick.alternative x) q := by
      simp [LifecycleClick.heldFit,LifecycleClick.listedPattern,LifecycleClick.enlarged,LifecycleClick.seen,
        LifecycleClick.keys,LifecycleClick.state,LifecycleClick.refused,n,m,l,LifecycleClick.altNote,
        LifecycleClick.alternative,LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleClick.key,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.draft,LifecycleClick.Draft.listing,LifecycleClick.authors,LifecycleClick.samples]
    have ok : LifecycleFirstFit.openQuestion (LifecycleClick.alternative x) (LifecycleClick.judgments n) := by
      simp [LifecycleClick.judgments,n,m,l,LifecycleClick.altNote,LifecycleFirstFit.openQuestion]
    have one := LifecycleClick.lastFit (LifecycleClick.enlarged x) (s := LifecycleClick.state x .untyped (1/2) n)
      (r := LifecycleStart.row x) named (LifecycleClick.alternate x n ok) m rfl (by simp [m,l])
    rw [(LifecycleClick.altTyping x q n ok named one).2]
    apply fillPlan _ _ _ _
    · simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
        LifecycleStart.row,LifecycleStart.start]
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
        LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]
      exact Finset.pair_comm _ _
    · rfl
    · rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [LifecycleClick.state,LifecycleStart.row] at hr
        subst r
        contradiction
      · simp [LifecycleClick.state,LifecycleStart.row] at hr
        subst r
        have seenReport := h.2.2.2.2
        simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,LifecycleStart.row,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at seenReport
  have firstStep : (step s c (.fitRow "initial") (LifecycleClick.noneAnswer x)).after = a := by
    rw [show a = LifecycleClick.click c s _ from rfl,LifecycleClick.click,h.1]; rfl
  have writeStep : (step a c (.writePattern "initial") (LifecycleClick.supply x)).after = b := by
    rw [show b = LifecycleClick.click c a _ from rfl,LifecycleClick.click,write]; rfl
  have fitStep : (step b d (.fitRow "initial") (LifecycleClick.altReply x q)).after = f := by
    rw [show f = LifecycleClick.click d b _ from rfl,LifecycleClick.click,fit]; rfl
  have typeStep : (step f d (.typeHole "initial" (LifecycleClick.key (LifecycleClick.alternative x)))
      (LifecycleClick.retry x q)).after = e := by
    rw [show e = LifecycleClick.click d f _ from rfl,LifecycleClick.click,typ]; rfl
  have last : (step e d (.attemptFill "initial") v₂).after = LifecycleClick.click d e v₂ := by
    rw [LifecycleClick.click,attempt]; rfl
  have firstP : plan s c [] = .act (.fitRow "initial") [] [] := first
  have finish : plan (LifecycleClick.click d e v₂) d [] = .heldAlready := by
    simp only [plan,SituatedReplan.compare,SituatedMove.decideMove]
    rw [show LifecycleClick.delivered (LifecycleClick.click d e v₂) = true from done]
    rfl
  dsimp only
  rw [show plannedLength = 4 from rfl]
  change (drive writtenRun 4 s c).moves.map Move.action = _ ∧
    (drive writtenRun 4 s c).ending = _ ∧ (drive writtenRun 4 s c).view = _ ∧
    plan (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view [] = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).moves.map Move.action = _ ∧
    (drive writtenRun 4 (drive writtenRun 4 s c).last (drive writtenRun 4 s c).view).ending = _
  have next (n : ℕ) (u : SavedOn Unit) (v : ViewOn Unit) (ps : Supply Unit) (act : Action)
      (answer : Verdict) (after : SavedOn Unit) (view : ViewOn Unit) (supply : Supply Unit)
      (pick : plan u v ps = .act act [] []) (sent : writtenRun u v act = answer)
      (change : (step u v act answer).after = after) (look : (SituatedMove.step v u act answer).2 = view)
      (supplyEq : extend ps u v act answer = supply) :
      drive writtenRun (n+1) u v ps =
        let t := drive writtenRun n after view supply
        {t with moves := step u v act answer :: t.moves, ending := t.ending.advance} := by
    rw [drive,pick]
    dsimp only [performed]
    rw [sent,change,look,supplyEq]
  rw [next 3 s c [] _ (LifecycleClick.noneAnswer x) a c [] firstP (by simp [writtenRun,show s.trail.isEmpty = true from rfl]) firstStep rfl rfl]
  dsimp only
  rw [next 2 a c [] _ (LifecycleClick.supply x) b d [LifecycleClick.alternative x] writeP rfl writeStep
    (congrArg Prod.snd (SituatedMove.sameStep c a _ _ write.symm))
    (by simp [extend,LifecycleClick.proposed,LifecycleClick.drafts,LifecycleClick.supply,proposed])]
  dsimp only
  rw [next 1 b d [LifecycleClick.alternative x] _ (LifecycleClick.altReply x q) f d [LifecycleClick.alternative x,LifecycleClick.alternative x]
    fitP (by simp [writtenRun,notEmpty]) fitStep rfl rfl]
  dsimp only
  rw [next 0 f d [LifecycleClick.alternative x,LifecycleClick.alternative x] _ (LifecycleClick.retry x q) e d [LifecycleClick.alternative x,LifecycleClick.alternative x]
    typedP rfl typeStep rfl rfl,drive]
  simp only [show LifecycleClick.delivered e = false from h.2.2.2.2.2.2.1,Bool.false_eq_true,if_false]
  rw [next 3 e d [] _ v₂ (LifecycleClick.click d e v₂) d [] attemptP rfl last rfl rfl,drive,finish]
  exact ⟨rfl,rfl,h.2.2.1,attemptP,rfl,rfl⟩

/- A saved two-fact mission. Both rows are typed and the first needs the
second, so the second is attempted first. The run takes two of four moves. -/
namespace TwoFacts
open LifecycleClick (delivered actions settled canFill waitingNeed met assumed)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def view : ViewOn Bool := ⟨LifecycleClick.passage,x.text.contentHash,[]⟩
def first := {row x with hole := {(row x).hole with typing := .typed q}, needs := some ["other"]}
def other := {row x with hole := {(row x).hole with id := "other", typing := .typed "Show the other fact"}}
def initial : SavedOn Bool :=
  ⟨{(LifecycleClick.fresh x true).mission with rows := [first,other], wantOf := fun i => if i = "initial" then {true} else {false}},[],[],none⟩
def input : ClickInputOn Bool :=
  ⟨raw,i₁.text,fun id => if id = "a" then some initial else none,fun _ => view,fun id => id == "a",fun _ => none,fun _ => [],LifecycleCostLearning.initial,none,LifecyclePreferenceTable.initial,none,none⟩
def reply : ReplyOn Bool := fun _ _ act => match act with
  | .attemptFill "other" => .fill "Show the other fact"
      {LifecycleClick.evidence .passingWitness with holeId := "other"}
  | _ => .fill q (LifecycleClick.evidence .passingWitness)

def m₁ := step initial view (.attemptFill "other") (reply initial view (.attemptFill "other"))
def m₂ := step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial"))

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission Bool (SelectionMissionReading.Key String))
    (r : LifecycleHoleRows.Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem firstMove : delivered initial = false ∧
    plan initial view [] = .act (.attemptFill "other") [] [] := by
  have openRow : delivered initial = false := by
    simp [delivered,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff]
  refine ⟨openRow,fillPlan _ _ _ _ openRow ?_ rfl rfl ?_⟩
  swap
  · apply SituatedNextMove.noExtra; simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleSplit.singleMiss,LifecycleClick.workerReady,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleClick.narrow,LifecycleClick.inHandParts,LifecycleClick.reported,LifecycleClick.workerHistory]
  simp [actions,LifecycleClick.menu,settled,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,
    assumed,List.idxOf_cons]
  exact Finset.pair_comm _ _

theorem secondMove : delivered m₁.after = false ∧
    plan m₁.after view [] = .act (.attemptFill "initial") [] [] := by
  have openRow : delivered m₁.after = false := by
    simp [delivered,settled,m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.obs]
  refine ⟨openRow,fillPlan _ _ _ _ openRow ?_ ?_ (by rw [m₁,stepCurrent]; rfl) ?_⟩
  simp [actions,LifecycleClick.menu,settled,m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
    first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,waitingNeed,met]
  · exact Finset.pair_comm _ _
  · simp [LifecycleClick.prior,m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
      first,other,row,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs]
  · apply SituatedNextMove.noExtra
    simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleSplit.singleMiss,LifecycleClick.workerReady,m₁,step,reply,SituatedMove.step,
      LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleClick.narrow,LifecycleClick.inHandParts,LifecycleClick.reported,LifecycleClick.workerHistory,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs]

theorem both : delivered m₂.after = true ∧ LifecycleClick.finish m₂.after = {true,false} := by
  let s := m₂.after
  let a := {LifecycleHoleContext.fill first with belief := some (9/10)}
  let b := {LifecycleHoleContext.fill other with belief := some (9/10)}
  have one : m₁.after.mission = {initial.mission with rows := [first,b]} := by
    simp [m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,
      b,LifecycleHoleContext.fill,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
      LifecycleTurn.Examples.instrument]
    norm_num
  have two : s.mission = {initial.mission with rows := [a,b]} := by
    change (LifecycleClick.apply view m₁.after (.attemptFill "initial") (.fill q (LifecycleClick.evidence .passingWitness))).mission = _
    have trail : m₁.after.trail = [.fill "Show the other fact"
        {LifecycleClick.evidence .passingWitness with holeId := "other"} (1/2) (9/10)] := by
      simp [m₁,step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,row,
        canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
        LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
        LifecycleTurn.Examples.instrument]
      norm_num
    simp [LifecycleClick.apply,one,trail,show m₁.after.splits = [] from LifecycleClick.applySplits _ _ _ _ (by simp [LifecycleClick.reviewMove,reply]),first,b,other,row,canFill,Available,LifecycleClick.evidence,
      LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
      waitingNeed,met,settled,assumed,LifecycleHoleContext.fill,Filled,LifecycleClick.writeFill,a,
      LifecycleClick.update,LifecycleTurn.Examples.instrument]
    norm_num
  have rs : s.mission.rows = [a,b] := by rw [two]
  have cb : LifecyclePlanBoundary.credited s.mission b := by
    simp [b,other,row,LifecycleHoleContext.fill,Filled]
  have ca : LifecyclePlanBoundary.credited s.mission a := by
    apply LifecyclePlanBoundary.creditRule
    · simp [a,first,row,LifecycleHoleContext.fill,Filled]
    · intro i hi
      have eq : i = "other" := by simpa [a,first,row,LifecycleHoleContext.fill] using hi
      exact ⟨b,by simp [rs],eq.symm,.inl cb⟩
  have goals : s.mission.wantOf = initial.mission.wantOf := by rw [two]
  change delivered s = true ∧ LifecycleClick.finish s = _
  constructor
  · simp [delivered,settled,rs,ca,cb]
  · ext v
    have stated : s.mission.stated.holds = ∅ := by rw [two]; rfl
    cases v <;> simp [LifecycleClick.finish,LifecycleFirstFit.factsHeld,rs,stated,goals,initial,a,b,
      first,other,row,LifecycleHoleContext.fill,Filled]
    exact ca

theorem whole : click input reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
    ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none⟩ ∧ store' input reply "a" = some m₂.after := by
  have d : decide input = .work (run raw) 1 a x initial view (.act (.attemptFill "other") [] []) := by
    have fed : input.fed = raw := by
      simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input,raw,
        show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,firstMove.1]
      constructor
      · funext id; by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,LifecycleClick.judgments,initial,
          SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      · funext id; by_cases eq : id = "a" <;> simp [eq] <;> rfl
    have found : lookup input 1 = some a := by rw [lookup,fed,disposed3]; rfl
    unfold decide
    dsimp only
    simp only [fed,result3.1.1,found]
    dsimp only [input]
    simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
      show a.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false,
      show (i₁.text "a").source = pin from rfl, show (i₁.text "a").contentHash = pin.sha256 from rfl]
    change (if initial.mission.entry.id ≠ "a" then DecisionOn.error (run raw) (.wrongSavedId "a")
      else DecisionOn.work (run raw) 1 a x initial view (plan initial view [])) = _
    simp [firstMove.2,show initial.mission.entry.id = "a" from rfl]
  have eq : click input reply = .work (run raw) "a" (.act (.attemptFill "other") [] [])
      ⟨[m₁,m₂],m₂.after,view,.delivered,some .noList,[],none,none⟩ := by
    rw [click,d,complete]
    change ClickRecordOn.work _ _ _ {drive reply 4 initial view with listIssue := some .noList} = _
    simp only [drive,performed,firstMove.2,secondMove.2,
      show (SituatedMove.step view initial (.attemptFill "other") (reply initial view (.attemptFill "other"))).2 = view from rfl,
      show extend [] initial view (.attemptFill "other") (reply initial view (.attemptFill "other")) = [] from rfl,
      show (SituatedMove.step view m₁.after (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial"))).2 = view from rfl,
      show extend [] m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial")) = [] from rfl,
      show step initial view (.attemptFill "other") (reply initial view (.attemptFill "other")) = m₁ from rfl,
      show step m₁.after view (.attemptFill "initial") (reply m₁.after view (.attemptFill "initial")) = m₂ from rfl,
      show plan m₂.after view [] = .heldAlready from SituatedMove.held _ _ _ _ both.1]
    rfl
  exact ⟨eq,by rw [store',eq]; simp [storeAt,closeStore,saveMoves,plannedLength,show m₂.after.current = none by simp [m₂,m₁,initial]]⟩

/-- The other row can still be worked when it has no need for the one
that was tried. With the original dependency it must wait instead. -/
theorem otherWork :
    let free := {initial with mission := {initial.mission with rows := [{first with needs := some []},other]}}
    let v : VerdictOn Bool := .notDone "other" "Show the other fact" "worker" "Missing input" "receipt"
    let t := (step free view (.attemptFill "other") v).after
    LifecycleClick.prior t (.attemptFill "other") = 1/10 ∧
    LifecycleClick.prior t (.attemptFill "initial") = 1/2 ∧
    plan t view [] = .act (.askSplit "other") [] [] ∧
    LifecycleClick.waitingNeed (step initial view (.attemptFill "other") v).after first := by
  dsimp only
  have loss : LifecycleClick.update (1/2) .recordedMismatch = 1/10 := by
    norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]
  rw [one_div,one_div] at loss
  simp [step,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,first,other,
    row,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,settled,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    canFill,Available,waitingNeed,met,assumed,LifecycleClick.beats,LifecycleClick.prior,
    LifecycleFirstStep.Defaults.provisional,loss,List.idxOf_cons]
  refine (reportedPlan _ _ _ "other" "initial" ?_ (.inr ⟨"other",?_⟩) ?_ ?_ (by simp [SituatedHandOver.free])).1 ?_
  · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  · simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed]
    ext a
    simp [or_comm,or_assoc]
  · ext i
    rw [SituatedHandOver.offered]
    simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,LifecycleClick.prior,
      LifecycleClick.beats]
    constructor
    · rintro ⟨e,win⟩
      rcases e with rfl|rfl
      · rfl
      · simp at win
    · rintro rfl
      exact ⟨.inl rfl,by simp⟩
  · simp [SituatedNextMove.extra,LifecycleSplit.askNow,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,
      LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,
      LifecycleClick.canFill,Available,LifecycleClick.waitingNeed,LifecycleClick.settled,LifecycleClick.finish,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleSplit.pending,LifecycleClick.needsWrite,view,x]
  · refine otherChoice _ ?_ ?_ rfl rfl ?_
    · simp [LifecycleClick.finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.contextOf,Filled]
    · simp [SituatedMissionTrial.wanted]
    · simp [LifecycleClick.prior]

end TwoFacts


namespace Changed
open LifecycleClick (state pattern seen note evidence key)
open LifecycleStart (row)
def pin₂ : LiveField.SourcePin := ⟨"file","hash-2"⟩
def a₂ := {a with pin := some pin₂}
def raw₂ : Raw := {raw with
  pub := {raw.pub with sources := [("a",pin₂),("b",pin),("e",pin)]}
  roster := [e,a₂,b]}
def y := fromRow a₂ ⟨pin₂,pin₂.sha256,"receipt-2"⟩ (by decide)
def input₂ (st : Store) : ClickInput :=
  {input3 st with
    raw := raw₂
    text := fun id => if id = "a" then y.text else i₁.text id
    view := fun id => if id = "a" then seen y else fixtureView id}

def account₂ : Account :=
  [⟨a₂,.old (.old .candidate),["x"]⟩, ⟨b,.old .noBenefitStated,[]⟩, ⟨e,.old (.old .delivered),[]⟩]

theorem disposed₂ : dispose raw₂ = .ok account₂ := by
  simp only [dispose, SelectionBenefitUnrealised.dispose, SelectionBenefitRequired.dispose,
    SelectionMissionField.dispose, SelectionMissionField.ids, SelectionMissionField.sorted,
    raw₂,raw, pub, a₂,a,b,e,SelectionMissionField.Example.row, Row.id, List.map_cons, List.map_nil,
    List.insertionSort, List.foldr_cons, List.foldr_nil, List.orderedInsert, String.le_iff_toList_le]
  rfl

theorem selectedSame (p : String → Bool) (f : String → SelectionLumped.Chance := raw.feasible) :
    selected (run {raw₂ with pending := p, feasible := f}) =
      selected (run {raw with pending := p, feasible := f}) := by
  let raw₂ := {raw₂ with pending := p, feasible := f}
  let raw := {raw with pending := p, feasible := f}
  have keep : selected (run raw₂) = selected (run raw) := by
    have h : SelectionRunRecord.failure raw₂ account₂ = none := by
      change SelectionRunRecord.failure Changed.raw₂ account₂ = none
      decide +kernel
    have h' : SelectionRunRecord.failure raw account = none := by
      change SelectionRunRecord.failure Example.raw account = none
      decide +kernel
    rw [(finishValid raw₂ account₂ (show dispose raw₂ = .ok account₂ from disposed₂) h ((SelectionFeasibility.stops _).1)).1,
      (finishValid raw account (show dispose raw = .ok account from disposed3) h' ((SelectionFeasibility.stops _).1)).1]
    change SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu raw₂ account₂)
      (code account₂) raw₂.β raw₂.draw raw₂.budget) =
      SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun (menu raw account)
        (code account) raw.β raw.draw raw.budget)
    have obsEq : obs raw₂ = obs raw := by
      funext i
      unfold obs
      simp only [raw₂,raw,Changed.raw₂,Example.raw,List.find?_cons,show a₂.id = a.id from rfl]
      split
      · rfl
      split
      · rfl
      · rfl
    have f : SelectionMissionField.facts (SelectionBenefitUnrealised.intake account₂) =
      SelectionMissionField.facts (SelectionBenefitUnrealised.intake account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have r : SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake account₂) =
      SelectionMissionField.rankKey (SelectionBenefitUnrealised.intake account) := by
      funext t
      cases t with
      | zero => rfl
      | succ t => cases t <;> rfl
    have c : code account₂ = code account := by
      unfold code
      rw [f,r]
    have n : (cs account₂).length = (cs account).length := by
      unfold cs
      rw [c,f]
      rfl
    have cEq : cs account₂ = cs account := by
      unfold cs
      rw [c,f]
      rfl
    have old : (cs account).map (fun c => c.units.image (·.pattern)) = [{0}] := by decide +kernel
    have new : (cs account₂).map (fun c => c.units.image (·.pattern)) = [{0}] := by rw [cEq]; exact old
    have same : menu raw₂ account₂ ≍ menu raw account := by
      unfold menu
      have chanceEq : numberedChance raw₂ account₂ = numberedChance raw account := by
        funext i
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
      rw [obsEq,chanceEq]
      rw [SelectionRunRecord.Example.polEq account old,SelectionRunRecord.Example.polEq account₂ new]
      have e (i j : ℕ) (h : i = j) :
          SelectionMissionEvidence.missionMenu raw₂.store (obs raw) raw₂.A raw₂.promised (SelectionBenefitUnrealised.intake account₂)
            (fun _ : Fin i => SelectionBenefitScore.policy) raw₂.focus (numbered raw₂ account₂) raw₂.C (numberedChance raw account) ≍
          SelectionMissionEvidence.missionMenu raw.store (obs raw) raw.A raw.promised (SelectionBenefitUnrealised.intake account)
            (fun _ : Fin j => SelectionBenefitScore.policy) raw.focus (numbered raw account) raw.C (numberedChance raw account) := by
        cases h
        have rel : numbered raw₂ account₂ = numbered raw account := by
          funext u t
          cases t with
          | zero => rfl
          | succ t => cases t <;> rfl
        have link : (SelectionMissionEvidence.missionInputs raw.store (obs raw) raw.A raw.promised
            (SelectionBenefitUnrealised.intake account₂)).1 =
            (SelectionMissionEvidence.missionInputs raw.store (obs raw) raw.A raw.promised
            (SelectionBenefitUnrealised.intake account)).1 := by
          funext t
          cases t with
          | zero => rfl
          | succ t => cases t <;> rfl
        unfold SelectionMissionEvidence.missionMenu
        dsimp only
        rw [f,rel,show raw₂.store = raw.store from rfl,show raw₂.A = raw.A from rfl,
          show raw₂.promised = raw.promised from rfl,link]
        rfl
      exact e _ _ n
    have eq {p q : ℕ} (u : SelectionCascadeTrial.Menu p (SelectionMissionEvidence.Lookup String))
        (v : SelectionCascadeTrial.Menu q (SelectionMissionEvidence.Lookup String)) (h : p = q) (e : u ≍ v) :
        SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun u (code account₂) raw₂.β raw₂.draw raw₂.budget) =
        SelectionExpandedExplanation.chosen (SelectionSurvivors.liveRun v (code account) raw.β raw.draw raw.budget) := by
      subst q
      rw [eq_of_heq e,c]
      rfl
    exact eq (menu raw₂ account₂) (menu raw account) n same
  exact keep

def failedChance (id : String) : SelectionLumped.Chance :=
  if id = "a" then ⟨2/11, by norm_num, by norm_num⟩ else SelectionFeasibility.fromSave (V := Unit) none

theorem failedPick : selected (run {raw with feasible := failedChance}) = none := by
  obtain ⟨g,eq,hi⟩ := SelectionFeasibility.failedAny (3/5) (by norm_num) .focused (by decide)
  rw [SelectionFeasibility.mismatch] at eq
  refine (solePick _ (show dispose {raw with feasible := failedChance} = .ok account from disposed3)
    (show failure raw account = none by decide +kernel) rfl cost3.le pairs3 g ?_).trans (if_neg hi.not_gt)
  intro j
  rw [SelectionLumped.scoredBy,SelectionLumped.label,SelectionLumped.chanceAt]
  have e := List.get_mem (pairs m) j
  have h := List.mem_map_of_mem (f := fun z : Fin (cs account).length × Target => (z.1.val,z.2)) e
  rw [pairs3,List.mem_singleton] at h
  have p := congrFun (SelectionRunRecord.Example.polEq account shape) ((pairs m).get j).1
  let u := menu {raw with feasible := failedChance} account
  dsimp only
  rw [show u.policies ((pairs u).get j).1 = SelectionBenefitScore.policy from p,
    show ((pairs u).get j).2 = 1 from (Prod.mk.inj h).2]
  change SelectionFeasibility.score SelectionFeasibility.preference (2/11)
    (SelectionR1.belowMass R1ThreeAxesWitness.uniform) .focused true 1 = _
  rw [SelectionMissionReading.priorQ]
  exact eq

theorem selected₂ : selected (run raw₂) = some 1 :=
  (selectedSame (fun _ => false)).trans result3.1.1

theorem handoff₂ (st : Store) (r : Raw) (fed : (input₂ st).fed = r) (pick : selected (run r) = some 1) (disposed : dispose r = .ok account₂) (z : Saved) (h : LifecycleClick.resume y (st "a") = z)
    (id : z.mission.entry.id = "a") :
    decide (input₂ st) = .work (run r) 1 a₂ y z (seen y) (plan z (seen y) []) := by
  have found : lookup (input₂ st) 1 = some a₂ := by simp [lookup,fed,disposed]; rfl
  unfold decide
  dsimp only
  simp only [fed, pick, found]
  dsimp only [input₂,input3]
  simp only [show a₂.kind ≠ .set [] by decide, show a₂.pin = some pin₂ from rfl,
    show a₂.id = "a" from rfl, ne_eq, not_true_eq_false, or_self, if_false,if_true,
    show y.text.source = pin₂ from rfl, show y.text.contentHash = pin₂.sha256 from rfl]
  rw [dif_neg (not_false)]
  change (if (LifecycleClick.resume y (st "a")).mission.entry.id ≠ "a" then Decision.error (run r) (.wrongSavedId "a")
    else Decision.work (run r) 1 a₂ y (LifecycleClick.resume y (st "a"))
      (seen y) (plan (LifecycleClick.resume y (st "a")) (seen y) [])) = _
  rw [h,id]
  simp

def oldFit : Verdict := .fit [(pattern x,q,.doesNot)]
def firstReply : Reply := fun s _ _ => if s.trail.isEmpty then oldFit else .nothing
def oldNote : LifecycleClick.Entry := .fitted (note (pattern x) q (pattern x).judge .doesNot) .doesNot (some ∅)
def mismatch : LifecycleClick.Entry := .rejected (.fitRow "initial") .wrongAction .nothing
def history : List LifecycleClick.Entry := [oldNote,mismatch,mismatch,mismatch]
def before := state x .untyped (1/2) history

theorem refusedFirst :
    let t := drive firstReply plannedLength (LifecycleClick.resume x none) (seen x)
    click i₁ firstReply = .work (run raw) "a" (.act (.fitRow "initial") [] []) t ∧
    t.moves.map Move.action = List.replicate 4 (.fitRow "initial") ∧
    t.last = before ∧ t.ending = .lengthReached 4 ∧
    store' i₁ firstReply "a" = some (LifecycleClick.appendPassive before (.lengthReached 4 false false)) := by
  have d : click i₁ firstReply = .work (run raw) "a" (.act (.fitRow "initial") [] [])
      (drive firstReply plannedLength (LifecycleClick.resume x none) (seen x)) := by
    rw [click,i₁,handoff _ rfl (LifecycleClick.resume x none) rfl rfl,complete,
      show fixtureView "a" = seen x from rfl,freshFit]
    simp only [startIssue,input3]
    rw [← driveIssue firstReply plannedLength (LifecycleClick.resume x none) (seen x)]
    rfl
  let l := [oldNote]
  have ask (t : List LifecycleClick.Entry) (ps : Supply Unit)
      (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) t) (row x) = [])
      (clear : LifecycleClick.needsWrite "initial" (seen x).textHash t.reverse = false)
      (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) t) "initial" (seen x).textHash .write) (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) t) = []) :
      plan (state x .untyped (1/2) t) (seen x) ps = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen x) (state x .untyped (1/2) t) (row x) = [.fitRow "initial"] := by
      rw [LifecycleClick.emptyOffer _ _ _ no]
      simpa [row,state,clear] using openWrite
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    exact plain
  have f : (step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).after =
      state x .untyped (1/2) l := by
    have named : LifecycleClick.askable (seen x) (LifecycleClick.resume x none) "initial" (pattern x) := by
      exact ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,by simp [LifecycleClick.answered,
        LifecycleClick.refused,LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.fresh]⟩
    simp only [step,SituatedMove.step,oldFit,LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,
      if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit,if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show LifecycleClick.missing (LifecycleClick.resume x none) "initial" (pattern x) = ∅ from LifecycleClick.freshMissing x ()]
    rfl
  have next (t : List LifecycleClick.Entry) :
      (step (state x .untyped (1/2) t) (seen x) (.fitRow "initial") .nothing).after =
        state x .untyped (1/2) (t ++ [mismatch]) := by rfl
  have openRow : LifecycleClick.delivered before = false := by
    simp [before,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]
  have t : drive firstReply plannedLength (LifecycleClick.resume x none) (seen x) =
      let a := step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit
      let b := step (state x .untyped (1/2) l) (seen x) (.fitRow "initial") .nothing
      let c := step (state x .untyped (1/2) (l ++ [mismatch])) (seen x) (.fitRow "initial") .nothing
      let e := step (state x .untyped (1/2) (l ++ [mismatch,mismatch])) (seen x) (.fitRow "initial") .nothing
      ⟨[a,b,c,e],before,seen x,.lengthReached 4,some .noList,[pattern x],none,none⟩ := by
    have later (t : List LifecycleClick.Entry) (k : ℕ)
        (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) t) (row x) = [])
        (clear : LifecycleClick.needsWrite "initial" (seen x).textHash t.reverse = false)
        (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) t) "initial" (seen x).textHash .write)
        (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) t) = [])
        (answer : firstReply (state x .untyped (1/2) t) (seen x) (.fitRow "initial") = .nothing) :
        drive firstReply (k+1) (state x .untyped (1/2) t) (seen x) [pattern x] =
          let z := drive firstReply k (state x .untyped (1/2) (t ++ [mismatch])) (seen x) [pattern x]
          {z with
            moves := step (state x .untyped (1/2) t) (seen x) (.fitRow "initial") .nothing :: z.moves
            ending := z.ending.advance} := by
      rw [drive,ask t _ no clear openWrite plain]
      dsimp only [performed]
      rw [answer,next]
      rfl
    rw [show plannedLength = 4 from rfl,drive,freshFit]
    dsimp only [performed]
    rw [show firstReply (LifecycleClick.resume x none) (seen x) (.fitRow "initial") = oldFit from rfl,
      f,show (SituatedMove.step (seen x) (LifecycleClick.resume x none) (.fitRow "initial") oldFit).2 = seen x from rfl,
      show extend [] (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit = [pattern x] from rfl,
      later l 2 rfl rfl (by simp [state,l,oldNote]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      later (l ++ [mismatch]) 1 rfl rfl (by simp [state,l,oldNote,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      later (l ++ [mismatch] ++ [mismatch]) 0 rfl rfl (by simp [state,l,oldNote,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,l,oldNote]) rfl,
      show state x .untyped (1/2) (l ++ [mismatch] ++ [mismatch] ++ [mismatch]) = before from rfl,drive]
    simp only [openRow,Bool.false_eq_true,if_false,Ending.advance]
    rfl
  dsimp only
  rw [store',d,t]
  exact ⟨rfl,rfl,rfl,rfl,by
    simp [storeAt,closeStore,saveMoves,plannedLength,TraceOn.saved,TraceOn.lengthEntry,MoveOn.typed,MoveOn.heldResult]
    rw [← one_div, next]
    have made : (step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).created = [oldNote] := by
      change ((step (LifecycleClick.resume x none) (seen x) (.fitRow "initial") oldFit).after.trail.drop _) = _
      rw [f]
      rfl
    simp only [TraceOn.left,List.flatMap_cons,made]
    rfl⟩

theorem afterLength :
    let i := input₂ (store' i₁ firstReply)
    click i replies = .noMission (run i.fed) ∧ store' i replies = i.saved := by
  dsimp only
  apply noMission
  have saved : store' i₁ firstReply = Function.update i₁.saved "a"
      (some (LifecycleClick.appendPassive before (.lengthReached 4 false false))) := by
    funext id
    by_cases h : id = "a"
    · subst id; rw [Function.update_self]; exact refusedFirst.2.2.2.2
    · rw [Function.update_of_ne h]
      apply others_untouched
      intro a
      rw [refusedFirst.1]
      intro he; cases he; exact h rfl
  rw [saved]
  have fed : (input₂ (Function.update i₁.saved "a" (some (LifecycleClick.appendPassive before
      (.lengthReached 4 false false))))).fed = {raw₂ with feasible := failedChance} := by
    have openRow : LifecycleClick.delivered before = false := by
      simp [before,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
        LifecycleHoleContext.Filled,Finset.subset_iff]
    simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      show LifecycleClick.delivered (LifecycleClick.appendPassive before (.lengthReached 4 false false)) = false from openRow]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,before,LifecycleClick.appendPassive,
      LifecycleClick.judgments,history,oldNote,mismatch,state,SelectionRunRecord.Example.one,
      SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,
      SelectionFeasibility.scan,SelectionFeasibility.observation,failedChance]
    exact SelectionFeasibility.mismatch
  rw [fed]
  exact (selectedSame (fun _ => false) failedChance).trans failedPick

def revised := state y .untyped (1/2) history
def fitted₂ := state y .untyped (1/2) (history ++ [.fitted (note (pattern y) q) .fits (some ∅)])
def typed₂ := state y (.typed q) (1/2)
  (history ++ [.fitted (note (pattern y) q) .fits (some ∅),.typing (LifecycleClick.judge y q .adequate)])
def passed₂ := state y (.filled q) (9/10)
  (history ++ [.fitted (note (pattern y) q) .fits (some ∅),.typing (LifecycleClick.judge y q .adequate),
    .fill q (evidence .passingWitness) (1/2) (9/10)])

theorem revisedStart : LifecycleClick.resume y (some before) = revised ∧
    LifecycleClick.typingBelief revised "initial" = 1/2 ∧
    (pattern x).patternHash ∈ LifecycleClick.refused "initial" x.text.contentHash before ∧
    (pattern y).patternHash ∉ LifecycleClick.answered "initial" y.text.contentHash revised := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      revised,before,state,row,LifecycleStart.start,x,y,input3,pin,pin₂,fromRow,a₂]
    rfl
  · simp [LifecycleClick.refused,before,state,history,oldNote,LifecycleClick.note,LifecycleClick.citation,
      pattern,LifecycleClick.patternOn]
  · simp [LifecycleClick.answered,LifecycleClick.refused,revised,state,history,oldNote,mismatch,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂]

theorem revisedFit : plan revised (seen y) [] = .act (.fitRow "initial") [] [] ∧
    (step revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q)).after = fitted₂ := by
  constructor
  · apply askPlan _ _ _ _ (by simp [revised,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,LifecycleClick.fullInHand,LifecycleClick.fitsInHand,
      LifecycleClick.needsWrite,LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,row,revised,state,
      history,oldNote,mismatch,Finset.subset_iff]
    exact Finset.pair_comm _ _
    apply SituatedNextMove.noTextList
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,revised,history,oldNote]
  · have named : LifecycleClick.askable (seen y) revised "initial" (pattern y) :=
      ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,revisedStart.2.2.2⟩
    simp only [step,SituatedMove.step,LifecycleClick.fitReply,LifecycleClick.apply,List.isEmpty_cons,
      Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil,LifecycleClick.recordFit,
      if_neg named.2,if_neg (not_not.mpr named.1)]
    rw [show LifecycleClick.missing revised "initial" (pattern y) = ∅ from
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Subset.trans Finset.sdiff_subset (Finset.subset_univ _))]
    rfl

theorem revisedTyping :
    plan fitted₂ (seen y) [pattern y] = .act (.typeHole "initial" (key (pattern y))) [] [] ∧
    (step fitted₂ (seen y) (.typeHole "initial" (key (pattern y)))
      (LifecycleClick.proposal y q .adequate)).after = typed₂ := by
  have named : LifecycleClick.heldFit (seen y) fitted₂ "initial" (pattern y) q := by
    refine ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,⟨(pattern y).judge,.fits,some ∅,?_,⟨rfl,rfl⟩,rfl⟩,?_⟩
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp [LifecycleClick.refused,fitted₂,state,history,oldNote,mismatch,LifecycleClick.note,
        LifecycleClick.citation,pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂,seen]
  have ok : LifecycleFirstFit.EligibleIndex (seen y).text fitted₂.mission (LifecycleClick.judgments fitted₂.trail)
      (LifecycleClick.single (pattern y)) (LifecycleClick.only (pattern y)) (row y) :=
    LifecycleClick.eligible y fitted₂.trail (by
      simp [LifecycleClick.judgments,fitted₂,state,history,oldNote,mismatch,LifecycleFirstFit.openQuestion])
  constructor
  · apply typePlan _ _ _ (pattern y) ?_ _ (by simp) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,row y,ok⟩ (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state,fitted₂,history,oldNote])
    · exact LifecycleClick.freshOpen y ()
    have one : LifecycleClick.offer (seen y) fitted₂ (row y) = [.typeHole "initial" (key (pattern y))] := by
      have one := LifecycleClick.lastFit _ named ok history rfl (by simp [history,oldNote,mismatch])
      have full := LifecycleClick.fullFit _ (r := row y) named ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
      rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,fitted₂,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
      LifecycleClick.canFill,LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
  · change LifecycleClick.apply (seen y) fitted₂ (.typeHole "initial" (key (pattern y)))
      (LifecycleClick.proposal y q .adequate) = typed₂
    rw [LifecycleClick.proposal,show "initial" = (row y).hole.id from rfl,
      LifecycleClick.applyTyping _ _ _ _ named ok (LifecycleClick.oneComparison ok)]
    rfl

/-- The changed text reopens the question at resume. The actual preceding
length ending also lowers feasibility and is checked separately below. -/
theorem secondClick :
    let i := input₂ (Function.update i₁.saved "a" (some before))
    let v : Reply := fun _ _ a => match a with
      | .fitRow _ => LifecycleClick.fitReply y q
      | .typeHole .. => LifecycleClick.proposal y q .adequate
      | _ => v₂
    let t := drive v plannedLength revised (seen y)
    click i v = .work (run raw₂) "a" (.act (.fitRow "initial") [] []) t ∧
    t.moves.map Move.action = [.fitRow "initial",.typeHole "initial" (key (pattern y)),.attemptFill "initial"] ∧
    t.ending = .delivered ∧ store' i v "a" = some passed₂ := by
  let i := input₂ (Function.update i₁.saved "a" (some before))
  let v : Reply := fun _ _ a => match a with
    | .fitRow _ => LifecycleClick.fitReply y q
    | .typeHole .. => LifecycleClick.proposal y q .adequate
    | _ => v₂
  have d : decide i = .work (run raw₂) 1 a₂ y revised (seen y) (plan revised (seen y) []) :=
    handoff₂ _ raw₂ (by
      have openRow : LifecycleClick.delivered before = false := by
        simp [before,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff]
      simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
        i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
        openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,before,
        LifecycleClick.judgments,history,oldNote,mismatch,state,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]) selected₂ disposed₂ _ (by rw [show (Function.update i₁.saved "a" (some before)) "a" = some before from Function.update_self _ _ _]; exact revisedStart.1) rfl
  have eq : click i v = .work (run raw₂) "a" (.act (.fitRow "initial") [] [])
      (drive v plannedLength revised (seen y)) := by
    rw [click,d,complete,revisedFit.1]
    simp only [show startIssue i a₂.id = some .noList from rfl]
    rw [← driveIssue v plannedLength revised (seen y)]
    rfl
  have fill : plan typed₂ (seen y) [pattern y] = .act (.attemptFill "initial") [] [] := by
    apply fillPlan _ _ _ _ (by simp [typed₂,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
    · simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        Finset.subset_iff,typed₂,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,
        LifecycleClick.canFill,LifecycleHoleRows.Available]
      exact Finset.pair_comm _ _
    · rfl
    · rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [typed₂,state,row] at hr
        subst r
        contradiction
      · simp [typed₂,state,row] at hr
        subst r
        simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,typed₂,state,row,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at h
  have pass : (step typed₂ (seen y) (.attemptFill "initial") v₂).after = passed₂ := by
    change LifecycleClick.apply (seen y) typed₂ (.attemptFill "initial") v₂ = passed₂
    have h := LifecycleClick.fillClick (seen y) y q (history ++ [.fitted (note (pattern y) q) .fits (some ∅),
      .typing (LifecycleClick.judge y q .adequate)]) .passingWitness (by rfl)
    rw [LifecycleClick.click,(LifecycleClick.fillChoice _ _ _ _ _ rfl).1] at h
    rw [typed₂,v₂,h]
    norm_num [passed₂,LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument]
  have done : plan passed₂ (seen y) [pattern y] = .heldAlready :=
    SituatedMove.held _ _ _ _ (by simp [passed₂,LifecycleClick.delivered,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start])
  dsimp only
  refine ⟨eq,?_⟩
  rw [store',eq]
  have expand : drive v plannedLength revised (seen y) =
      let a := step revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q)
      let b := step fitted₂ (seen y) (.typeHole "initial" (key (pattern y))) (LifecycleClick.proposal y q .adequate)
      let c := step typed₂ (seen y) (.attemptFill "initial") v₂
      ⟨[a,b,c],passed₂,seen y,.delivered,some .noList,[pattern y],none,none⟩ := by
    rw [show plannedLength = 4 from rfl,drive,revisedFit.1]
    dsimp only [performed]
    rw [show v revised (seen y) (.fitRow "initial") = LifecycleClick.fitReply y q from rfl,
      revisedFit.2,show (SituatedMove.step (seen y) revised (.fitRow "initial") (LifecycleClick.fitReply y q)).2 = seen y from rfl,
      show extend [] revised (seen y) (.fitRow "initial") (LifecycleClick.fitReply y q) = [pattern y] from rfl,
      drive,revisedTyping.1]
    dsimp only [performed]
    rw [show v fitted₂ (seen y) (.typeHole "initial" (key (pattern y))) = LifecycleClick.proposal y q .adequate from rfl,
      revisedTyping.2,show (SituatedMove.step (seen y) fitted₂ (.typeHole "initial" (key (pattern y)))
        (LifecycleClick.proposal y q .adequate)).2 = seen y from rfl,
      show extend [pattern y] fitted₂ (seen y) (.typeHole "initial" (key (pattern y)))
        (LifecycleClick.proposal y q .adequate) = [pattern y] from rfl,drive,fill]
    dsimp only [performed]
    rw [show v typed₂ (seen y) (.attemptFill "initial") = v₂ from rfl,pass,
      show (SituatedMove.step (seen y) typed₂ (.attemptFill "initial") v₂).2 = seen y from rfl,
      show extend [pattern y] typed₂ (seen y) (.attemptFill "initial") v₂ = [pattern y] from rfl,drive,done]
    rfl
  rw [expand]
  exact ⟨rfl,rfl,by simp [storeAt,closeStore,saveMoves,plannedLength,pass,show passed₂.current = none by rw [← pass]; simp [typed₂,state]]⟩

theorem keepStatement :
    let i := input₂ i₂.saved
    let s := LifecycleClick.first x q
    let t := drive replies plannedLength s (seen y)
    click i replies = .work (run {raw₂ with pending := (· == "a")}) "a" (.act (.attemptFill "initial") [] []) t ∧
    t.moves.map Move.action = [.attemptFill "initial"] ∧ t.ending = .delivered ∧
    store' i replies "a" = some (LifecycleClick.second x q) := by
  let s := LifecycleClick.first x q
  have t := LifecycleClick.run_two x q
  have h : LifecycleClick.resume y (i₂.saved "a") = s := by
    rw [fixture_click2.1]
    exact LifecycleClick.refreshTyped _ _ (by rw [t.2.1]; simp [state])
  have fed : (input₂ i₂.saved).fed = {raw₂ with pending := (· == "a")} := by
    simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
      i₂,i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,t.2.2.2.1]
    constructor
    · funext id; by_cases eq : id = "a" <;> simp [eq,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
      rw [t.2.1]; rfl
    · funext id; by_cases eq : id = "a" <;> simp [eq,t.2.1]
      rfl
  have picked : selected (run {raw₂ with pending := (· == "a")}) = some 1 := by
    have eq : selected (run {raw₂ with pending := (· == "a")}) = selected (run {raw with pending := (· == "a")}) := by
      exact selectedSame (· == "a")
    rw [eq]
    exact typedSelected
  have decision := handoff₂ i₂.saved _ fed picked disposed₂ s h (by rw [show s = _ from t.2.1]; rfl)
  have pick : plan s (seen y) [] = .act (.attemptFill "initial") [] [] := by
    rw [show s = _ from t.2.1]
    apply fillPlan _ _ _ _ (by rw [← t.2.1]; exact t.2.2.2.1) _ rfl rfl
    · apply SituatedNextMove.noExtra
      intro r hr
      rintro (h|h)
      · have rowEq := h.1.2.2.1
        simp [state,row] at hr
        subst r
        contradiction
      · simp [state,row] at hr
        subst r
        simp [LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,state,row,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal] at h
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available]
    exact Finset.pair_comm _ _
  have finish : (step s (seen y) (.attemptFill "initial") v₂).after = LifecycleClick.second x q := by
    rw [LifecycleClick.second,LifecycleClick.click,t.2.2.2.2.1.1]
    rfl
  have done : plan (LifecycleClick.second x q) (seen y) [] = .heldAlready :=
    SituatedMove.held _ _ _ _ t.2.2.2.2.2.2
  have eq : click (input₂ i₂.saved) replies = .work (run {raw₂ with pending := (· == "a")}) "a"
      (.act (.attemptFill "initial") [] []) (drive replies plannedLength s (seen y)) := by
    rw [click,decision,complete,pick]
    simp only [show startIssue (input₂ i₂.saved) a₂.id = some .noList from rfl]
    rw [← driveIssue replies plannedLength s (seen y)]
    rfl
  dsimp only
  refine ⟨eq,?_⟩
  rw [store',eq]
  have trace : drive replies plannedLength s (seen y) =
      ⟨[step s (seen y) (.attemptFill "initial") v₂],LifecycleClick.second x q,
        seen y,.delivered,some .noList,[],none,none⟩ := by
    rw [show plannedLength = 4 from rfl,drive,pick]
    dsimp only [performed]
    rw [show replies s (seen y) (.attemptFill "initial") = v₂ from rfl,finish,
      show (SituatedMove.step (seen y) s (.attemptFill "initial") v₂).2 = seen y from rfl,
      show extend [] s (seen y) (.attemptFill "initial") v₂ = [] from rfl,drive,done]
    rfl
  rw [trace]
  exact ⟨rfl,rfl,by simp [storeAt,closeStore,saveMoves,plannedLength,finish]⟩

def declineTyping : Verdict := LifecycleClick.proposal x q .inadequate
def oldReply : Reply := fun s _ a => match a with
  | .fitRow _ => if s.trail.isEmpty then v₀ else .nothing
  | .typeHole .. => declineTyping
  | _ => .nothing

def declined := state x .untyped (1/2)
  [.fitted (note (pattern x) q) .fits (some ∅),.typing (LifecycleClick.judge x q .inadequate)]

theorem oldDecline :
    (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).after = declined := by
  let l : List LifecycleClick.Entry := [.fitted (note (pattern x) q) .fits (some ∅)]
  rw [LifecycleClick.fittedOne]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,
      by simp [LifecycleClick.refused,state,l]⟩
  change LifecycleClick.apply (seen x) (state x .untyped (1/2) l)
    (.typeHole (row x).hole.id (key (pattern x))) (LifecycleClick.proposal x q .inadequate) = declined
  rw [LifecycleClick.proposal,LifecycleClick.applyTyping _ _ _ _ named ok (LifecycleClick.oneComparison ok)]
  rfl

theorem asksAgain (z : StartInput) (l : List LifecycleClick.Entry) (ps : Supply Unit)
    (none : ∀ i f t mark, LifecycleClick.EntryOn.noneFits i (seen z).textHash f t mark ∉ l)
    (old : ∀ (f : LifecycleClick.FitNote Unit) comparison, LifecycleClick.EntryOn.fitted f .fits comparison ∈ l →
      f.cited.textHash ≠ (seen z).textHash)
    (openWrite : ¬ LifecycleClick.closed (state z .untyped (1/2) l) (row z).hole.id (seen z).textHash .write) (plain : SituatedNextMove.extra (seen z) (state z .untyped (1/2) l) = []) :
    plan (state z .untyped (1/2) l) (seen z) ps = .act (.fitRow "initial") [] [] := by
  apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start])
  have one := LifecycleClick.newText (seen z) (state z .untyped (1/2) l) (row z) none old openWrite
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
    LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
  exact plain

def oldLast := state x .untyped (1/2) (declined.trail ++ [mismatch,mismatch])
def oldSave := LifecycleClick.appendPassive oldLast (.lengthReached 4 false false)

theorem oldClick : store' i₁ oldReply "a" = some oldSave := by
  have h := firstPair oldReply rfl declineTyping rfl
  dsimp only at h
  rw [oldDecline,show extend [pattern x] (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping =
    [pattern x] from rfl] at h
  have ask (l : List LifecycleClick.Entry) (ps : Supply Unit)
      (no : LifecycleClick.fitsInHand (seen x) (state x .untyped (1/2) l) (row x) = [])
      (clear : LifecycleClick.needsWrite "initial" (seen x).textHash l.reverse = false)
      (openWrite : ¬ LifecycleClick.closed (state x .untyped (1/2) l) "initial" (seen x).textHash .write) (plain : SituatedNextMove.extra (seen x) (state x .untyped (1/2) l) = []) :
      plan (state x .untyped (1/2) l) (seen x) ps = .act (.fitRow "initial") [] [] := by
    apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen x) (state x .untyped (1/2) l) (row x) = [.fitRow "initial"] := by
      rw [LifecycleClick.emptyOffer _ _ _ no]
      simpa [row,state,clear] using openWrite
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    exact plain
  let t := state x .untyped (1/2) (declined.trail ++ [mismatch])
  have a : plan declined (seen x) [pattern x] = .act (.fitRow "initial") [] [] := by
    apply ask _ _ _ rfl (by simp [state]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state])
    simp [LifecycleClick.fitsInHand,state,LifecycleClick.refused,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,seen,row]
    grind
  have stepOne : (step declined (seen x) (.fitRow "initial") .nothing).after = t := rfl
  have stepTwo : (step t (seen x) (.fitRow "initial") .nothing).after = oldLast := rfl
  have b' : plan t (seen x) [pattern x] = .act (.fitRow "initial") [] [] := by
    apply ask _ _ _ rfl (by simp [state,declined,mismatch]) (by apply SituatedNextMove.noTextList; simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,declined])
    simp [LifecycleClick.fitsInHand,declined,state,LifecycleClick.refused,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleClick.note,LifecycleClick.citation,pattern,LifecycleClick.patternOn,seen,row,mismatch]
    grind
  rw [store',h]
  rw [drive,a]
  dsimp only [performed]
  rw [show oldReply declined (seen x) (.fitRow "initial") = .nothing from rfl,stepOne,
    show (SituatedMove.step (seen x) declined (.fitRow "initial") .nothing).2 = seen x from rfl,
    show extend [pattern x] declined (seen x) (.fitRow "initial") .nothing = [pattern x] from rfl,
    drive,b']
  dsimp only [performed]
  rw [show oldReply t (seen x) (.fitRow "initial") = .nothing from rfl,stepTwo,
    show (SituatedMove.step (seen x) t (.fitRow "initial") .nothing).2 = seen x from rfl,
    show extend [pattern x] t (seen x) (.fitRow "initial") .nothing = [pattern x] from rfl,drive]
  have typed : (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).typed = false := by
    unfold MoveOn.typed
    rw [oldDecline]
    rfl
  simp [storeAt,closeStore,saveMoves,plannedLength,stepTwo,Ending.advance,TraceOn.saved,TraceOn.lengthEntry,typed,
    show fitStep.typed = false from rfl,show fitStep.heldResult = false from rfl,
    show (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).heldResult = false from rfl,
    show (step declined (seen x) (.fitRow "initial") .nothing).heldResult = false from rfl,
    show (step t (seen x) (.fitRow "initial") .nothing).heldResult = false from rfl,
    show (step declined (seen x) (.fitRow "initial") .nothing).typed = false from rfl,
    show (step t (seen x) (.fitRow "initial") .nothing).typed = false from rfl,
    show LifecycleClick.delivered oldLast = false from
    by simp [oldLast,state,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,row,LifecycleStart.start]]
  have made : fitStep.created = [.fitted (note (pattern x) q) .fits (some ∅)] := by
    change fitStep.after.trail.drop _ = _
    rw [firstSteps.1,LifecycleClick.fittedOne]
    rfl
  have unused : (step (LifecycleClick.fitted x q) (seen x) typeStep.action declineTyping).created = [] := rfl
  simp only [TraceOn.left,List.flatMap_cons,made,unused]
  simp [MoveOn.created,remaining,previousBare,oldLast,declined,state,
    LifecycleClick.refused,LifecycleClick.note,LifecycleClick.citation,LifecycleClick.judge,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    pattern,LifecycleClick.patternOn,seen,mismatch,step,row,oldSave,appendPassive]

def moved : StartInput :=
  {x with text := {x.text with source := {x.text.source with path := "elsewhere"}, receiptHash := "new"}}

theorem movedFile :
    let s := LifecycleClick.resume moved (some oldSave)
    s.mission.rows = (state moved .untyped (1/2) oldSave.trail).mission.rows ∧
    LifecycleClick.typingBelief s "initial" = 1/10 ∧
    (pattern x).patternHash ∈ LifecycleClick.refused "initial" moved.text.contentHash s ∧
    plan s (seen moved) [] = .act (.fitRow "initial") [] [] := by
  dsimp only
  have resumed : LifecycleClick.resume moved (some oldSave) = state moved .untyped (1/2) oldSave.trail := by
    simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      oldSave,LifecycleClick.appendPassive,oldLast,state,row,LifecycleStart.start,moved,x,input3,pin,fromRow]
  rw [resumed]
  refine ⟨rfl,?_,?_,?_⟩
  · norm_num [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide,moved]
  · simp [LifecycleClick.refused,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,moved]
  · apply askPlan _ _ _ _ (by simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start])
    have one : LifecycleClick.offer (seen moved) (state moved .untyped (1/2) oldSave.trail) (row moved) =
        [.fitRow "initial"] := by
      let t := state moved .untyped (1/2) oldSave.trail
      have old : (pattern x).patternHash ∈ LifecycleClick.refused (row moved).hole.id (seen moved).textHash t := by
        simp [LifecycleClick.refused,t,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
          LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,pattern,LifecycleClick.patternOn,moved]
        rfl
      have empty : LifecycleClick.fitsInHand (seen moved) t (row moved) = [] := by
        unfold LifecycleClick.fitsInHand
        change List.filterMap _ [.fitted (note (pattern x) q) .fits (some ∅),.typing (LifecycleClick.judge x q .inadequate),
          mismatch,mismatch,.lengthReached 4 false false] = []
        simp only [mismatch,List.filterMap_cons,List.filterMap_nil]
        rw [if_neg]
        rintro ⟨p,h,_,good,_⟩
        have hash : p.patternHash = (pattern x).patternHash := congrArg (fun f => f.cited.hash) h
        exact good (hash.symm ▸ old)
      rw [LifecycleClick.emptyOffer _ _ _ empty]
      simp [t,LifecycleClick.needsWrite,state,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch]
      rfl
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
      LifecycleHoleRows.Available] at one ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)
    apply SituatedNextMove.noTextList
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,oldSave,LifecycleClick.appendPassive,oldLast,declined]

/- The approved fit is supplied with its original reading. The next click
uses today's pin, types once and attempts the row without asking again. -/
namespace MovedFit

def saved := LifecycleClick.fitted moved q
def current := LifecycleClick.resume x (some saved)
def input := {atSave saved with patterns := fun _ => [pattern moved]}
def response : Reply := fun _ _ act => match act with
  | .typeHole .. => LifecycleClick.proposal moved q .adequate
  | _ => v₂
def known : List LifecycleClick.Entry := [.fitted (note (pattern moved) q) .fits (some ∅)]

theorem resumed : current = state x .untyped (1/2) known := by
  rw [current,saved,LifecycleClick.fittedOne]
  simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
    moved,x,input3,pin,fromRow,state,row,LifecycleStart.start,known]

theorem canType :
    LifecycleClick.heldFit (seen x) current "initial" (pattern moved) q ∧
    LifecycleFirstFit.EligibleIndex (seen x).text current.mission
      (LifecycleClick.judgments current.trail) (LifecycleClick.single (pattern moved))
      (LifecycleClick.only (pattern moved)) (row x) := by
  rw [resumed]
  refine ⟨⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys,pattern,LifecycleClick.patternOn]⟩,
    ⟨_,_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [LifecycleClick.refused,state,known]⟩,?_⟩
  have e := LifecycleClick.eligible moved known (by simp [LifecycleFirstFit.openQuestion,
    LifecycleClick.judgments,known])
  refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,?_,
    fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,?_,e.fresh,?_⟩
  · have c := e.fit.2.2.1
    exact ⟨rfl,by simp [LifecycleHoleContext.Filled,row],
      ⟨rfl,rfl,c.2.2⟩,rfl,by simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
         LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start],
      ⟨⟨(),by simp [LifecycleClick.single,LifecycleClick.only,pattern,LifecycleClick.patternOn]⟩,
       trivial,trivial,trivial⟩⟩
  · simp [LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,state,row,LifecycleStart.start,LifecycleClick.single,
      LifecycleClick.only,pattern,LifecycleClick.patternOn]
  · intro t h _ ne
    exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp h))).elim

theorem firstMove : plan current (seen x) [pattern moved] = .act typeStep.action [] [] := by
  have named := canType.1
  have ok := canType.2
  have one : LifecycleClick.offer (seen x) current (row x) =
      [.typeHole "initial" (key (pattern moved))] := by
    have full := LifecycleClick.fullFit _ named ok (LifecycleClick.oneComparison ok)
    rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ (LifecycleClick.lastFit _ named ok [] (by rw [resumed]; rfl) (by simp)) full,if_pos full]
    rfl
  apply typePlan _ _ _ (pattern moved) ?_ _ (by simp) ⟨rfl,⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩,row x,ok⟩
    (by apply SituatedNextMove.noTextList
        simp [resumed,LifecycleClick.workerReady,LifecycleClick.canFill,row,
          LifecycleSplit.parentStatement,state,known])
  · rw [resumed]
    exact LifecycleClick.freshOpen x ()
  rw [resumed] at one ⊢
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    Finset.subset_iff,state,row,LifecycleStart.start,LifecycleHoleWork.CanWork,LifecycleClick.canFill,
    LifecycleHoleRows.Available] at one ⊢
  exact (congrArg (fun z => insert Action.stop z.toFinset) one).trans (Finset.pair_comm _ _)

def typed := state x (.typed q) (1/2) (known ++ [.typing (LifecycleClick.judge x q .adequate)])
def done := state x (.filled q) (9/10) (typed.trail ++ [.fill q (evidence .passingWitness) (1/2) (9/10)])

theorem worked :
    (step current (seen x) typeStep.action (response current (seen x) typeStep.action)).after = typed ∧
    plan typed (seen x) [pattern moved] = .act (.attemptFill "initial") [] [] ∧
    (step typed (seen x) (.attemptFill "initial") v₂).after = done ∧ LifecycleClick.delivered done = true := by
  refine ⟨?_,?_,?_,?_⟩
  · change LifecycleClick.apply (seen x) current (.typeHole (row x).hole.id (key (pattern moved)))
      (.typing (pattern moved) q "adequacy-review" .adequate) = _
    rw [LifecycleClick.applyTyping _ _ _ _ canType.1 canType.2 (LifecycleClick.oneComparison canType.2)]
    unfold LifecycleFirstFit.write
    rw [resumed]
    rfl
  · have one : LifecycleClick.actions (seen x) typed = {.attemptFill "initial",.stop} :=
      SituatedMove.Example.typedMenu _ _ _ _
    apply fillPlan _ _ _ _ _ one rfl rfl (oneFactPlan _ _ _ one (by
      simp [typed,known,state,LifecycleClick.reported,LifecycleClick.workerHistory,row,LifecycleClick.judge,List.takeWhile_cons,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]) (by simp [typed,state]))
    simp [typed,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]
  · change LifecycleClick.apply (seen x) typed (.attemptFill "initial") v₂ = _
    rw [← show LifecycleClick.click (seen x) typed v₂ =
      LifecycleClick.apply (seen x) typed (.attemptFill "initial") v₂ from by
        rw [LifecycleClick.click]
        exact congrArg (fun a => LifecycleClick.apply (seen x) typed a v₂)
          (LifecycleClick.fillChoice (seen x) x q (1/2) _ rfl).1]
    rw [typed,v₂,LifecycleClick.fillClick _ _ _ _ _ (by rfl)]
    norm_num [done,typed,LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
      LifecycleTurn.Examples.instrument]
    rfl
  · simp [done,LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,state,row,LifecycleStart.start]

theorem next :
    let t := drive response plannedLength current (seen x) [pattern moved]
    click input response = .work (run raw) "a" (.act typeStep.action [] []) t ∧
    t.moves.map MoveOn.action = [typeStep.action,.attemptFill "initial"] ∧
    t.last = done ∧ t.ending = .delivered ∧
    t.last.trail.head? = some (.fitted (note (pattern moved) q) .fits (some ∅)) := by
  have fed : input.fed = raw := by
    simp [input,atSave,ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,input3,i₁,
      raw,show a.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,
      saved,LifecycleClick.fittedOne,LifecycleClick.state,LifecycleStart.row,LifecycleStart.start,
      LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,
      LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
      SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation]
  have lookup : WholeClick.lookup input 1 = some a := by simp [WholeClick.lookup,fed,disposed3]; rfl
  have d : decide input = .work (run raw) 1 a x current (seen x) (.act typeStep.action [] []) [pattern moved] := by
    unfold decide
    dsimp only
    simp only [fed,result3.1.1,lookup]
    rw [dif_neg (show a.kind ≠ .set [] by decide)]
    rw [show a.pin = some pin from rfl]
    dsimp only
    rw [if_neg (show ¬ ((input.text a.id).source ≠ pin ∨ (input.text a.id).contentHash ≠ pin.sha256) from by
      simp [input,atSave,input3])]
    change (if current.mission.entry.id ≠ "a" then _ else
      Decision.work (run raw) 1 a x current (seen x) (plan current (seen x) [pattern moved]) [pattern moved]) = _
    rw [firstMove]
    simp [resumed,state,LifecycleStart.start,x,fromRow,show a.id = "a" from rfl]
  dsimp only
  rw [click,d]
  refine ⟨?_,?_⟩
  · simp only [complete,show a.id = "a" from rfl,show startIssue input "a" = some .noList from rfl]
    exact congrArg (ClickRecordOn.work _ _ _) (by rw [← driveIssue response plannedLength current (seen x) [pattern moved]]; rfl)
  · simp only [show plannedLength = 4 from rfl,drive,performed,firstMove,worked.1,
      show (SituatedMove.step (seen x) current typeStep.action (response current (seen x) typeStep.action)).2 =
        seen x from rfl,show extend [pattern moved] current (seen x) typeStep.action
        (response current (seen x) typeStep.action) = [pattern moved] from rfl,worked.2.1,
      show response typed (seen x) (.attemptFill "initial") = v₂ from rfl,worked.2.2.1,
      show (SituatedMove.step (seen x) typed (.attemptFill "initial") v₂).2 = seen x from rfl,
      show extend [pattern moved] typed (seen x) (.attemptFill "initial") v₂ = [pattern moved] from rfl,
      show plan done (seen x) [pattern moved] = .heldAlready from SituatedMove.held _ _ _ _ worked.2.2.2]
    exact ⟨rfl,trivial,rfl,rfl⟩

end MovedFit

theorem typingChanged :
    let i := input₂ (store' i₁ oldReply)
    let s := LifecycleClick.resume y (i.saved "a")
    LifecycleClick.typingBelief oldSave "initial" = 1/10 ∧
    LifecycleClick.typingBelief s "initial" = 1/2 ∧
    SituatedFitRow.requestChance s "initial" = 1/4 ∧
    s.trail = oldSave.trail ∧
    plan s (seen y) [] = .act (.fitRow "initial") [] [] ∧
    click i replies = .noMission (run i.fed) := by
  dsimp only
  rw [show (input₂ (store' i₁ oldReply)).saved "a" = some oldSave from oldClick]
  have resumed : LifecycleClick.resume y (some oldSave) = state y .untyped (1/2) oldSave.trail := by
    simp [LifecycleClick.resume,LifecycleClick.resumeOn,LifecycleClick.refresh,LifecycleClick.reanchor,
      oldSave,LifecycleClick.appendPassive,oldLast,state,row,LifecycleStart.start,x,y,input3,pin,pin₂,fromRow,a₂]
    rfl
  rw [resumed]
  have prior : LifecycleClick.typingBelief (state y .untyped (1/2) oldSave.trail) "initial" = 1/2 := by
    simp [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,x,y,input3,pin,pin₂,fromRow,a₂,LifecycleFirstStep.Defaults.provisional]
  refine ⟨?_,prior,SituatedFitRow.restartedRequest _ _ prior,rfl,?_,?_⟩
  · norm_num [LifecycleClick.typingBelief,oldSave,LifecycleClick.appendPassive,oldLast,declined,mismatch,state,row,LifecycleClick.judge,
      LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      pattern,LifecycleClick.patternOn,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,
      show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide]
  · have pick : plan (state y .untyped (1/2) oldSave.trail) (seen y) [] = .act (.fitRow "initial") [] [] := by
      apply asksAgain
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch]
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch,LifecycleClick.note,LifecycleClick.citation,pattern,
          LifecycleClick.patternOn,seen,x,y,input3,pin,pin₂,fromRow,a₂]
      · simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,mismatch]
      · apply SituatedNextMove.noTextList
        simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,state,oldSave,LifecycleClick.appendPassive,oldLast,declined]
    exact pick
  · refine (noMission _ _ ?_).1
    have fed : (input₂ (store' i₁ oldReply)).fed = {raw₂ with feasible := failedChance} := by
      have openRow : LifecycleClick.delivered oldSave = false := by
        simp [oldSave,LifecycleClick.appendPassive,oldLast,declined,state,row,LifecycleStart.start,LifecycleClick.delivered,LifecycleClick.settled,
          LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
          LifecycleHoleContext.Filled,Finset.subset_iff]
      have saved : store' i₁ oldReply = Function.update i₁.saved "a" (some oldSave) := by
        funext id
        by_cases h : id = "a"
        · subst id; rw [Function.update_self]; exact oldClick
        · rw [Function.update_of_ne h]
          apply others_untouched
          intro a
          rw [firstPair oldReply rfl declineTyping rfl]
          intro he; cases he; exact h rfl
      rw [saved]
      simp [ClickInputOn.fed,input₂,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,
        i₁,input3,raw₂,raw,show a₂.id = "a" from rfl,show b.id = "b" from rfl,show e.id = "e" from rfl,openRow]
      constructor <;> funext id <;> by_cases eq : id = "a" <;> simp [eq,WholeClickDelivered.pending,oldSave,LifecycleClick.appendPassive,oldLast,declined,
        LifecycleClick.judgments,mismatch,state,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw,
        SelectionFeasibility.fromSave,SelectionFeasibility.readings,SelectionFeasibility.scan,SelectionFeasibility.observation,failedChance]
      exact show LifecycleHole.TypingVerdict.inadequate ≠ .adequate by decide
      exact SelectionFeasibility.mismatch
    rw [fed]
    exact (selectedSame (fun _ => false) failedChance).trans failedPick

end Changed

theorem no_benefit_today (st : Store) (fed : (input3 st).fed = raw) :
    SelectionBenefitRequired.revise b .candidate = .noBenefitStated ∧
    ∀ t, selected (run (input3 st).fed) = some t → lookup (input3 st) t ≠ some b := by
  refine ⟨rfl,?_⟩
  intro t h
  rw [fed] at h
  have e := Option.some.inj (h.symm.trans result3.1.1)
  rw [e, found3 _ fed]
  intro bad
  exact (by decide : "a" ≠ "b") (congrArg Row.id (Option.some.inj bad))

end Example
end
end DarkTower.WarMachine.WholeClick


namespace DarkTower.WarMachine.WholeClick
open LifecycleClick (SavedOn EntryOn ViewOn JudgedList SkimNote SkimReply SkimRefusal independentSeats appendPassive Passive fresh freshFor begun skimOnly resumeOn beforeFailures closesFailures failurePrior actions passiveActions refresh reanchor)
open SelectionRunRecord
open SelectionFeasibility (observation readings)
open SelectionMissionField (atTarget rankKey)
open SelectionBenefitUnrealised (intake)
open R20Step (Target)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A skim records the actual entry the reader saw, by its place in
the trail. Use work failures, including counted returns and length
endings, even if an operator later offsets their effect on the chance.
A negative skim is not a work failure. -/
def workFailure : EntryOn V → Bool
  | .skim _ | .naming _ => false
  | e => match observation e with
    | some (_, .recordedMismatch) => true
    | _ => false

def lastFailure (s : SavedOn V) :=
  (s.trail.zipIdx.reverse.find? (fun p => workFailure p.1)).map Prod.snd

def consumed (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String)
    (afterFailure : Bool) :=
  ∃ n, EntryOn.skim n ∈ s.trail ∧ n.used k afterFailure

def canRead (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String) :=
  ¬ consumed s k (lastFailure s).isSome

theorem lastFailureSkim (s : SavedOn V) (n : SkimNote) :
    lastFailure (appendPassive s (.skim n)) = lastFailure s := by
  simp [lastFailure,appendPassive,List.zipIdx_append,workFailure]

def skimRefusal (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String)
    (text : String) (a : SkimReply) : Option SkimRefusal :=
  if a.textHash ≠ k.2.2 then some .wrongHash
  else if ¬ (a.passage.startByte < a.passage.endByte ∧ a.passage.endByte ≤ text.utf8ByteSize) then
    some .outsideText
  else if !independentSeats a.reader a.judge then some .notIndependent
  else if a.receipt == "" then some .missingReceipt
  else if canRead s k then none else some .alreadyRead

/-- A row that failed may have a different failure from the mission's
latest work failure. Locate its own latest failure, after its last
pass or restoration. The location is in the original trail. -/
def rowFailure (s : SavedOn V) (id : String) :=
  ((s.trail.zipIdx.reverse.takeWhile fun e => !closesFailures id e.1).find?
    fun e => (failurePrior id e.1).isSome).map Prod.snd

def advanceRow (s : SavedOn V) (a : SkimReply) : Option (ℕ × ℚ × ℚ) := do
  guard (a.answer = .yes)
  let id ← a.row
  let i ← rowFailure s id
  let r ← s.mission.rows.find? (fun r => r.hole.id == id)
  guard (r.scope = .inScope ∧ ¬ LifecycleHoleContext.Filled r ∧ r.hole.resolver ≠ .operator)
  let b := LifecycleClick.prior s (.attemptFill id)
  return (i,b,LifecycleClick.update b .passingWitness)

/-- A yes naming an active row failure needs an explanation even when
the row cannot be raised. A prior refusal retains its own reason. -/
def skimChecked (s : SavedOn V) (n : SkimNote) :=
  if n.refusal.isSome then {n with raised := none}
  else if n.reply.words.toList.all Char.isWhitespace then
    if n.reply.answer = .yes ∧ ∃ id, n.reply.row = some id ∧ (rowFailure s id).isSome then
      {n with refusal := some .missingExplanation, raised := none}
    else {n with raised := none}
  else {n with raised := advanceRow s n.reply}

def saveReading (s : SavedOn V) (n : SkimNote) : SavedOn V :=
  let t := appendPassive s (.skim n)
  match n.raised with
  | none => t
  | some (_,_,b) =>
    let rows := t.mission.rows.map fun r =>
      if n.reply.row = some r.hole.id then {r with belief := some b} else r
    {t with mission := {t.mission with rows := rows}}


/-- Return to the ordinary instrument, not to the start value. -/
theorem retryBelief :
    LifecycleClick.update (1/10) .passingWitness = 1/2 ∧
    LifecycleClick.update (1/2) .recordedMismatch = 1/10 := by
  norm_num [LifecycleClick.update,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument,show LifecycleTurn.ObservationValue.recordedMismatch ≠ .passingWitness by decide]

theorem changedRow (s : SavedOn V) (n : SkimNote) (p : ℕ) (b d : ℚ)
    (yes : n.raised = some (p,b,d)) :
    (saveReading s n).mission.rows = s.mission.rows.map fun r =>
      if n.reply.row = some r.hole.id then {r with belief := some d} else r := by
  simp only [saveReading,yes,appendPassive]

theorem failureExplanation (s : SavedOn V) (n : SkimNote) (id : String)
    (ok : n.refusal = none) (yes : n.reply.answer = .yes) (row : n.reply.row = some id)
    (failed : (rowFailure s id).isSome)
    (empty : n.reply.words.toList.all Char.isWhitespace = true) :
    (skimChecked s n).refusal = some .missingExplanation ∧
    (saveReading s (skimChecked s n)).mission = s.mission ∧ readings (saveReading s (skimChecked s n)) = readings s := by
  simp [saveReading,skimChecked,ok,yes,row,failed,empty,SkimNote.observed,
    appendPassive,readings,SelectionFeasibility.scanSkim]

theorem noExplanation (s : SavedOn V) (n : SkimNote) (p : ℕ) (b d : ℚ)
    (ok : n.refusal = none) (yes : advanceRow s n.reply = some (p,b,d))
    (empty : n.reply.words.toList.all Char.isWhitespace = true) :
    (skimChecked s n).refusal = some .missingExplanation ∧
    (saveReading s (skimChecked s n)).mission = s.mission ∧ readings (saveReading s (skimChecked s n)) = readings s := by
  by_cases a : n.reply.answer = .yes
  · cases row : n.reply.row with
    | none => simp [advanceRow,a,row] at yes
    | some id =>
      apply failureExplanation s n id ok a row _ empty
      cases failed : rowFailure s id with
      | none => simp [advanceRow,a,row,failed] at yes
      | some _ => rfl
  · simp [advanceRow,a] at yes

theorem noRow (s : SavedOn V) (n : SkimNote) (h : advanceRow s n.reply = none) :
    (saveReading s (skimChecked s n)).mission = s.mission := by
  unfold skimChecked
  split_ifs <;> simp [saveReading,h,appendPassive]

theorem oneReading (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none) :
    consumed (saveReading s n) n.key n.failure.isSome :=
  ⟨n,by unfold saveReading; split <;> exact List.mem_append_right _ (List.mem_singleton_self _),by simp [SkimNote.used,ok]⟩

theorem spent (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (period : n.failure = lastFailure s) :
    ¬ canRead (saveReading s n) n.key := by
  unfold canRead
  have eq : lastFailure (saveReading s n) = lastFailure s := by
    unfold saveReading
    split <;> exact lastFailureSkim s n
  rw [eq,← period]
  exact not_not.mpr (oneReading s n ok)

/-- A row update requires a failure position. It spends the one
post-failure reading of the mission for these bytes, even if a different
row fails later. No later judgement reopens that question on this version. -/
theorem oneRaise (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (period : n.failure = lastFailure s) (_h : n.raised.isSome) :
    ¬ canRead (saveReading s n) n.key := spent s n ok period

theorem failureOfRow (s : SavedOn V) (id : String) (h : (rowFailure s id).isSome) :
    (lastFailure s).isSome := by
  unfold rowFailure at h
  cases eq : ((s.trail.zipIdx.reverse.takeWhile fun e => !closesFailures id e.1).find?
    fun e => (failurePrior id e.1).isSome) with
  | none => simp [eq] at h
  | some e =>
    have mem := (List.takeWhile_prefix _).subset (List.mem_of_find?_eq_some eq)
    have failed : workFailure e.1 = true := by
      have yes := List.find?_some eq
      cases he : e.1 <;> simp [he,failurePrior] at yes
      · simp [workFailure,observation,yes.2]
      · simp [workFailure,observation]
    unfold lastFailure
    cases last : s.trail.zipIdx.reverse.find? (fun p => workFailure p.1) with
    | none => exact (List.find?_eq_none.mp last e mem failed).elim
    | some _ => rfl

theorem rowReadAfter (s : SavedOn V) (a : SkimReply) (raised : (advanceRow s a).isSome) :
    (lastFailure s).isSome := by
  cases id : a.row with
  | none => simp [advanceRow,id] at raised
  | some i =>
    apply failureOfRow s i
    cases pos : rowFailure s i with
    | none => simp [advanceRow,id,pos] at raised
    | some _ => rfl

/-- An accepted row update spends this version's post-failure question.
A longer trail, even one containing further failures, cannot reopen it. -/
theorem barredAfterFailure (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none)
    (post : n.failure.isSome) (prior : EntryOn.skim n ∈ s.trail) (after : (lastFailure s).isSome) :
    ¬ canRead s n.key := by
  intro allowed
  exact allowed ⟨n,prior,by simp [SkimNote.used,ok,post,after]⟩


theorem noThird (s : SavedOn V) (k) (first : consumed s k false) (second : consumed s k true) :
    ¬ canRead s k := by
  unfold canRead
  cases (lastFailure s).isSome
  · exact not_not.mpr first
  · exact not_not.mpr second

theorem silentRefusal (s : SavedOn V) (n : SkimNote) (bad : n.refusal ≠ none) :
    readings (saveReading s n) = readings s := by
  have tr : (saveReading s n).trail = s.trail ++ [.skim n] := by
    unfold saveReading
    split <;> rfl
  rw [readings,tr,SelectionFeasibility.scanSkim]
  simp [SkimNote.observed,bad,readings]

theorem skimChance (s : SavedOn V) (n : SkimNote) (ok : n.refusal = none) :
    (SelectionFeasibility.fromSave (some (saveReading s n))).val =
      SelectionSkim.after (SelectionFeasibility.fromSave (some s)).val n.reply.answer := by
  have tr : (saveReading s n).trail = s.trail ++ [.skim n] := by
    unfold saveReading
    split <;> rfl
  change SelectionFeasibility.chance (SelectionFeasibility.belief (readings (saveReading s n))) = _
  rw [readings,tr,SelectionFeasibility.scanSkim,SelectionFeasibility.order List.perm_append_comm]
  simpa [SkimNote.observed,ok,SelectionFeasibility.fromSave,readings] using
    SelectionSkim.readChance (readings s) n.reply.answer

/-- A mission yet to start has a place to keep the skim. Its first
judged list is still available. Keep the list at the next trail position. -/
def readBase (i : ClickInputOn V) (row : SelectionMissionField.Row String)
    (h : row.kind ≠ .set []) :=
  (i.saved row.id).getD (fresh (LifecycleStart.fromRow row (i.text row.id) h) (i.fact row.id))

def skimAvailable (i : ClickInputOn V) (a : Account) :=
  let m := menu i.fed a
  (SelectionSkim.available m a ∅).filter fun t =>
    ∃ row pin, ∃ h : row.kind ≠ .set [], atTarget (intake a) t = some row ∧
      row.pin = some pin ∧ canRead (readBase i row h) (SelectionSkim.key row pin)

def skimNote (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) : SkimNote :=
  let m := menu i.fed a
  let p := m.feasible
  let k := SelectionSkim.key row pin
  let s := readBase i row h
  let rank := rankKey (intake a)
  let tied := SelectionSkim.leaders m p (skimAvailable i a)
  skimChecked s ⟨k,lastFailure s,reply,skimRefusal s k (i.view row.id).text reply,(p t).val,
    SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes)) (SelectionSkim.stopAt m),
    SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) (SelectionSkim.stopAt m),
    SelectionSkim.price m p t,
    tied.toList.filterMap (fun u => (atTarget (intake a) u).map fun x => (x.id,rank u)),
    rank t,none⟩

/-- The present best is the comparison for asking. The price itself is
the expectation of the two conditional best scores, even on a refused reply. -/
theorem skimNumbers (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) :
    let m := menu i.fed a
    let p := m.feasible
    let n := skimNote i a t row pin h reply
    n.before = (p t).val ∧
    n.ifYes = SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes)) (SelectionSkim.stopAt m) ∧
    n.ifNo = SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) (SelectionSkim.stopAt m) ∧
    n.price = SelectionSkim.price m p t ∧
    n.price = SelectionSkim.r n.before * n.ifYes + (1 - SelectionSkim.r n.before) * n.ifNo ∧
    (n.price < SelectionSkim.best (SelectionSkim.cost m p) (SelectionSkim.stopAt m) ↔
      SelectionSkim.price m p t < SelectionSkim.best (SelectionSkim.cost m p) (SelectionSkim.stopAt m)) := by
  dsimp only [skimNote,skimChecked]
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

/-- At the starting preference even the old default gives the same whole note. -/
theorem skimAtStart (i : ClickInputOn V) (a : Account) (t : Target)
    (row : SelectionMissionField.Row String) (pin : LiveField.SourcePin)
    (h : row.kind ≠ .set []) (reply : SkimReply) (start : i.preferences = LifecyclePreferenceTable.initial) :
    let m := menu i.fed a
    let p := m.feasible
    let n := skimNote i a t row pin h reply
    n = { n with
      ifYes := SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .yes))
      ifNo := SelectionSkim.best (SelectionSkim.cost m (SelectionSkim.step p t .no)) } := by
  have hc : (menu i.fed a).C = SelectionFeasibility.preference := by
    change LifecyclePreferenceTable.selectionC i.preferences = _
    rw [start,startingPreference]
  dsimp only [skimNote,skimChecked]
  rw [SelectionSkim.stopInitial _ hc]
  split_ifs <;> rfl

/-- Save one supplied answer between clicks. This is the write, not the
decision to ask. The loop must first check admission and strict gain. -/
def skimStore (i : ClickInputOn V) (t : Target) (reply : SkimReply) : StoreOn V :=
  match dispose i.fed with
  | .error _ => i.saved
  | .ok a =>
    match atTarget (intake a) t with
    | none => i.saved
    | some row =>
      if h : row.kind = .set [] then i.saved
      else match row.pin with
      | none => i.saved
      | some pin =>
        if (i.text row.id).source ≠ pin ∨ (i.text row.id).contentHash ≠ pin.sha256 ∨
            (i.view row.id).textHash ≠ pin.sha256 then i.saved
        else Function.update i.saved row.id
          (some (saveReading (readBase i row h) (skimNote i a t row pin h reply)))

theorem otherSkim (i : ClickInputOn V) (t : Target) (r : SkimReply) (id : String)
    (elsewhere : ∀ row, lookup i t = some row → id ≠ row.id) :
    skimStore i t r id = i.saved id := by
  unfold skimStore
  cases h : dispose i.fed with
  | error _ => rfl
  | ok a =>
    dsimp only
    cases j : atTarget (intake a) t with
    | none => rfl
    | some row =>
      have different := elsewhere row (by rw [lookup,h]; exact j)
      dsimp only
      split <;> try rfl
      cases row.pin with
      | none => rfl
      | some pin =>
        dsimp only
        split <;> simp [different]

theorem quietSkim (s : SavedOn V) (c : ViewOn V) (ps : Supply V) (n : SkimNote) (h : n.raised = none) :
    let t := saveReading s n
    t.mission.rows = s.mission.rows ∧ t.mission.wantOf = s.mission.wantOf ∧
    LifecycleClick.delivered t = LifecycleClick.delivered s ∧
    actions c t = actions c s ∧ plan t c ps = plan s c ps ∧
    (∀ id, beforeFailures id t.trail = beforeFailures id s.trail) ∧
    previousBare t.trail.reverse = previousBare s.trail.reverse := by
  dsimp only [saveReading]
  rw [h]
  have quiet : Passive (EntryOn.skim (V := V) n) := .inr (.inr (.inr (.inl ⟨_,rfl⟩)))
  exact ⟨rfl,rfl,rfl,passiveActions c s _ quiet,passivePlan s c _ quiet ps,by
    intro id
    simp [appendPassive,beforeFailures,closesFailures,failurePrior,List.findSome?_append],
    by simp [appendPassive,previousBare]⟩

theorem beforeStart (x : LifecycleStart.StartInput) (v : V) (n : SkimNote) (h : n.raised = none) :
    let s := saveReading (fresh x v) n
    begun (some s) = false ∧
    resumeOn x v (some s) none = saveReading (resumeOn x v none) n ∧
    ∀ l : JudgedList V, l.issue x.text.contentHash = none →
      (resumeOn x v (some s) (some l)).mission = (resumeOn x v none (some l)).mission := by
  dsimp only [saveReading]
  rw [h]
  refine ⟨rfl,?_,?_⟩
  · simp [resumeOn,appendPassive,fresh,freshFor,refresh,
      reanchor,LifecycleStart.start,LifecycleStart.row]
  · intro l ok
    simp [resumeOn,appendPassive,skimOnly,fresh,freshFor,ok]

theorem changedQuestion (s : SavedOn V) (k : String × (SelectionGOverCascades.SelectionPattern × String) × String) (new : ∀ n, EntryOn.skim n ∈ s.trail →
    n.key.2.2 ≠ k.2.2) : canRead s k := by
  rintro ⟨n,h,_,eq,_⟩
  exact new n h (congrArg (fun x => x.2.2) eq)

theorem likelihoods :
    SelectionSkim.r (2/3) = 19/30 ∧ SelectionSkim.after (2/3) .yes = 18/19 ∧
    SelectionSkim.r (18/19) = 163/190 ∧ SelectionSkim.after (18/19) .no = 2/3 ∧
    SelectionSkim.after (2/3) .no = 2/11 := by
  norm_num [SelectionSkim.after,SelectionSkim.r]

end
end DarkTower.WarMachine.WholeClick

namespace DarkTower.WarMachine.WholeClick.SkimExample
open WholeClick.Example
open LifecycleClick (SkimReply SkimNote begun appendPassive seen passage fresh freshFor resumeOn)
open SelectionMissionField.Example (a pin)
open SelectionFeasibility (readings)
noncomputable section

def reply : SkimReply := ⟨.yes,pin.sha256,⟨0,4⟩,"reader","judge","receipt",none,""⟩

def freshNote := skimNote i₁ account 1 a pin (by decide) reply
def saved := saveReading (LifecycleClick.resume x none) freshNote

theorem savedFirst :
    skimStore i₁ 1 reply "a" = some saved ∧
    begun (some saved) = false ∧ freshNote.refusal = none ∧
    readings saved = [.passingWitness] ∧
    ((input3 (skimStore i₁ 1 reply)).fed.feasible "a").val = 18/19 := by
  have ok : freshNote.refusal = none := by
    simp [freshNote,skimNote,skimChecked,skimRefusal,reply,SelectionSkim.key,canRead,consumed,readBase,
      i₁,input3,fixtureView,seen,passage,fresh,freshFor]
    decide +kernel
  have same : skimStore i₁ 1 reply "a" = some saved := by
    unfold skimStore
    rw [show i₁.fed = raw from rfl,disposed3]
    change Function.update i₁.saved "a" (some saved) "a" = _
    simp
  have clear : freshNote.raised = none := by
    simp [freshNote,skimNote,skimChecked,reply]
  have answer : freshNote.reply.answer = .yes := by
    simp [freshNote,skimNote,skimChecked,reply]
  have t : saved = appendPassive (LifecycleClick.resume x none) (.skim freshNote) := by
    simp [saved,saveReading,clear]
  refine ⟨same,by rw [t]; rfl,ok,?_,?_⟩
  · rw [t,SelectionFeasibility.skimReadings]
    simp only [SkimNote.observed,ok,Option.isNone_none,if_true,answer,SelectionSkim.observe]
    rfl
  · change (SelectionFeasibility.fromSave (skimStore i₁ 1 reply "a")).val = _
    rw [same,show saved = saveReading (LifecycleClick.resume x none) freshNote from rfl,skimChance _ _ ok]
    rw [show (SelectionFeasibility.fromSave (some (LifecycleClick.resume x none))).val = 2/3 from SelectionFeasibility.initial]
    rw [answer]
    exact SelectionSkim.readings.2.1

end
end DarkTower.WarMachine.WholeClick.SkimExample

namespace DarkTower.WarMachine.SituatedNextMove
open LifecycleClick (Action ViewOn SavedOn actions delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)
variable {T : ℕ} (ht : 2 ≤ T)
theorem startingTies (base : s.current = none) :
    holeTies c s = (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ b : ↥(holeMenu c s), LifecycleClick.scoreOn s (holeMenu c s) a ≤
        LifecycleClick.scoreOn s (holeMenu c s) b).image Subtype.val := by
  unfold holeTies
  simp only [startingOrder c s _ _ base, fixedScore]

/-- The two comparisons here use the same menu and plan winners. The
only replacement is the cost likelihood in the attempt and stop menu. -/
theorem startingChoice (hand : InHand c fits s) (base : s.current = none) :
    let fixed := (Finset.univ.filter fun a : ↥(holeMenu c s) =>
      ∀ b : ↥(holeMenu c s), LifecycleClick.scoreOn s (holeMenu c s) a ≤
        LifecycleClick.scoreOn s (holeMenu c s) b).image Subtype.val
    let a := (first (ordered c s) fixed).getD .stop
    choose c fits s ht hand = if delivered s then .done else
      (first (ordered c s) (additions c fits s ht hand)).getD
        (if a = .stop then (first (ordered c s) (writes c s)).getD .stop else a) := by
  dsimp only [choose,handOver]
  rw [startingTies c s base]

end DarkTower.WarMachine.SituatedNextMove
