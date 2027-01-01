import DarkTower.WarMachine.WholeClick

/-! # Occasions for work and operator help

This is a companion to a click record. Neither choice nor learning reads it.
Dates, stable occasion identifiers and evidence references are supplied by
the recorder. A checked account of help is an explicit statement by that
recorder. Missing coverage remains unknown.

Learning over one click is a candidate answer for Joe, not his ruling. The
log can span clicks. It retains all openings. A later report may choose a
window or apply a fading rule to the measurements without rewriting events.
-/

namespace DarkTower.WarMachine.OccasionRecord

abbrev Date := Nat
abbrev Id := String

inductive Scope where
  | row (id : String)
  | other (name : String)
  deriving DecidableEq, Repr

inductive Kind where
  | fit | typing | work | other (name : String)
  deriving DecidableEq, Repr

inductive Version where
  | text (hash : String)
  | statement (textHash words : String)
  deriving DecidableEq, Repr

structure Need where
  mission : String
  scope : Scope
  kind : Kind
  version : Version
  deriving DecidableEq, Repr

structure Place where
  click : String
  move : Option Nat := none
  trail : Option Nat := none
  deriving DecidableEq, Repr

structure Reading where
  date : Date
  place : Place
  deriving DecidableEq, Repr

structure Opening where
  id : Id
  need : Need
  atBoundary : Reading
  trigger : String
  deriving DecidableEq, Repr

structure Witness where
  need : Need
  result : Reading
  credit : Option Place := none
  deriving DecidableEq, Repr

inductive Coverage where
  | unknown | checked
  deriving DecidableEq, Repr

inductive Disposition where
  | done (witness : Witness) (coverage : Coverage := .unknown)
  | withdrawn (reason : String)
  | superseded (reason : String)
  deriving DecidableEq, Repr

structure Closing where
  id : Id
  date : Date
  disposition : Disposition
  deriving DecidableEq, Repr

inductive Mark where
  | clarify | explain | disagree
  deriving DecidableEq, Repr

inductive Use where
  | unknown | unused | used (evidence : Place)
  deriving DecidableEq, Repr

structure Help where
  id : Id
  need : Need
  date : Date
  receipt : String
  mark : Option Mark
  use : Use
  deriving DecidableEq, Repr

inductive Event where
  | opened (o : Opening)
  | closed (c : Closing)
  | helped (h : Help)
  deriving DecidableEq, Repr

abbrev Log := List Event

structure RecordOn (V : Type) [Fintype V] [DecidableEq V] where
  click : WholeClick.ClickRecordOn V
  occasions : Log

def RecordOn.append {V : Type} [Fintype V] [DecidableEq V] (r : RecordOn V) (es : Log) :=
  {r with occasions := r.occasions ++ es}

theorem appendKeepsPrefix {V : Type} [Fintype V] [DecidableEq V] (r : RecordOn V) (es : Log) :
    r.occasions <+: (r.append es).occasions := ⟨es,rfl⟩

/-- The first opening owns the identifier throughout the log. -/
def opening : Event → Option Opening
  | .opened o => some o
  | _ => none

def openings (log : Log) := log.filterMap opening

def firstOpening (log : Log) (id : Id) := (openings log).find? fun o => o.id == id

def afterOpening (id : Id) : Log → Log
  | [] => []
  | .opened o :: xs => if o.id = id then xs else afterOpening id xs
  | _ :: xs => afterOpening id xs

inductive Outcome where
  | alone | withHelp | stillOpen | withdrawnOrSuperseded | helpUnknown
  deriving DecidableEq, Repr, Fintype

/-- A witness must belong to this occasion. A fill also needs credit. -/
def canClose (o : Opening) (cutoff : Date) (c : Closing) : Bool :=
  c.id == o.id && decide (o.atBoundary.date ≤ c.date ∧ c.date ≤ cutoff) &&
    match c.disposition with
    | .done w _ => w.need == o.need &&
        decide (o.atBoundary.date ≤ w.result.date ∧ w.result.date ≤ c.date) &&
        (o.need.kind != .work || w.credit.isSome)
    | _ => true

theorem workNeedsCredit (o : Opening) (cutoff : Date) (id : Id) (date : Date)
    (w : Witness) (coverage : Coverage) (work : o.need.kind = .work) (uncredited : w.credit = none) :
    canClose o cutoff ⟨id,date,.done w coverage⟩ = false := by
  simp [canClose,work,uncredited]

def relevantHelp (o : Opening) (closing : Date) (h : Help) : Bool :=
  h.id == o.id && h.need == o.need && h.receipt != "" &&
    decide (o.atBoundary.date ≤ h.date ∧ h.date ≤ closing)

def used (h : Help) : Bool :=
  match h.use with
  | .used _ => true
  | _ => false

def untested (h : Help) : Bool := h.use == .unknown

def closedOutcome (o : Opening) (prior : List Help) (c : Closing) : Outcome :=
  match c.disposition with
  | .done _ coverage =>
    let relevant := prior.filter (relevantHelp o c.date)
    if relevant.any used then .withHelp
    else if coverage == .checked && !(relevant.any untested) then .alone else .helpUnknown
  | _ => .withdrawnOrSuperseded

/-- Use the first applicable closing. Events at equal dates use list order. -/
def finish (o : Opening) (cutoff : Date) (prior : List Help) : Log → Outcome
  | [] => .stillOpen
  | .closed c :: xs =>
    if canClose o cutoff c then closedOutcome o prior c else finish o cutoff prior xs
  | .helped h :: xs => finish o cutoff (h :: prior) xs
  | _ :: xs => finish o cutoff prior xs

def outcome (log : Log) (cutoff : Date) (o : Opening) :=
  finish o cutoff [] (afterOpening o.id log)

/-- Events after the accepted closing cannot change its help status. -/
theorem firstClosing (o : Opening) (cutoff : Date) (us : List Help) (c : Closing)
    (tail : Log) (h : canClose o cutoff c = true) :
    finish o cutoff us (.closed c :: tail) = closedOutcome o us c := by simp [finish,h]

theorem otherNeedHelp (o : Opening) (date : Date) (h : Help) (other : h.need ≠ o.need) :
    relevantHelp o date h = false := by simp [relevantHelp,other]

theorem laterHelp (o : Opening) (date : Date) (h : Help) (later : date < h.date) :
    relevantHelp o date h = false := by simp [relevantHelp,not_le_of_gt later]

theorem markDoesNotMakeUse (h : Help) (m : Option Mark) : used {h with mark := m} = used h := rfl
theorem unmarkedUse (h : Help) (place : Place) : used {h with mark := none, use := .used place} = true := rfl

structure Period where
  start : Date
  endExclusive : Date
  cutoff : Date
  deriving DecidableEq, Repr

def inPeriod (p : Period) (o : Opening) :=
  decide (p.start ≤ o.atBoundary.date ∧ o.atBoundary.date < p.endExclusive ∧ o.atBoundary.date ≤ p.cutoff)

def cohort (log : Log) (p : Period) : Finset Id :=
  ((openings log).map Opening.id).toFinset.filter fun id =>
    ((firstOpening log id).any (inPeriod p)) = true

def status (log : Log) (p : Period) (id : Id) : Outcome :=
  ((firstOpening log id).map (outcome log p.cutoff)).getD .stillOpen

def count (log : Log) (p : Period) (k : Outcome) : ℕ :=
  ((cohort log p).filter fun id => status log p id = k).card

structure Counts where
  needed : ℕ
  alone : ℕ
  withHelp : ℕ
  stillOpen : ℕ
  withdrawnOrSuperseded : ℕ
  helpUnknown : ℕ
  deriving DecidableEq, Repr

def counts (l : Log) (p : Period) : Counts :=
  ⟨(cohort l p).card, count l p .alone, count l p .withHelp, count l p .stillOpen,
    count l p .withdrawnOrSuperseded, count l p .helpUnknown⟩

theorem byOccasion (l : Log) (p : Period) :
    ∑ k : Outcome, count l p k = (counts l p).needed := by
  simpa [count,counts]
    using Finset.sum_card_fiberwise_eq_card_filter (cohort l p) Finset.univ (status l p)

theorem totals (l : Log) (p : Period) :
    let c := counts l p
    c.alone + c.withHelp + c.stillOpen + c.withdrawnOrSuperseded + c.helpUnknown = c.needed := by
  have every : (Finset.univ : Finset Outcome) =
      {.alone,.withHelp,.stillOpen,.withdrawnOrSuperseded,.helpUnknown} := by decide
  have h := byOccasion l p
  rw [every] at h
  simp [Finset.sum_insert,Finset.sum_singleton] at h
  simp only [counts] at h ⊢
  omega

def rate (c : Counts) : Option ℚ :=
  if c.needed = 0 then none else some (c.alone / (c.needed : ℚ))

def possibleRate (c : Counts) : Option ℚ :=
  if c.needed = 0 then none else some ((c.alone + c.helpUnknown : ℕ) / (c.needed : ℚ))

theorem noNeed (c : Counts) (empty : c.needed = 0) : rate c = none ∧ possibleRate c = none := by
  simp [rate,possibleRate,empty]

/-- Remove closings for just this identifier. Keep every observed need and
every other action and observation. -/
def skipped (l : Log) (id : Id) : Log :=
  l.filter fun
    | .closed c => c.id != id
    | _ => true

theorem sameOpenings (l : Log) (id : Id) : openings (skipped l id) = openings l := by
  induction l with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | opened o => simpa [openings,skipped,opening,List.filter_cons] using congrArg (o :: ·) ih
    | closed c =>
      by_cases h : c.id = id <;> simpa [openings,skipped,opening,List.filter_cons,h] using ih
    | helped h => simpa [openings,skipped,opening,List.filter_cons] using ih

theorem sameCohort (l : Log) (p : Period) (id : Id) : cohort (skipped l id) p = cohort l p := by
  simp [cohort,firstOpening,sameOpenings]

theorem skippedSuffix (l : Log) (i j : Id) :
    afterOpening i (skipped l j) = skipped (afterOpening i l) j := by
  induction l with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [skipped,List.filter_cons] at ih ⊢
    · simp [afterOpening]
      split <;> simp_all
    · split <;> simpa [afterOpening] using ih
    · simpa [afterOpening] using ih

theorem leftOpen (l : Log) (p : Period) (o : Opening) (hs : List Help) :
    finish o p.cutoff hs (skipped l o.id) = .stillOpen := by
  induction l generalizing hs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [skipped,List.filter_cons] at ih ⊢
    · exact ih hs
    · rename_i c
      by_cases h : c.id = o.id
      · simpa [h] using ih hs
      · simpa [h,finish,canClose] using ih hs
    · rename_i h
      exact ih (h :: hs)

theorem otherUnchanged (l : Log) (cutoff : Date) (o : Opening) (hs : List Help) (i : Id)
    (other : i ≠ o.id) : finish o cutoff hs (skipped l i) = finish o cutoff hs l := by
  induction l generalizing hs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [skipped,List.filter_cons] at ih ⊢
    · exact ih hs
    · rename_i c
      by_cases h : c.id = i
      · simpa [h,other,finish,canClose] using ih hs
      · simp [h,finish,ih]
    · rename_i h
      exact ih (h :: hs)

theorem skipStatus (l : Log) (p : Period) (i j : Id) :
    status (skipped l i) p j = if j = i then .stillOpen else status l p j := by
  cases eq : (openings l).find? (fun o => o.id == j) with
  | none => simp [status,firstOpening,sameOpenings,eq]
  | some o =>
    have same : o.id = j := beq_iff_eq.mp (List.find?_some (p := fun (a : Opening) => a.id == j) eq)
    simp only [status,firstOpening,sameOpenings,eq,Option.map_some,Option.getD_some,
      outcome,skippedSuffix,same]
    by_cases h : j = i
    · rw [if_pos h, ← h, ← same]
      exact leftOpen (afterOpening o.id l) p o []
    · simp only [if_neg h]
      exact otherUnchanged (afterOpening j l) p.cutoff o [] i (by simpa [same] using Ne.symm h)

theorem skipAlone (l : Log) (p : Period) (i : Id) :
    (counts (skipped l i) p).alone ≤ (counts l p).alone := by
  change count (skipped l i) p .alone ≤ count l p .alone
  unfold count
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter,sameCohort,skipStatus] at hj ⊢
  refine ⟨hj.1,?_⟩
  split at hj <;> simp_all

theorem skipCannotRaise (l : Log) (p : Period) (i : Id) (a b : ℚ)
    (ha : rate (counts (skipped l i) p) = some a) (hb : rate (counts l p) = some b) :
    a ≤ b := by
  have hn : (counts (skipped l i) p).needed = (counts l p).needed := by
    simp [counts,sameCohort]
  by_cases z : (counts l p).needed = 0
  · simp [rate,z] at hb
  · simp [rate,hn,z] at ha hb
    rw [← ha, ← hb]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast skipAlone l p i

section Boundary
open LifecycleClick (SavedOn ViewOn Action EntryOn)
open LifecycleHoleRows (Row)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def version (r : Row) (k : Kind) : Version :=
  let hash := r.hole.place.reading.contentHash
  match k, r.hole.typing with
  | .work, .typed q | .work, .filled q => .statement hash q
  | _, _ => .text hash

def rowNeed (s : SavedOn V) (r : Row) (k : Kind) : Need :=
  ⟨s.mission.entry.id,.row r.hole.id,k,version r k⟩

/-- The menu is computed from the save and view. Read offers before choosing
among them. A blocked request does not erase its earlier opening. -/
def dueRow (c : ViewOn V) (s : SavedOn V) (r : Row) : List Need :=
  let menu := LifecycleClick.actions c s
  let id := r.hole.id
  (if Action.fitRow id ∈ menu then [rowNeed s r .fit] else []) ++
  (if ∃ k, Action.typeHole id k ∈ menu then [rowNeed s r .typing] else []) ++
  (if Action.attemptFill id ∈ menu then [rowNeed s r .work] else [])

def due (c : ViewOn V) (s : SavedOn V) : List Need := s.mission.rows.flatMap (dueRow c s)

def beforeMove (c : ViewOn V) (m : WholeClick.MoveOn V) := due c m.before

theorem sameBoundary (c : ViewOn V) (m n : WholeClick.MoveOn V) (same : m.before = n.before) :
    beforeMove c m = beforeMove c n := by simp [beforeMove,same]

inductive Result where
  | fit (key : String × String)
  | typing (statement : String)
  | pass
  deriving DecidableEq, Repr

structure Checked where
  need : Need
  atResult : Reading
  result : Result
  deriving DecidableEq, Repr

/-- Read an accepted trail entry and its target. A positive fit still needs
to be usable. A passing fill still needs credit. -/
def accepted (e : EntryOn V) (k : Need) : Option Result :=
  match e,k.kind,k.scope,k.version with
  | .fitted f .fits _, .fit, .row id, .text hash =>
    if f.cited.row = id ∧ f.cited.textHash = hash ∧ f.positive then
      some (.fit (f.cited.name,f.cited.hash)) else none
  | .typing b .., .typing, .row id, .text hash =>
    if b.before.id = id ∧ b.before.place.reading.contentHash = hash ∧
        b.before.typing = .untyped ∧ b.observation.verdict = .adequate ∧
        b.after.typing = .typed b.observation.proposal then
      some (.typing b.observation.proposal) else none
  | .fill q v .., .work, .row id, .statement _ words =>
    if q = words ∧ v.holeId = id ∧ v.value = .passingWitness then some .pass else none
  | _, _, _, _ => none

/-- Only examine new saved entries on the actual move. The work statement's
source version comes from the earlier save, separate from the artifact hash. -/
def reads (c : ViewOn V) (m : WholeClick.MoveOn V) (atResult : Reading) (k : Need) : List Checked :=
  if k ∈ beforeMove c m then
    ((m.after.trail.drop m.before.trail.length).zipIdx m.before.trail.length).filterMap fun (e,i) =>
      (accepted e k).map fun result => ⟨k,{atResult with place := {atResult.place with trail := some i}},result⟩
  else []

/-- A later boundary may supply credit for a previously recorded passing
result. It cannot supply the passing result itself. -/
def witness (c : ViewOn V) (s : SavedOn V) (atCredit : Place) (read : Checked) : Option Witness :=
  if read.need.mission ≠ s.mission.entry.id then none else
  match read.result, read.need.scope with
  | .fit q, .row id =>
    if ∃ r ∈ s.mission.rows, r.hole.id = id ∧ rowNeed s r .fit = read.need ∧
        q ∈ LifecycleClick.fitsInHand c s r then
      some ⟨read.need,read.atResult,none⟩ else none
  | .typing q, .row id =>
    if ∃ r ∈ s.mission.rows, r.hole.id = id ∧ rowNeed s r .typing = read.need ∧ r.hole.typing = .typed q then
      some ⟨read.need,read.atResult,none⟩ else none
  | .pass, .row _ =>
    if ∃ r ∈ LifecyclePlanBoundary.creditedRows s.mission, rowNeed s r .work = read.need then
      some ⟨read.need,read.atResult,some atCredit⟩ else none
  | _, _ => none

/-- The caller supplies the occasion's id and the closing date. The count
checks that the close and its witness agree with the opening. -/
def closeFrom (id : Id) (c : ViewOn V) (s : SavedOn V) (atClosing : Reading)
    (coverage : Coverage) (read : Checked) : Option Closing :=
  (witness c s atClosing.place read).map fun w => ⟨id,atClosing.date,.done w coverage⟩

theorem refusedEntry (k : Need) (a : Action) (why : LifecycleClick.Rejection)
    (answer : LifecycleClick.Answer V) :
    accepted (.rejected a why answer) k = none := by cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

theorem unansweredEntry (k : Need) (req : LifecycleClick.Request) (row hash who words : String) :
    accepted (.noAnswer (V := V) req row hash who words) k = none := by
  cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

theorem negativeFit (k : Need) (row hash who words : String) :
    accepted (.noneFits (V := V) row hash who words) k = none := by
  cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

theorem fitDidNotPass (k : Need) (f : LifecycleClick.FitNote V)
    (verdict : DarkTower.AIF.CascadeBuild.Verdict) (comparison : Option (Finset V))
    (negative : verdict ≠ .fits) :
    accepted (.fitted f verdict comparison) k = none := by
  cases verdict with
  | fits => exact (negative rfl).elim
  | doesNot | couldNotSay => cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

theorem inadequateTyping (k : Need) (b : LifecycleHole.TypingBreadcrumb)
    (omitted found covered : Finset V) (said : LifecycleHole.TypingVerdict) (words : String)
    (negative : b.observation.verdict ≠ .adequate) :
    accepted (.typing b omitted said found covered words) k = none := by
  rcases k with ⟨_,scope,kind,version⟩
  cases kind <;> cases scope <;> cases version <;> first | rfl | simp [accepted,negative]

theorem workFailed (k : Need) (q : String) (v : LifecycleTurn.HoleObservation) (b a : ℚ)
    (assumptions : List String) (audit : Option LifecycleClick.FillAudit)
    (negative : v.value ≠ .passingWitness) :
    accepted (.fill (V := V) q v b a assumptions audit) k = none := by
  rcases k with ⟨_,scope,kind,version⟩
  cases kind <;> cases scope <;> cases version <;> first | rfl | simp [accepted,negative]

theorem workReported (k : Need) (row statement worker reason receipt : String) (b a : ℚ)
    (assumptions : List String) (hash : String) :
    accepted (.notDone (V := V) row statement worker reason receipt b a assumptions hash) k = none := by
  cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

theorem returnedEntry (k : Need) (why : LifecycleClick.ReturnReasons) (held : Bool) :
    accepted (.returned (V := V) why held) k = none := by
  cases k.kind <;> cases k.scope <;> cases k.version <;> rfl

end
end Boundary

namespace Example

def typing (row : String) : Need := ⟨"mission",.row row,.typing,.text "text-1"⟩
def dated (d : Date) : Reading := ⟨d,⟨"example",none,none⟩⟩
def openAt (row : String) : Event := .opened ⟨row,typing row,dated 1,"fit can be typed"⟩
def doneAt (row : String) (d : Date) (coverage : Coverage) : Event :=
  .closed ⟨row,d,.done ⟨typing row,dated d,none⟩ coverage⟩
def clarification : Event :=
  .helped ⟨"two",typing "two",2,"operator-turn-2",some .clarify,.used (dated 2).place⟩

def week : Period := ⟨1,8,7⟩
def four : Log :=
  [openAt "one",openAt "two",openAt "three",openAt "four",clarification,
    doneAt "one" 3 .checked,doneAt "two" 3 .checked,doneAt "four" 4 .unknown]
def nextCut : Period := {week with cutoff := 10}
def later : Log := four ++ [doneAt "three" 9 .checked]
def threeAlone : Log :=
  [openAt "one",openAt "two",openAt "three",openAt "four",
    doneAt "one" 3 .checked,doneAt "two" 3 .checked,doneAt "four" 4 .checked]

theorem fourTyping :
    counts four week = ⟨4,1,1,1,0,1⟩ ∧ rate (counts four week) = some (1/4) ∧
      possibleRate (counts four week) = some (2/4) := by
  have h : counts four week = ⟨4,1,1,1,0,1⟩ := by decide
  rw [h]
  norm_num [rate,possibleRate]

theorem laterCutoff :
    counts later week = ⟨4,1,1,1,0,1⟩ ∧ counts later nextCut = ⟨4,2,1,0,0,1⟩ ∧
      rate (counts later nextCut) = some (2/4) ∧
      possibleRate (counts later nextCut) = some (3/4) := by
  have before : counts later week = ⟨4,1,1,1,0,1⟩ := by decide
  have after : counts later nextCut = ⟨4,2,1,0,0,1⟩ := by decide
  rw [before,after]
  norm_num [rate,possibleRate]

def successful (c : Counts) := c.alone + c.withHelp + c.helpUnknown

theorem comparison :
    successful (counts four week) = 3 ∧ successful (counts threeAlone week) = 3 ∧
      counts threeAlone week = ⟨4,3,0,1,0,0⟩ ∧ rate (counts threeAlone week) = some (3/4) := by
  have observed : counts four week = ⟨4,1,1,1,0,1⟩ := fourTyping.1
  have all : counts threeAlone week = ⟨4,3,0,1,0,0⟩ := by decide
  rw [observed,all]
  norm_num [successful,rate]

def replayed : Log := four ++ [openAt "two",clarification,doneAt "two" 3 .checked]

theorem retriesCountOnce : counts replayed week = counts four week := by decide

def helpAt (row : String) (d : Date) (mark : Option Mark) (u : Use) : Event :=
  .helped ⟨"one",typing row,d,"receipt",mark,u⟩

theorem helpExamples :
    counts [openAt "one", helpAt "two" 2 (some .clarify) (.used (dated 2).place),
      helpAt "one" 2 (some .explain) .unused, doneAt "one" 3 .checked,
      helpAt "one" 3 none (.used (dated 3).place)] week = ⟨1,1,0,0,0,0⟩ ∧
    counts [openAt "one", helpAt "one" 2 none (.used (dated 2).place),
      doneAt "one" 3 .checked] week = ⟨1,0,1,0,0,0⟩ ∧
    counts [openAt "one", helpAt "one" 5 none (.used (dated 5).place),
      doneAt "one" 3 .checked] week = ⟨1,1,0,0,0,0⟩ := by decide


section RealClick
open scoped Classical
noncomputable section
open LifecycleClick (actions canFill waitingNeed met assumed settled)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)
open WholeClick.Example (q)
open WholeClick.Example.TwoFacts (view initial first other m₁ m₂ reply)

attribute [local simp] WholeClick.Example.TwoFacts.uncredited

def otherNeed := rowNeed initial other .work
def firstNeed := rowNeed initial first .work

def filled (r : LifecycleHoleRows.Row) :=
  {LifecycleHoleContext.fill r with belief := some (9/10)}

theorem firstDue : due view initial = [otherNeed] := by
  have menu : actions view initial = {.stop, .attemptFill "other"} := by
    simp [actions,LifecycleClick.menu,settled,initial,first,other,row,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons]
  unfold due dueRow
  simp only [menu]
  simp [initial,first,other,row,otherNeed,rowNeed]

theorem otherSaved :
    m₁.after.mission = {initial.mission with rows := [first,filled other]} ∧
    m₁.after.trail = [.fill "Show the other fact"
        {LifecycleClick.evidence .passingWitness with holeId := "other"} (1/2) (9/10)] := by
  simp [m₁,WholeClick.step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.writeFill,initial,
    first,other,row,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,LifecycleClick.update,
    LifecycleTurn.Examples.instrument,filled,LifecycleHoleContext.fill]
  norm_num

theorem secondDue : due view m₁.after = [firstNeed] := by
  have menu : actions view m₁.after = {.stop, .attemptFill "initial"} := by
    simp [actions,LifecycleClick.menu,settled,m₁,WholeClick.step,reply,SituatedMove.step,LifecycleClick.apply,
      LifecycleClick.writeFill,initial,first,other,row,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.evidence,LifecycleTurn.JudgeIndependent,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,waitingNeed,met]
  unfold due dueRow
  simp only [menu,otherSaved.1]
  simp [first,other,row,filled,LifecycleHoleContext.fill,firstNeed,rowNeed,otherSaved.1]

-- This run keeps the same view at both boundaries.
def twoFactsNeeds (r : WholeClick.ClickRecordOn Bool) : List (List Need) :=
  match r with
  | .work _ _ _ trace => trace.moves.map (beforeMove view)
  | _ => []

theorem realDue : twoFactsNeeds (WholeClick.click WholeClick.Example.TwoFacts.input reply) =
    [[otherNeed],[firstNeed]] := by
  rw [WholeClick.Example.TwoFacts.whole.1]
  change [due view initial, due view m₁.after] = _
  rw [firstDue,secondDue]

theorem finalSaved :
    m₂.after.mission = {initial.mission with rows := [filled first,filled other]} ∧
    m₂.after.trail = m₁.after.trail ++ [.fill q (LifecycleClick.evidence .passingWitness) (1/2) (9/10)] := by
  have splits : m₁.after.splits = [] := LifecycleClick.applySplits _ _ _ _ (by simp [LifecycleClick.reviewMove,reply])
  change (LifecycleClick.apply view m₁.after (.attemptFill "initial")
    (.fill q (LifecycleClick.evidence .passingWitness))).mission = _ ∧
    (LifecycleClick.apply view m₁.after (.attemptFill "initial")
    (.fill q (LifecycleClick.evidence .passingWitness))).trail = _
  rw [otherSaved.2]
  simp [LifecycleClick.apply,otherSaved.1,splits,otherSaved.2,first,other,row,canFill,Available,LifecycleClick.evidence,
    LifecycleTurn.JudgeIndependent,LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.obs,
    waitingNeed,met,settled,assumed,LifecycleHoleContext.fill,Filled,LifecycleClick.writeFill,filled,
    LifecycleClick.update,LifecycleTurn.Examples.instrument]
  norm_num

def resultAt (move : Nat) : Reading := ⟨1,⟨"two-facts",some move,none⟩⟩

theorem realPassing :
    reads view m₁ (resultAt 0) otherNeed =
      [⟨otherNeed,⟨1,⟨"two-facts",some 0,some 0⟩⟩,.pass⟩] ∧
    reads view m₂ (resultAt 1) firstNeed =
      [⟨firstNeed,⟨1,⟨"two-facts",some 1,some 1⟩⟩,.pass⟩] := by
  have firstAt : m₁.before = initial := rfl
  have secondAt : m₂.before = m₁.after := rfl
  simp [reads,beforeMove,firstAt,secondAt,firstDue,secondDue,otherSaved.2,finalSaved.2,
    show initial.trail = [] from rfl,accepted,otherNeed,firstNeed,rowNeed,version,
    first,other,row,resultAt,LifecycleClick.evidence]

theorem realClosed :
    let atEnd := resultAt 1
    ((reads view m₁ (resultAt 0) otherNeed).head?.bind
      (closeFrom "other-work" view m₂.after atEnd .unknown)).isSome = true ∧
    ((reads view m₂ (resultAt 1) firstNeed).head?.bind
      (closeFrom "initial-work" view m₂.after atEnd .unknown)).isSome = true := by
  have b : LifecyclePlanBoundary.credited m₂.after.mission (filled other) := by
    simp [filled,other,row,LifecycleHoleContext.fill,Filled]
  have a : LifecyclePlanBoundary.credited m₂.after.mission (filled first) := by
    apply LifecyclePlanBoundary.creditRule
    · simp [filled,first,row,LifecycleHoleContext.fill,Filled]
    · intro i hi
      have eq : i = "other" := by simpa [filled,first,row,LifecycleHoleContext.fill] using hi
      exact ⟨filled other,by simp [finalSaved.1],eq.symm,.inl b⟩
  have bm : filled other ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission :=
    (LifecyclePlanBoundary.creditedMem _ _).mpr ⟨by simp [finalSaved.1],b⟩
  have am : filled first ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission :=
    (LifecyclePlanBoundary.creditedMem _ _).mpr ⟨by simp [finalSaved.1],a⟩
  have idEq : m₂.after.mission.entry.id = initial.mission.entry.id := by rw [finalSaved.1]
  have bw : rowNeed m₂.after (filled other) .work = otherNeed := by
    simp [rowNeed,otherNeed,idEq,version,filled,other,row,LifecycleHoleContext.fill]
  have aw : rowNeed m₂.after (filled first) .work = firstNeed := by
    simp [rowNeed,firstNeed,idEq,version,filled,first,row,LifecycleHoleContext.fill]
  have bc : ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = otherNeed := ⟨_,bm,bw⟩
  have ac : ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = firstNeed := ⟨_,am,aw⟩
  simp only [realPassing.1,realPassing.2,List.head?_cons,Option.bind_some,closeFrom,Option.isSome_map]
  constructor
  · have same : otherNeed.mission = m₂.after.mission.entry.id := idEq.symm
    rw [witness]
    simp only [ne_eq,same,not_true_eq_false,if_false]
    change (if ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = otherNeed then _ else none).isSome = true
    simp [bc]
  · have same : firstNeed.mission = m₂.after.mission.entry.id := idEq.symm
    rw [witness]
    simp only [ne_eq,same,not_true_eq_false,if_false]
    change (if ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = firstNeed then _ else none).isSome = true
    simp [ac]

end
end RealClick

end Example

end DarkTower.WarMachine.OccasionRecord
