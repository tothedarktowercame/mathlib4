import DarkTower.WarMachine.WholeClick

/-! # Occasions for work and operator help

This is a companion to a click record. Neither choice nor learning reads it.
Dates, stable occasion identifiers and evidence references are supplied by
the recorder. A checked account of help is an explicit statement by that
recorder. Missing coverage remains unknown. An open predecessor on the same row
leaves help uncertain because there is no completed record to clear it.
The count of needed occasions covers observed openings for offered steps.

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
  predecessor : Option Id := none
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
  h.predecessor.isNone && h.id == o.id && h.need == o.need && h.receipt != "" &&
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

/-- Use the first applicable closing. List order decides precedence even
when dates differ. A later withdrawal does not undo a closing. -/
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

def keeps (id : Id) : Event → Bool
  | .closed c => c.id != id
  | _ => true

theorem takeBeforeSkip (l : Log) (id : Id) (stop : Event → Bool)
    (keepStop : ∀ e, stop e = true → keeps id e = true) :
    (skipped l id).takeWhile (fun e => !stop e) =
      skipped (l.takeWhile (fun e => !stop e)) id := by
  induction l with
  | nil => rfl
  | cons e xs ih =>
    change ((e :: xs).filter (keeps id)).takeWhile (fun e => !stop e) =
      ((e :: xs).takeWhile (fun e => !stop e)).filter (keeps id)
    change ((xs.filter (keeps id)).takeWhile (fun e => !stop e)) =
      (xs.takeWhile (fun e => !stop e)).filter (keeps id) at ih
    cases b : stop e
    · cases h : keeps id e <;> simp [h,b,ih]
    · simp [keepStop e b,b]

theorem findClosingSkip (l : Log) (id : Id) (stop : Event → Bool)
    (keepStop : ∀ e, stop e = true → keeps id e = true) :
    (skipped l id).find? stop = l.find? stop := by
  induction l with
  | nil => rfl
  | cons e xs ih =>
    change ((e :: xs).filter (keeps id)).find? stop = _
    change (xs.filter (keeps id)).find? stop = xs.find? stop at ih
    cases b : stop e
    · cases h : keeps id e <;> simp [h,b,ih]
    · simp [keepStop e b,b]

def opensId (id : Id) : Event → Bool
  | .opened o => o.id == id
  | _ => false

def closesAt (o : Opening) (cutoff : Date) : Event → Bool
  | .closed c => canClose o cutoff c
  | _ => false

theorem keepsOpening (i j : Id) (e : Event) (h : opensId j e = true) : keeps i e = true := by
  cases e <;> simp_all [opensId,keeps]

theorem keepsOtherClosing (o : Opening) (cutoff : Date) (i : Id) (different : i ≠ o.id)
    (e : Event) (h : closesAt o cutoff e = true) : keeps i e = true := by
  cases e with
  | opened | helped => simp [closesAt] at h
  | closed c =>
    change canClose o cutoff c = true at h
    unfold canClose at h
    have eq : c.id = o.id := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    simp [keeps,eq,Ne.symm different]

def preOpening (l : Log) (o : Opening) := l.takeWhile fun e => !opensId o.id e

def preClosing (l : Log) (o : Opening) (cutoff : Date) :=
  preOpening l o ++ (afterOpening o.id l).takeWhile fun e => !closesAt o cutoff e

def firstClose (l : Log) (o : Opening) (cutoff : Date) :=
  ((afterOpening o.id l).find? (closesAt o cutoff)).bind fun
    | .closed c => some c
    | _ => none

def sameRow (a b : Need) : Bool :=
  match a.scope,b.scope with
  | .row i,.row j => a.mission == b.mission && i == j
  | _,_ => false

def predecessors (l : Log) (o : Opening) : List Opening :=
  let before := preOpening l o
  ((openings before).map Opening.id).filterMap fun id =>
    (firstOpening before id).filter fun p => sameRow p.need o.need

def helpEvents (l : Log) : List Help := l.filterMap fun
  | .helped h => some h
  | _ => none

def linked (hs : List Help) (o : Opening) (date : Date) (p : Opening) : List Help :=
  hs.filter fun h => h.id == o.id && h.need == o.need && h.predecessor == some p.id && decide (h.date ≤ date)

/-- A superseded or withdrawn predecessor clears only when its
record has no used or unresolved help. -/
def clears (before : Log) (hs : List Help) (o : Opening) (date : Date) (p : Opening) : Bool :=
  (linked hs o date p).any (fun h => h.use == .unused) ||
    match outcome before date p with
    | .alone => true
    | .withdrawnOrSuperseded =>
      !(hs.any fun h => (relevantHelp p date h ||
        (h.id == p.id && h.need == p.need && h.predecessor.isSome && decide (h.date ≤ date))) &&
        (used h || untested h))
    | _ => false

def withPredecessors (own : Outcome) (used clear : Bool) : Outcome :=
  match own with
  | .alone | .helpUnknown =>
    if used then .withHelp else if own = .alone ∧ clear then .alone else .helpUnknown
  | _ => own

theorem withPredecessorsAlone (own : Outcome) (used clear : Bool) :
    withPredecessors own used clear = .alone ↔ own = .alone ∧ used = false ∧ clear = true := by
  cases own <;> cases used <;> cases clear <;> decide

def carriedOutcome (l : Log) (cutoff : Date) (o : Opening) : Outcome :=
  let own := outcome l cutoff o
  match firstClose l o cutoff with
  | none => own
  | some c =>
    let before := preClosing l o cutoff
    let hs := helpEvents before
    let ps := predecessors l o
    withPredecessors own
      (ps.any fun p => (linked hs o c.date p).any used)
      (ps.all (clears before hs o c.date))

theorem helpEventsSkip (l : Log) (i : Id) : helpEvents (skipped l i) = helpEvents l := by
  induction l with
  | nil => rfl
  | cons e xs ih =>
    cases e with
    | opened o => simpa [helpEvents,skipped,List.filter_cons] using ih
    | closed c =>
      by_cases h : c.id = i <;> simpa [helpEvents,skipped,List.filter_cons,h] using ih
    | helped h => simpa [helpEvents,skipped,List.filter_cons] using congrArg (h :: ·) ih

theorem preOpeningSkip (l : Log) (o : Opening) (i : Id) :
    preOpening (skipped l i) o = skipped (preOpening l o) i :=
  takeBeforeSkip l i (opensId o.id) (keepsOpening i o.id)

theorem preClosingSkip (l : Log) (o : Opening) (cutoff : Date) (i : Id) (different : i ≠ o.id) :
    preClosing (skipped l i) o cutoff = skipped (preClosing l o cutoff) i := by
  rw [preClosing,preOpeningSkip,skippedSuffix,
    takeBeforeSkip _ _ _ (keepsOtherClosing o cutoff i different),preClosing]
  exact (List.filter_append _ _).symm

theorem firstCloseSkip (l : Log) (o : Opening) (cutoff : Date) (i : Id) (different : i ≠ o.id) :
    firstClose (skipped l i) o cutoff = firstClose l o cutoff := by
  simp only [firstClose,skippedSuffix,findClosingSkip _ _ _ (keepsOtherClosing o cutoff i different)]

theorem predecessorsSkip (l : Log) (o : Opening) (i : Id) :
    predecessors (skipped l i) o = predecessors l o := by
  simp [predecessors,preOpeningSkip,firstOpening,sameOpenings]

theorem ownSkip (l : Log) (cutoff : Date) (o : Opening) (i : Id) :
    outcome (skipped l i) cutoff o = if i = o.id then .stillOpen else outcome l cutoff o := by
  rw [outcome,skippedSuffix]
  split
  · rename_i h
    subst i
    exact leftOpen (afterOpening o.id l) ⟨0,0,cutoff⟩ o []
  · rename_i h
    exact otherUnchanged (afterOpening o.id l) cutoff o [] i h

theorem clearsSkip (l : Log) (hs : List Help) (o p : Opening) (date : Date) (i : Id)
    (h : clears (skipped l i) hs o date p = true) : clears l hs o date p = true := by
  unfold clears at h ⊢
  rw [ownSkip] at h
  by_cases eq : i = p.id
  · have unused : (linked hs o date p).any (fun h => h.use == .unused) = true := by simpa [eq] using h
    simp [unused]
  · simpa [eq] using h

theorem carriedAloneSkip (l : Log) (cutoff : Date) (o : Opening) (i : Id)
    (h : carriedOutcome (skipped l i) cutoff o = .alone) :
    carriedOutcome l cutoff o = .alone := by
  unfold carriedOutcome at h ⊢
  rw [ownSkip] at h
  by_cases eq : i = o.id
  · subst i
    cases close : firstClose (skipped l o.id) o cutoff <;> simp [close,withPredecessors] at h
  · simp only [if_neg eq,firstCloseSkip _ _ _ _ eq,preClosingSkip _ _ _ _ eq,
      helpEventsSkip,predecessorsSkip] at h
    cases close : firstClose l o cutoff with
    | none => simpa [close] using h
    | some c =>
      simp only [close,withPredecessorsAlone] at h ⊢
      refine ⟨h.1,h.2.1,List.all_eq_true.mpr fun p hp => ?_⟩
      exact clearsSkip _ _ _ _ _ _ (List.all_eq_true.mp h.2.2 p hp)

def status (log : Log) (p : Period) (id : Id) : Outcome :=
  ((firstOpening log id).map (carriedOutcome log p.cutoff)).getD .stillOpen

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

theorem skipAlone (l : Log) (p : Period) (i : Id) :
    (counts (skipped l i) p).alone ≤ (counts l p).alone := by
  change count (skipped l i) p .alone ≤ count l p .alone
  unfold count
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter,sameCohort] at hj ⊢
  refine ⟨hj.1,?_⟩
  have alone := hj.2
  unfold status at alone ⊢
  have same : firstOpening (skipped l i) j = firstOpening l j := by simp [firstOpening,sameOpenings]
  rw [same] at alone
  cases eq : firstOpening l j with
  | none => simp [eq] at alone
  | some o =>
    simp only [eq,Option.map_some,Option.getD_some] at alone ⊢
    exact carriedAloneSkip l p.cutoff o i alone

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

/-- Outstanding rows with none of the three measured offers. Report
these beside the observed opening count. -/
def notOffered (c : ViewOn V) (s : SavedOn V) : List Row :=
  s.mission.rows.filter fun r => decide
    ((LifecycleClick.owed s r).Nonempty ∧ dueRow c s r = [])

def notOfferedCount (c : ViewOn V) (s : SavedOn V) : Nat := (notOffered c s).length

theorem dueRowScope (c : ViewOn V) (s : SavedOn V) (r : Row) (k : Need)
    (h : k ∈ dueRow c s r) : k.scope = .row r.hole.id := by
  dsimp only [dueRow] at h
  split_ifs at h <;> simp_all [rowNeed] <;> grind

theorem dueRowEmpty (c : ViewOn V) (s : SavedOn V) (r : Row) :
    dueRow c s r = [] ↔
      Action.fitRow r.hole.id ∉ LifecycleClick.actions c s ∧
      (¬ ∃ k, Action.typeHole r.hole.id k ∈ LifecycleClick.actions c s) ∧
      Action.attemptFill r.hole.id ∉ LifecycleClick.actions c s := by
  dsimp only [dueRow]
  split_ifs <;> simp_all

theorem notOfferedDisjoint (c : ViewOn V) (s : SavedOn V) (r : Row)
    (h : r ∈ notOffered c s) (k : Need) (scope : k.scope = .row r.hole.id) : k ∉ due c s := by
  intro mem
  obtain ⟨t,_,offered⟩ := List.mem_flatMap.mp mem
  have same : t.hole.id = r.hole.id := Scope.row.inj ((dueRowScope c s t k offered).symm.trans scope)
  have empty := (of_decide_eq_true (List.mem_filter.mp h).2).2
  have no := (dueRowEmpty c s r).mp empty
  rw [← same] at no
  rw [(dueRowEmpty c s t).mpr no] at offered
  exact List.not_mem_nil offered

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
  if read.need.mission ≠ s.mission.entry.id ∨ read.need ∈ due c s then none else
  match read.result, read.need.scope with
  | .fit q, .row id =>
    if ∃ r ∈ s.mission.rows, r.hole.id = id ∧ rowNeed s r .fit = read.need ∧
        q ∈ LifecycleClick.typingKeys c s r then
      some ⟨read.need,read.atResult,none⟩ else none
  | .typing q, .row id =>
    if ∃ r ∈ s.mission.rows, r.hole.id = id ∧ rowNeed s r .typing = read.need ∧ r.hole.typing = .typed q then
      some ⟨read.need,read.atResult,none⟩ else none
  | .pass, .row _ =>
    if ∃ r ∈ LifecyclePlanBoundary.creditedRows s.mission, rowNeed s r .work = read.need then
      some ⟨read.need,read.atResult,some atCredit⟩ else none
  | _, _ => none

/-- The caller supplies the occasion id and closing date, and must link
the credit to the attempt that earned it. When one fill settles two
occasions, the second closes as superseded and remains in the denominator
without adding an independent completion. -/
def closeFrom (id : Id) (c : ViewOn V) (s : SavedOn V) (atClosing : Reading)
    (coverage : Coverage) (read : Checked) : Option Closing :=
  (witness c s atClosing.place read).map fun w => ⟨id,atClosing.date,.done w coverage⟩

theorem witnessLeavesNoNeed (c : ViewOn V) (s : SavedOn V) (atCredit : Place)
    (read : Checked) (w : Witness) (found : witness c s atCredit read = some w) :
    read.need ∉ due c s := by
  intro dueNow
  simp [witness,dueNow] at found

theorem closingLeavesNoNeed (id : Id) (c : ViewOn V) (s : SavedOn V) (atClosing : Reading)
    (coverage : Coverage) (read : Checked) (closing : Closing)
    (found : closeFrom id c s atClosing coverage read = some closing) :
    read.need ∉ due c s := by
  cases h : witness c s atClosing.place read with
  | none => simp [closeFrom,h] at found
  | some w => exact witnessLeavesNoNeed c s atClosing.place read w h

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
  .helped ⟨"two",typing "two",2,"operator-turn-2",some .clarify,.used (dated 2).place,none⟩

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
  .helped ⟨"one",typing row,d,"receipt",mark,u,none⟩

theorem helpExamples :
    counts [openAt "one", helpAt "two" 2 (some .clarify) (.used (dated 2).place),
      helpAt "one" 2 (some .explain) .unused, doneAt "one" 3 .checked,
      helpAt "one" 3 none (.used (dated 3).place)] week = ⟨1,1,0,0,0,0⟩ ∧
    counts [openAt "one", helpAt "one" 2 none (.used (dated 2).place),
      doneAt "one" 3 .checked] week = ⟨1,0,1,0,0,0⟩ ∧
    counts [openAt "one", helpAt "one" 5 none (.used (dated 5).place),
      doneAt "one" 3 .checked] week = ⟨1,1,0,0,0,0⟩ := by decide


def chainNeed : Kind → Need
  | .work => ⟨"mission",.row "one",.work,.statement "text-1" "the statement"⟩
  | k => ⟨"mission",.row "one",k,.text "text-1"⟩

def chainOpen (id : Id) (k : Kind) (d : Date) : Event :=
  .opened ⟨id,chainNeed k,dated d,"offered"⟩

def chainClose (id : Id) (k : Kind) (d : Date) : Event :=
  .closed ⟨id,d,.done ⟨chainNeed k,dated d,if k = .work then some (dated d).place else none⟩ .checked⟩

def fitHelp : Event :=
  .helped ⟨"F",chainNeed .fit,1,"operator-turn",some .clarify,.used (dated 2).place,none⟩

def fitAndType : Log :=
  [chainOpen "F" .fit 1,chainClose "F" .fit 2,chainOpen "T" .typing 3,chainClose "T" .typing 4]

def helpedFitAndType : Log :=
  [chainOpen "F" .fit 1,fitHelp,chainClose "F" .fit 2,chainOpen "T" .typing 3,chainClose "T" .typing 4]

theorem skipHelpedFit :
    counts helpedFitAndType week = ⟨2,0,1,0,0,1⟩ ∧
    counts (skipped helpedFitAndType "F") week = ⟨2,0,0,1,0,1⟩ := by decide

theorem skipIndependentFit :
    counts fitAndType week = ⟨2,2,0,0,0,0⟩ ∧
    counts (skipped fitAndType "F") week = ⟨2,0,0,1,0,1⟩ := by decide

def linkedFit (id : Id) (k : Kind) (u : Use) : Event :=
  .helped ⟨id,chainNeed k,1,"",none,u,some "F"⟩

def chainWithLinks (typingCheck workCheck : List Event) : Log :=
  [chainOpen "F" .fit 1,fitHelp,chainClose "F" .fit 2,chainOpen "T" .typing 3] ++
    typingCheck ++ [chainClose "T" .typing 4,chainOpen "W" .work 5] ++ workCheck ++ [chainClose "W" .work 6]

theorem carryFitHelp :
    counts (chainWithLinks [] []) week = ⟨3,0,1,0,0,2⟩ ∧
    counts (chainWithLinks [linkedFit "T" .typing (.used (dated 4).place)]
      [linkedFit "W" .work (.used (dated 6).place)]) week = ⟨3,0,3,0,0,0⟩ ∧
    counts (chainWithLinks [linkedFit "T" .typing .unused]
      [linkedFit "W" .work .unused]) week = ⟨3,2,1,0,0,0⟩ := by decide

theorem withdrawnBeforeTyping :
    counts [chainOpen "F" .fit 1,.closed ⟨"F",2,.withdrawn "ended"⟩,
      chainOpen "T" .typing 3,chainClose "T" .typing 4] week = ⟨2,1,0,0,1,0⟩ ∧
    counts [chainOpen "F" .fit 1,fitHelp,.closed ⟨"F",2,.withdrawn "ended"⟩,
      chainOpen "T" .typing 3,chainClose "T" .typing 4] week = ⟨2,0,0,0,1,1⟩ := by decide

section FitExamples
open scoped Classical
noncomputable section
open LifecycleClick (Action EntryOn ViewOn SavedOn note key fitsInHand typingKeys fullInHand)
open LifecycleClick (actions canFill waitingNeed met assumed settled owed)
open LifecycleClick (patternOn oneView passage samples keys listedPattern askable mayJudge missing refused)
open LifecycleClick.OmissionExample (startTwo)
open LifecycleClick (single only)
open LifecycleFirstFit (EligibleIndex)
open LifecycleHoleContext (held Filled)
open LifecycleHoleRows (Available)
open LifecycleStart (row)

def input := LifecycleStart.Example.single
def seed := startTwo input
def shortFit := patternOn input true
def wholeFit :=
  { shortFit with
    patternId := "whole"
    patternHash := "whole-v1"
    square := {shortFit.square with thenYields := Finset.univ} }
def shortView := oneView input true
def wholeView : ViewOn Bool := ⟨passage,input.text.contentHash,samples (keys [shortFit,wholeFit])⟩
def shortMove := WholeClick.step seed shortView (.fitRow "initial") (.fit [(shortFit,"only true",.fits)])
def wholeMove := WholeClick.step shortMove.after wholeView (.fitRow "initial")
  (.fit [(wholeFit,"both facts",.fits)])
def fitNeed := rowNeed seed (row input) .fit

theorem seedFacts : LifecycleClick.finish seed = ∅ := by
  ext v
  simp [seed,startTwo,LifecycleClick.finish,LifecycleFirstFit.factsHeld,LifecycleClick.fresh,LifecycleClick.freshFor,
    LifecycleStart.start,row,Filled]

theorem shortSaved :
    shortMove.after = {seed with trail := [.fitted (note shortFit "only true") .fits (some {false})]} := by
  have named : askable shortView seed "initial" shortFit := by
    simp [shortView,seed,startTwo,askable,listedPattern,oneView,keys,shortFit,patternOn,LifecycleClick.answered,refused]
  have no : missing seed "initial" shortFit = {false} := by
    rw [missing,seedFacts]
    exact (by decide : ({true,false} \ ∅) \ ({true} : Finset Bool) = {false})
  change LifecycleClick.apply shortView seed (.fitRow "initial") (.fit [(shortFit,"only true",.fits)]) = _
  simp only [LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [LifecycleClick.acceptedFit _ _ _ _ _ named ⟨rfl,rfl⟩,no]
  rfl

theorem wholeSaved :
    wholeMove.after = {seed with trail := [.fitted (note shortFit "only true") .fits (some {false}),
      .fitted (note wholeFit "both facts") .fits (some ∅)]} := by
  have named : askable wholeView shortMove.after "initial" wholeFit := by
    rw [shortSaved]
    simp [askable,listedPattern,wholeView,keys,wholeFit,shortFit,patternOn,
      LifecycleClick.answered,refused,note,LifecycleClick.citation]
  have no : missing shortMove.after "initial" wholeFit = ∅ := by
    unfold missing
    exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  change LifecycleClick.apply wholeView shortMove.after (.fitRow "initial")
    (.fit [(wholeFit,"both facts",.fits)]) = _
  simp only [LifecycleClick.apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
  rw [LifecycleClick.acceptedFit _ _ _ _ _ named ⟨rfl,by rw [shortSaved]; rfl⟩,no,shortSaved]
  rfl

theorem shortNotFull (c : ViewOn Bool) : ¬ fullInHand c shortMove.after (row input) := by
  rintro ⟨f,cmp,mem,_,_,_,_,full⟩
  rw [shortSaved] at mem full
  have eq : f = note shortFit "only true" := (EntryOn.fitted.inj (List.mem_singleton.mp mem)).1
  subst f
  change ({true,false} \ LifecycleClick.finish seed) ⊆ ({true} : Finset Bool) at full
  rw [seedFacts,Finset.sdiff_empty] at full
  exact (by decide : ¬ ({true,false} : Finset Bool) ⊆ {true}) full

theorem wholeInHand : key wholeFit ∈ typingKeys wholeView wholeMove.after (row input) := by
  have name : listedPattern wholeView "initial" wholeFit := by
    simp [listedPattern,wholeView,keys,wholeFit,shortFit,patternOn]
  have ok : EligibleIndex wholeView.text wholeMove.after.mission
      (LifecycleClick.judgments wholeMove.after.trail) (single wholeFit) (only wholeFit) (row input) := by
    have old := LifecycleClick.oneEligible input true
    rw [wholeSaved]
    refine ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,
      LifecycleFirstFit.openRow input old.fit.2.2.1 ?_
        ⟨⟨true,by simp [single,only,wholeFit,shortFit,patternOn]⟩,trivial,trivial,trivial⟩,
      old.work,?_,?_,?_⟩
    · simp [seed,startTwo,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,row,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    · have h : (LifecycleFirstFit.facts wholeMove.after.mission).holds = ∅ := by
        rw [wholeSaved]
        exact seedFacts
      rw [wholeSaved] at h
      rw [h]
      change ¬ (Finset.univ : Finset Bool) ⊆ ∅
      decide
    · simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have heldFull : LifecycleClick.heldFit wholeView wholeMove.after (row input).hole.id wholeFit "both facts" := by
    rw [wholeSaved]
    refine ⟨name,⟨wholeFit.judge,.fits,some ∅,by simp,⟨rfl,rfl⟩,rfl⟩,?_⟩
    simp [refused,wholeFit,shortFit,patternOn,note,LifecycleClick.citation]
  apply List.mem_filter.mpr
  refine ⟨LifecycleClick.inHand wholeView heldFull ok,decide_eq_true ?_⟩
  refine ⟨note wholeFit "both facts",some ∅,by rw [wholeSaved]; simp,rfl,rfl,rfl,⟨rfl,rfl⟩,?_⟩
  exact Finset.subset_univ _

theorem singleRowMenus :
    due shortView seed = [fitNeed] ∧ due wholeView shortMove.after = [fitNeed] ∧
    fitNeed ∉ due wholeView wholeMove.after := by
  have narrowKeys := (LifecycleClick.typingKeysEmpty wholeView shortMove.after (row input)).mpr (shortNotFull _)
  have shortRows : shortMove.after.mission.rows = [row input] := by rw [shortSaved]; rfl
  have f : fullInHand wholeView wholeMove.after (row input) := by
    by_contra no
    have empty := (LifecycleClick.typingKeysEmpty wholeView wholeMove.after (row input)).mpr no
    simpa [empty] using wholeInHand
  have m₁ : actions shortView seed = {.stop,.fitRow "initial"} := by
    simp [actions,LifecycleClick.menu,settled,seed,startTwo,LifecycleClick.fresh,LifecycleClick.freshFor,
      LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.offer,LifecycleClick.typingKeys,
      fullInHand,fitsInHand,LifecycleClick.needsWrite,Finset.pair_comm]
  have m₂ : actions wholeView shortMove.after = {.stop,.fitRow "initial"} := by
    have offerEq : LifecycleClick.offer wholeView shortMove.after (row input) = [.fitRow "initial"] := by
      rw [LifecycleClick.offer,narrowKeys]
      simp only [List.map_nil,List.nil_append,if_neg (shortNotFull _)]
      rw [shortSaved]
      simp [wholeView,LifecycleClick.needsWrite,row]
    have openRow : ¬ settled shortMove.after (row input) := by
      rw [shortSaved]
      simp [settled,seed,startTwo,LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,
        row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    have canType : LifecycleHoleWork.CanWork [row input] (row input)
        (.typeHole (row input).hole.id "") := by
      simp [LifecycleHoleWork.CanWork,Available,row]
    have noWork : ¬ canFill shortMove.after (row input) (row input).hole.id := by
      simp [canFill,row]
    rw [actions,LifecycleClick.menu,shortRows]
    simp [openRow,canType,noWork,offerEq,Finset.pair_comm]
  have fullRows : wholeMove.after.mission.rows = [row input] := by rw [wholeSaved]; rfl
  have absent : Action.fitRow "initial" ∉ actions wholeView wholeMove.after := by
    have h : Action.fitRow "initial" ∉ LifecycleClick.offer wholeView wholeMove.after (row input) := by
      simp [LifecycleClick.offersFitting,f]
    intro mem
    simp only [actions,LifecycleClick.menu,fullRows,Finset.mem_insert,List.mem_toFinset,
      List.mem_flatMap,List.mem_singleton] at mem
    rcases mem with bad | ⟨r,rfl,yes⟩
    · cases bad
    split_ifs at yes <;> simp_all
  refine ⟨?_,?_,?_⟩
  · have rs : seed.mission.rows = [row input] := rfl
    simp [due,dueRow,m₁,rs,show (row input).hole.id = "initial" from rfl,fitNeed]
  · have eq : rowNeed shortMove.after (row input) .fit = fitNeed := by rw [shortSaved]; rfl
    simp [due,dueRow,m₂,shortRows,eq,show (row input).hole.id = "initial" from rfl]
  · have eq : rowNeed wholeMove.after (row input) .fit = fitNeed := by rw [wholeSaved]; rfl
    have rows : wholeMove.after.mission.rows = [row input] := by rw [wholeSaved]; rfl
    simp only [due,rows,List.flatMap_cons,List.flatMap_nil,List.append_nil,dueRow,
      show (row input).hole.id = "initial" from rfl,if_neg absent,List.nil_append]
    split_ifs <;> simp_all [fitNeed,rowNeed]

def tryClosing (c : ViewOn Bool) (m : WholeClick.MoveOn Bool) (d : Date) :=
  ((reads c m (dated d) fitNeed).head?).bind (closeFrom "fit" c m.after (dated d) .checked)

theorem partialThenFull :
    tryClosing shortView shortMove 2 = none ∧ (tryClosing wholeView wholeMove 3).isSome = true := by
  have firstAt : shortMove.before = seed := rfl
  have nextAt : wholeMove.before = shortMove.after := rfl
  have firstResult : accepted (.fitted (note shortFit "only true") .fits (some {false})) fitNeed =
      some (.fit (key shortFit)) := by
    simp [accepted,fitNeed,rowNeed,version,shortFit,patternOn,note,LifecycleClick.citation,row,key]
  have nextResult : accepted (.fitted (note wholeFit "both facts") .fits (some ∅)) fitNeed =
      some (.fit (key wholeFit)) := by
    simp [accepted,fitNeed,rowNeed,version,wholeFit,shortFit,patternOn,note,LifecycleClick.citation,row,key]
  have before : seed.trail = [] := rfl
  have shortRead : (reads shortView shortMove (dated 2) fitNeed).head? =
      some ⟨fitNeed,⟨2,{(dated 2).place with trail := some 0}⟩,.fit (key shortFit)⟩ := by
    simp [reads,beforeMove,firstAt,singleRowMenus.1,before,shortSaved,firstResult,dated]
  have fullRead : (reads wholeView wholeMove (dated 3) fitNeed).head? =
      some ⟨fitNeed,⟨3,{(dated 3).place with trail := some 1}⟩,.fit (key wholeFit)⟩ := by
    rw [reads,if_pos (by simp [beforeMove,nextAt,singleRowMenus.2.1])]
    simp [nextAt,shortSaved,wholeSaved,nextResult,dated]
  have shortRows : shortMove.after.mission.rows = [row input] := by rw [shortSaved]; rfl
  have shortKeys := (LifecycleClick.typingKeysEmpty shortView shortMove.after (row input)).mpr (shortNotFull _)
  have covered : ∃ r ∈ wholeMove.after.mission.rows, r.hole.id = "initial" ∧
      rowNeed wholeMove.after r .fit = fitNeed ∧ key wholeFit ∈ typingKeys wholeView wholeMove.after r :=
    ⟨row input,by rw [wholeSaved]; exact List.mem_singleton_self _,rfl,by rw [wholeSaved]; rfl,wholeInHand⟩
  have mission : fitNeed.mission = wholeMove.after.mission.entry.id := by rw [wholeSaved]; rfl
  have sameScope : fitNeed.scope = .row "initial" := rfl
  simp only [tryClosing,shortRead,fullRead,Option.bind_some,closeFrom,Option.isSome_map,
    witness,mission,ne_eq,not_true_eq_false,singleRowMenus.2.2,or_self,if_false,sameScope]
  constructor
  · split <;> simp [shortRows,shortKeys]
  · simp [covered]

def closedWrite : SavedOn Bool :=
  {seed with trail := [.noAnswer .write "initial" input.text.contentHash "writer" "cannot supply"]}

def operatorRow := {row input with hole := {(row input).hole with
  typing := .typed "both facts", resolver := .operator}}
def reserved : SavedOn Bool := {seed with mission := {seed.mission with rows := [operatorRow]}}

theorem closedWriteNotOffered :
    notOffered shortView closedWrite = [row input] ∧ notOfferedCount shortView closedWrite = 1 := by
  simp [notOfferedCount,notOffered,closedWrite,seed,startTwo,shortView,oneView,owed,LifecycleClick.finish,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,row,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,Filled,LifecycleHoleContext.contextOf,dueRow,actions,LifecycleClick.menu,settled,
    LifecycleHoleWork.CanWork,canFill,Available,LifecycleClick.offer,LifecycleClick.typingKeys,
    fullInHand,fitsInHand,LifecycleClick.needsWrite,Finset.subset_iff]

theorem operatorNotOffered :
    notOffered shortView reserved = [operatorRow] ∧ notOfferedCount shortView reserved = 1 := by
  simp [notOfferedCount,notOffered,reserved,operatorRow,seed,startTwo,owed,LifecycleClick.finish,LifecycleClick.fresh,
    LifecycleClick.freshFor,LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    Filled,LifecycleHoleContext.contextOf,dueRow,actions,LifecycleClick.menu,settled,LifecycleHoleWork.CanWork,canFill,Available,
    Finset.subset_iff]

end
end FitExamples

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

theorem firstMenu : actions view initial = {.stop, .attemptFill "other"} := by
  simp [actions,LifecycleClick.menu,settled,initial,first,other,row,LifecycleClick.fresh,
    LifecycleClick.freshFor,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
    Finset.subset_iff,LifecycleHoleWork.CanWork,canFill,Available,waitingNeed,met,assumed,List.idxOf_cons]

theorem firstDue : due view initial = [otherNeed] := by
  unfold due dueRow
  simp only [firstMenu]
  simp [initial,first,other,row,otherNeed,rowNeed]

theorem waitingNotOffered :
    notOffered view initial = [first] ∧ notOfferedCount view initial = 1 := by
  unfold notOfferedCount notOffered
  simp only [dueRow,firstMenu]
  simp [LifecycleClick.owed,initial,first,other,row,LifecycleClick.finish,
    LifecycleClick.fresh,LifecycleClick.freshFor,LifecycleStart.start,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Filled,LifecycleHoleContext.contextOf]

theorem otherSaved :
    m₁.after.mission = {initial.mission with rows := [first,filled other]} ∧
    m₁.after.trail = [.fill "Show the other fact"
        {LifecycleClick.evidence .passingWitness with holeId := "other"} (1/2) (9/10)] := by
  simp [m₁,WholeClick.step,reply,SituatedMove.step,LifecycleClick.apply,LifecycleClick.prior,LifecycleClick.writeFill,initial,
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
  have plain : m₁.after.current = none := by rw [m₁,WholeClick.stepCurrent]; rfl
  rw [otherSaved.2]
  simp [LifecycleClick.apply,LifecycleClick.prior,plain,otherSaved.1,splits,otherSaved.2,first,other,row,canFill,Available,LifecycleClick.evidence,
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
  have noOffers : actions view m₂.after = {.stop} := by
    simp [actions,LifecycleClick.menu,finalSaved.1,filled,first,other,row,
      LifecycleHoleContext.fill,canFill,LifecycleHoleWork.CanWork]
  have noneDue : due view m₂.after = [] := by
    simp [due,dueRow,noOffers]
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
    simp only [ne_eq,same,not_true_eq_false,noneDue,List.not_mem_nil,or_self,if_false]
    change (if ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = otherNeed then _ else none).isSome = true
    simp [bc]
  · have same : firstNeed.mission = m₂.after.mission.entry.id := idEq.symm
    rw [witness]
    simp only [ne_eq,same,not_true_eq_false,noneDue,List.not_mem_nil,or_self,if_false]
    change (if ∃ r ∈ LifecyclePlanBoundary.creditedRows m₂.after.mission,
      rowNeed m₂.after r .work = firstNeed then _ else none).isSome = true
    simp [ac]

end
end RealClick

end Example

end DarkTower.WarMachine.OccasionRecord
