import DarkTower.WarMachine.PatternTheta
import DarkTower.WarMachine.LifecycleSplit
import DarkTower.WarMachine.SelectionFeasibilityTrail

/-!
The mission's own `EntryOn` and `SplitEntry` are the record. Read them
without changing either. A use with no work yet has an empty list of
results. A fit alone supplies nothing. The two typing verdicts are the
judge's word and the effective reading, respectively. Neither is a work
result. A division's review and its acceptance are also distinct.

`PatternTheta.witnessedOutcomes` needs a witnessed Boolean for an actual
fire. Here the outcomes are still dated by their receipts or revisions.
No choice of a Boolean, count update or change to `clickReading` is made.
-/

namespace DarkTower.WarMachine.PatternUse
open LifecycleClick (SavedOn EntryOn SplitEntry)
open LifecycleHole (TypingVerdict TypingBreadcrumb)
open LifecycleTurn (ObservationValue HoleObservation EvidenceProvenance)
open SelectionFeasibility (Attempt)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

inductive Purpose where
  | typing (statement : String) (said effective : TypingVerdict) (receipt : EvidenceProvenance)
  | split (name : String) (accepted : Bool) (review : Option TypingVerdict)
      (parts : List (String × String))
  deriving DecidableEq

/-- A position in the trail or in the split ledger distinguishes two
uses even when the row, statement and pattern are identical. -/
structure Use where
  mission : String
  row : String
  pattern : Option (String × String)
  place : Nat
  purpose : Purpose
  deriving DecidableEq

def typing (mission : String) (n : Nat) (b : TypingBreadcrumb) (said : TypingVerdict) : Use :=
  ⟨mission,b.before.id,b.observation.pattern,n,
    .typing b.observation.proposal said b.observation.verdict b.observation.evidence.evidence⟩

def division (mission : String) (n : Nat) (s : SplitEntry V) : Use :=
  let p := s.proposal
  ⟨mission,p.parent.hole.id,LifecycleSplit.patternName p,n,
    .split p.name s.accepted (p.review.map (·.verdict)) (p.parts.map fun a => (a.id,a.statement))⟩

/-- The worker's report is distinct from a judge's mismatch. -/
inductive Result where
  | fill (value : ObservationValue) (revision : String)
  | notDone (worker receipt : String)
  deriving DecidableEq

structure Work where
  row : String
  statement : String
  result : Result
  deriving DecidableEq

def Work.key (w : Work) : Attempt :=
  match w.result with
  | .fill _ revision => .fill w.row revision
  | .notDone worker receipt => .report w.row worker receipt

def fill (q : String) (o : HoleObservation) : Work :=
  ⟨o.holeId,q,.fill o.value o.artifactRevision⟩

def Use.matches (u : Use) (w : Work) : Bool :=
  match u.purpose with
  | .typing q _ effective _ =>
    decide (effective = .adequate ∧ u.row = w.row ∧ q = w.statement)
  | .split _ accepted _ parts => accepted && parts.contains (w.row,w.statement)

/-- A split installs its own statements. No typing breadcrumb is
invented for a child. An unlinked attempt remains visible as such. -/
def owner (uses : List Use) (w : Work) :=
  uses.reverse.find? (fun u => u.matches w)

structure Witness where
  work : Work
  source : Option Use
  deriving DecidableEq

structure Ledger where
  uses : List Use := []
  witnesses : List Witness := []

def Ledger.keys (l : Ledger) := l.witnesses.map (·.work.key)

def Ledger.add (l : Ledger) (w : Work) : Ledger :=
  if w.key ∈ l.keys then l
  else {l with witnesses := l.witnesses ++ [⟨w,owner l.uses w⟩]}

def Ledger.results (l : Ledger) (u : Use) :=
  l.witnesses.filterMap fun e => if e.source = some u then some e.work.result else none

def step (mission : String) (l : Ledger) (x : EntryOn V × Nat) : Ledger :=
  match x.1 with
  | .typing b _ said .. => {l with uses := l.uses ++ [typing mission x.2 b said]}
  | .fill q o .. => l.add (fill q o)
  | .notDone id q worker _ receipt .. => l.add ⟨id,q,.notDone worker receipt⟩
  | _ => l

/-- A separate built fill is in the split itself. Feasibility is a
prediction about a part, not an attempt. Do not recurse into originals. -/
def splitStep (mission : String) (l : Ledger) (x : SplitEntry V × Nat) : Ledger :=
  let next := {l with uses := l.uses ++ [division mission x.2 x.1]}
  x.1.proposal.parts.foldl (fun b part =>
    match part.built with
    | none => b
    | some (q,o) => b.add (fill q o)) next

def read (s : SavedOn V) : Ledger :=
  let id := s.mission.entry.id
  let splits := s.splits.zipIdx.foldl (splitStep id) {}
  s.trail.zipIdx.foldl (step id) splits

def uses (s : SavedOn V) : List (Use × List Result) :=
  let l := read s
  l.uses.map fun u => (u,l.results u)

theorem duplicate (l : Ledger) (w : Work) (h : w.key ∈ l.keys) : l.add w = l := by
  simp [Ledger.add,h]

theorem addedKey (l : Ledger) (w : Work) : w.key ∈ (l.add w).keys := by
  by_cases h : w.key ∈ l.keys
  · rw [duplicate _ _ h]; exact h
  · rw [Ledger.add,if_neg h]
    simp [Ledger.keys]

theorem once (l : Ledger) (w : Work) : (l.add w).add w = l.add w := by
  exact duplicate _ _ (addedKey l w)

theorem unique (l : Ledger) (w : Work) (h : l.keys.Nodup) : (l.add w).keys.Nodup := by
  by_cases seen : w.key ∈ l.keys
  · rw [duplicate _ _ seen]; exact h
  · rw [Ledger.add,if_neg seen]
    simp only [Ledger.keys,List.map_append,List.map_cons,List.map_nil]
    refine List.nodup_append.mpr ⟨h,by simp,?_⟩
    intro k hk t ht
    rw [List.mem_singleton] at ht
    subst t
    exact fun eq => seen (eq ▸ hk)

private theorem foldUnique {A : Type} (f : Ledger → A → Ledger)
    (keep : ∀ l a, l.keys.Nodup → (f l a).keys.Nodup)
    (xs : List A) (l : Ledger) (h : l.keys.Nodup) : (xs.foldl f l).keys.Nodup := by
  induction xs generalizing l with
  | nil => exact h
  | cons a xs ih => exact ih _ (keep l a h)

theorem readUnique (s : SavedOn V) : (read s).keys.Nodup := by
  unfold read
  apply foldUnique
  · intro l a h
    rcases a with ⟨e,n⟩
    cases e <;> first | exact h | exact unique l _ h
  · apply foldUnique
    · intro l a h
      unfold splitStep
      apply foldUnique
      · intro b part hb
        cases part.built with
        | none => exact hb
        | some pair => exact unique b _ hb
      · exact h
    · simp [Ledger.keys]

theorem matched (l : Ledger) (w : Work) (u : Use) (h : owner l.uses w = some u) :
    u ∈ l.uses ∧ u.matches w = true :=
  ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),List.find?_some (p := fun t : Use => t.matches w) h⟩

theorem latestOwner (l : Ledger) (w : Work) (u : Use) (h : u.matches w = true)
    (earlier : List Use) (after : List Use) (later : ∀ t ∈ after, ¬ t.matches w)
    (eq : l.uses = earlier ++ [u] ++ after) : owner l.uses w = some u := by
  rw [owner,eq,List.reverse_append,List.reverse_append,List.find?_append]
  have no : after.reverse.find? (fun t => t.matches w) = none :=
    List.find?_eq_none.mpr (fun t ht => later t (List.mem_reverse.mp ht))
  simp [no,h]

theorem newest (l : Ledger) (u : Use) (w : Work) (h : u.matches w = true) :
    owner (l.uses ++ [u]) w = some u := by
  simp [owner,h]

theorem countedUnder (l : Ledger) (w : Work) (h : w.key ∉ l.keys) (u : Use) :
    (l.add w).results u = l.results u ++
      if owner l.uses w = some u then [w.result] else [] := by
  by_cases eq : owner l.uses w = some u <;> simp [Ledger.add,h,Ledger.results,eq]

theorem typingOnly (l : Ledger) (mission : String) (i : Nat) (b : TypingBreadcrumb)
    (omitted : Finset V) (said : TypingVerdict) (found covered : Finset V) (words : String) :
    step mission l (.typing b omitted said found covered words,i) =
      {l with uses := l.uses ++ [typing mission i b said]} := rfl

theorem appendEntry (s : SavedOn V) (e : EntryOn V) :
    read {s with trail := s.trail ++ [e]} =
      step s.mission.entry.id (read s) (e,s.trail.length) := by
  simp [read,List.zipIdx_append]

theorem noChangeElsewhere (l : Ledger) (w : Work) (u : Use) (h : owner l.uses w ≠ some u) :
    (l.add w).results u = l.results u := by
  by_cases seen : w.key ∈ l.keys
  · rw [duplicate _ _ seen]
  · simp [countedUnder _ _ seen,h]

theorem sameRevision (l : Ledger) (q t : String) (x y : HoleObservation)
    (id : x.holeId = y.holeId) (rev : x.artifactRevision = y.artifactRevision) :
    (l.add (fill q x)).add (fill t y) = l.add (fill q x) := by
  apply duplicate
  have eq : (fill t y).key = (fill q x).key := by simp [fill,Work.key,id,rev]
  rw [eq]
  exact addedKey l _

theorem fitAlone (s : SavedOn V) (f : LifecycleClick.FitNote V) (v : DarkTower.AIF.CascadeBuild.Verdict) :
    read {s with trail := s.trail ++ [.fitted f v]} = read s := by
  rw [appendEntry]
  rfl

def forPattern (k : String × String) (s : SavedOn V) :=
  (uses s).filter fun a => a.1.pattern == some k

theorem joined (k : String × String) (s t : SavedOn V) :
    ((uses s ++ uses t).filter fun a => a.1.pattern == some k) =
      forPattern k s ++ forPattern k t := List.filter_append _ _

namespace Example
open LifecycleClick (pattern alternative evidence)
open LifecycleStart (row)

def start := LifecycleStart.Example.single
def first := LifecycleClick.judge start "first" .adequate
def second := LifecycleFirstFit.breadcrumb (row start) (alternative start) (fun _ => "second")
  "another judgment" .adequate
def failure := {evidence .recordedMismatch with artifactRevision := "r1"}
def success := {evidence .passingWitness with artifactRevision := "r2"}
/-- A reader fixture only. LifecycleHoleWork.second_typing_refused
prevents two accepted typings in this order on the live path. -/
def history : SavedOn Unit :=
  {LifecycleClick.fresh start () with trail :=
    [.typing first,.fill "first" failure (1/2) (1/10),
     .typing second,.fill "second" success (1/2) (9/10)]}

theorem retyped :
    (uses history).map (fun a => (a.1.pattern,a.2)) =
      [(some ("name","name-v1"),[.fill .recordedMismatch "r1"]),
       (some ("name-alt","name-v2"),[.fill .passingWitness "r2"])] := by
  rfl

theorem openUse :
    (uses {history with trail := [.typing first]}).map (fun a => a.2) = [[]] := by
  rfl

theorem divided :
    (uses LifecycleSplit.Example.openParts).map (fun a => (a.1.pattern,a.2)) =
      [(some ("split","split-v1"),[])] := by
  unfold LifecycleSplit.Example.openParts LifecycleSplit.split
  rw [if_pos LifecycleSplit.Example.acceptedPlan]
  simp only [uses,read,LifecycleSplit.restoreTrail,LifecycleSplit.restoreSplits]
  rfl

end Example
end
end DarkTower.WarMachine.PatternUse
