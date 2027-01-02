import DarkTower.WarMachine.LifecycleRequestTable
import DarkTower.WarMachine.PatternUse
import DarkTower.WarMachine.LifecycleRetype

/-!
One row's fit request, read from the before and after saves and the view
at that move. Use the same unjudged keys as SituatedRetyping.question,
in the view's order. The save alone does not retain that order or the
unjudged offers. The caller must supply the view from that move.

A missing judgment is not a negative judgment. A whole-request answer
belongs to the request alone. Refused replies stay in the save with their
reasons and are left out here. A judged pattern is guaranteed to have
been offered only when reading a real move with its own view.
No chooser reads this record.
-/
namespace DarkTower.WarMachine.PatternOffers
open DarkTower.AIF.CascadeBuild (Verdict)
open LifecycleClick (Action EntryOn FitNote SavedOn ViewOn)
open LifecyclePatternInput (FittedPattern)
open LifecycleHole (HoleStatement)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Key := String × String

inductive Coverage where
  | full | part | nothing
  deriving DecidableEq

structure Judgment where
  place : Nat
  pattern : Key
  judge : String
  said : Verdict
  verdict : Verdict
  words : String
  coverage : Option Coverage
  deriving DecidableEq

structure NoneFits where
  fitter : String
  tension : String
  deriving DecidableEq

structure Record where
  click : String
  move : Nat
  mission : String
  row : String
  textHash : String
  inUse : Option Key
  offered : List Key
  judged : List Judgment
  notJudged : List Key
  answer : Option NoneFits

def statementAt (s : SavedOn V) (row : String) : Option HoleStatement :=
  (s.mission.rows.find? (fun r => r.hole.id == row)).bind LifecycleSplit.Refuted.claim

/-- Only the current statement can name a pattern in use. The latest
matching installation wins, even when it did not name a pattern.
The owner test uses just the row and statement of its work argument. -/
def inUse (s : SavedOn V) (row : String) : Option Key :=
  (statementAt s row).bind fun q =>
    (PatternUse.owner (PatternUse.read s).uses ⟨row,q,.notDone "" ""⟩).bind (·.pattern)

theorem noStatement (s : SavedOn V) (row : String) (h : statementAt s row = none) :
    inUse s row = none := by simp [inUse,h]

theorem currentInstallation (s : SavedOn V) (row : String) (k : Key)
    (h : inUse s row = some k) :
    ∃ q u, statementAt s row = some q ∧ u ∈ (PatternUse.read s).uses ∧ u.pattern = some k ∧
      u.accepted = true ∧ u.matches ⟨row,q,.notDone "" ""⟩ = true := by
  cases current : statementAt s row with
  | none => simp [inUse,current] at h
  | some q =>
    cases owner : PatternUse.owner (PatternUse.read s).uses ⟨row,q,.notDone "" ""⟩ with
    | none => simp [inUse,current,owner] at h
    | some u =>
      have hit := PatternUse.matched _ _ _ owner
      exact ⟨q,u,rfl,hit.1,by simpa [inUse,current,owner] using h,
        (Bool.and_eq_true _ _ |>.mp hit.2).1,hit.2⟩

def offers (c : ViewOn V) (s : SavedOn V) (row : String) : List Key :=
  c.library.filter fun k => decide (k.2 ∉ LifecycleClick.answered row c.textHash s)

theorem offerKeys (c : ViewOn V) (s : SavedOn V) (row : String) (p : FittedPattern V) :
    LifecycleClick.askable c s row p ↔
      p.rowId = row ∧ p.reading.contentHash = c.textHash ∧ LifecycleClick.key p ∈ offers c s row := by
  simp [LifecycleClick.askable,LifecycleClick.listedPattern,LifecycleClick.key,offers,and_assoc]

def resultCoverage : LifecycleRequestTable.Outcome → Coverage
  | .full => .full
  | .part => .part
  | .noneFits => .nothing

/-- Coverage uses the comparison saved with the fit. An old positive
without a comparison, or a judge who could not say, has no coverage word. -/
def word (row : String) (owed : Finset V) (entry : EntryOn V × Nat) : Option Judgment :=
  match entry.1 with
  | .fitted f verdict comparison =>
    if f.cited.row = row then
      some ⟨entry.2,(f.cited.name,f.cited.hash),f.judge,f.judgment.said,verdict,
        f.judgment.words,(LifecycleRequestTable.reading row owed
          (.fitted f verdict comparison)).map resultCoverage⟩
    else none
  | _ => none

def requestAnswer (row hash : String) : EntryOn V → Option NoneFits
  | .noneFits i h f t _ => if i = row ∧ h = hash then some ⟨f,t⟩ else none
  | _ => none

def added (before after : SavedOn V) := after.trail.drop before.trail.length

def judgments (before after : SavedOn V) (row : String) : List Judgment :=
  let owed := before.mission.wantOf row \ LifecycleClick.finish before
  ((added before after).zipIdx before.trail.length).filterMap (word row owed)

def unanswered (offered : List Key) (judged : List Judgment) :=
  offered.filter fun k => !(judged.any fun j => j.pattern == k)

def fromMove (click : String) (move : Nat) (c : ViewOn V) (before after : SavedOn V) :
    Action → Option Record
  | .fitRow row =>
    let offered := offers c before row
    let judged := judgments before after row
    some ⟨click,move,before.mission.entry.id,row,c.textHash,inUse before row,offered,
      judged,unanswered offered judged,
      (added before after).findSome? (requestAnswer row c.textHash)⟩
  | _ => none

theorem judgmentSource (before after : SavedOn V) (row : String) (j : Judgment) :
    j ∈ judgments before after row ↔
      ∃ (f : FitNote V) (d : Verdict) (cmp : Option (Finset V)) (n : Nat),
        (EntryOn.fitted f d cmp,n) ∈ (added before after).zipIdx before.trail.length ∧
        f.cited.row = row ∧
        j = ⟨n,(f.cited.name,f.cited.hash),f.judge,f.judgment.said,d,f.judgment.words,
          (LifecycleRequestTable.reading row
            (before.mission.wantOf row \ LifecycleClick.finish before)
            (.fitted f d cmp)).map resultCoverage⟩ := by
  rw [judgments,List.mem_filterMap]
  constructor
  · rintro ⟨⟨entry,n⟩,mem,read⟩
    cases entry <;> simp only [word,reduceCtorEq] at read
    split at read
    · exact ⟨_,_,_,n,mem,by assumption,(Option.some.inj read).symm⟩
    · contradiction
  · rintro ⟨f,d,cmp,n,mem,same,rfl⟩
    exact ⟨_,mem,by simp [word,same]⟩

theorem offeredStatus (offered : List Key) (judged : List Judgment) (k : Key)
    (h : k ∈ offered) :
    k ∈ unanswered offered judged ↔ ¬ ∃ j ∈ judged, j.pattern = k := by
  simp [unanswered,h]

/-- The suffix position identifies one entry in the after save. -/
theorem entryAt (before after : SavedOn V) (e : EntryOn V) (n : Nat)
    (h : (e,n) ∈ (added before after).zipIdx before.trail.length) :
    after.trail[n]? = some e := by
  have member : ∃ p ∈ (added before after).zipIdx before.trail.length, p = (e,n) :=
    ⟨(e,n),h,rfl⟩
  obtain ⟨i,hi,eq⟩ := List.exists_mem_zipIdx.mp member
  have pos : before.trail.length + i = n := congrArg Prod.snd eq
  have value : (added before after)[i] = e := congrArg Prod.fst eq
  have bound : before.trail.length + i < after.trail.length := by
    simp only [added,List.length_drop] at hi
    omega
  rw [← pos, getElem?_pos after.trail _ bound]
  simpa only [added,List.getElem_drop] using congrArg some value

theorem wholeAnswer (es : List (EntryOn V)) (owed : Finset V) (row hash fitter tension : String) :
    ([EntryOn.noneFits (V := V) row hash fitter tension].findSome? (requestAnswer row hash)) =
      some ⟨fitter,tension⟩ ∧
    ((es ++ [EntryOn.noneFits row hash fitter tension]).zipIdx).filterMap
        (word row owed) = (es.zipIdx).filterMap (word row owed) := by
  simp [requestAnswer,List.zipIdx_append,word]

theorem otherMoves (click : String) (move : Nat) (c : ViewOn V) (s t : SavedOn V)
    (row : String) (k : Key) :
    fromMove click move c s t (.askSplit row) = none ∧
    fromMove click move c s t (.attemptFill row) = none ∧
    fromMove click move c s t (.typeHole row k) = none := ⟨rfl,rfl,rfl⟩

/-- Pair the report with the saved result of the move. The next chooser
can use that same save, with its own view and pattern supply. -/
def observe (click : String) (move : Nat) (c : ViewOn V) (before after : SavedOn V) (a : Action) :=
  (after,fromMove click move c before after a)

theorem unchanged {D : Type*} (click : String) (move : Nat) (c : ViewOn V)
    (before after : SavedOn V) (a : Action) (nextDecision : SavedOn V → D) :
    (observe click move c before after a).1 = after ∧
    nextDecision (observe click move c before after a).1 = nextDecision after := ⟨rfl,rfl⟩

namespace Example
open LifecycleClick (FitReply samples)
open LifecycleFirstFit.Example (second)
open SituatedFitRow.Example (mixed view)

def yesKey : Key := ("yes","yes-v1")
def noKey : Key := ("no","no-v1")
def unreadKey : Key := ("unread","unread-v1")
def library : ViewOn (Fin 3) := {view with entries := samples [yesKey,noKey,unreadKey]}

def yesPattern := {second with patternId := yesKey.1, patternHash := yesKey.2}
def noPattern := {second with patternId := noKey.1, patternHash := noKey.2}

def answered : SavedOn (Fin 3) :=
  LifecycleClick.apply library mixed (.fitRow "other")
    (.fit [(yesPattern,"Separate jobs",FitReply.fits),
           (noPattern,"Separate jobs",FitReply.doesNot)])

def summary (after : SavedOn (Fin 3)) :=
  (fromMove "click" 0 library mixed after (.fitRow "other")).map fun r =>
    (r.offered,r.judged.map (fun j => (j.pattern,j.verdict)),r.notJudged,r.answer)

theorem twoJudgments : summary answered =
    some ([yesKey,noKey,unreadKey],[(yesKey,.fits),(noKey,.doesNot)],[unreadKey],none) := by
  simp [summary,answered,LifecycleClick.apply,
    LifecycleClick.recordFit,LifecycleClick.listedPattern,LifecycleClick.mayJudge,
    LifecycleClick.independentSeats,LifecycleClick.samples,FitReply.fits,FitReply.doesNot,FitReply.read,
    fromMove,offers,unanswered,added,judgments,word,requestAnswer,library,view,
    LifecycleClick.answered,LifecycleClick.refused,mixed,LifecycleClick.note,LifecycleClick.citation,
    LifecycleFirstFit.Example.alt,second,yesPattern,noPattern,yesKey,noKey,unreadKey,
    LifecycleFirstFit.Example.pattern]

theorem noJudgments :
    summary (LifecycleClick.apply library mixed (.fitRow "other") .nothing) =
      some ([yesKey,noKey,unreadKey],[],[yesKey,noKey,unreadKey],none) := by
  simp [summary,LifecycleClick.apply,fromMove,offers,
    unanswered,added,judgments,word,requestAnswer,library,LifecycleClick.answered,
    LifecycleClick.refused,mixed,LifecycleClick.note,LifecycleClick.citation,
    LifecycleFirstFit.Example.alt,yesKey,noKey,unreadKey,LifecycleFirstFit.Example.pattern]

open LifecycleSplit.Refuted.Cases.Again (backA reopens beforeB)

theorem returnedParent : inUse backA "initial" = none := by
  apply noStatement
  rw [statementAt,reopens.1]
  rfl

theorem retainedPart : inUse backA "B" = some ("split","split-v1") := by
  rw [inUse,statementAt,reopens.1]
  simp only [PatternUse.read,PatternUse.events,reopens.2.2.2.2.1,reopens.2.2.2.2.2.1,
    beforeB.2.2.2.2]
  rfl

theorem inadequateRetyping : inUse (LifecycleRetype.Example.result .inadequate) "initial" = none := by
  apply noStatement
  rw [LifecycleRetype.Example.written .inadequate]
  rfl

end Example
end
end DarkTower.WarMachine.PatternOffers
