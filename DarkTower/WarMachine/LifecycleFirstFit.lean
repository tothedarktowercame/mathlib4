import DarkTower.WarMachine.LifecyclePatternInput
import DarkTower.WarMachine.LifecycleFirstStep

/-!
The first typing reads the square's THEN in the mission. PatternInput supplies
the citation bounds and distinct seats. HoleFit supplies the outstanding goal
and JointFit. The reader supplies the interpretation of THEN as text and the
fit verdict. LifecycleFirstStep records a separate adequacy judgment. The
existing external judgment receipt carries the pattern reference as text.
-/
namespace DarkTower.WarMachine.LifecycleFirstFit
open DarkTower.AIF LifecycleHole LifecycleHoleRows LifecycleHoleContext LifecyclePatternInput
open LifecycleStart LifecycleTurn
open DarkTower.AIF.CascadeBuild (Verdict)
open LifecycleFirstStep.Defaults (provisional)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Type}

/-- The reading and span conditions of PatternInput on the row in question. -/
def Cited (r : Row) (p : FittedPattern V) : Prop :=
  r.hole.place.reading = p.reading ∧ r.hole.id = p.rowId ∧
  (∀ v hv, let span := p.cite v hv; span.startByte < span.endByte ∧ span.endByte ≤ p.byteLength) ∧
  p.fitter ≠ "" ∧ p.judge ≠ "" ∧ p.judge ≠ p.fitter

/-- An open row can use cited inputs. Only the first typing requires untyped. -/
def CitedFit (ctx : Context V) (want : Finset V) (r : Row) (p : FittedPattern V) (v : Verdict) : Prop :=
  r.scope = .inScope ∧ ¬ Filled r ∧ Cited r p ∧ v = .fits ∧
  ¬ want ⊆ ctx.holds ∧ JointFit p.tension p.ground p.result r.hole p.square

variable {ctx : Context V} {want : Finset V} {r : Row} {p : FittedPattern V} {v : Verdict}

theorem judge_differs (h : CitedFit ctx want r p v) : p.judge ≠ p.fitter :=
  h.2.2.1.2.2.2.2.2

theorem needs_citation (a : V) (ha : a ∈ p.square.ifHolds ∪ p.square.howeverHolds ∪ p.square.becauseHolds)
    (bad : (p.cite a ha).endByte ≤ (p.cite a ha).startByte ∨ p.byteLength < (p.cite a ha).endByte) :
    ¬ CitedFit ctx want r p v := by
  intro h
  have good := h.2.2.1.2.2.1 a ha
  exact bad.elim good.1.not_ge good.2.not_gt

theorem ofHoleFit (scope : r.scope = .inScope) (typed : ∃ s, r.hole.typing = .typed s)
    (c : Cited r p) (accepted : v = .fits)
    (h : HoleFit ctx want p.square p.tension p.ground p.result r.hole) :
    CitedFit ctx want r p v := by
  obtain ⟨s,hs⟩ := typed
  exact ⟨scope,by simp [Filled,hs],c,accepted,h.2.2.2.2.1,h.joint⟩

theorem fromPatternInput {rs : List Row} {stated : Context V} {wantOf : LifecycleHole.HoleId → Finset V}
    (h : PatternInput rs stated wantOf p) (hr : r ∈ rs) (id : r.hole.id = p.rowId)
    (accepted : v = .fits) :
    CitedFit (contextOf stated wantOf rs) (wantOf r.hole.id) r p v := by
  obtain ⟨t,_,_,unique,scope,openRow,_⟩ := h.2.2.2.2.2
  have fit := h.fit hr id
  have eq := unique r hr id
  exact ⟨eq.symm ▸ scope,eq.symm ▸ openRow,⟨h.1 r hr,id,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,
    accepted,fit.2.2.2.2.1,fit.joint⟩

theorem openRow (x : StartInput) (c : Cited (row x) p)
    (outstanding : ¬ want ⊆ ctx.holds)
    (joint : JointFit p.tension p.ground p.result (row x).hole p.square) :
    CitedFit ctx want (row x) p .fits :=
  ⟨rfl,by simp [Filled,row],c,rfl,outstanding,joint⟩

theorem start_has_fit (x : StartInput) (q : FittedPattern Unit) (c : Cited (row x) q)
    (joint : JointFit q.tension q.ground q.result (row x).hole q.square) :
    let m := start x
    let held := contextOf m.stated m.wantOf m.rows
    CitedFit held (m.wantOf (row x).hole.id) (row x) q .fits ∧
    ¬ HoleFit held (m.wantOf (row x).hole.id) q.square q.tension q.ground q.result (row x).hole := by
  refine ⟨openRow x c ?_ joint,no_fit x _ _ _ _⟩
  intro h
  have empty := (start_not_delivered x).2.1
  change (contextOf (start x).stated (start x).wantOf (start x).rows).holds = ∅ at empty
  exact Finset.notMem_empty () (empty ▸ h (show () ∈ (start x).wantOf (row x).hole.id by simp [start]))

/-- The receipt is opaque to TypingBreadcrumb.Valid. -/
def proposal (p : FittedPattern V) (readThen : Finset V → HoleStatement) (d : TypingVerdict) :
    TypingObservation :=
  ⟨readThen p.square.thenYields, d, ⟨p.rowId,provisional.instrument,d.asObservationValue,
    .low,p.reading.contentHash,p.fitter,p.judge,.externalJudgment (reprStr (p.patternId,p.patternHash))⟩⟩

variable (x : StartInput) (h : CitedFit ctx want (row x) p .fits)
  (readThen : Finset V → HoleStatement) (d : TypingVerdict)

include h in
theorem judged : (LifecycleFirstStep.entry x (proposal p readThen d)).Valid :=
  LifecycleFirstStep.judged x _ ⟨⟨(judge_differs h).symm,by simp [proposal]⟩,
    h.2.2.1.2.1.symm,rfl⟩ rfl

def firstTyping : State × List TypingBreadcrumb :=
  LifecycleFirstStep.record x (proposal p readThen d) (judged x h readThen d)

theorem typed_after :
    (firstTyping x h readThen .adequate).1.rows =
      [{ row x with hole := { (row x).hole with typing := .typed (readThen p.square.thenYields) } }] ∧
    (firstTyping x h readThen .adequate).2 = [LifecycleFirstStep.entry x (proposal p readThen .adequate)] ∧
    (LifecycleFirstStep.entry x (proposal p readThen .adequate)).Valid :=
  ⟨(LifecycleFirstStep.typed_then x _ (judged x h readThen .adequate) rfl).1,rfl,judged x h readThen _⟩

theorem rejected_unchanged :
    (firstTyping x h readThen .inadequate).1 = start x ∧
    (firstTyping x h readThen .inadequate).2 = [LifecycleFirstStep.entry x (proposal p readThen .inadequate)] ∧
    (LifecycleFirstStep.entry x (proposal p readThen .inadequate)).Valid :=
  ⟨(LifecycleFirstStep.rejected_then x _ (judged x h readThen .inadequate) rfl).1,rfl,judged x h readThen _⟩

theorem citedRecord :
    let b := LifecycleFirstStep.entry x (proposal p readThen d)
    (firstTyping x h readThen d).2 = [b] ∧ b.observation.evidence.author = p.fitter ∧
    b.observation.evidence.judge = p.judge ∧
    b.observation.evidence.evidence = .externalJudgment (reprStr (p.patternId,p.patternHash)) ∧
    LifecycleHoleWork.StrictStep (.typeHole "initial" (readThen p.square.thenYields)) (row x).hole b.after (some b) :=
  ⟨rfl,rfl,rfl,rfl,LifecycleFirstStep.strict x _ (judged x h readThen d)⟩

/-- The gap preceding StructuralMove.newPattern. The catalogue pairs each
candidate with the verdict supplied for its citations. -/
def NoCitedFit (catalogue : List (FittedPattern V × Verdict)) (m : LifecyclePlanBoundary.Mission V B) : Prop :=
  ∀ a ∈ catalogue, ∀ t ∈ m.rows, t.scope = .inScope → t.hole.typing = .untyped →
    ¬ CitedFit (contextOf m.stated m.wantOf m.rows) (m.wantOf t.hole.id) t a.1 a.2

theorem newPattern_then_fit {catalogue : List (FittedPattern V × Verdict)}
    {m : LifecyclePlanBoundary.Mission V B} (none : NoCitedFit catalogue m)
    (hr : r ∈ m.rows) (scope : r.scope = .inScope) (untyped : r.hole.typing = .untyped)
    (c : Cited r p) (outstanding : ¬ m.wantOf r.hole.id ⊆ (contextOf m.stated m.wantOf m.rows).holds)
    (joint : JointFit p.tension p.ground p.result r.hole p.square) :
    (p,.fits) ∉ catalogue ∧ ¬ NoCitedFit ((p,.fits) :: catalogue) m ∧
    CitedFit (contextOf m.stated m.wantOf m.rows) (m.wantOf r.hole.id) r p .fits := by
  have fit : CitedFit (contextOf m.stated m.wantOf m.rows) (m.wantOf r.hole.id) r p .fits :=
    ⟨scope,by simp [Filled,untyped],c,rfl,outstanding,joint⟩
  exact ⟨fun old => none _ old _ hr scope untyped fit,
    fun absent => absent _ List.mem_cons_self _ hr scope untyped fit,fit⟩

namespace Example

/-- Two ASCII passages. The reading supplies their pinned reference. -/
def text := "Press busy.\nJobs clash."
def input := LifecycleStart.Example.single
def pattern : FittedPattern (Fin 3) where
  patternId := "press"
  patternHash := "press-v1"
  reading := input.text
  byteLength := text.utf8ByteSize
  rowId := "initial"
  square := ⟨{0},{1},{0},{2},∅,1,zero_le_one,le_rfl⟩
  cite i _ := if i = 0 then ⟨0,11⟩ else ⟨12,23⟩
  fitter := "writer"
  judge := "reader"
  tension _ i w := i = {0} ∧ w = {1}
  ground _ _ _ g := g = {0}
  result _ _ _ _ y := y = {2}

def ctx0 : Context (Fin 3) := ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim⟩
def goal : Finset (Fin 3) := {2}
def readingThen (y : Finset (Fin 3)) : HoleStatement :=
  if y = {2} then "Schedule the jobs in separate slots." else ""

theorem passages :
    text.utf8ByteSize = 23 ∧
    pattern.cite 0 (by decide) = ⟨0,11⟩ ∧ pattern.cite 1 (by decide) = ⟨12,23⟩ := by
  decide +kernel

theorem cited : Cited (row input) pattern := by
  refine ⟨rfl,rfl,?_,by decide,by decide,by decide⟩
  intro i _
  fin_cases i <;> decide +kernel +revert

theorem joint : JointFit pattern.tension pattern.ground pattern.result (row input).hole pattern.square :=
  ⟨⟨1,by decide⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem fit : CitedFit ctx0 goal (row input) pattern .fits :=
  openRow input cited (by decide) joint

def mission : LifecyclePlanBoundary.Mission (Fin 3) (SelectionMissionReading.Key String) :=
  ⟨(start input).entry,(start input).rows,ctx0,fun _ => goal⟩

theorem added :
    NoCitedFit [] mission ∧ ¬ NoCitedFit [(pattern,.fits)] mission := by
  have none : NoCitedFit [] mission := by simp [NoCitedFit]
  have outstanding : ¬ mission.wantOf (row input).hole.id ⊆
      (contextOf mission.stated mission.wantOf mission.rows).holds := by
    intro h
    have e := held.mp (h (show (2 : Fin 3) ∈ mission.wantOf (row input).hole.id by decide))
    simp [mission,ctx0,start,row,Filled] at e
  exact ⟨none,(newPattern_then_fit none (r := row input) (by simp [mission,start])
    rfl rfl cited outstanding joint).2.1⟩

theorem typedCounterexample :
    let t := { row input with hole := { (row input).hole with typing := .typed (readingThen goal) } }
    CitedFit ctx0 goal t pattern .fits ∧
    ¬ HoleFit ctx0 goal pattern.square pattern.tension pattern.ground pattern.result t.hole := by
  dsimp only
  refine ⟨⟨rfl,by simp [Filled],cited,rfl,by decide,joint⟩,?_⟩
  exact fun h => Finset.notMem_empty 1 (h.2.1 (by decide))

theorem oldFails : ¬ HoleFit ctx0 goal pattern.square pattern.tension pattern.ground pattern.result
    (row input).hole :=
  fun h => Finset.notMem_empty 1 (h.2.1 (by decide))

theorem written :
    let b := LifecycleFirstStep.entry input (proposal pattern readingThen .adequate)
    (firstTyping input fit readingThen .adequate).1.rows =
      [{ row input with hole := { (row input).hole with typing := .typed "Schedule the jobs in separate slots." } }] ∧
    (firstTyping input fit readingThen .adequate).2 = [b] ∧ b.Valid ∧
    b.observation.evidence.author = "writer" ∧ b.observation.evidence.judge = "reader" ∧
    b.observation.evidence.evidence = .externalJudgment (reprStr ("press","press-v1")) := by
  have t := typed_after input fit readingThen
  exact ⟨t.1,t.2.1,t.2.2,rfl,rfl,rfl⟩

theorem rejected :
    (firstTyping input fit readingThen .inadequate).1 = start input ∧
    (firstTyping input fit readingThen .inadequate).2.length = 1 :=
  ⟨(rejected_unchanged input fit readingThen).1,rfl⟩

def emptySpan : FittedPattern (Fin 3) := { pattern with cite := fun _ _ => ⟨0,0⟩ }

theorem emptyFails : ¬ CitedFit ctx0 goal (row input) emptySpan .fits :=
  needs_citation 0 (by decide) (.inl le_rfl)

end Example
end
end DarkTower.WarMachine.LifecycleFirstFit
