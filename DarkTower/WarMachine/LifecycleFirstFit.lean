import DarkTower.WarMachine.LifecyclePatternInput
import DarkTower.WarMachine.LifecycleFirstStep

/-!
The first typing reads the square's THEN in the mission. PatternInput supplies
the citation bounds and distinct seats. HoleFit supplies the outstanding goal
and JointFit. The reader supplies the interpretation of THEN as text and the
fit verdict. LifecycleFirstStep records a separate adequacy judgment. The
judging seat supplies its own receipt. The observation records the pattern
identifier and hash separately.
-/
namespace DarkTower.WarMachine.LifecycleFirstFit
open DarkTower.AIF LifecycleHole LifecycleHoleRows LifecycleHoleContext LifecyclePatternInput
open LifecycleStart LifecycleTurn
open DarkTower.AIF.CascadeBuild (Verdict)
open LifecycleFirstStep.Defaults (provisional)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {B : Type}

/-- The reading and span conditions of PatternInput on the row in question. -/
def Cited (text : String) (r : Row) (p : FittedPattern V) : Prop :=
  r.hole.place.reading = p.reading ∧ r.hole.id = p.rowId ∧
  (∀ v hv, let span := p.cite v hv; span.startByte < span.endByte ∧ span.endByte ≤ text.utf8ByteSize) ∧
  p.fitter ≠ "" ∧ p.judge ≠ "" ∧ p.judge ≠ p.fitter

/-- An open row can use cited inputs. Only the first typing requires untyped.
The reader supplies the text named by the reading hash. Each pattern is
checked against that text's UTF-8 bytes. -/
def CitedFit (text : String) (ctx : Context V) (want : Finset V) (r : Row) (p : FittedPattern V) (v : Verdict) : Prop :=
  r.scope = .inScope ∧ ¬ Filled r ∧ Cited text r p ∧ v = .fits ∧
  ¬ want ⊆ ctx.holds ∧ JointFit p.tension p.ground p.result r.hole p.square

variable {body : String} {ctx : Context V} {want : Finset V} {r : Row} {p : FittedPattern V} {v : Verdict}

theorem judge_differs (h : CitedFit body ctx want r p v) : p.judge ≠ p.fitter :=
  h.2.2.1.2.2.2.2.2

theorem needs_citation (a : V) (ha : a ∈ p.square.ifHolds ∪ p.square.howeverHolds ∪ p.square.becauseHolds)
    (bad : (p.cite a ha).endByte ≤ (p.cite a ha).startByte ∨ body.utf8ByteSize < (p.cite a ha).endByte) :
    ¬ CitedFit body ctx want r p v := by
  intro h
  have good := h.2.2.1.2.2.1 a ha
  exact bad.elim good.1.not_ge good.2.not_gt

theorem past_end (a : V) (ha : a ∈ p.square.ifHolds ∪ p.square.howeverHolds ∪ p.square.becauseHolds)
    (bad : body.utf8ByteSize < (p.cite a ha).endByte) : ¬ CitedFit body ctx want r p v :=
  needs_citation a ha (.inr bad)

theorem ofHoleFit (scope : r.scope = .inScope) (typed : ∃ s, r.hole.typing = .typed s)
    (c : Cited body r p) (accepted : v = .fits)
    (h : HoleFit ctx want p.square p.tension p.ground p.result r.hole) :
    CitedFit body ctx want r p v := by
  obtain ⟨s,hs⟩ := typed
  exact ⟨scope,by simp [Filled,hs],c,accepted,h.2.2.2.2.1,h.joint⟩

theorem fromPatternInput {rs : List Row} {stated : Context V} {wantOf : LifecycleHole.HoleId → Finset V}
    (h : PatternInput body rs stated wantOf p) (hr : r ∈ rs) (id : r.hole.id = p.rowId)
    (accepted : v = .fits) :
    CitedFit body (contextOf stated wantOf rs) (wantOf r.hole.id) r p v := by
  obtain ⟨t,_,_,unique,scope,openRow,_⟩ := h.2.2.2.2.2
  have fit := h.fit hr id
  have eq := unique r hr id
  exact ⟨eq.symm ▸ scope,eq.symm ▸ openRow,⟨h.1 r hr,id,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,
    accepted,fit.2.2.2.2.1,fit.joint⟩

theorem openRow (x : StartInput) (c : Cited body (row x) p)
    (outstanding : ¬ want ⊆ ctx.holds)
    (joint : JointFit p.tension p.ground p.result (row x).hole p.square) :
    CitedFit body ctx want (row x) p .fits :=
  ⟨rfl,by simp [Filled,row],c,rfl,outstanding,joint⟩

theorem start_has_fit (x : StartInput) (q : FittedPattern Unit) (c : Cited body (row x) q)
    (joint : JointFit q.tension q.ground q.result (row x).hole q.square) :
    let m := start x
    let held := contextOf m.stated m.wantOf m.rows
    CitedFit body held (m.wantOf (row x).hole.id) (row x) q .fits ∧
    ¬ HoleFit held (m.wantOf (row x).hole.id) q.square q.tension q.ground q.result (row x).hole := by
  refine ⟨openRow x c ?_ joint,no_fit x _ _ _ _⟩
  intro h
  have empty := (start_not_delivered x).2.1
  change (contextOf (start x).stated (start x).wantOf (start x).rows).holds = ∅ at empty
  exact Finset.notMem_empty () (empty ▸ h (show () ∈ (start x).wantOf (row x).hole.id by simp [start]))

/-- The independent judge supplies the receipt for the adequacy verdict. -/
def proposal (p : FittedPattern V) (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) :
    TypingObservation :=
  ⟨readThen p.square.thenYields, d, ⟨p.rowId,provisional.instrument,d.asObservationValue,
    .low,p.reading.contentHash,p.fitter,p.judge,.externalJudgment receipt⟩,
    some (p.patternId,p.patternHash)⟩

variable (x : StartInput) (h : CitedFit body ctx want (row x) p .fits)
  (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)

include h in
theorem judged : (LifecycleFirstStep.entry x (proposal p readThen receipt d)).Valid :=
  LifecycleFirstStep.judged x _ ⟨⟨(judge_differs h).symm,by simp [proposal]⟩,
    h.2.2.1.2.1.symm,rfl⟩ rfl

def firstTyping : State × List TypingBreadcrumb :=
  LifecycleFirstStep.record x (proposal p readThen receipt d) (judged x h readThen receipt d)

theorem typed_after :
    (firstTyping x h readThen receipt .adequate).1.rows =
      [{ row x with hole := { (row x).hole with typing := .typed (readThen p.square.thenYields) } }] ∧
    (firstTyping x h readThen receipt .adequate).2 = [LifecycleFirstStep.entry x (proposal p readThen receipt .adequate)] ∧
    (LifecycleFirstStep.entry x (proposal p readThen receipt .adequate)).Valid :=
  ⟨(LifecycleFirstStep.typed_then x _ (judged x h readThen receipt .adequate) rfl).1,rfl,judged x h readThen receipt _⟩

theorem rejected_unchanged :
    (firstTyping x h readThen receipt .inadequate).1 = start x ∧
    (firstTyping x h readThen receipt .inadequate).2 = [LifecycleFirstStep.entry x (proposal p readThen receipt .inadequate)] ∧
    (LifecycleFirstStep.entry x (proposal p readThen receipt .inadequate)).Valid :=
  ⟨(LifecycleFirstStep.rejected_then x _ (judged x h readThen receipt .inadequate) rfl).1,rfl,judged x h readThen receipt _⟩

theorem rejected_pattern :
    ∃ b ∈ (firstTyping x h readThen receipt .inadequate).2,
      b.observation.verdict = .inadequate ∧ b.observation.pattern = some (p.patternId,p.patternHash) :=
  ⟨LifecycleFirstStep.entry x (proposal p readThen receipt .inadequate),List.mem_singleton_self _,rfl,rfl⟩

theorem citedRecord :
    let b := LifecycleFirstStep.entry x (proposal p readThen receipt d)
    (firstTyping x h readThen receipt d).2 = [b] ∧ b.observation.evidence.author = p.fitter ∧
    b.observation.evidence.judge = p.judge ∧
    b.observation.pattern = some (p.patternId,p.patternHash) ∧
    b.observation.evidence.evidence = .externalJudgment receipt ∧
    LifecycleHoleWork.StrictStep (.typeHole "initial" (readThen p.square.thenYields)) (row x).hole b.after (some b) :=
  ⟨rfl,rfl,rfl,rfl,rfl,LifecycleFirstStep.strict x _ (judged x h readThen receipt d)⟩

/-- The gap preceding StructuralMove.newPattern. The catalogue pairs each
candidate with the verdict supplied for its citations on the same text. -/
def NoCitedFit (text : String) (catalogue : List (FittedPattern V × Verdict)) (m : LifecyclePlanBoundary.Mission V B) : Prop :=
  ∀ a ∈ catalogue, ∀ t ∈ m.rows, t.scope = .inScope → t.hole.typing = .untyped →
    ¬ CitedFit text (contextOf m.stated m.wantOf m.rows) (m.wantOf t.hole.id) t a.1 a.2

theorem newPattern_then_fit {catalogue : List (FittedPattern V × Verdict)}
    {m : LifecyclePlanBoundary.Mission V B} (none : NoCitedFit body catalogue m)
    (hr : r ∈ m.rows) (scope : r.scope = .inScope) (untyped : r.hole.typing = .untyped)
    (c : Cited body r p) (outstanding : ¬ m.wantOf r.hole.id ⊆ (contextOf m.stated m.wantOf m.rows).holds)
    (joint : JointFit p.tension p.ground p.result r.hole p.square) :
    (p,.fits) ∉ catalogue ∧ ¬ NoCitedFit body ((p,.fits) :: catalogue) m ∧
    CitedFit body (contextOf m.stated m.wantOf m.rows) (m.wantOf r.hole.id) r p .fits := by
  have fit : CitedFit body (contextOf m.stated m.wantOf m.rows) (m.wantOf r.hole.id) r p .fits :=
    ⟨scope,by simp [Filled,untyped],c,rfl,outstanding,joint⟩
  exact ⟨fun old => none _ old _ hr scope untyped fit,
    fun absent => absent _ List.mem_cons_self _ hr scope untyped fit,fit⟩

theorem newPatterns_then_fit {catalogue additions : List (FittedPattern V × Verdict)}
    {m : LifecyclePlanBoundary.Mission V B} (none : NoCitedFit body catalogue m)
    (member : (p,.fits) ∈ additions)
    (hr : r ∈ m.rows) (scope : r.scope = .inScope) (untyped : r.hole.typing = .untyped)
    (c : Cited body r p) (outstanding : ¬ m.wantOf r.hole.id ⊆ (contextOf m.stated m.wantOf m.rows).holds)
    (joint : JointFit p.tension p.ground p.result r.hole p.square) :
    (p,.fits) ∉ catalogue ∧ ¬ NoCitedFit body (additions ++ catalogue) m ∧
    CitedFit body (contextOf m.stated m.wantOf m.rows) (m.wantOf r.hole.id) r p .fits := by
  obtain ⟨fresh,_,fit⟩ := newPattern_then_fit none hr scope untyped c outstanding joint
  exact ⟨fresh,fun absent => absent _ (List.mem_append_left _ member) _ hr scope untyped fit,fit⟩

namespace Example

/-- Two ASCII passages. The reading supplies their pinned reference. -/
def text := "Press busy.\nJobs clash."
def input := LifecycleStart.Example.single
def pattern : FittedPattern (Fin 3) where
  patternId := "press"
  patternHash := "press-v1"
  reading := input.text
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

theorem cited : Cited text (row input) pattern := by
  refine ⟨rfl,rfl,?_,by decide,by decide,by decide⟩
  intro i _
  fin_cases i <;> decide +kernel +revert

theorem joint : JointFit pattern.tension pattern.ground pattern.result (row input).hole pattern.square :=
  ⟨⟨1,by decide⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem fit : CitedFit text ctx0 goal (row input) pattern .fits :=
  openRow input cited (by decide) joint

def mission : LifecyclePlanBoundary.Mission (Fin 3) (SelectionMissionReading.Key String) :=
  ⟨(start input).entry,(start input).rows,ctx0,fun _ => goal⟩

theorem added :
    NoCitedFit text [] mission ∧ ¬ NoCitedFit text [(pattern,.fits)] mission := by
  have none : NoCitedFit text [] mission := by simp [NoCitedFit]
  have outstanding : ¬ mission.wantOf (row input).hole.id ⊆
      (contextOf mission.stated mission.wantOf mission.rows).holds := by
    intro h
    have e := held.mp (h (show (2 : Fin 3) ∈ mission.wantOf (row input).hole.id by decide))
    simp [mission,ctx0,start,row,Filled] at e
  exact ⟨none,(newPattern_then_fit none (r := row input) (by simp [mission,start])
    rfl rfl cited outstanding joint).2.1⟩

theorem typedCounterexample :
    let t := { row input with hole := { (row input).hole with typing := .typed (readingThen goal) } }
    CitedFit text ctx0 goal t pattern .fits ∧
    ¬ HoleFit ctx0 goal pattern.square pattern.tension pattern.ground pattern.result t.hole := by
  dsimp only
  refine ⟨⟨rfl,by simp [Filled],cited,rfl,by decide,joint⟩,?_⟩
  exact fun h => Finset.notMem_empty 1 (h.2.1 (by decide))

theorem oldFails : ¬ HoleFit ctx0 goal pattern.square pattern.tension pattern.ground pattern.result
    (row input).hole :=
  fun h => Finset.notMem_empty 1 (h.2.1 (by decide))

def judgmentReceipt := "synthetic:adequacy-review"

theorem written :
    let b := LifecycleFirstStep.entry input (proposal pattern readingThen judgmentReceipt .adequate)
    (firstTyping input fit readingThen judgmentReceipt .adequate).1.rows =
      [{ row input with hole := { (row input).hole with typing := .typed "Schedule the jobs in separate slots." } }] ∧
    (firstTyping input fit readingThen judgmentReceipt .adequate).2 = [b] ∧ b.Valid ∧
    b.observation.evidence.author = "writer" ∧ b.observation.evidence.judge = "reader" ∧
    b.observation.pattern = some ("press","press-v1") ∧
    b.observation.evidence.evidence = .externalJudgment judgmentReceipt := by
  have t := typed_after input fit readingThen judgmentReceipt
  exact ⟨t.1,t.2.1,t.2.2,rfl,rfl,rfl,rfl⟩

theorem rejected :
    (firstTyping input fit readingThen judgmentReceipt .inadequate).1 = start input ∧
    (firstTyping input fit readingThen judgmentReceipt .inadequate).2.length = 1 :=
  ⟨(rejected_unchanged input fit readingThen judgmentReceipt).1,rfl⟩

def emptySpan : FittedPattern (Fin 3) := { pattern with cite := fun _ _ => ⟨0,0⟩ }

theorem emptyFails : ¬ CitedFit text ctx0 goal (row input) emptySpan .fits :=
  needs_citation 0 (by decide) (.inl le_rfl)

theorem shorterText : ¬ CitedFit "Press busy." ctx0 goal (row input) pattern .fits :=
  past_end 1 (by decide) (by decide +kernel)

end Example
end
end DarkTower.WarMachine.LifecycleFirstFit
