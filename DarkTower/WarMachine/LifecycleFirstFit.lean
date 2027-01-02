import DarkTower.WarMachine.LifecyclePatternInput
import DarkTower.WarMachine.LifecycleFirstStep

/-!
The first typing reads the square's THEN in the mission. PatternInput supplies
the citation bounds and distinct seats. HoleFit supplies the outstanding goal
and JointFit. The reader supplies the interpretation of THEN as text and the
fit verdict. LifecycleFirstStep records a separate adequacy judgment. The
judging seat supplies its own receipt. The observation records the pattern
identifier and hash separately. An eligible catalogue index can be added by
CascadeBuild.step. The judgment writes the row and its goal after the move.
The rule from a-split-does-not-repeat-an-ancestor applies here to typings:
a proposed THEN must differ from every other in-scope goal. A plan must
also avoid repeating a proposed goal across two indices.
Joe’s S5 warning about trying exactly the same failed fill again concerns
fills. Applying it to refused typing is claude-67’s extension. The last
judgment on the same row, pattern and reading decides this condition.
A later adequate judgment lifts it. There is no rebuttal writer yet.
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
  r.hole.place.reading.contentHash = p.reading.contentHash ∧ r.hole.id = p.rowId ∧
  (∀ v hv, let span := p.cite v hv; span.startByte < span.endByte ∧ span.endByte ≤ text.utf8ByteSize) ∧
  p.fitter ≠ "" ∧ p.judge ≠ "" ∧ p.judge ≠ p.fitter

/-- An open row can use cited inputs. Only the first typing requires untyped.
A moved file keeps its old citations, including their original reading.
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
  exact ⟨eq.symm ▸ scope,eq.symm ▸ openRow,⟨congrArg (·.contentHash) (h.1 r hr),id,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,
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
  have free : ∀ t ∈ (start x).rows, t.needs.getD [] = [] := by simp [start,row]
  rw [LifecyclePlanBoundary.startOf,LifecyclePlanBoundary.freeFacts _ free] at empty
  exact Finset.notMem_empty () (empty ▸ h (show () ∈ (start x).wantOf (row x).hole.id by simp [start]))

/-- The adequacy judge supplies this receipt. An older reply uses the
earlier fit judge, while a new reply can name its own independent judge. -/
def proposal (p : FittedPattern V) (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)
    (judge : Option String := none) : TypingObservation :=
  ⟨readThen p.square.thenYields, d, ⟨p.rowId,provisional.instrument,d.asObservationValue,
    .low,p.reading.contentHash,p.fitter,judge.getD p.judge,.externalJudgment receipt⟩,
    some (p.patternId,p.patternHash)⟩

variable (x : StartInput) (h : CitedFit body ctx want (row x) p .fits)
  (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict)

include h in
theorem judged : (LifecycleFirstStep.entry x (proposal p readThen receipt d)).Valid :=
  LifecycleFirstStep.judged x _ ⟨⟨(judge_differs h).symm,by simp [proposal]⟩,
    h.2.2.1.2.1.symm,rfl,rfl⟩ rfl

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

section Plan
open LifecyclePlanBoundary
open DarkTower.AIF.CascadeBuild (Move Partial step step_addSquare step_handOver Tidy tidy_cons
  tidy_replicate_handOver run_cons run_of_not_building stateOf built HandsOver Allowable buildHabit
  buildHabit_of_allowable)

abbrev Catalogue (V : Type) [Fintype V] [DecidableEq V] := List (FittedPattern V × Verdict)
abbrev Index (cat : Catalogue V) := Fin cat.length

def facts (m : Mission V B) := contextOf m.stated m.wantOf (creditedRows m)

theorem factsHeld {m : Mission V B} {v : V} :
    v ∈ (facts m).holds ↔ v ∈ m.stated.holds ∨ ∃ t ∈ m.rows, credited m t ∧ v ∈ m.wantOf t.hole.id := by
  rw [facts,held]
  simp only [creditedMem]
  exact or_congr Iff.rfl ⟨fun ⟨t,⟨ht,c⟩,_,hv⟩ => ⟨t,ht,c,hv⟩,
    fun ⟨t,ht,c,hv⟩ => ⟨t,⟨ht,c⟩,creditFilled m t c,hv⟩⟩

def question (p : FittedPattern V) :=
  (p.rowId, some (p.patternId,p.patternHash), p.reading.contentHash)

def asked (b : TypingBreadcrumb) :=
  (b.before.id, b.observation.pattern, b.observation.evidence.artifactRevision)

def openQuestion (p : FittedPattern V) (trail : List TypingBreadcrumb) : Prop :=
  ∀ b, trail.reverse.find? (fun t => decide (asked t = question p)) = some b →
    b.observation.verdict ≠ .inadequate

theorem latest (p : FittedPattern V) (trail : List TypingBreadcrumb) (b : TypingBreadcrumb) :
    openQuestion p (trail ++ [b]) ↔
      if asked b = question p then b.observation.verdict ≠ .inadequate else openQuestion p trail := by
  by_cases h : asked b = question p <;> simp [openQuestion,h]

def DistinctGoals (m : Mission V B) : Prop :=
  ∀ t ∈ m.rows, t.scope = .inScope → ∀ u ∈ m.rows, u.scope = .inScope →
    t ≠ u → m.wantOf t.hole.id ≠ m.wantOf u.hole.id

structure EligibleIndex (text : String) (m : Mission V B) (trail : List TypingBreadcrumb) (cat : Catalogue V)
    (i : Index cat) (r : Row) : Prop where
  listed : r ∈ m.rows
  unique : ∀ t ∈ m.rows, t.hole.id = r.hole.id → t = r
  untyped : r.hole.typing = .untyped
  fit : CitedFit text (facts m) (m.wantOf r.hole.id) r (cat.get i).1 (cat.get i).2
  work : ∀ q, LifecycleHoleWork.CanWork m.rows r (.typeHole r.hole.id q)
  outstanding : ¬ (cat.get i).1.square.thenYields ⊆ (facts m).holds
  fresh : openQuestion (cat.get i).1 trail
  distinct : ∀ t ∈ m.rows, t.scope = .inScope → t.hole.id ≠ r.hole.id →
    (cat.get i).1.square.thenYields ≠ m.wantOf t.hole.id

/-- StructuralMove.newPattern is available when no row has an eligible index. -/
def NoEligibleIndex (text : String) (m : Mission V B) (trail : List TypingBreadcrumb)
    (cat : Catalogue V) : Prop :=
  ∀ i r, ¬ EligibleIndex text m trail cat i r

theorem noCitedFit_implies {m : Mission V B} {cat : Catalogue V}
    (old : ∀ a ∈ cat, ∀ t ∈ m.rows, t.scope = .inScope → t.hole.typing = .untyped →
      ¬ CitedFit body (facts m) (m.wantOf t.hole.id) t a.1 a.2)
    (trail : List TypingBreadcrumb) : NoEligibleIndex body m trail cat :=
  fun i r ok => old _ (List.get_mem cat i) r ok.listed ok.fit.1 ok.untyped ok.fit

theorem transfer {m : Mission V B} {trail : List TypingBreadcrumb} {cat other : Catalogue V}
    {i : Index cat} {j : Index other} (ok : EligibleIndex body m trail cat i r)
    (same : other.get j = cat.get i) : EligibleIndex body m trail other j r := by
  refine ⟨ok.listed,ok.unique,ok.untyped,?_,ok.work,?_,?_,?_⟩
  · rw [same]
    exact ok.fit
  · rw [same]
    exact ok.outstanding
  · rw [same]
    exact ok.fresh
  · rw [same]
    exact ok.distinct

def appended {additions : Catalogue V} (cat : Catalogue V) (j : Index additions) :
    Index (additions ++ cat) :=
  ⟨j.val, by rw [List.length_append]; exact Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

theorem newPatterns_then_fit {cat additions : Catalogue V} {m : Mission V B}
    {trail : List TypingBreadcrumb} (none : NoEligibleIndex body m trail cat)
    (j : Index additions) (ok : EligibleIndex body m trail additions j r) :
    additions.get j ∉ cat ∧ ¬ NoEligibleIndex body m trail (additions ++ cat) ∧
    EligibleIndex body m trail (additions ++ cat) (appended cat j) r := by
  have fit : EligibleIndex body m trail (additions ++ cat) (appended cat j) r := by
    apply transfer ok
    simp [appended,List.get_eq_getElem,List.getElem_append_left j.isLt]
  refine ⟨?_,fun gap => gap _ _ fit,fit⟩
  intro old
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp old
  exact none i r (transfer ok eq)

theorem newPattern_then_fit {cat : Catalogue V} {m : Mission V B}
    {trail : List TypingBreadcrumb} (none : NoEligibleIndex body m trail cat)
    (ok : EligibleIndex body m trail [(p,.fits)] ⟨0,by simp⟩ r) :
    (p,.fits) ∉ cat ∧ ¬ NoEligibleIndex body m trail ((p,.fits) :: cat) ∧
    EligibleIndex body m trail ((p,.fits) :: cat) ⟨0,by simp⟩ r :=
  newPatterns_then_fit none _ ok

def good {J : Type} (text : String) (m : Mission V B) (trail : List TypingBreadcrumb) (cat : Catalogue V)
    (sq : Finset (Index cat)) (_ : Finset J) : Prop :=
  (∀ i ∈ sq, ∃ t, EligibleIndex text m trail cat i t) ∧
  ∀ i ∈ sq, ∀ j ∈ sq,
    (cat.get i).1.rowId = (cat.get j).1.rowId ∨
    (cat.get i).1.square.thenYields = (cat.get j).1.square.thenYields → i = j

variable {m : Mission V B} {trail : List TypingBreadcrumb} {cat : Catalogue V} {i : Index cat}
  (ok : EligibleIndex body m trail cat i r)

theorem addedSquare (_ok : EligibleIndex body m trail cat i r) {J : Type} [DecidableEq J]
    (s : Partial (Index cat) J) (hs : s.phase = .building) :
    i ∈ (step (.addSquare i) s).squares ∧ (step (.addSquare i) s).last = some i := by
  rw [step_addSquare hs]
  simp

def sequence {J : Type} {T : ℕ} (i : Index cat) : Policy (Move (Index cat) J) T :=
  fun k => if k.val = 0 then .addSquare i else .handOver

include ok in
theorem allowable {J : Type} [DecidableEq J] {T : ℕ} (ht : 2 ≤ T) :
    Allowable (good body m trail cat) (sequence (J := J) (T := T) i) := by
  obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
  let s : Partial (Index cat) J := DarkTower.AIF.CascadeBuild.start
  let a := step (.addSquare i) s
  have ha : a.phase = .building := by rw [show a = _ from step_addSquare (p := s) rfl i]
  have hl : List.ofFn (sequence (J := J) (T := n+2) i) =
      .addSquare i :: .handOver :: List.replicate n .handOver := by
    unfold sequence
    rw [List.ofFn_succ,List.ofFn_succ]
    simp [List.ofFn_const]
  have next : (step .handOver a).phase ≠ .building := by rw [step_handOver ha]; simp
  obtain ⟨sq,_,phase⟩ := run_of_not_building (List.replicate n .handOver) _ next
  have state : stateOf (sequence (J := J) (T := n+2) i) =
      DarkTower.AIF.CascadeBuild.run (List.replicate n .handOver) (step .handOver a) := by
    rw [stateOf,hl,run_cons,run_cons]
  refine ⟨by rw [HandsOver,state]; exact phase,?_,?_⟩
  · rw [hl,tidy_cons,tidy_cons]
    exact ⟨⟨rfl,by simp [DarkTower.AIF.CascadeBuild.start]⟩,trivial,tidy_replicate_handOver _ _⟩
  · have one : (built (sequence (J := J) (T := n+2) i)).1 = {i} := by
      rw [built,state,sq,step_handOver ha]
      exact congrArg Partial.squares (step_addSquare (p := s) rfl i)
    rw [one]
    simp only [good,Finset.mem_singleton]
    exact ⟨fun _ e => e.symm ▸ ⟨r,ok⟩,fun _ e _ f _ => e.trans f.symm⟩

include ok in
theorem weight {J : Type} [DecidableEq J] {T : ℕ} (ht : 2 ≤ T)
    (E : Habit (Policy (Move (Index cat) J) T)) :
    (buildHabit (good body m trail cat) E).weight (sequence i) = E.weight (sequence i) :=
  buildHabit_of_allowable _ _ _ (allowable ok ht)

/-- The LifecycleFirstStep.entry update at an arbitrary row. -/
def entryFor (t : Row) (o : TypingObservation) : TypingBreadcrumb :=
  ⟨t.hole, o, provisional.adequacy,
    if o.verdict = .adequate then provisional.instrument.reliability.probability
    else 1 - provisional.instrument.reliability.probability, provisional.threshold,
    if o.verdict = .adequate then { t.hole with typing := .typed o.proposal } else t.hole⟩

def breadcrumb (t : Row) (p : FittedPattern V) (readThen : Finset V → HoleStatement)
    (receipt : String) (d : TypingVerdict) (judge : Option String := none) :=
  entryFor t (proposal p readThen receipt d judge)

include ok in
theorem validWrite (readThen : Finset V → HoleStatement) (receipt : String) (d : TypingVerdict) :
    (breadcrumb r (cat.get i).1 readThen receipt d).Valid := by
  refine ⟨⟨⟨(judge_differs ok.fit).symm,by simp [breadcrumb,entryFor,proposal]⟩,
    ok.fit.2.2.1.2.1.symm,rfl,rfl⟩,by simp [breadcrumb,entryFor,ok.untyped],?_,?_⟩
  all_goals
    cases d <;> norm_num [breadcrumb,entryFor,proposal,provisional,TypingBeliefUpdate,
      show TypingVerdict.inadequate ≠ .adequate by decide,typingLikelihood,TypingTruth.asClaimTruth,TypingVerdict.asObservationValue,
      instrumentLikelihood,bayesClaim,LifecycleTurn.Examples.instrument,LifecycleTurn.Examples.threshold]

def replaceRow (t : Row) (b : TypingBreadcrumb) (u : Row) :=
  if u.hole.id = t.hole.id then { t with hole := b.after } else u

def write (_ok : EligibleIndex body m trail cat i r) (readThen : Finset V → HoleStatement)
    (receipt : String) (d : TypingVerdict) (judge : Option String := none) : Mission V B × List TypingBreadcrumb :=
  let p := (cat.get i).1
  let b := breadcrumb r p readThen receipt d
  (if d = .adequate then
    { m with rows := m.rows.map (replaceRow r b), wantOf := Function.update m.wantOf r.hole.id p.square.thenYields }
   else m, [breadcrumb r p readThen receipt d judge])

theorem fresh_agrees (x : StartInput) {q : FittedPattern Unit} {c : Context Unit} {w : Finset Unit}
    (h : CitedFit body c w (row x) q .fits)
    {cs : Catalogue Unit} {j : Index cs} (e : EligibleIndex body (start x) trail cs j (row x))
    (eq : (cs.get j).1 = q)
    (reader : Finset Unit → HoleStatement) (note : String) (verdict : TypingVerdict) :
    (write e reader note verdict).1.rows = (firstTyping x h reader note verdict).1.rows ∧
    (write e reader note verdict).2 = (firstTyping x h reader note verdict).2 := by
  subst q
  cases verdict <;> exact ⟨rfl,rfl⟩

variable (reader : Finset V → HoleStatement) (note : String)
abbrev after := (write ok reader note .adequate).1

theorem rejectedWrite :
    write ok reader note .inadequate = (m,[breadcrumb r (cat.get i).1 reader note .inadequate]) ∧
    (breadcrumb r (cat.get i).1 reader note .inadequate).observation.pattern =
      some ((cat.get i).1.patternId,(cat.get i).1.patternHash) :=
  ⟨rfl,rfl⟩

include ok in
theorem refusalQuestion :
    asked (breadcrumb r (cat.get i).1 reader note .inadequate) = question (cat.get i).1 := by
  exact congrArg (fun id => (id, some ((cat.get i).1.patternId,(cat.get i).1.patternHash), (cat.get i).1.reading.contentHash)) ok.fit.2.2.1.2.1

theorem refusedAgain (j : Index cat) (same : question (cat.get j).1 = question (cat.get i).1)
    (t : Row) :
    ¬ EligibleIndex body (write ok reader note .inadequate).1
      (trail ++ (write ok reader note .inadequate).2) cat j t := by
  intro h
  have fresh := h.fresh
  rw [(rejectedWrite ok reader note).1] at fresh
  rw [latest,same,refusalQuestion ok reader note,if_pos rfl] at fresh
  exact fresh rfl

theorem otherQuestion (j : Index cat) (different : question (cat.get j).1 ≠ question (cat.get i).1)
    (t : Row) :
    EligibleIndex body (write ok reader note .inadequate).1
      (trail ++ (write ok reader note .inadequate).2) cat j t ↔
    EligibleIndex body m trail cat j t := by
  rw [(rejectedWrite ok reader note).1]
  have same := latest (cat.get j).1 trail (breadcrumb r (cat.get i).1 reader note .inadequate)
  rw [refusalQuestion ok reader note,if_neg (Ne.symm different)] at same
  exact ⟨fun h => ⟨h.listed,h.unique,h.untyped,h.fit,h.work,h.outstanding,same.mp h.fresh,h.distinct⟩,
    fun h => ⟨h.listed,h.unique,h.untyped,h.fit,h.work,h.outstanding,same.mpr h.fresh,h.distinct⟩⟩

theorem acceptedWrite :
    let b := breadcrumb r (cat.get i).1 reader note .adequate
    let t := { r with hole := { r.hole with typing := .typed (reader (cat.get i).1.square.thenYields) } }
    t ∈ (after ok reader note).rows ∧
    (after ok reader note).wantOf r.hole.id = (cat.get i).1.square.thenYields ∧
    (write ok reader note .adequate).2 = [b] ∧ b.Valid := by
  refine ⟨List.mem_map.mpr ⟨r,ok.listed,?_⟩,?_,rfl,validWrite ok _ _ _⟩
  · rw [replaceRow,if_pos rfl]
    rfl
  · exact Function.update_self _ _ _

theorem otherGoal (id : LifecycleHole.HoleId) (ne : id ≠ r.hole.id) :
    (after ok reader note).wantOf id = m.wantOf id :=
  Function.update_of_ne ne _ _

theorem others (t : Row) (ne : t.hole.id ≠ r.hole.id) :
    (t ∈ (after ok reader note).rows ↔ t ∈ m.rows) ∧
    (after ok reader note).wantOf t.hole.id = m.wantOf t.hole.id := by
  refine ⟨?_,otherGoal ok reader note _ ne⟩
  change t ∈ m.rows.map (replaceRow r _) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,eq⟩
    unfold replaceRow at eq
    split at eq
    · have h := congrArg (fun z : Row => z.hole.id) eq.symm
      exact (ne h).elim
    · exact eq ▸ hu
  · exact fun h => ⟨t,h,by simp [replaceRow,ne]⟩

theorem keepsGoals (wf : DistinctGoals m) (d : TypingVerdict) :
    DistinctGoals (write ok reader note d).1 := by
  cases d
  · intro t ht st u hu su ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    by_cases ex : x.hole.id = r.hole.id <;> by_cases ey : y.hole.id = r.hole.id
    · exact (ne (by simp [replaceRow,ex,ey])).elim
    · simpa [write,replaceRow,ex,ey,breadcrumb,entryFor,proposal,Function.update_of_ne] using
        ok.distinct y hy (by simpa [replaceRow,ey] using su) ey
    · simpa [write,replaceRow,ex,ey,breadcrumb,entryFor,proposal,Function.update_of_ne] using
        (ok.distinct x hx (by simpa [replaceRow,ex] using st) ex).symm
    · simpa [write,replaceRow,ex,ey,breadcrumb,entryFor,proposal,Function.update_of_ne] using
        wf x hx (by simpa [replaceRow,ex] using st) y hy
          (by simpa [replaceRow,ey] using su) (fun e => ne (congrArg _ e))
  · exact wf

theorem sameHeld (d : TypingVerdict) (free : ∀ t ∈ m.rows, t.needs.getD [] = []) :
    startOf (fun _ : Unit => (write ok reader note d).1) () = startOf (fun _ : Unit => m) () := by
  cases d <;> try rfl
  let a := after ok reader note
  have clear (u : Row) (hu : u ∈ a.rows) (id : u.hole.id = r.hole.id) : ¬ Filled u := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    by_cases e : t.hole.id = r.hole.id
    · simp [replaceRow,e,Filled,breadcrumb,entryFor,proposal]
    · simp [replaceRow,e] at id
  change (facts a).holds = (facts m).holds
  ext z
  have still : ∀ t ∈ a.rows, t.needs.getD [] = [] := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    by_cases e : u.hole.id = r.hole.id
    · simpa [replaceRow,e] using free r ok.listed
    · simpa [replaceRow,e] using free u hu
  rw [facts,facts,freeFacts a still,freeFacts m free,held,held]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,ht,ft,hz⟩
    have ne : t.hole.id ≠ r.hole.id := fun id => clear t ht id ft
    have o := others ok reader note t ne
    exact ⟨t,o.1.mp ht,ft,o.2 ▸ hz⟩
  · rintro ⟨t,ht,ft,hz⟩
    have ne : t.hole.id ≠ r.hole.id := by
      intro id
      rw [ok.unique t ht id] at ft
      simp [Filled,ok.untyped] at ft
    have o := others ok reader note t ne
    exact ⟨t,o.1.mpr ht,ft,o.2.symm ▸ hz⟩

theorem partialReport (free : ∀ t ∈ m.rows, t.needs.getD [] = []) :
    ∃ ids, report (fun _ : Unit => after ok reader note) ()
      (startOf (fun _ : Unit => after ok reader note) ()) = .«partial» ids ∧ r.hole.id ∈ ids := by
  let a := after ok reader note
  let s := startOf (fun _ : Unit => a) ()
  have h : r.hole.id ∈ missing (fun _ : Unit => a) () s := by
    let t := { r with hole := { r.hole with typing := .typed (reader (cat.get i).1.square.thenYields) } }
    have g := acceptedWrite ok reader note
    have out : ¬ a.wantOf t.hole.id ⊆ s := by
      change ¬ (after ok reader note).wantOf r.hole.id ⊆ startOf (fun _ : Unit => (write ok reader note .adequate).1) ()
      rw [g.2.1,sameHeld ok reader note .adequate free]
      exact ok.outstanding
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t.hole,List.mem_map.mpr
      ⟨t,List.mem_filter.mpr ⟨g.1,decide_eq_true ⟨ok.fit.1,out⟩⟩,rfl⟩,rfl⟩)
  refine ⟨_,?_,h⟩
  exact if_neg (fun e => Finset.notMem_empty _ (e ▸ h))

theorem noRetyping (j : Index cat) (id : (cat.get j).1.rowId = (cat.get i).1.rowId)
    (t : Row) : ¬ EligibleIndex body (after ok reader note) (trail ++ (write ok reader note .adequate).2) cat j t := by
  intro h
  have same := h.fit.2.2.1.2.1.trans (id.trans ok.fit.2.2.1.2.1.symm)
  obtain ⟨u,_,eq⟩ := List.mem_map.mp h.listed
  unfold replaceRow at eq
  split at eq
  · rw [← eq] at h
    have ht := h.untyped
    simp [breadcrumb,entryFor,proposal] at ht
  · exact ‹u.hole.id ≠ r.hole.id› ((congrArg (fun z : Row => z.hole.id) eq).trans same)

theorem typedFit (later : Context V)
    (hi : (cat.get i).1.square.ifHolds ⊆ later.holds)
    (hw : (cat.get i).1.square.howeverHolds ⊆ later.holds)
    (hb : (cat.get i).1.square.becauseHolds ⊆ later.holds)
    (joint : JointFit (cat.get i).1.tension (cat.get i).1.ground (cat.get i).1.result
      (breadcrumb r (cat.get i).1 reader note .adequate).after (cat.get i).1.square) :
    HoleFit later ((after ok reader note).wantOf r.hole.id) (cat.get i).1.square
      (cat.get i).1.tension (cat.get i).1.ground (cat.get i).1.result
      (breadcrumb r (cat.get i).1 reader note .adequate).after ↔
    ¬ (cat.get i).1.square.thenYields ⊆ later.holds := by
  rw [(acceptedWrite ok reader note).2.1]
  exact ⟨fun h => h.2.2.2.2.1,fun out => ⟨hi,hw,hb,rfl,out,joint⟩⟩

end Plan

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
    NoEligibleIndex text mission [] [] ∧ ¬ NoEligibleIndex text mission [] [(pattern,.fits)] := by
  have none : NoEligibleIndex text mission [] [] := fun i => Fin.elim0 i
  have outstanding : ¬ mission.wantOf (row input).hole.id ⊆
      (facts mission).holds := by
    intro h
    have e := factsHeld.mp (h (show (2 : Fin 3) ∈ mission.wantOf (row input).hole.id by decide))
    simp [mission,ctx0,start,row,Filled] at e
  have ok : EligibleIndex text mission [] [(pattern,.fits)] ⟨0,by decide⟩ (row input) :=
    ⟨List.mem_singleton_self _,fun _ h _ => List.mem_singleton.mp h,rfl,
      openRow input cited outstanding joint,
      fun _ => ⟨⟨List.mem_singleton_self _,rfl⟩,by simp [row],rfl,rfl⟩,
      outstanding,by simp [openQuestion],fun t ht _ ne => (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim⟩
  exact ⟨none,(newPattern_then_fit none ok).2.1⟩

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

open LifecyclePlanBoundary

def other : Row := { row input with hole := { (row input).hole with id := "other" } }
def two := { mission with rows := [row input,other], wantOf := fun i => if i = "initial" then {0} else {1} }
def alt := { pattern with patternId := "press-alt" }
def second := { pattern with rowId := "other", patternId := "other-press" }
def catalogue : Catalogue (Fin 3) := [(pattern,.fits),(alt,.fits),(second,.fits)]

def i0 : Index catalogue := ⟨0,by decide⟩
def i1 : Index catalogue := ⟨1,by decide⟩
def i2 : Index catalogue := ⟨2,by decide⟩

theorem eligible0 : EligibleIndex text two [] catalogue i0 (row input) := by
  refine ⟨by simp [two],?_,rfl,⟨rfl,by simp [Filled,row],cited,rfl,?_,joint⟩,?_,?_,by simp [openQuestion],?_⟩
  · intro t h eq
    rcases List.mem_cons.mp h with e|e
    · exact e
    · rw [List.mem_singleton.mp e] at eq
      exact (by decide : ("other" : String) ≠ "initial") eq |>.elim
  · intro h
    have e := factsHeld.mp (h (show (0 : Fin 3) ∈ two.wantOf (row input).hole.id by decide))
    simp [two,ctx0,mission,other,row,Filled] at e
  · intro q
    exact ⟨⟨by simp [two],rfl⟩,by simp [row],rfl,rfl⟩
  · intro h
    have e := factsHeld.mp (h (show (2 : Fin 3) ∈ (catalogue.get i0).1.square.thenYields by decide))
    simp [two,ctx0,mission,other,row,Filled] at e
  · intro t ht _ ne
    rcases List.mem_cons.mp ht with h|h
    · exact (ne (congrArg (·.hole.id) h)).elim
    · rw [List.mem_singleton.mp h]; decide +kernel

theorem eligible1 : EligibleIndex text two [] catalogue i1 (row input) :=
  ⟨eligible0.listed,eligible0.unique,rfl,eligible0.fit,eligible0.work,eligible0.outstanding,by simp [openQuestion],eligible0.distinct⟩

theorem eligible2 : EligibleIndex text two [] catalogue i2 other := by
  refine ⟨by simp [two],?_,rfl,⟨rfl,by simp [Filled,other,row],
    ⟨rfl,rfl,cited.2.2⟩,rfl,?_,joint⟩,?_,eligible0.outstanding,by simp [openQuestion],?_⟩
  · intro t h eq
    rcases List.mem_cons.mp h with e|e
    · rw [e] at eq
      exact (by decide : ("initial" : String) ≠ "other") eq |>.elim
    · exact List.mem_singleton.mp e
  · intro h
    have e := factsHeld.mp (h (show (1 : Fin 3) ∈ two.wantOf other.hole.id by decide))
    simp [two,ctx0,mission,other,row,Filled] at e
  · intro q
    exact ⟨⟨by simp [two],rfl⟩,by simp [other,row],rfl,rfl⟩
  · intro t ht _ ne
    rcases List.mem_cons.mp ht with h|h
    · rw [h]; decide +kernel
    · exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp h))).elim

def accepted := write eligible0 readingThen judgmentReceipt .adequate
def refused := write eligible0 readingThen judgmentReceipt .inadequate

theorem acceptedValues :
    accepted.1.rows = [{ row input with hole := { (row input).hole with
      typing := .typed "Schedule the jobs in separate slots." } },other] ∧
    accepted.1.wantOf "initial" = {2} ∧ accepted.1.wantOf "other" = {1} ∧
    accepted.2 = [LifecycleFirstStep.entry input (proposal pattern readingThen judgmentReceipt .adequate)] ∧
    report (fun _ : Unit => accepted.1) () ∅ = .«partial» {"initial","other"} := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  simp [report,missing,accepted,write,replaceRow,two,other,row,mission,goal,catalogue,i0,pattern,
    breadcrumb,entryFor,proposal]

theorem refusedValues :
    refused.1.rows = [row input,other] ∧ refused.1.wantOf "initial" = {0} ∧
    refused.1.wantOf "other" = {1} ∧
    refused.2 = [LifecycleFirstStep.entry input (proposal pattern readingThen judgmentReceipt .inadequate)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem alternativeBlocked (t : Row) : ¬ EligibleIndex text accepted.1 accepted.2 catalogue i1 t :=
  noRetyping eligible0 readingThen judgmentReceipt i1 rfl t

theorem secondBlocked (t : Row) : ¬ EligibleIndex text accepted.1 accepted.2 catalogue i2 t := by
  intro h
  have id := h.fit.2.2.1.2.1
  have first := (acceptedWrite eligible0 readingThen judgmentReceipt).1
  have different := h.distinct _ first rfl (by rw [id]; decide)
  exact different (acceptedValues.2.1.symm)

theorem noPair : ¬ good text two [] catalogue {i0,i2} (∅ : Finset Empty) := by
  intro h
  exact (by decide : i0 ≠ i2) (h.2 i0 (by simp) i2 (by simp) (.inr rfl))

theorem trailExample :
    ¬ EligibleIndex text two refused.2 catalogue i0 (row input) ∧
    EligibleIndex text two refused.2 catalogue i1 (row input) ∧
    EligibleIndex text two refused.2 catalogue i2 other ∧
    openQuestion pattern (refused.2 ++ accepted.2) := by
  refine ⟨refusedAgain eligible0 _ _ i0 rfl _,(otherQuestion eligible0 _ _ i1 ?_ _).mpr eligible1,
    (otherQuestion eligible0 _ _ i2 ?_ _).mpr eligible2,?_⟩
  · simp [question,catalogue,i0,i1,alt,pattern]
  · simp [question,catalogue,i0,i2,second,pattern]
  · simp [openQuestion,refused,accepted,write,breadcrumb,entryFor,proposal,asked,question,
      pattern,catalogue,i0,row]

theorem duplicateBlocked :
    let twins : Catalogue (Fin 3) := [(pattern,.fits),(pattern,.fits)]
    ¬ EligibleIndex text two refused.2 twins ⟨1,by decide⟩ (row input) := by
  let twins : Catalogue (Fin 3) := [(pattern,.fits),(pattern,.fits)]
  have ok : EligibleIndex text two [] twins ⟨0,by decide⟩ (row input) :=
    ⟨eligible0.listed,eligible0.unique,rfl,eligible0.fit,eligible0.work,eligible0.outstanding,eligible0.fresh,eligible0.distinct⟩
  exact refusedAgain ok readingThen judgmentReceipt ⟨1,by decide⟩ rfl _

theorem laterAdequate : EligibleIndex text two (refused.2 ++ accepted.2) catalogue i0 (row input) :=
  ⟨eligible0.listed,eligible0.unique,rfl,eligible0.fit,eligible0.work,eligible0.outstanding,
    trailExample.2.2.2,eligible0.distinct⟩

def emptyThen : FittedPattern (Fin 3) :=
  { pattern with square := { pattern.square with thenYields := ∅ }, result := fun _ _ _ _ y => y = ∅ }

theorem premature :
    CitedFit text (facts mission) (mission.wantOf "initial") (row input) emptyThen .fits ∧
    ¬ EligibleIndex text mission [] [(emptyThen,.fits)] 0 (row input) ∧
    let t := { row input with hole := { (row input).hole with typing := .typed (readingThen ∅) } }
    let bad := { mission with rows := [t], wantOf := Function.update mission.wantOf "initial" ∅ }
    ¬ Filled t ∧ report (fun _ : Unit => bad) () ∅ = .delivered := by
  refine ⟨openRow input ⟨rfl,rfl,cited.2.2⟩ ?_ ⟨⟨1,by decide⟩,⟨rfl,rfl⟩,rfl,rfl⟩,?_,?_⟩
  · intro h
    have e := factsHeld.mp (h (show (2 : Fin 3) ∈ mission.wantOf "initial" by decide))
    simp [mission,ctx0,start,row,Filled] at e
  · exact fun h => h.outstanding (Finset.empty_subset _)
  · simp [Filled,report,missing,row]

end Example
end
end DarkTower.WarMachine.LifecycleFirstFit
