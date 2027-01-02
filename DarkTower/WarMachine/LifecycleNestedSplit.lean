import DarkTower.WarMachine.LifecycleSplit

/-! # Nested split readings (provisional on V-LEAN-63)

Read the latest entry first. Open parents report the product of their active
parts without becoming actions. The click still works on the saved rows.
-/
namespace DarkTower.WarMachine.LifecycleSplit
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleClick LifecycleHoleContext
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A filled parent's belief is unused by the click. Delivery uses held facts.
In V-LEAN-62 answer 8 the parent wants {0}, and the parts want {0,1} and {1}.
At 1/1000 the new shares are 1001/2000 and 2/1001. After two positive
readings and a passing fill on the larger goal, the other part is settled
without work. The parent reads as filled at (3003/3040)(2/113) = 3003/171760,
instead of the old 3/40. -/
def readAll (l : Ledger V) := l.splits.foldr roll l.saved

theorem rollFields (e : Entry V) (s : SavedOn V) :
    (roll e s).mission.wantOf = s.mission.wantOf ∧ (roll e s).trail = s.trail := by
  unfold roll
  split
  · split
    · exact restoredFields _ _
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem rollIds (e : Entry V) (s : SavedOn V) :
    s.mission.rows.map (·.hole.id) ⊆ (roll e s).mission.rows.map (·.hole.id) := by
  unfold roll
  split
  · split
    · rw [restoredRows]
      split
      · exact List.subset_cons_of_subset _ (List.Subset.refl _)
      · exact List.Subset.refl _
    · exact List.subset_cons_of_subset _ (List.Subset.refl _)
  · exact List.Subset.refl _

theorem rollParent (e : Entry V) (s : SavedOn V) (yes : e.active = true) :
    e.proposal.parent.hole.id ∈ (roll e s).mission.rows.map (·.hole.id) := by
  unfold roll
  by_cases h : absent s e.proposal
  · rw [if_pos ⟨yes,h⟩]
    split
    · rw [restoredRows,if_pos ⟨by assumption,h⟩]
      exact List.mem_cons_self
    · exact List.mem_cons_self
  · rw [if_neg (fun a => h a.2)]
    simpa [absent,List.mem_map] using h

theorem readOnce (l : Ledger V) : readAll {l with saved := readAll l} = readAll l := by
  have ids (es : List (Entry V)) (s : SavedOn V) :
      ∀ e ∈ es, e.active = true → e.proposal.parent.hole.id ∈ (es.foldr roll s).mission.rows.map (·.hole.id) := by
    induction es with
    | nil => simp
    | cons a es ih =>
      intro e he yes
      rcases List.mem_cons.mp he with rfl|he
      · exact rollParent _ _ yes
      · exact rollIds _ _ (ih _ he yes)
  have fixed (es : List (Entry V)) (s : SavedOn V)
      (h : ∀ e ∈ es, e.active = true → e.proposal.parent.hole.id ∈ s.mission.rows.map (·.hole.id)) :
      es.foldr roll s = s := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      rw [List.foldr_cons,ih (fun e he => h e (List.mem_cons_of_mem _ he)),roll,if_neg]
      intro ha
      obtain ⟨r,hr,id⟩ := List.mem_map.mp (h a List.mem_cons_self ha.1)
      exact ha.2 r hr id
  have keep (es : List (Entry V)) (s : SavedOn V) : (es.foldr roll s).splits = s.splits := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      unfold roll
      split
      · split
        · unfold restoreRows; split <;> exact ih
        · exact ih
      · exact ih
  change (readAll l).splits.foldr roll (readAll l) = _
  rw [show (readAll l).splits = l.splits from keep _ _]
  exact fixed l.splits (readAll l) (ids _ _)


/-- At the entry itself, before an earlier restoration removes this parent. -/
def atEntry (l : Ledger V) (n : Fin l.splits.length) :=
  (l.splits.drop (n.val + 1)).foldr roll l.saved

theorem read_filled_iff (earlier l : Ledger V) (n : Fin l.splits.length) (yes : (l.splits.get n).active = true)
    (ok : Valid earlier (l.splits.get n).proposal)
    (fresh : absent (atEntry l n) (l.splits.get n).proposal) :
    let e := l.splits.get n
    let s := atEntry l n
    let r := ((l.splits.drop n.val).foldr roll l.saved).mission.rows.head?
    ∃ t, r = some t ∧ t.hole.id = e.proposal.parent.hole.id ∧
      (Filled t ↔ complete s e.proposal) ∧ t.belief = some (belief s e.proposal) := by
  dsimp only
  rw [show (l.splits.drop n.val).foldr roll l.saved = roll (l.splits.get n) (atEntry l n) by
        simp only [atEntry,Ledger.splits,List.drop_eq_getElem_cons n.isLt,List.foldr_cons]
        rfl,roll,if_pos ⟨yes,fresh⟩]
  split
  · rename_i h
    refine ⟨parentNow _ _,by rw [restoreRows,if_pos ⟨h,fresh⟩]; rfl,?_,filled_iff ok _,?_⟩
    · rw [parentNow,if_pos h,returnHole]
      change (fill _).hole.id = _
      unfold fill
      split <;> rfl
    · rw [parentNow,if_pos h,returnBelief]
  · rename_i h
    let q := (l.splits.get n).proposal
    refine ⟨{q.parent with belief := some (belief (atEntry l n) q)},rfl,rfl,?_,rfl⟩
    have no := (filled_iff ok (atEntry l n)).not.mpr h
    rw [parentNow,if_neg h] at no
    simp only [iff_false_intro h]
    exact iff_false_intro no

private theorem rollReading (e : Entry V) (s : SavedOn V) :
    chanceReading (roll e s) = chanceReading s := by
  unfold roll
  split <;> try rfl
  split <;> try rfl
  unfold restoreRows
  split <;> rfl

theorem product (s : SavedOn V) (e : Entry V) (yes : e.active = true) (fresh : absent s e.proposal)
    (plain : chanceReading s = none) :
    prior (roll e s) (.attemptFill e.proposal.parent.hole.id) = belief s e.proposal := by
  rw [priorWithoutReading _ _ ((rollReading e s).trans plain)]
  have id : (fill e.proposal.parent).hole.id = e.proposal.parent.hole.id := by
    unfold fill
    split <;> rfl
  by_cases h : complete s e.proposal <;>
    simp only [roll,yes,fresh,if_true,h,if_false,restoreRows,parentNow,storedPrior,List.find?_cons,and_true,
      returnHole,returnBelief,id,beq_self_eq_true,Option.bind_some,Option.getD_some]

theorem nestedProduct (s : SavedOn V) (outer inner : Entry V)
    (yes : outer.active = true) (yes' : inner.active = true)
    (a : Part V) (id : a.id = inner.proposal.parent.hole.id)
    (outside : absent (roll inner s) outer.proposal) (inside : absent s inner.proposal)
    (plain : chanceReading s = none) :
    prior (roll outer (roll inner s)) (.attemptFill outer.proposal.parent.hole.id) =
      belief (roll inner s) outer.proposal ∧
    prior (roll inner s) (.attemptFill a.id) = belief s inner.proposal :=
  ⟨product _ _ yes outside ((rollReading inner s).trans plain),
    id.symm ▸ product s inner yes' inside plain⟩

namespace Nested
attribute [local simp] prior rollReading
open Example (ballot)
abbrev F := Fin 3
def library : ViewOn F := ⟨"","",[]⟩
def root : Row := Example.whole
def start : Ledger F :=
  let s := fresh LifecycleStart.Example.single (0 : F)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => Finset.univ}}⟩

def part (i : String) (g : Finset F) (b : ℚ) : Part F :=
  ⟨i,i,.agent "agent",g,b,some (ballot i i),Example.reading i,none,[]⟩
def a := part "A" {0,1} (1/10)
def b := part "B" {2} (1/10)
def x := part "X" {0} (3/4)
def y := part "Y" {1} (2/3)
def plan (r : Row) (ps : List (Part F)) (goal : Finset F) : Proposal F :=
  ⟨r,"author","Combine the facts",some (Example.reviewed r 0 goal "Combine the facts"),ps,
    "Both",some (Example.pattern r 0 goal,.fits),fun _ => .mission,"",[],""⟩
def outer := plan root [a,b] Finset.univ
def inner := plan (child outer a) [x,y] {0,1}
@[local simp] theorem rootNeeds : root.needs = some [] := rfl
@[local simp] theorem wholeNeeds : Example.whole.needs = some [] := rfl
@[local simp] theorem outerNeeds : outer.parent.needs = some [] := rfl
@[local simp] theorem innerNeeds : inner.parent.needs = some [] := rfl
def one := split start outer
def two := split one inner
@[local simp] private theorem twoCurrent : two.saved.current = none := by
  rw [two,splitReadout,one,splitReadout]
  rfl


theorem ready (l : Ledger F) (p : Proposal F) (ok : Valid l p) (yes : approved p)
    (pass : readings p .passingWitness) (lo : 0 < before p) (hi : before p < 1) : accepts l p :=
  ⟨ok,yes,(rise ok yes pass).mpr ⟨lo,hi⟩⟩

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission F (SelectionMissionReading.Key String))
    (r : Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem first : accepts start outer := by
  apply ready
  · refine ⟨typedParent _ _ ⟨by simp [start,outer,plan],rfl⟩ (by simp [namesPresent,start,rootNeeds]),rfl,?_,by decide,by decide,by simp [start],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · norm_num [outer,plan,before,root,Example.whole,a,b,part]
    · simp [outer,plan,start,used,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
        fresh,a,b,part]
      norm_num
      decide
    · intro v _
      fin_cases v <;> simp [outer,plan,a,b,part]
    · rw [show before outer = (1/10:ℚ)^2 by norm_num [before,outer,plan,a,b,part],
        show outer.parts.length = 2 from rfl,shares_equal (1/10) (by norm_num) 2 (by decide)]
      rfl
    · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [outer,plan,root,Example.whole,Filled]) ?_ ?_ rfl
      · intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ Finset.univ by simp))
        simp [start,root,Example.whole,LifecycleStart.row,Filled,fresh] at h
      · intro v _
        fin_cases v <;> simp [outer,plan,a,b,part]
    · simp [outer,plan,a,b,part,BuiltOK]
    · simp [outer,plan,root,Example.whole,LifecycleStart.row]
    · simp [outer,plan,a,b,part]
    · apply noSpare
      · simp [reservedNames,start,fresh]
      · simp [rowFacts,start,outer,plan,a,b,part,fresh]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer,plan,voteOK,observedBy,a,b,part,ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,outer,plan,a,b,part,Example.reading,evidence]
  all_goals norm_num [before,outer,plan,a,b,part]

theorem openOuter : ¬ complete (install start.saved outer) outer := by
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h a (by simp [outer,plan])
  simp [install,replace,start,outer,plan] at hr
  rcases hr with rfl|rfl
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
      replace,start,fresh,outer,plan,goals,child,a,b,part,root,Example.whole,LifecycleStart.row] at ready
    exact (ready (x := 0)).1 rfl
  · contradiction

theorem oneMission : one.saved.mission = (install start.saved outer).mission :=
  splitOpen _ _ first openOuter (by simp [Ledger.splits,start,fresh])

theorem oneRows :
    one.saved.mission.rows = [child outer a,child outer b] ∧
    one.saved.mission.wantOf "A" = {0,1} ∧ one.saved.mission.wantOf "B" = {2} := by
  rw [oneMission]
  refine ⟨?_,listed first.1 a (by simp [outer,plan]),listed first.1 b (by simp [outer,plan])⟩
  simp [install,replace,start,outer,plan]

theorem second : accepts one inner := by
  apply ready
  · refine ⟨typedParent _ _ ⟨by simp [oneRows.1,inner,plan],rfl⟩ (by simp [namesPresent,oneRows.1,child,outer,plan,a,b,part]),rfl,?_,by decide,by decide,?_,
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · norm_num [inner,plan,child,before,a,x,y,part,Part.posterior,Example.reading,evidence,
        update,provisional,LifecycleTurn.Examples.instrument]
    · rw [oneRows.1]; decide
    · have h : one.saved.trail = [] := by rw [one,split,if_pos first,restoreTrail]; rfl
      have es : one.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩] := by
        rw [one,splitEntries,decide_eq_true first]; rfl
      simp [inner,plan,used,oneRows,h,es,outer,child,x,y,a,b,part,root,Example.whole,
        LifecycleStart.row,LifecycleStart.Example.single,start]
      norm_num
      decide
    · intro v hv
      change v ∈ one.saved.mission.wantOf "A" at hv
      rw [oneRows.2.1] at hv
      fin_cases v <;> simp_all [inner,plan,x,y,part]
    · rw [show before inner = 1/2 by norm_num [before,inner,plan,x,y,part],
        show inner.parts.length = 2 from rfl,Example.halfShares]
      rfl
    · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [inner,plan,child,Filled,a,part]) ?_ ?_ oneRows.2.1 (ok := by rw [one,split,if_pos first]; simp only [restoreTrail]; rfl)
      · change ¬ one.saved.mission.wantOf "A" ⊆ _
        rw [oneRows.2.1]
        intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ ({0,1} : Finset F) by simp))
        simp [oneRows.1,child,Filled,a,b,part] at h
        rw [oneMission] at h
        simp [install,start,fresh] at h
      · intro v hv
        fin_cases v <;> simp_all [inner,plan,x,y,part]
    · simp [inner,plan,x,y,part,BuiltOK]
    · simp [inner,plan,child,outer,root,Example.whole,LifecycleStart.row,a,part]
    · simp [inner,plan,x,y,part]
    · apply noSpare
      · have es : one.saved.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩] := by
          rw [one,show (split start outer).saved.splits = _ from splitEntries start outer,decide_eq_true first]; rfl
        simp [reservedNames,es,start,rowFacts,fresh]
      · simp [rowFacts,oneRows.1,child,outer,plan,inner,part,a,b,x,y,oneRows.2.1,oneRows.2.2]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,inner,plan,voteOK,observedBy,x,y,part,ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,inner,plan,x,y,part,Example.reading,evidence]
  all_goals norm_num [before,inner,plan,x,y,part]

theorem twoMission : two.saved.mission = (install one.saved inner).mission := by
  apply splitOpen _ _ second
  · intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h x (by simp [inner,plan])
    simp [install,replace,oneRows.1,inner,plan,child,x,y,a,b,part,route] at hr
    rcases hr with rfl|rfl|rfl
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
        replace,oneMission,start,fresh,inner,outer,plan,goals,child,x,y,a,b,part,root,Example.whole,LifecycleStart.row] at ready
      have bad := LifecyclePlanBoundary.creditFilled _ _ ready.1
      simp [Filled,route] at bad
    · contradiction
    · contradiction
  · intro e he _
    rw [one,splitEntries] at he
    simp [Ledger.splits,start,fresh] at he
    subst e
    intro h
    obtain ⟨r,hr,eq,_,_⟩ := h a (by simp [outer,plan])
    simp [install,replace,oneRows.1,inner,plan,child,x,y,a,b,part,route] at hr
    rcases hr with rfl|rfl|rfl <;> contradiction

theorem rows :
    two.saved.mission.rows = [child inner x,child inner y,child outer b] ∧
    two.saved.mission.wantOf "X" = {0} ∧ two.saved.mission.wantOf "Y" = {1} ∧
    two.saved.mission.wantOf "B" = {2} ∧ two.saved.mission.stated.holds = ∅ := by
  rw [twoMission]
  refine ⟨?_,listed second.1 x (by simp [inner,plan]),listed second.1 y (by simp [inner,plan]),?_,?_⟩
  · simp [install,replace,oneRows.1,inner,plan,child,x,y,a,b,part,route]
  · exact (unchanged second.1 (child outer b) (by simp [oneRows.1])).trans oneRows.2.2
  · simp only [install,oneMission]; rfl

open DarkTower.AIF PolicyRollout PolicyHorizon LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (base obs typeG stopG)
def sx : ℝ := 61/70 * Real.log (2013/560) + 9/70 * Real.log (297/70) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))
def sy : ℝ := 163/190 * Real.log (5379/1520) + 27/190 * Real.log (891/190) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem scores :
    (direct (27/28)).expectedFreeEnergy obs attemptPolicy 0 = ↑sx ∧
    (direct (18/19)).expectedFreeEnergy obs attemptPolicy 0 = ↑sy := by
  constructor <;> unfold direct LifecycleCostLearning.fixedDirect base obs
  all_goals
    rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
    simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
    rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
    simp (disch := decide) [sx,sy, attemptPrediction, M, forwardModel, rowEntropy,
      LifecycleTurnModel.likelihood, adapterLikelihood, instrumentLikelihood, provisional,
      LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
      LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
      LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
      show (Finset.univ : Finset SliceState) =
        {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
      show (Finset.univ : Finset (Option ObservationValue)) =
        {none, some .passingWitness, some .recordedMismatch} by decide,
      show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
    norm_num
    norm_cast
    rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
    ring

theorem order : sx < sy ∧ sy < typeG ∧ typeG < stopG := by
  refine ⟨?_,?_,LifecycleFirstStep.order⟩
  · unfold sx sy
    have l := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1159/1141)
    have t := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 19/21)
    rw [show (2013:ℝ)/560 = (1159/1141)*(5379/1520) by norm_num,
      show (297:ℝ)/70 = (19/21)*(891/190) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
    have d := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (5379/1520)/(891/190))
    rw [Real.log_div (by norm_num) (by norm_num)] at d
    linarith
  · unfold sy typeG
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < (891/190)^2 * 2^3)
      (by norm_num : ((891:ℝ)/190)^2 * 2^3 < (33/2)^2)
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at h
    norm_num at h
    linarith [Real.log_lt_log (by norm_num : (0:ℝ) < 5379/1520) (by norm_num : (5379:ℝ)/1520 < 891/190)]

def pass (t : Part F) : VerdictOn F := .fill t.statement {evidence .passingWitness with holeId := t.id, artifactRevision := "fill"}
@[local simp] theorem entries : two.saved.splits =
    [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩,⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩] := by
  rw [two,← show (split one inner).splits = (split one inner).saved.splits from rfl,splitEntries,decide_eq_true second,one,splitEntries,decide_eq_true first]
  rfl

@[local simp] theorem clean (s : SavedOn F) (i : String) (o : HoleObservation)
    (fresh : o.artifactRevision = "fill")
    (known : s.splits = two.saved.splits) : ¬ repeatedRevision s i o := by
  simp [repeatedRevision,known,outer,inner,plan,x,y,a,b,part,Example.reading,evidence,LifecycleTurn.Examples.obs,fresh]

def firstClick := work library two (pass x)
def secondClick := work library firstClick (pass y)
def endStep := work library secondClick (pass b)
def filled (p : Proposal F) (t : Part F) (v : ℚ) : Row := {fill (child p t) with belief := some v}

theorem win (s : SavedOn F) (i : String) (openRow : delivered s = false)
    (has : .attemptFill i ∈ actions library s) (bestG : ℝ)
    (score : (direct (prior s (.attemptFill i))).expectedFreeEnergy obs attemptPolicy 0 = ↑bestG)
    (lt : ∀ a ∈ actions library s, a ≠ .attemptFill i →
      ↑bestG < (direct (prior s a)).expectedFreeEnergy obs (fun _ => channel a) 0) :
    choose library s = .attemptFill i := by
  apply chooses library s openRow ⟨_,has⟩
  intro t ne
  rw [directG,directG]
  change (direct (prior s (.attemptFill i))).expectedFreeEnergy obs attemptPolicy 0 < _
  rw [score]
  exact lt _ t.property (fun e => ne (Subtype.ext e))

theorem baseScores :
    (direct (1/2)).expectedFreeEnergy obs attemptPolicy 0 = ↑typeG ∧
    (direct (1/2)).expectedFreeEnergy obs (fun _ => SliceAction.returnToOperator) 0 = ↑stopG := by
  rw [half, ← (LifecycleFirstStep.scores LifecycleStart.Example.single).1,
    ← (LifecycleFirstStep.scores LifecycleStart.Example.single).2,LifecycleFirstStep.projection,
    LifecycleFirstStep.projection]
  exact ⟨rfl,rfl⟩

theorem different : ("X" == "Y") = false ∧ ("X" == "B") = false ∧ ("Y" == "B") = false ∧ ("A" == "B") = false := by decide

/-- The example uses one new revision for work. None of the accepted parts
has a feasibility or built reading on that revision. -/
theorem freshWork (l : Ledger F) (t : Part F) :
    (work library l (pass t)).saved = click library l.saved (pass t) := by
  rfl

private theorem workFillReadout (l : Ledger F) (t : Part F) :
    (work library l (pass t)).saved.current = l.saved.current := by
  rw [freshWork,click]
  generalize choose library l.saved = act
  cases act <;> try rfl
  rw [pass,fillReadout]

@[local simp] private theorem firstCurrent : firstClick.saved.current = none := by
  rw [firstClick,workFillReadout,twoCurrent]

@[local simp] private theorem secondCurrent : secondClick.saved.current = none := by
  rw [secondClick,workFillReadout,firstCurrent]

@[local simp] private theorem endCurrent : endStep.saved.current = none := by
  rw [endStep,workFillReadout,secondCurrent]

@[local simp] theorem firstRecord : firstClick.saved.splits = two.saved.splits := keepsRecord _ _ (by simp [pass,VerdictOn.plain])
@[local simp] theorem secondRecord : secondClick.saved.splits = two.saved.splits :=
  (keepsRecord _ _ (by simp [pass,VerdictOn.plain])).trans firstRecord

theorem fillFields (s : SavedOn V) (view : ViewOn V) (i q : String) (o : HoleObservation) (ids : List String) :
    let t := apply view s (.attemptFill i) (.fill q o ids)
    t.mission.wantOf = s.mission.wantOf ∧ t.mission.stated = s.mission.stated := by
  have preserve (es : List (Entry V)) (b : SavedOn V) :
      let u := es.foldr (fun e z => if e.active then restoreRows z e.proposal else z) b
      u.mission.wantOf = b.mission.wantOf ∧ u.mission.stated = b.mission.stated := by
    induction es with
    | nil => exact ⟨rfl,rfl⟩
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold restoreRows
        split <;> exact ih
      · exact ih
  dsimp only [apply]
  split <;> try exact ⟨rfl,rfl⟩
  split <;> try exact ⟨rfl,rfl⟩
  split <;> try exact ⟨rfl,rfl⟩
  split
  · exact preserve _ _
  · exact ⟨rfl,rfl⟩

theorem fillEntry (s : SavedOn V) (view : ViewOn V) (i q : String) (o : HoleObservation) (ids : List String) :
    let t := apply view s (.attemptFill i) (.fill q o ids)
    t.mission.entry = s.mission.entry := by
  have preserve (es : List (Entry V)) (b : SavedOn V) :
      let u := es.foldr (fun e z => if e.active then restoreRows z e.proposal else z) b
      u.mission.entry = b.mission.entry := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold restoreRows
        split <;> exact ih
      · exact ih
  dsimp only [apply]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  · exact preserve _ _
  · rfl

theorem fieldsX :
    firstClick.saved.mission.wantOf = two.saved.mission.wantOf ∧
    firstClick.saved.mission.stated = two.saved.mission.stated := by
  rw [firstClick,freshWork,click]
  generalize choose library two.saved = act
  cases act <;> try exact ⟨rfl,rfl⟩
  exact fillFields _ _ _ _ _ _

theorem fieldsY :
    secondClick.saved.mission.wantOf = two.saved.mission.wantOf ∧
    secondClick.saved.mission.stated = two.saved.mission.stated := by
  have h : secondClick.saved.mission.wantOf = firstClick.saved.mission.wantOf ∧
      secondClick.saved.mission.stated = firstClick.saved.mission.stated := by
    rw [secondClick,freshWork,click]
    generalize choose library firstClick.saved = act
    cases act <;> try exact ⟨rfl,rfl⟩
    exact fillFields _ _ _ _ _ _
  exact ⟨h.1.trans fieldsX.1,h.2.trans fieldsX.2⟩

theorem extraGoals : two.saved.mission.wantOf "A" = {0,1} ∧ two.saved.mission.wantOf "initial" = Finset.univ := by
  rw [twoMission]
  simp only [install,goals,oneMission]
  simp [start,outer,inner,plan,a,b,x,y,part,root,Example.whole,LifecycleStart.row]

@[local simp] theorem twoHistory : two.saved.trail = [] := by
  rw [two,split,if_pos second,restoreTrail]
  change one.saved.trail = []
  rw [one,split,if_pos first,restoreTrail]; rfl

theorem firstRows (hy : choose library two.saved = .attemptFill "X") : firstClick.saved.mission.rows =
    [filled inner x (243/244),child inner y,child outer b] := by
  rw [firstClick,freshWork two,click,hy]
  simp [apply,writeFill,pass,restoreCompleted,restoreRows,complete,absent,inner,outer,plan,
    rows,child,x,y,a,b,part,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
    Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,filled,fill,settled,Filled,held,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff]
  norm_num
  simp only [or_and_right,exists_or]
  simp [Filled,rows]

theorem firstHistory (hy : choose library two.saved = .attemptFill "X") :
    firstClick.saved.trail = [.fill x.statement {evidence .passingWitness with holeId := x.id, artifactRevision := "fill"}
      ((child inner x).belief.getD provisional.adequacy) (update ((child inner x).belief.getD provisional.adequacy) .passingWitness)] := by
  rw [firstClick,freshWork two,click,hy]
  simp [apply,writeFill,pass,restoreTrail,inner,outer,plan,rows,child,x,y,a,b,part,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,Part.posterior,Example.reading,update,
    LifecycleTurn.Examples.instrument]

theorem secondRows (hy : choose library two.saved = .attemptFill "X") (hx : choose library firstClick.saved = .attemptFill "Y") : secondClick.saved.mission.rows =
    [{fill (child outer a) with belief := some (19683/19886)},filled inner x (243/244),
      filled inner y (162/163),child outer b] := by
  have firstRows := firstRows hy
  rw [secondClick,freshWork firstClick,click,hx]
  simp [firstHistory hy,apply,writeFill,pass,restoreCompleted,restoreRows,complete,absent,inner,outer,plan,
    firstRows,child,x,y,a,b,part,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
    Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,filled,fill,settled,Filled,held,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff,extraGoals,fieldsX,joined,canRejoin,parentNow,
    belief,prior,List.find?_cons,different,root,Example.whole,LifecycleStart.row,rows]
  norm_num
  simp only [or_and_right,exists_or]
  simp [Filled,rows,extraGoals]

theorem choices :
    choose library two.saved = .attemptFill "X" ∧ choose library firstClick.saved = .attemptFill "Y" ∧
    choose library secondClick.saved = .attemptFill "B" := by
  have act : actions library two.saved = {.attemptFill "Y",.attemptFill "X",.attemptFill "B",.stop} := by
    simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows,child,x,y,b,part,
      LifecycleHoleWork.CanWork,canFill,Available]
    ext t; simp; tauto
  have hy : choose library two.saved = .attemptFill "X" := by
    apply win _ _ ?_ (by simp [act]) sx
    · norm_num [prior,List.find?_cons,different,rows,child,x,y,b,part,Part.posterior,Example.reading,evidence,
        update,provisional,LifecycleTurn.Examples.instrument]
      exact scores.1
    · intro t ht ne
      simp [act,ne] at ht
      rcases ht with rfl|rfl|rfl <;>
        norm_num [prior,List.find?_cons,different,rows,child,x,y,b,part,Part.posterior,Example.reading,evidence,
          update,provisional,LifecycleTurn.Examples.instrument,channel]
      · rw [show (fun _ => SliceAction.attempt) = attemptPolicy from rfl,scores.2,EReal.coe_lt_coe_iff]
        exact order.1
      · rw [show (fun _ => SliceAction.attempt) = attemptPolicy from rfl,baseScores.1,EReal.coe_lt_coe_iff]
        exact order.1.trans order.2.1
      · rw [baseScores.2,EReal.coe_lt_coe_iff]
        exact order.1.trans (order.2.1.trans order.2.2)
    · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows,child,x,y,b,part]
  have firstRows := firstRows hy
  have hx : choose library firstClick.saved = .attemptFill "Y" := by
    have act' : actions library firstClick.saved = {.attemptFill "Y",.attemptFill "B",.stop} := by
      simp [firstRows,fieldsX,rows,filled,fill,child,x,y,b,part,actions,menu,LifecycleHoleWork.CanWork,canFill,Available,settled,Filled,Finset.subset_iff,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held]
      ext t; simp; tauto
    apply win _ _ ?_ (by simp [act']) sy
    · norm_num [firstRows,filled,fill,child,x,y,a,b,part,prior,different,List.find?_cons,channel,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument,evidence]
      exact scores.2
    · intro t ht ne
      simp [act',ne] at ht
      rcases ht with rfl|rfl <;>
        norm_num [firstRows,filled,fill,child,x,y,a,b,part,prior,different,List.find?_cons,channel,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument,evidence]
      · rw [show (fun _ => SliceAction.attempt) = attemptPolicy from rfl,baseScores.1,EReal.coe_lt_coe_iff]
        exact order.2.1
      · rw [baseScores.2,EReal.coe_lt_coe_iff]
        exact order.2.1.trans order.2.2
    · simp [firstRows,fieldsX,rows,filled,fill,child,x,y,b,part,delivered,settled,Filled,Finset.subset_iff,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held]
  refine ⟨hy,hx,?_⟩
  have secondRows := secondRows hy hx
  have act'' : actions library secondClick.saved = {.attemptFill "B",.stop} := by
    simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
      Filled,Finset.subset_iff,secondRows,fieldsY,extraGoals,rows,child,x,y,a,b,part,LifecycleHoleWork.CanWork,canFill,Available,filled,fill]
    exact Finset.pair_comm _ _
  have openRow : delivered secondClick.saved = false := by
    simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
      Filled,Finset.subset_iff,secondRows,fieldsY,extraGoals,rows,child,x,y,a,b,part,filled,fill]
  have hp : prior secondClick.saved (.attemptFill "B") = 1/2 := by
    norm_num [prior,List.find?_cons,secondRows,different,child,x,y,a,b,part,filled,fill,Part.posterior,Example.reading,
      evidence,update,provisional,LifecycleTurn.Examples.instrument]
  exact (LifecycleClick.two library _ _ openRow act'' rfl hp).1

/-- A reply for the former first choice is now rejected. -/
theorem oldFirst : (work library two (pass y)).saved.mission = two.saved.mission ∧
    (work library two (pass y)).saved.trail.length = two.saved.trail.length + 1 := by
  rw [freshWork two, click, choices.1]
  simp [apply,pass,rows,child,x,y,b,part,canFill,Available]

theorem finalRows :
    endStep.saved.mission.rows =
      [{fill root with belief := some (177147/198860)}, {fill (child outer a) with belief := some (19683/19886)},
      filled inner x (243/244), filled inner y (162/163), filled outer b (9/10)] := by
  have secondRows := secondRows choices.1 choices.2.1
  have trail : secondClick.saved.trail =
      firstClick.saved.trail ++ [.fill y.statement {evidence .passingWitness with holeId := y.id, artifactRevision := "fill"}
        ((child inner y).belief.getD provisional.adequacy) (update ((child inner y).belief.getD provisional.adequacy) .passingWitness)] := by
    rw [secondClick,freshWork firstClick,click,choices.2.1]
    simp [apply,writeFill,pass,restoreTrail,firstHistory choices.1,firstRows choices.1,inner,outer,plan,
      child,x,y,a,b,part,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
      Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,filled,fill,fieldsX]
  rw [endStep,freshWork secondClick,click,choices.2.2]
  simp [trail,firstHistory choices.1,apply,writeFill,pass,restoreCompleted,restoreRows,complete,absent,inner,outer,plan,
    secondRows,child,x,y,a,b,part,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
    Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,filled,fill,settled,Filled,held,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff,extraGoals,fieldsY,joined,canRejoin,parentNow,
    belief,prior,List.find?_cons,different,root,Example.whole,LifecycleStart.row,rows]
  norm_num

theorem stages :
    before outer = 1/100 ∧ belief one.saved outer = 1/4 ∧
    prior (readAll two) (.attemptFill root.hole.id) = 243/532 ∧
    prior (readAll firstClick) (.attemptFill root.hole.id) = 2187/4636 ∧
    prior (readAll secondClick) (.attemptFill root.hole.id) = 19683/39772 ∧
    prior (readAll endStep) (.attemptFill root.hole.id) = 177147/198860 ∧
    delivered endStep.saved = true ∧
    secondClick.saved.mission.rows =
      [{fill (child outer a) with belief := some (19683/19886)},filled inner x (243/244),filled inner y (162/163),child outer b] ∧
    endStep.saved.mission.rows = [{fill root with belief := some (177147/198860)}, {fill (child outer a) with belief := some (19683/19886)},
      filled inner x (243/244), filled inner y (162/163), filled outer b (9/10)] := by
  have es : two.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩,
      ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩] := by
    rw [two,splitEntries,decide_eq_true second,one,splitEntries,decide_eq_true first]
    rfl
  have fr := firstRows choices.1
  have sr := secondRows choices.1 choices.2.1
  have er := finalRows
  have fields : endStep.saved.mission.wantOf = two.saved.mission.wantOf ∧ endStep.saved.mission.stated = two.saved.mission.stated := by
    have h : endStep.saved.mission.wantOf = secondClick.saved.mission.wantOf ∧
        endStep.saved.mission.stated = secondClick.saved.mission.stated := by
      rw [endStep,freshWork,click,choices.2.2]
      exact fillFields _ _ _ _ _ _
    exact ⟨h.1.trans fieldsY.1,h.2.trans fieldsY.2⟩
  have hs : firstClick.splits = two.splits := keepsRecord _ _ (by simp [pass,VerdictOn.plain])
  have hs₂ : secondClick.splits = two.splits := (keepsRecord _ _ (by simp [pass,VerdictOn.plain])).trans hs
  have hs₃ : endStep.splits = two.splits := (keepsRecord _ _ (by simp [pass,VerdictOn.plain])).trans hs₂
  simp only [readAll,hs,hs₂,hs₃,es,List.foldr_cons,List.foldr_nil]
  have outerProduct (s : SavedOn F) (h : absent s outer) (plain : chanceReading s = none) :
      prior (roll ⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩ s) (.attemptFill root.hole.id) =
      belief s outer := product s _ rfl h plain
  have blocked : ¬complete two.saved inner := by
    intro h
    obtain ⟨r,hr,id,_,done⟩ := h x (by simp [inner,plan])
    simp [rows,child,x,y,b,part] at hr
    rcases hr with rfl|rfl|rfl <;>
      simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows,child,x,y,b,part] at done
  have notDone : ¬complete firstClick.saved inner := by
    intro h
    obtain ⟨r,hr,id,_,done⟩ := h y (by simp [inner,plan])
    simp [fr,child,x,y,b,part,filled,fill] at hr
    rcases hr with rfl|rfl|rfl
    · simp [y,part] at id
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
        fr,fieldsX,rows,child,x,y,b,part,filled,fill] at done
    · simp [y,part] at id
  have freshX : absent firstClick.saved inner := by simp [absent,fr,filled,fill,child,inner,plan,x,y,a,b,part]
  have firstRead : roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ firstClick.saved =
      {firstClick.saved with mission := {firstClick.saved.mission with rows :=
        {inner.parent with belief := some (belief firstClick.saved inner)} :: firstClick.saved.mission.rows}} := by
    rw [roll,if_pos ⟨rfl,freshX⟩,if_neg notDone]
  have secondRead : roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ secondClick.saved = secondClick.saved := by
    simp [roll,absent,sr,inner,plan,child,fill,a,part]
  have finalInner : roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ endStep.saved = endStep.saved := by
    simp [roll,absent,er,inner,plan,child,fill,a,part]
  have finalOuter : roll ⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩ endStep.saved = endStep.saved := by
    simp [roll,absent,er,outer,plan,fill,root,Example.whole,LifecycleStart.row]
  rw [secondRead,finalInner,finalOuter]
  rw [outerProduct secondClick.saved
    (by simp [absent,sr,outer,plan,child,fill,filled,x,y,a,b,part,root,Example.whole,LifecycleStart.row])
    (by simp)]
  rw [outerProduct (roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ firstClick.saved)
    (by rw [firstRead]; simp [absent,fr,outer,inner,plan,child,fill,filled,x,y,a,b,part,root,Example.whole,LifecycleStart.row])
    (by rw [rollReading]; simp)]
  rw [firstRead]
  have freshTwo : absent two.saved inner := by simp [absent,rows,child,inner,plan,x,y,a,b,part]
  have twoRead : roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ two.saved =
      {two.saved with mission := {two.saved.mission with rows :=
        {inner.parent with belief := some (belief two.saved inner)} :: two.saved.mission.rows}} := by
    rw [roll,if_pos ⟨rfl,freshTwo⟩,if_neg blocked]
  rw [outerProduct (roll ⟨{one.saved with current := none},inner,true,[x.posterior,y.posterior],false⟩ two.saved)
    (by rw [twoRead]; simp [absent,rows,outer,inner,plan,child,x,y,a,b,part,root,Example.whole,LifecycleStart.row])
    (by rw [rollReading]; simp)]
  rw [twoRead]
  simp [rows,oneRows,fr,sr,er,fields,delivered,settled,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,prior,List.find?_cons,different,belief,before,
    inner,outer,plan,child,filled,fill,a,b,x,y,part,root,Example.whole,LifecycleStart.row,
    Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument,evidence]
  norm_num

theorem parentsFilled :
    ∃ r ∈ secondClick.saved.mission.rows,
      r.hole.id = "A" ∧ Filled r ∧
      ∃ t ∈ endStep.saved.mission.rows, t.hole.id = root.hole.id ∧ Filled t := by
  obtain ⟨_,_,_,_,_,_,_,innerRows,outerRows⟩ := stages
  rw [innerRows,outerRows]
  simp [Filled,fill,child,root,Example.whole,LifecycleStart.row,a,part]

/- The inner split replaces A by X and Y. The outside row B originally needs A. -/
def dependentPart := {y with needs := ["X"]}
def dependentPlan := {inner with parts := [x,dependentPart]}
def outside := {child outer b with needs := some ["A"]}
def priorRows : Ledger F :=
  {one with saved := {one.saved with mission :=
    {one.saved.mission with rows := [child outer a,outside]}}}

theorem dependentOK : accepts priorRows dependentPlan := by
  have original := second.1
  refine ⟨{original with available := ?_, unique := ?_, parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_, names := ?_},?_,second.2.2⟩
  · exact typedParent _ _ ⟨by simp [priorRows,dependentPlan,inner,plan],rfl⟩
      (by simp [namesPresent,priorRows,outside,child,outer,plan,a,b,part])
  · simp [priorRows,outside,child,part,a,b]
  · have h : one.saved.trail = [] := by rw [one,split,if_pos first,restoreTrail]; rfl
    have es : one.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩] := by
      rw [one,splitEntries,decide_eq_true first]; rfl
    simp [dependentPlan,dependentPart,inner,plan,used,priorRows,outside,oneRows,h,show one.saved.splits = _ from es,Ledger.splits,outer,child,x,y,a,b,part,root,
      Example.whole,LifecycleStart.row,LifecycleStart.Example.single,start]
    norm_num
    decide
  · intro v hv
    change v ∈ one.saved.mission.wantOf "A" at hv
    rw [oneRows.2.1] at hv
    fin_cases v <;> simp_all [dependentPlan,dependentPart,inner,plan,x,y,part]
  · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [dependentPlan,inner,plan,child,Filled,a,part]) ?_ ?_ oneRows.2.1 (ok := by unfold priorRows; rw [one,split,if_pos first]; simp only [restoreTrail]; rfl)
    · change ¬ one.saved.mission.wantOf "A" ⊆ _
      rw [oneRows.2.1]
      intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ ({0,1} : Finset F) by simp))
      simp [priorRows,outside,child,Filled,a,b,part] at h
      rw [oneMission] at h
      simp [install,start,fresh] at h
    · intro v hv
      fin_cases v <;> simp_all [dependentPlan,dependentPart,inner,plan,x,y,part]
  · simp [dependentPlan,dependentPart,x,y,part,BuiltOK]
  · simp [dependentPlan,dependentPart,x,y,part]
  · apply noSpare
    · have es : one.saved.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩] := by
        rw [one,show (split start outer).saved.splits = _ from splitEntries start outer,decide_eq_true first]; rfl
      simp [reservedNames,priorRows,es,start,rowFacts,fresh]
    · simp [rowFacts,priorRows,outside,child,outer,plan,dependentPlan,dependentPart,inner,part,a,b,x,y,oneRows.2.1,oneRows.2.2]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,dependentPlan,dependentPart,inner,plan,
      voteOK,observedBy,x,y,part,ballot,Example.reading,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

def installed := (split priorRows dependentPlan).saved
def xRow := child dependentPlan x
def yRow := child dependentPlan dependentPart
def bRow := route dependentPlan outside
def untypedX := {xRow with hole := {xRow.hole with typing := .untyped}}
def beforeX := {installed with mission := {installed.mission with rows := [untypedX,yRow,bRow]}}
def afterX := apply library installed (.attemptFill "X") (pass x)
def afterY := apply library afterX (.attemptFill "Y") (pass dependentPart)
def waitingY := apply library installed (.attemptFill "Y")
  (.fill dependentPart.statement {evidence .passingWitness with holeId := "Y", artifactRevision := "fill"} ["X"])
def releasedY := apply library waitingY (.attemptFill "X") (pass x)

@[local simp] private theorem installedCurrent : installed.current = none := by
  rw [installed,splitReadout]
  change one.saved.current = none
  rw [one,splitReadout]
  rfl

@[local simp] private theorem afterXCurrent : afterX.current = none := by
  rw [afterX,pass,fillReadout,installedCurrent]

@[local simp] private theorem waitingYCurrent : waitingY.current = none := by
  rw [waitingY,fillReadout,installedCurrent]

@[local simp] theorem installedHistory : installed.trail = [] := by
  rw [installed,split,if_pos dependentOK,restoreTrail]
  change one.saved.trail = []
  rw [one,split,if_pos first,restoreTrail]; rfl

theorem dependentMission : installed.mission = (install priorRows.saved dependentPlan).mission := by
  apply splitOpen _ _ dependentOK
  · intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h x (by simp [dependentPlan])
    simp [install,replace,priorRows,dependentPlan,inner,plan,child,outer,x,y,a,b,part,route,outside,dependentPart] at hr
    rcases hr with rfl|rfl|rfl
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
        replace,priorRows,oneMission,start,fresh,inner,outer,plan,goals,child,x,y,a,b,part,root,Example.whole,
        LifecycleStart.row,dependentPlan,dependentPart,outside,route] at ready
    · contradiction
    · contradiction
  · intro e he _
    change e ∈ one.splits at he
    rw [one,splitEntries] at he
    simp [Ledger.splits,start,fresh] at he
    subst e
    intro h
    obtain ⟨r,hr,eq,_,_⟩ := h a (by simp [outer,plan])
    simp [install,replace,priorRows,dependentPlan,inner,plan,child,outer,x,y,a,b,part,route,outside,dependentPart] at hr
    rcases hr with rfl|rfl|rfl <;> contradiction

theorem installedRows : installed.mission.rows = [xRow,yRow,bRow] ∧
    yRow.needs = some ["X"] ∧ bRow.needs = some ["X","Y"] := by
  rw [dependentMission]
  simp [install,replace,priorRows,dependentPlan,inner,plan,xRow,yRow,bRow,route,outside,
    child,outer,root,Example.whole,LifecycleStart.row,x,y,a,b,part,dependentPart]

/-- A returning row with the original need for A must still use X and Y
until A itself returns. This checks the name substitution on the existing
nested example, independently of the reason the row was restoreRows. -/
theorem liveNeeds : (returnNeeds installed outside).needs = some ["X","Y"] := by
  have log : installed.splits =
    [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩,
     ⟨{priorRows.saved with current := none},dependentPlan,true,[x.posterior,dependentPart.posterior],false⟩] := by
    rw [installed,← show (split priorRows dependentPlan).splits = (split priorRows dependentPlan).saved.splits from rfl,
      splitEntries,decide_eq_true dependentOK]
    change one.splits ++ _ = _
    rw [one,splitEntries,decide_eq_true first]
    rfl
  simp [returnNeeds,turnBack,installedRows.1,log,absent,route,dependentPlan,dependentPart,inner,outer,plan,
    outside,xRow,yRow,bRow,child,x,y,a,b,part,root,Example.whole,LifecycleStart.row]

theorem reverseNames : (back dependentPlan bRow).needs = some ["A"] := by
  rw [show (back dependentPlan bRow).needs = bRow.needs.map (fun ids =>
    (ids.map fun i => if i ∈ dependentPlan.parts.map Part.id then dependentPlan.parent.hole.id else i).eraseDups) from rfl,
    installedRows.2.2]
  decide

theorem rejoined :
    (joined afterY dependentPlan yRow).needs = some ["X"] ∧
    (joined afterY dependentPlan bRow).needs = some ["A"] := by
  have fillGoals (s : SavedOn F) (i : String) (o : Part F) :
      (apply library s (.attemptFill i) (pass o)).mission.wantOf = s.mission.wantOf := by
    simp only [pass,apply]
    split
    · rfl
    split
    · rfl
    · split
      · split
        · unfold restoreCompleted
          have keep (es : List (Entry F)) (t : SavedOn F) :
              (es.foldr (fun e z => if e.active then restoreRows z e.proposal else z) t).mission.wantOf = t.mission.wantOf := by
            induction es with
            | nil => rfl
            | cons e es ih =>
              rw [List.foldr_cons]
              split
              · rw [(restoredFields _ _).1]; exact ih
              · exact ih
          rw [keep]; rfl
        · rfl
      · rfl
  have goals : afterY.mission.wantOf = installed.mission.wantOf := by
    rw [afterY,fillGoals,afterX,fillGoals]
  have covered : canRejoin afterY dependentPlan := by
    rw [canRejoin,goals,dependentMission]
    have ga : (install priorRows.saved dependentPlan).mission.wantOf dependentPlan.parent.hole.id = {0,1} :=
      (unchanged dependentOK.1 (child outer a) (by simp [priorRows])).trans oneRows.2.1
    change ((install priorRows.saved dependentPlan).mission.wantOf dependentPlan.parent.hole.id).Nonempty ∧
      ∀ v ∈ (install priorRows.saved dependentPlan).mission.wantOf dependentPlan.parent.hole.id,
        ∃ i ∈ dependentPlan.parts.map Part.id, v ∈ (install priorRows.saved dependentPlan).mission.wantOf i
    rw [ga]
    have gx := listed dependentOK.1 x (by simp [dependentPlan])
    have gy := listed dependentOK.1 dependentPart (by simp [dependentPlan])
    refine ⟨by simp,fun v hv => ?_⟩
    simp at hv
    rcases hv with rfl|rfl
    · exact ⟨"X",by simp [dependentPlan,x,part],by rw [show (install priorRows.saved dependentPlan).mission.wantOf "X" = {0} from gx]; simp⟩
    · exact ⟨"Y",by simp [dependentPlan,dependentPart,y,part],by rw [show (install priorRows.saved dependentPlan).mission.wantOf "Y" = {1} from gy]; simp⟩
  refine ⟨by rw [joinedPart _ _ _ (by simp [yRow,child,dependentPlan])]; rfl,?_⟩
  rw [joined,if_pos ⟨by decide,by decide,covered⟩,reverseNames]

set_option maxHeartbeats 2400000 in
theorem stagesWithNeeds :
    actions library beforeX = {.fitRow "X",.stop} ∧
    actions library installed = {.attemptFill "X",.attemptFill "Y",.attemptFill "B",.stop} ∧
    actions library afterX = {.attemptFill "Y",.attemptFill "B",.stop} ∧
    actions library afterY = {.attemptFill "B",.stop} ∧
    assumed beforeX bRow = ["Y"] ∧ assumed installed yRow = ["X"] ∧ assumed installed bRow = ["X","Y"] ∧
    assumed afterX bRow = ["Y"] ∧ assumed afterY bRow = [] ∧
    assumed waitingY bRow = ["X","Y"] ∧
    actions library waitingY = {.attemptFill "X",.attemptFill "B",.stop} ∧
    finish waitingY = ∅ ∧ finish releasedY = {0,1} ∧
    belief installed dependentPlan = 243/266 ∧ belief afterX dependentPlan = 2187/2318 ∧
    belief afterY dependentPlan = 19683/19886 := by
  have cur : installed.current = none := by
    rw [installed,splitReadout,show priorRows.saved.current = one.saved.current from rfl,
      one,splitReadout]
    rfl
  have xCur : afterX.current = none := by
    unfold afterX pass apply
    dsimp only
    rw [← cur]
    repeat' first | rfl | exact restoreReadout _ | split
  have yCur : waitingY.current = none := by
    unfold waitingY apply
    dsimp only
    rw [← cur]
    repeat' first | rfl | exact restoreReadout _ | split
  have rows' := installedRows.1
  have goalX : installed.mission.wantOf "X" = {0} := by
    rw [dependentMission]
    exact listed dependentOK.1 x (by simp [dependentPlan])
  have goalY : installed.mission.wantOf "Y" = {1} := by
    rw [dependentMission]
    exact listed dependentOK.1 dependentPart (by simp [dependentPlan])
  have goalB : installed.mission.wantOf "B" = {2} := by
    rw [dependentMission]
    exact (unchanged dependentOK.1 outside (by simp [priorRows])).trans oneRows.2.2
  have facts : installed.mission.stated.holds = ∅ := by
    rw [dependentMission]
    rw [show (install priorRows.saved dependentPlan).mission.stated.holds = one.saved.mission.stated.holds from rfl,oneMission]
    rfl
  let fx := {fill xRow with belief := some (243/244)}
  let fy := {fill yRow with belief := some (162/163)}
  let pending := {installed.mission with rows := [xRow,fy,bRow]}
  let done := {installed.mission with rows := [fx,fy,bRow]}
  have noY : ¬ LifecyclePlanBoundary.credited pending fy := by
    intro h
    apply h (fun t => t ∉ pending.rows) _ (by simp [pending])
    intro t f need mem
    simp [pending] at mem
    rcases mem with rfl|rfl|rfl
    · simp [Filled,xRow,child,x,part] at f
    · simp [LifecyclePlanBoundary.supports,pending,fy,fill,yRow,child,dependentPart,innerNeeds,
        dependentPlan,y,part,xRow,x,bRow,route,outside,b,goalX,facts] at need
    · simp [Filled,bRow,route,outside,child,b,part] at f
  have yesY : LifecyclePlanBoundary.credited done fy := by
    apply LifecyclePlanBoundary.creditRule
    · simp [Filled,fy,fill,yRow,child,dependentPart,y,part]
    · intro i hi
      have eq : i = "X" := by simpa [fy,fill,yRow,child,dependentPart,y,part,dependentPlan,innerNeeds] using hi
      exact ⟨fx,by simp [done],eq.symm,.inl (by simp [fx,fill,xRow,child,x,part,dependentPlan,innerNeeds,Filled])⟩
  have credit : LifecyclePlanBoundary.credited done {fill yRow with belief := some (162/163)} := yesY
  have neg : ¬ LifecyclePlanBoundary.credited pending {fill yRow with belief := some (162/163)} := noY
  simp [done,pending,fx,fy,fill,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,
    inner,outer,plan,root,Example.whole,LifecycleStart.row,child,x,y,a,b,part,Part.posterior,
    Example.reading,evidence,LifecycleTurn.Examples.obs,update,provisional,LifecycleTurn.Examples.instrument] at neg credit
  norm_num at neg credit
  simp only [one_div] at neg credit
  have es : installed.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior],false⟩,
      ⟨{priorRows.saved with current := none},dependentPlan,true,dependentPlan.parts.map Part.posterior,false⟩] := by
    rw [installed,← show (split priorRows dependentPlan).splits = (split priorRows dependentPlan).saved.splits from rfl,splitEntries,decide_eq_true dependentOK,priorRows,one,splitEntries,decide_eq_true first]
    rfl
  have gA : installed.mission.wantOf "A" = {0,1} := by
    rw [dependentMission,priorRows,oneMission]
    simp [install,goals,dependentPlan,dependentPart,outer,inner,plan,a,b,x,y,part]
  have noReuse (i : String) (o : HoleObservation) (h : o.artifactRevision = "fill")
      (u : SavedOn F) (e : u.splits = installed.splits) : ¬ repeatedRevision u i o := by
    simp [repeatedRevision,e,es,outer,dependentPlan,dependentPart,inner,plan,a,b,x,y,part,
      Example.reading,evidence,LifecycleTurn.Examples.obs,h]
  have wx : wins (27/28) := monotoneWin (by norm_num) winsHalf
  have wy : wins (18/19) := monotoneWin (by norm_num) winsHalf
  have xr : afterX.mission.rows = [fx,yRow,bRow] := by
    simp [afterX,apply,writeFill,pass,rows',noReuse,restoreCompleted,es,restoreRows,complete,
      canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,Part.posterior,
      Example.reading,update,LifecycleTurn.Examples.instrument,fx,fill,xRow,yRow,bRow,route,outside,
      dependentPlan,dependentPart,inner,outer,plan,root,Example.whole,LifecycleStart.row,child,x,y,a,b,part,
      settled,Filled,held,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff]
    norm_num
    simp only [or_and_right,exists_or]
    simp [Filled,goalX,goalY,facts]
  have yr : waitingY.mission.rows = [xRow,fy,bRow] := by
    simp [waitingY,apply,writeFill,rows',noReuse,restoreCompleted,es,restoreRows,complete,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,Part.posterior,Example.reading,update,
      LifecycleTurn.Examples.instrument,fy,fill,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,
      inner,outer,plan,root,Example.whole,LifecycleStart.row,child,x,y,a,b,part,settled,Filled,held,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff,waitingNeed,assumed,met,beats,
      prior,List.find?_cons,goalX,goalY,goalB,facts]
    norm_num
    simp only [or_and_right,exists_or]
    simp [Filled,neg,goalX,goalY,facts,wx]
  have xg : afterX.mission.wantOf = installed.mission.wantOf ∧ afterX.mission.stated = installed.mission.stated :=
    fillFields _ _ _ _ _ _
  have yg : waitingY.mission.wantOf = installed.mission.wantOf ∧ waitingY.mission.stated = installed.mission.stated :=
    fillFields _ _ _ _ _ _
  have xs : afterX.splits = installed.splits := applySplits _ _ (.attemptFill "X") (pass x) (by simp [reviewMove,pass])
  have ys : waitingY.splits = installed.splits := applySplits _ _ (.attemptFill "Y") _
  have xe : afterX.mission.entry = installed.mission.entry := fillEntry _ _ _ _ _ _
  have ye : waitingY.mission.entry = installed.mission.entry := fillEntry _ _ _ _ _ _
  have hx : afterX.trail = [.fill x.statement {evidence .passingWitness with holeId := "X", artifactRevision := "fill"}
      (xRow.belief.getD provisional.adequacy) (update (xRow.belief.getD provisional.adequacy) .passingWitness)] := by
    simp [afterX,apply,writeFill,pass,rows',noReuse,canFill,Available,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,
      inner,outer,plan,child,x,y,a,b,part]
  have hy : waitingY.trail = [.fill dependentPart.statement
      {evidence .passingWitness with holeId := "Y", artifactRevision := "fill"}
      (yRow.belief.getD provisional.adequacy) (update (yRow.belief.getD provisional.adequacy) .passingWitness) ["X"]] := by
    simp [waitingY,apply,writeFill,rows',noReuse,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
      provisional,Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,xRow,yRow,bRow,route,
      outside,dependentPlan,dependentPart,inner,outer,plan,child,x,y,a,b,part,waitingNeed,assumed,met,beats,
      prior,List.find?_cons,goalX,goalY,goalB,facts,held,settled,Finset.subset_iff,Filled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows]
    norm_num
    simp [wx]
  let parent := {fill (child outer a) with belief := some (19683/19886)}
  have yx : afterY.mission.rows = [parent,fx,fy,back dependentPlan bRow] := by
    simp [afterY,apply,writeFill,pass,hx,xr,xg,xe,xs,noReuse,restoreCompleted,es,restoreRows,complete,absent,joined,
      canRejoin,parentNow,belief,prior,List.find?_cons,canFill,Available,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional,Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,
      parent,fx,fy,fill,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,inner,outer,plan,root,Example.whole,
      LifecycleStart.row,child,x,y,a,b,part,settled,Filled,held,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      Finset.subset_iff,waitingNeed,assumed,met,goalX,goalY,goalB,gA,facts,back]
    norm_num
    simp only [or_and_right,exists_or]
    simp [Filled,credit,goalX,goalY,goalB,gA,facts]
    simp only [or_and_right,exists_or]
    simp [Filled,goalX,goalY,goalB,gA]
  have xy : releasedY.mission.rows = [parent,fx,fy,back dependentPlan bRow] := by
    simp [releasedY,apply,writeFill,pass,hy,yr,yg,ye,ys,noReuse,restoreCompleted,es,restoreRows,complete,absent,joined,
      canRejoin,parentNow,belief,prior,List.find?_cons,canFill,Available,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional,Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,
      parent,fx,fy,fill,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,inner,outer,plan,root,Example.whole,
      LifecycleStart.row,child,x,y,a,b,part,settled,Filled,held,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      Finset.subset_iff,goalX,goalY,goalB,gA,facts,back]
    norm_num
    simp only [or_and_right,exists_or]
    simp [Filled,credit,goalX,goalY,goalB,gA,facts]
    simp only [or_and_right,exists_or]
    simp [Filled,goalX,goalY,goalB,gA]
  have yg' : afterY.mission.wantOf = afterX.mission.wantOf ∧ afterY.mission.stated = afterX.mission.stated :=
    fillFields _ _ _ _ _ _
  have xg' : releasedY.mission.wantOf = waitingY.mission.wantOf ∧ releasedY.mission.stated = waitingY.mission.stated :=
    fillFields _ _ _ _ _ _
  have wp : waitingY.mission = pending := by
    change waitingY.mission = ⟨installed.mission.entry,[xRow,fy,bRow],installed.mission.stated,installed.mission.wantOf⟩
    rw [← ye,← yg.1,← yg.2,← yr]
  have okY : LifecyclePlanBoundary.credited releasedY.mission fy := by
    apply LifecyclePlanBoundary.creditRule
    · simp [Filled,fy,fill,yRow,child,dependentPart,y,part]
    · intro i hi
      have eq : i = "X" := by simpa [fy,fill,yRow,child,dependentPart,y,part,dependentPlan,innerNeeds] using hi
      exact ⟨fx,by simp [xy],eq.symm,.inl (by simp [fx,fill,xRow,child,x,part,dependentPlan,innerNeeds,Filled])⟩
  have badY : ¬ LifecyclePlanBoundary.credited waitingY.mission fy := wp.symm ▸ noY
  have yc : LifecyclePlanBoundary.credited releasedY.mission {fill yRow with belief := some (162/163)} := okY
  have yn : ¬ LifecyclePlanBoundary.credited waitingY.mission {fill yRow with belief := some (162/163)} := badY
  simp [fill,yRow,child,dependentPlan,dependentPart,inner,outer,plan,root,Example.whole,LifecycleStart.row,
    a,b,y,part] at yc yn
  simp [actions,menu,settled,canFill,Available,waitingNeed,assumed,beats,met,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,offer,typingKeys,fullInHand,fitsInHand,needsWrite,LifecycleHoleWork.CanWork,
    beforeX,finish,xr,yr,yx,xy,xg,yg,yg',xg',rows',goalX,goalY,goalB,gA,facts,untypedX,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,
    inner,outer,plan,root,Example.whole,LifecycleStart.row,child,x,y,a,b,part,Part.posterior,
    Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument,belief,prior,List.find?_cons,fx,fy,fill,parent,back]
  norm_num
  simp only [or_and_right,exists_or]
  simp [wx,wy,Filled,goalY,goalB,Finset.pair_comm,yn,yc,held,
    Finset.ext_iff,or_and_right,exists_or]
  simp [facts,gA,goalX,or_assoc,or_comm,or_left_comm]

abbrev Four := Fin 4
def c4 : Row :=
  {root with hole := {root.hole with id := "C", typing := .typed "C"},needs := some [], belief := some (1/10)}
def start4 : Ledger Four :=
  let s := fresh LifecycleStart.Example.single (0 : Four)
  ⟨{s with mission := {s.mission with rows := [root,c4], wantOf := fun i => if i = "C" then {2,3} else {0,1}}}⟩
def a4 : Part Four := ⟨"A","A",.agent "agent",{0,1,2},1/10,
  some (Example.ballot "A" "A"),Example.reading "A",none,[]⟩
def b4 : Part Four := ⟨"B","B",.agent "agent",{3},1/10,
  some (Example.ballot "B" "B"),Example.reading "B",none,[]⟩
def outer4 : Proposal Four :=
  ⟨root,"author","Combine the facts",some (Example.reviewed root (0:Four) Finset.univ "Combine the facts"),
    [a4,b4],"Both",some (Example.pattern root (0:Four) Finset.univ,.fits),fun _ => .mission,"",[],""⟩
def view4 : ViewOn Four := ⟨"","",[]⟩
def pass4 (t : Part Four) : VerdictOn Four := .fill t.statement {evidence .passingWitness with holeId := t.id, artifactRevision := "fill"}
def filled4 (p : Proposal Four) (t : Part Four) (v : ℚ) : Row := {fill (child p t) with belief := some v}

theorem allowed4 : accepts start4 outer4 := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start4,outer4],rfl⟩ (by simp [namesPresent,start4,c4,rootNeeds]),rfl,?_,by decide,by decide,by simp [start4,c4,root,Example.whole,LifecycleStart.row],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [outer4,before,root,Example.whole,a4,b4]
  · simp [outer4,start4,used,c4,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      fresh,a4,b4]
    norm_num
    decide
  · intro v _
    fin_cases v <;> simp [outer4,a4,b4,root,Example.whole,LifecycleStart.row]
  · rw [show before outer4 = (1/10:ℚ)^2 by norm_num [before,outer4,a4,b4],
      show outer4.parts.length = 2 from rfl,shares_equal (1/10) (by norm_num) 2 (by decide)]
    rfl
  · refine ⟨_,_,rfl,rfl,⟨by simp [Example.pattern],?_,rfl⟩,?_,?_⟩
    · intro i hi
      refine ⟨"Both",rfl,rfl,by simp [outer4,root,Example.whole,Filled],
        ⟨rfl,rfl,?_,by simp [Example.pattern],by simp [Example.pattern],by simp [Example.pattern]⟩,
        rfl,?_,⟨⟨0,by simp [Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _
        simp [Example.pattern]; decide
      · intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:Four) ∈ start4.saved.mission.wantOf outer4.parent.hole.id by simp [start4,outer4,root,Example.whole,LifecycleStart.row]))
        simp [start4,root,c4,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [outer4,a4,b4,root,Example.whole,LifecycleStart.row]
    · simp [Example.pattern]
  · simp [outer4,a4,b4,BuiltOK]
  · simp [outer4,root,Example.whole,LifecycleStart.row]
  · simp [outer4,a4,b4]
  · apply noSpare
    · simp [reservedNames,start4,fresh]
    · simp [rowFacts,outer4,start4,root,Example.whole,a4,b4,c4,LifecycleStart.row,fresh]
      decide +kernel
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer4,voteOK,observedBy,a4,b4,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer4,a4,b4,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
@[local simp] theorem rootFree : root.needs = some [] := rfl
@[local simp] theorem rowFree : (LifecycleStart.row LifecycleStart.Example.single).needs = some [] := rfl
def parts := (split start4 outer4).saved
def once := apply view4 parts (.attemptFill a4.id) (pass4 a4)
@[local simp] private theorem partsCurrent : parts.current = none := by
  rw [parts,splitReadout]
  rfl

@[local simp] private theorem onceCurrent : once.current = none := by
  rw [once,pass4,fillReadout,partsCurrent]

def routedC := route outer4 c4

@[local simp] theorem partsEntries : parts.splits =
    [⟨start4.saved,outer4,true,outer4.parts.map Part.posterior,false⟩] := by
  rw [parts,← show (split start4 outer4).splits = (split start4 outer4).saved.splits from rfl,splitEntries,decide_eq_true allowed4]
  rfl

@[local simp] theorem clean4 (s : SavedOn Four) (i : String) (o : HoleObservation)
    (fresh : o.artifactRevision = "fill") (known : s.splits = parts.splits) :
    ¬ repeatedRevision s i o := by
  simp [repeatedRevision,known,outer4,a4,b4,Example.reading,evidence,LifecycleTurn.Examples.obs,fresh]

@[local simp] theorem onceEntries : once.splits = parts.splits := applySplits _ _ (.attemptFill "A") _ (by simp [reviewMove,pass4])

@[local simp] theorem partsHistory : parts.trail = [] := by
  rw [parts,split,if_pos allowed4,restoreTrail]; rfl

theorem fourMission : parts.mission = (install start4.saved outer4).mission := by
  apply splitOpen _ _ allowed4 _ (by simp [Ledger.splits,start4,fresh])
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h a4 (by simp [outer4])
  simp [install,replace,start4,outer4,c4,root,Example.whole,LifecycleStart.row] at hr
  rcases hr with rfl|rfl|rfl
  · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
      replace,start4,fresh,outer4,goals,child,a4,b4,c4,route,root,Example.whole,LifecycleStart.row] at ready
    exact (ready (x := 0)).1 rfl
  · contradiction
  · contradiction

theorem liveRows : parts.mission.rows = [child outer4 a4,child outer4 b4,routedC] := by
  rw [fourMission]
  simp [install,replace,start4,outer4,c4,root,Example.whole,LifecycleStart.row,routedC]

@[local simp] theorem cFree : routedC.needs = some [] := rfl

theorem goals4 : parts.mission.wantOf root.hole.id = {0,1} ∧ parts.mission.wantOf "A" = {0,1,2} ∧
    parts.mission.wantOf "B" = {3} ∧ parts.mission.stated.holds = ∅ ∧ parts.mission.wantOf "C" = {2,3} := by
  rw [fourMission]
  simp [install,goals,start4,outer4,a4,b4,root,Example.whole,LifecycleStart.row,fresh]

theorem afterFill : once.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4,routedC] := by
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,restoreCompleted,restoreRows,complete,settled,goals4,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  simp [absent,goals4,root,Example.whole,LifecycleStart.row,Filled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff]

theorem goalsAfter : once.mission.wantOf root.hole.id = {0,1} ∧ once.mission.wantOf "A" = {0,1,2} ∧
    once.mission.wantOf "B" = {3} ∧ once.mission.stated.holds = ∅ ∧ once.mission.wantOf "C" = {2,3} := by
  have h : once.mission.wantOf = parts.mission.wantOf ∧ once.mission.stated = parts.mission.stated :=
    fillFields _ _ _ _ _ _
  rw [h.1,h.2]
  exact goals4

@[local simp] theorem onceHistory : once.trail =
    [.fill a4.statement {evidence .passingWitness with holeId := a4.id, artifactRevision := "fill"}
      ((child outer4 a4).belief.getD provisional.adequacy)
      (update ((child outer4 a4).belief.getD provisional.adequacy) .passingWitness)] := by
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

def both := apply view4 once (.attemptFill b4.id) (pass4 b4)
def written := both

theorem doneRows : both.mission.rows =
    [{fill root with belief := some (81/100)},filled4 outer4 a4 (9/10),filled4 outer4 b4 (9/10),routedC] := by
  simp [both,apply,writeFill,pass4,afterFill,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,restoreCompleted,restoreRows,complete,absent,joined,canRejoin,parentNow,belief,prior,goalsAfter,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  simp [goalsAfter,root,Example.whole,LifecycleStart.row,settled,Filled]

theorem sameGoals : both.mission.wantOf = once.mission.wantOf ∧ both.mission.stated = once.mission.stated := by
  exact fillFields _ _ _ _ _ _

theorem allFilled : complete both outer4 := by
  simp [complete,doneRows,outer4,settled,filled4,child,fill,Filled,a4,b4]

theorem hasParent : ¬ absent both outer4 := by
  simp [absent,doneRows,outer4,root,Example.whole,LifecycleStart.row,filled4,fill,child,a4,b4,routedC,route,c4]

theorem fourRows : written.mission.rows =
    [parentNow both outer4, filled4 outer4 a4 (9/10), filled4 outer4 b4 (9/10),routedC] := by
  rw [written,doneRows,parentNow,if_pos allFilled]
  simp [belief,doneRows,outer4,filled4,child,fill,a4,b4,routedC,route,c4,root,Example.whole,LifecycleStart.row]
  norm_num

theorem result : delivered both = true ∧ delivered written = true ∧
    finish both = Finset.univ ∧ finish written = Finset.univ ∧
    settled written routedC ∧ .attemptFill "C" ∉ actions view4 written := by
  have g := goalsAfter
  have get : once.mission.wantOf "initial" = {0,1} := g.1
  have w : written.mission.wantOf = once.mission.wantOf ∧ written.mission.stated = once.mission.stated := by
    exact sameGoals
  have filledParent : parentNow both outer4 = {fill root with belief := some (belief both outer4)} := by
    rw [parentNow,if_pos allFilled]; rfl
  have finalRows := fourRows.trans (congrArg (fun r => [r, filled4 outer4 a4 (9/10), filled4 outer4 b4 (9/10),routedC]) filledParent)
  simp [delivered,finish,settled,actions,menu,doneRows,finalRows,w,sameGoals,g,get,outer4,
    root,Example.whole,LifecycleStart.row,a4,b4,child,filled4,fill,routedC,route,c4,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    Finset.eq_univ_iff_forall]
  intro i; fin_cases i <;> simp


theorem winning (s : SavedOn Four) (i : String) (openRow : delivered s = false)
    (has : .attemptFill i ∈ actions view4 s)
    (hp : prior s (.attemptFill i) = 1/2)
    (hc : prior s (.attemptFill "C") = 1/10) :
    choose view4 s ≠ .stop ∧ choose view4 s ≠ .attemptFill "C" := by
  let w : Work view4 s := ⟨_,has⟩
  let t := best view4 s
  have le : G view4 s t ≤ G view4 s w := (minimum view4 s).choose_spec w
  rw [directG,directG,show w.val = .attemptFill i from rfl,hp,
    show (fun _ => channel (.attemptFill i)) = attemptPolicy from rfl,baseScores.1] at le
  rw [choose_eq,if_neg (by simp [openRow])]
  constructor
  · intro h
    rw [h,show prior s .stop = 1/2 from rfl,
      show (fun _ => channel .stop) = (fun _ => SliceAction.returnToOperator) from rfl,
      baseScores.2,EReal.coe_le_coe_iff] at le
    exact LifecycleFirstStep.order.not_ge le
  · intro h
    rw [h,hc,show (fun _ => channel (.attemptFill "C")) = attemptPolicy from rfl,
      retryScore,EReal.coe_le_coe_iff] at le
    exact (LifecycleFirstStep.order.trans retryOrder).not_ge le

@[local simp] theorem diffs : ("A" == "B") = false ∧ ("A" == "C") = false ∧
    ("B" == "C") = false ∧ ("B" == "A") = false := by decide

theorem firstChoice : choose view4 parts = .attemptFill "A" ∨ choose view4 parts = .attemptFill "B" := by
  have g : parts.mission.wantOf "A" = {0,1,2} ∧ parts.mission.wantOf "B" = {3} ∧
      parts.mission.wantOf "C" = {2,3} ∧ parts.mission.stated.holds = ∅ := by
    rw [fourMission]
    simp [install,goals,start4,outer4,a4,b4,root,Example.whole,LifecycleStart.row,fresh]
  have acts : actions view4 parts = {.attemptFill "A",.attemptFill "B",.attemptFill "C",.stop} := by
    simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,liveRows,child,outer4,root,Example.whole,a4,b4,routedC,route,c4,
      LifecycleHoleWork.CanWork,canFill,Available,g]
    ext t; simp; tauto
  have h : delivered parts = false := by
    simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,liveRows,child,outer4,root,Example.whole,a4,b4,routedC,route,c4,g]
  have w := winning parts "A" h (by simp [acts]) (by
    norm_num [prior,List.find?_cons,liveRows,child,a4,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]) (by
    norm_num [prior,List.find?_cons,liveRows,child,a4,b4,routedC,route,c4])
  have mem : choose view4 parts ∈ actions view4 parts := by
    rw [choose_eq,if_neg (by simp [h])]
    exact (best view4 parts).property
  simpa [acts,w.1,w.2] using mem

theorem secondChoice : choose view4 once = .attemptFill "B" := by
  have g := goalsAfter
  refine freshWins view4 once _ (.attemptFill "C") ?_ ?_ rfl rfl ?_ ?_
  · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,afterFill,child,filled4,fill,outer4,root,Example.whole,a4,b4,routedC,route,c4,g]
  · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,afterFill,child,filled4,fill,outer4,root,Example.whole,a4,b4,routedC,route,c4,
      LifecycleHoleWork.CanWork,canFill,Available,g]
    ext t; simp; tauto
  · norm_num [prior,List.find?_cons,afterFill,child,filled4,fill,a4,b4,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
  · norm_num [prior,List.find?_cons,afterFill,child,filled4,fill,a4,b4,routedC,route,c4]

def firstB := apply view4 parts (.attemptFill b4.id) (pass4 b4)
@[local simp] private theorem firstBCurrent : firstB.current = none := by
  rw [firstB,pass4,fillReadout,partsCurrent]


@[local simp] theorem bHistory : firstB.trail =
    [.fill b4.statement {evidence .passingWitness with holeId := b4.id, artifactRevision := "fill"}
      ((child outer4 b4).belief.getD provisional.adequacy)
      (update ((child outer4 b4).belief.getD provisional.adequacy) .passingWitness)] := by
  simp [firstB,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

theorem rowsB : firstB.mission.rows =
    [child outer4 a4,filled4 outer4 b4 (9/10),routedC] := by
  simp [firstB,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,restoreCompleted,restoreRows,complete,settled,goals4,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  simp [absent,goals4,root,Example.whole,LifecycleStart.row,Filled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff]

theorem goalsB : firstB.mission.wantOf = once.mission.wantOf ∧ firstB.mission.stated = once.mission.stated := by
  have h : firstB.mission.wantOf = parts.mission.wantOf ∧ firstB.mission.stated = parts.mission.stated :=
    fillFields _ _ _ _ _ _
  have g : once.mission.wantOf = parts.mission.wantOf ∧ once.mission.stated = parts.mission.stated :=
    fillFields _ _ _ _ _ _
  exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩

theorem secondB : choose view4 firstB = .attemptFill "A" := by
  have g := goalsAfter
  have w := goalsB
  refine freshWins view4 firstB _ (.attemptFill "C") ?_ ?_ rfl rfl ?_ ?_
  · simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,rowsB,child,filled4,fill,outer4,root,Example.whole,a4,b4,routedC,route,c4,w,g]
  · simp [actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,
      Finset.subset_iff,rowsB,child,filled4,fill,outer4,root,Example.whole,a4,b4,routedC,route,c4,
      LifecycleHoleWork.CanWork,canFill,Available,w,g]
    ext t; simp; tauto
  · norm_num [prior,List.find?_cons,rowsB,child,filled4,fill,a4,b4,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
  · norm_num [prior,List.find?_cons,rowsB,child,filled4,fill,a4,b4,routedC,route,c4]

theorem byClicks (h : choose view4 parts = .attemptFill "A") :
    click view4 (click view4 parts (pass4 a4)) (pass4 b4) = both := by
  rw [click,click,h,show apply view4 parts (.attemptFill "A") (pass4 a4) = once from rfl,secondChoice]
  rfl

def other := apply view4 firstB (.attemptFill a4.id) (pass4 a4)

theorem otherFields : other.mission = both.mission := by
  have goal := goalsB
  have g := goalsAfter
  have entry : firstB.splits = parts.splits := applySplits _ _ (.attemptFill "B") _ (by simp [reviewMove,pass4])
  simp [other,both,apply,writeFill,pass4,rowsB,afterFill,entry,child,outer4,root,Example.whole,a4,b4,canFill,Available,restoreCompleted,restoreRows,complete,absent,joined,canRejoin,parentNow,belief,prior,goalsAfter,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,routedC,route,c4,filled4,fill,goal,
    Part.posterior,Example.reading,update,LifecycleTurn.Examples.instrument,settled,Filled,held,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,Finset.subset_iff,g,List.find?_cons]
  norm_num
  simp [LifecycleStart.row]
  have b : firstB.mission.entry = parts.mission.entry := fillEntry _ _ _ _ _ _
  have a : once.mission.entry = parts.mission.entry := fillEntry _ _ _ _ _ _
  exact b.trans a.symm

theorem eitherOrder :
    let endSave := if choose view4 parts = .attemptFill "A" then
        click view4 (click view4 parts (pass4 a4)) (pass4 b4)
      else click view4 (click view4 parts (pass4 b4)) (pass4 a4)
    endSave.mission = both.mission := by
  dsimp only
  rcases firstChoice with h|h
  · rw [if_pos h,byClicks h]
  · rw [if_neg (by rw [h]; decide),click,click,h,show apply view4 parts (.attemptFill "B") (pass4 b4) = firstB from rfl,secondB]
    exact otherFields

theorem restoredEither :
    let endSave := if choose view4 parts = .attemptFill "A" then
        click view4 (click view4 parts (pass4 a4)) (pass4 b4)
      else click view4 (click view4 parts (pass4 b4)) (pass4 a4)
    let afterSave := restoreRows endSave outer4
    finish afterSave = Finset.univ ∧ delivered afterSave = true ∧
      settled afterSave routedC ∧ .attemptFill "C" ∉ actions view4 afterSave := by
  dsimp only
  have same (s : SavedOn Four) (eq : s.mission = both.mission) :
      (restoreRows s outer4).mission = written.mission := by
    have present : ¬ absent s outer4 := by simpa [absent,eq] using hasParent
    rw [restoreRows,if_neg (fun h => present h.2)]
    exact eq
  have fields := same _ eitherOrder
  have all : ∀ r ∈ written.mission.rows, settled written r := by
    have goals := goalsAfter
    have get : once.mission.wantOf "initial" = {0,1} := goals.1
    have w : written.mission.wantOf = once.mission.wantOf ∧ written.mission.stated = once.mission.stated := by
      exact sameGoals
    have filledParent : parentNow both outer4 = {fill root with belief := some (belief both outer4)} := by
      rw [parentNow,if_pos allFilled]; rfl
    have finalRows := fourRows.trans (congrArg (fun r => [r, filled4 outer4 a4 (9/10), filled4 outer4 b4 (9/10),routedC]) filledParent)
    simp [settled,finalRows,w,goals,get,outer4,root,Example.whole,LifecycleStart.row,a4,b4,child,filled4,fill,routedC,route,c4,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  have every (save : SavedOn Four) (eq : save.mission = written.mission) :
      finish save = Finset.univ ∧ delivered save = true ∧ settled save routedC ∧ .attemptFill "C" ∉ actions view4 save := by
    have done : ∀ r ∈ save.mission.rows, settled save r := by simpa [settled,eq] using all
    refine ⟨by simpa [finish,eq] using result.2.2.2.1,?_,by simpa [settled,eq] using result.2.2.2.2.1,?_⟩
    · exact List.all_eq_true.mpr (fun r hr => decide_eq_true (fun _ => done r hr))
    · simp [actions,menu,List.mem_flatMap]
      exact fun r hr => by simp [done r hr]
  exact every _ fields

end Nested
end
end DarkTower.WarMachine.LifecycleSplit
