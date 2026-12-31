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
def roll (e : Entry V) (s : SavedOn V) :=
  if e.accepted = true ∧ absent s e.proposal then
    if complete s e.proposal then restored s e.proposal
    else {s with mission := {s.mission with rows :=
      {e.proposal.parent with belief := some (belief s e.proposal)} :: s.mission.rows}}
  else s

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

theorem rollParent (e : Entry V) (s : SavedOn V) (yes : e.accepted = true) :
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
      ∀ e ∈ es, e.accepted = true → e.proposal.parent.hole.id ∈ (es.foldr roll s).mission.rows.map (·.hole.id) := by
    induction es with
    | nil => simp
    | cons a es ih =>
      intro e he yes
      rcases List.mem_cons.mp he with rfl|he
      · exact rollParent _ _ yes
      · exact rollIds _ _ (ih _ he yes)
  have fixed (es : List (Entry V)) (s : SavedOn V)
      (h : ∀ e ∈ es, e.accepted = true → e.proposal.parent.hole.id ∈ s.mission.rows.map (·.hole.id)) :
      es.foldr roll s = s := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      rw [List.foldr_cons,ih (fun e he => h e (List.mem_cons_of_mem _ he)),roll,if_neg]
      intro ha
      obtain ⟨r,hr,id⟩ := List.mem_map.mp (h a List.mem_cons_self ha.1)
      exact ha.2 r hr id
  exact fixed l.splits (readAll l) (ids _ _)


/-- At the entry itself, before an earlier restoration removes this parent. -/
def atEntry (l : Ledger V) (n : Fin l.splits.length) :=
  readAll {l with splits := l.splits.drop (n.val + 1)}

theorem read_filled_iff (earlier l : Ledger V) (n : Fin l.splits.length) (yes : (l.splits.get n).accepted = true)
    (ok : Valid earlier (l.splits.get n).proposal)
    (fresh : absent (atEntry l n) (l.splits.get n).proposal) :
    let e := l.splits.get n
    let s := atEntry l n
    let r := (readAll {l with splits := l.splits.drop n.val}).mission.rows.head?
    ∃ t, r = some t ∧ t.hole.id = e.proposal.parent.hole.id ∧
      (Filled t ↔ complete s e.proposal) ∧ t.belief = some (belief s e.proposal) := by
  dsimp only
  rw [show readAll {l with splits := l.splits.drop n.val} = roll (l.splits.get n) (atEntry l n) by
        simp only [readAll,atEntry,List.drop_eq_getElem_cons n.isLt,List.foldr_cons]
        rfl,roll,if_pos ⟨yes,fresh⟩]
  split
  · rename_i h
    refine ⟨parentNow _ _,by rw [restored,if_pos ⟨h,fresh⟩]; rfl,?_,filled_iff ok _,?_⟩
    · rw [parentNow,if_pos h]
      change (fill _).hole.id = _
      unfold fill
      split <;> rfl
    · rw [parentNow,if_pos h]
  · rename_i h
    let q := (l.splits.get n).proposal
    refine ⟨{q.parent with belief := some (belief (atEntry l n) q)},rfl,rfl,?_,rfl⟩
    have no := (filled_iff ok (atEntry l n)).not.mpr h
    rw [parentNow,if_neg h] at no
    simp only [iff_false_intro h]
    exact iff_false_intro no

theorem product (s : SavedOn V) (e : Entry V) (yes : e.accepted = true) (fresh : absent s e.proposal) :
    prior (roll e s) (.attemptFill e.proposal.parent.hole.id) = belief s e.proposal := by
  have id : (fill e.proposal.parent).hole.id = e.proposal.parent.hole.id := by
    unfold fill
    split <;> rfl
  by_cases h : complete s e.proposal <;>
    simp only [roll,yes,fresh,if_true,h,if_false,restored,parentNow,prior,List.find?_cons,and_true,
      id,beq_self_eq_true,Option.bind_some,Option.getD_some]

theorem nestedProduct (s : SavedOn V) (outer inner : Entry V)
    (yes : outer.accepted = true) (yes' : inner.accepted = true)
    (a : Part V) (id : a.id = inner.proposal.parent.hole.id)
    (outside : absent (roll inner s) outer.proposal) (inside : absent s inner.proposal) :
    prior (roll outer (roll inner s)) (.attemptFill outer.proposal.parent.hole.id) =
      belief (roll inner s) outer.proposal ∧
    prior (roll inner s) (.attemptFill a.id) = belief s inner.proposal :=
  ⟨product _ _ yes outside, id.symm ▸ product s inner yes' inside⟩

namespace Nested
open Example (ballot)
abbrev F := Fin 3
def library : ViewOn F := ⟨"","",[]⟩
def root : Row := Example.whole
def start : Ledger F :=
  let s := fresh LifecycleStart.Example.single (0 : F)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => Finset.univ}}, []⟩

def part (i : String) (g : Finset F) (b : ℚ) : Part F :=
  ⟨i,i,.agent "agent",g,b,some (ballot i i),Example.reading i,none,[]⟩
def a := part "A" {0,1} (1/10)
def b := part "B" {2} (1/10)
def x := part "X" {0} (3/4)
def y := part "Y" {1} (2/3)
def plan (r : Row) (ps : List (Part F)) (goal : Finset F) : Proposal F :=
  ⟨r,"author","Combine the facts",some (Example.reviewed r 0 goal "Combine the facts"),ps,
    "Both",some (Example.pattern r 0 goal,.fits)⟩
def outer := plan root [a,b] Finset.univ
def inner := plan (child outer a) [x,y] {0,1}
@[local simp] theorem rootNeeds : root.needs = some [] := rfl
@[local simp] theorem wholeNeeds : Example.whole.needs = some [] := rfl
@[local simp] theorem outerNeeds : outer.parent.needs = some [] := rfl
@[local simp] theorem innerNeeds : inner.parent.needs = some [] := rfl
def one := split start outer
def two := split one inner

theorem ready (l : Ledger F) (p : Proposal F) (ok : Valid l p) (yes : approved p)
    (pass : readings p .passingWitness) (lo : 0 < before p) (hi : before p < 1) : accepts l p :=
  ⟨ok,yes,(rise ok yes pass).mpr ⟨lo,hi⟩⟩

@[local simp] theorem uncredited (m : LifecyclePlanBoundary.Mission F (SelectionMissionReading.Key String))
    (r : Row) (h : ¬ Filled r) : ¬ LifecyclePlanBoundary.credited m r :=
  fun c => h (LifecyclePlanBoundary.creditFilled _ _ c)

theorem first : accepts start outer := by
  apply ready
  · refine ⟨⟨by simp [start,outer,plan],rfl⟩,rfl,?_,by decide,by decide,by simp [start],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩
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
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer,plan,voteOK,observedBy,a,b,part,ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,outer,plan,a,b,part,Example.reading,evidence]
  all_goals norm_num [before,outer,plan,a,b,part]

theorem oneRows :
    one.saved.mission.rows = [child outer a,child outer b] ∧
    one.saved.mission.wantOf "A" = {0,1} ∧ one.saved.mission.wantOf "B" = {2} := by
  rw [one,split,if_pos first]
  refine ⟨?_,listed first.1 a (by simp [outer,plan]),listed first.1 b (by simp [outer,plan])⟩
  simp [install,replace,start,outer,plan]

theorem second : accepts one inner := by
  apply ready
  · refine ⟨⟨by simp [oneRows.1,inner,plan],rfl⟩,rfl,?_,by decide,by decide,?_,
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩
    · norm_num [inner,plan,child,before,a,x,y,part,Part.posterior,Example.reading,evidence,
        update,provisional,LifecycleTurn.Examples.instrument]
    · rw [oneRows.1]; decide
    · have h : one.saved.trail = [] := by rw [one,split,if_pos first]; rfl
      have es : one.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior]⟩] := by
        rw [one,split,decide_eq_true first]; rfl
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
    · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [inner,plan,child,Filled,a,part]) ?_ ?_ oneRows.2.1
      · change ¬ one.saved.mission.wantOf "A" ⊆ _
        rw [oneRows.2.1]
        intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ ({0,1} : Finset F) by simp))
        simp [oneRows.1,child,Filled,a,b,part] at h
        rw [one,split,if_pos first] at h
        simp [install,start,fresh] at h
      · intro v hv
        fin_cases v <;> simp_all [inner,plan,x,y,part]
    · simp [inner,plan,x,y,part,BuiltOK]
    · simp [inner,plan,child,outer,root,Example.whole,LifecycleStart.row,a,part]
    · simp [inner,plan,x,y,part]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,inner,plan,voteOK,observedBy,x,y,part,ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,inner,plan,x,y,part,Example.reading,evidence]
  all_goals norm_num [before,inner,plan,x,y,part]

theorem rows :
    two.saved.mission.rows = [child inner x,child inner y,child outer b] ∧
    two.saved.mission.wantOf "X" = {0} ∧ two.saved.mission.wantOf "Y" = {1} ∧
    two.saved.mission.wantOf "B" = {2} ∧ two.saved.mission.stated.holds = ∅ := by
  rw [two,split,if_pos second]
  refine ⟨?_,listed second.1 x (by simp [inner,plan]),listed second.1 y (by simp [inner,plan]),?_,?_⟩
  · simp [install,replace,oneRows.1,inner,plan,child,x,y,a,b,part,route]
  · exact (unchanged second.1 (child outer b) (by simp [oneRows.1])).trans oneRows.2.2
  · rw [one,split,if_pos first]; rfl

open DarkTower.AIF PolicyRollout PolicyHorizon LifecycleTurnModel LifecycleTurnEFE
open LifecycleFirstStep (base obs typeG stopG)
def sx : ℝ := 61/70 * Real.log (2013/560) + 9/70 * Real.log (297/70) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))
def sy : ℝ := 163/190 * Real.log (5379/1520) + 27/190 * Real.log (891/190) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem scores :
    (direct (27/28)).expectedFreeEnergy obs attemptPolicy 0 = ↑sx ∧
    (direct (18/19)).expectedFreeEnergy obs attemptPolicy 0 = ↑sy := by
  constructor <;> unfold direct base obs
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

theorem different : ("X" == "Y") = false ∧ ("X" == "B") = false ∧ ("Y" == "B") = false := by decide

/-- The example uses one new revision for work. None of the accepted parts
has a feasibility or built reading on that revision. -/
theorem freshWork (l : Ledger F) (same : l.splits = two.splits) (t : Part F) :
    (work library l (pass t)).saved = click library l.saved (pass t) := by
  have clean (i : String) : ¬ repeatedRevision l i {evidence .passingWitness with
      holeId := t.id, artifactRevision := "fill"} := by
    rw [repeatedRevision,same]
    simp [two,one,split,start,outer,inner,plan,x,y,a,b,part,Example.reading,evidence,LifecycleTurn.Examples.obs]
  simp only [work,click,pass]
  rw [if_neg]
  cases choose library l.saved <;> simp [repeats,clean]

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
  have cleanX : firstClick.saved = apply library two.saved (.attemptFill "X") (pass x) := by
    rw [firstClick,freshWork two rfl,click,hy]
  have hx : choose library firstClick.saved = .attemptFill "Y" := by
    have act' : actions library firstClick.saved = {.attemptFill "Y",.attemptFill "B",.stop} := by
      simp [cleanX,apply,writeFill,pass,actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
        Filled,Finset.subset_iff,rows,child,x,y,b,part,LifecycleHoleWork.CanWork,canFill,Available,
        JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
      ext t; simp; tauto
    apply win _ _ ?_ (by simp [act']) sy
    · simp [cleanX,apply,writeFill,pass,rows,child,x,y,b,part,canFill,Available,
        JudgeIndependent,evidence,LifecycleTurn.Examples.obs,prior,Part.posterior,Example.reading,
        update,provisional,LifecycleTurn.Examples.instrument]
      norm_num
      exact scores.2
    · intro t ht ne
      simp [act',ne] at ht
      rcases ht with rfl|rfl <;>
        simp [cleanX,apply,writeFill,pass,rows,child,x,y,b,part,canFill,Available,
          JudgeIndependent,evidence,LifecycleTurn.Examples.obs,prior,different,Part.posterior,Example.reading,
          update,provisional,LifecycleTurn.Examples.instrument,channel]
      · norm_num
        rw [show (fun _ => SliceAction.attempt) = attemptPolicy from rfl,baseScores.1,EReal.coe_lt_coe_iff]
        exact order.2.1
      · rw [show (2:ℚ)⁻¹ = 1/2 by norm_num,baseScores.2,EReal.coe_lt_coe_iff]
        exact order.2.1.trans order.2.2
    · simp [cleanX,apply,writeFill,pass,delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
        Filled,Finset.subset_iff,rows,child,x,y,b,part,canFill,Available,JudgeIndependent,evidence,
        LifecycleTurn.Examples.obs,provisional]
  refine ⟨hy,hx,?_⟩
  have act'' : actions library secondClick.saved = {.attemptFill "B",.stop} := by
    rw [secondClick,freshWork firstClick rfl,click,hx,firstClick,freshWork two rfl,click,hy]
    simp [apply,writeFill,pass,actions,menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      held,Filled,Finset.subset_iff,rows,child,x,y,b,part,LifecycleHoleWork.CanWork,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
    exact Finset.pair_comm _ _
  have openRow : delivered secondClick.saved = false := by
    rw [secondClick,freshWork firstClick rfl,click,hx,firstClick,freshWork two rfl,click,hy]
    simp [apply,writeFill,pass,delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,
      Filled,Finset.subset_iff,rows,child,x,y,b,part,canFill,Available,JudgeIndependent,evidence,
      LifecycleTurn.Examples.obs,provisional]
  have hp : prior secondClick.saved (.attemptFill "B") = 1/2 := by
    rw [secondClick,freshWork firstClick rfl,click,hx,firstClick,freshWork two rfl,click,hy]
    simp [apply,writeFill,pass,rows,child,x,y,b,part,canFill,Available,
      JudgeIndependent,evidence,LifecycleTurn.Examples.obs,prior,different,Part.posterior,Example.reading,
      update,provisional,LifecycleTurn.Examples.instrument]
    norm_num
  exact (LifecycleClick.two library _ _ openRow act'' rfl hp).1

/-- A reply for the former first choice is now rejected. -/
theorem oldFirst : (work library two (pass y)).saved.mission = two.saved.mission ∧
    (work library two (pass y)).saved.trail.length = two.saved.trail.length + 1 := by
  rw [freshWork two rfl, click, choices.1]
  simp [apply,pass,rows,child,x,y,b,part,canFill,Available]

theorem stages :
    before outer = 1/100 ∧ belief one.saved outer = 1/4 ∧
    prior (readAll two) (.attemptFill root.hole.id) = 243/532 ∧
    prior (readAll firstClick) (.attemptFill root.hole.id) = 2187/4636 ∧
    prior (readAll secondClick) (.attemptFill root.hole.id) = 19683/39772 ∧
    prior (readAll endStep) (.attemptFill root.hole.id) = 177147/198860 ∧
    delivered endStep.saved = true ∧
    (readAll {endStep with splits := endStep.splits.drop 1}).mission.rows =
      [{fill (child outer a) with belief := some (19683/19886)},filled inner x (243/244),filled inner y (162/163),filled outer b (9/10)] ∧
    (readAll endStep).mission.rows = [{fill root with belief := some (177147/198860)}, {fill (child outer a) with belief := some (19683/19886)},
      filled inner x (243/244), filled inner y (162/163), filled outer b (9/10)] := by
  have es : two.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior]⟩,
      ⟨one.saved,inner,true,[x.posterior,y.posterior]⟩] := by
    rw [two,split,decide_eq_true second,one,split,decide_eq_true first]
    rfl
  have oneClick : firstClick.saved = apply library two.saved (.attemptFill "X") (pass x) := by
    rw [firstClick,freshWork two rfl,click,choices.1]
  have nextClick : secondClick.saved = apply library firstClick.saved (.attemptFill "Y") (pass y) := by
    rw [secondClick,freshWork firstClick rfl,click,choices.2.1]
  have lastClick : endStep.saved = apply library secondClick.saved (.attemptFill "B") (pass b) := by
    rw [endStep,freshWork secondClick rfl,click,choices.2.2]
  simp only [readAll,lastClick,nextClick,oneClick,show endStep.splits = two.splits from rfl,
    show firstClick.splits = two.splits from rfl,show secondClick.splits = two.splits from rfl,es,
    List.foldr_cons,List.foldr_nil]
  have outerProduct (s : SavedOn F) (h : absent s outer) :
      prior (roll ⟨start.saved,outer,true,[a.posterior,b.posterior]⟩ s) (.attemptFill root.hole.id) =
      belief s outer := product s _ rfl h
  have innerProduct (s : SavedOn F) (h : absent s inner) :
      prior (roll ⟨one.saved,inner,true,[x.posterior,y.posterior]⟩ s) (.attemptFill "A") =
      belief s inner := product s _ rfl h
  have outerFormula (s : SavedOn F) :
      belief s outer = prior s (.attemptFill "A") * prior s (.attemptFill "B") := by
    simp only [belief,outer,plan,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rfl
  have blocked : ¬complete two.saved inner := by
    intro h
    obtain ⟨r,hr,id,_,done⟩ := h x (by simp [inner,plan])
    simp [rows,child,x,y,b,part] at hr
    rcases hr with rfl|rfl|rfl <;>
      simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,rows,child,x,y,b,part] at done
  simp (disch := simp [absent,apply,writeFill,pass,rows,child,inner,outer,plan,x,y,a,b,part,root,
    Example.whole,LifecycleStart.row,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
    provisional,roll,restored,parentNow,complete,joined,canRejoin,fill,settled,Filled,back]) only
    [outerProduct,outerFormula,innerProduct]
  have freshTwo : absent two.saved inner := by simp [absent,rows,child,inner,plan,x,y,a,b,part]
  have twoRead : roll ⟨one.saved,inner,true,[x.posterior,y.posterior]⟩ two.saved =
      {two.saved with mission := {two.saved.mission with rows :=
        {inner.parent with belief := some (belief two.saved inner)} :: two.saved.mission.rows}} := by
    rw [roll,if_pos ⟨rfl,freshTwo⟩,if_neg blocked]
  rw [twoRead]
  simp [apply,writeFill,pass,rows,oneRows,roll,complete,absent,restored,parentNow,joined,canRejoin,delivered,settled,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,prior,List.find?_cons,different,belief,before,
    inner,outer,plan,child,filled,fill,a,b,x,y,part,root,Example.whole,LifecycleStart.row,
    LifecycleStart.Example.single,canFill,Available,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
    Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num

theorem parentsFilled :
    ∃ r ∈ (readAll {endStep with splits := endStep.splits.drop 1}).mission.rows,
      r.hole.id = "A" ∧ Filled r ∧
      ∃ t ∈ (readAll endStep).mission.rows, t.hole.id = root.hole.id ∧ Filled t := by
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
  refine ⟨{original with available := ?_, unique := ?_, parts := ?_, covers := ?_, fitted := ?_, built := ?_, earlier := ?_},?_,second.2.2⟩
  · exact ⟨by simp [priorRows,dependentPlan,inner,plan],rfl⟩
  · simp [priorRows,outside,child,part,a,b]
  · have h : one.saved.trail = [] := by rw [one,split,if_pos first]; rfl
    have es : one.splits = [⟨start.saved,outer,true,[a.posterior,b.posterior]⟩] := by
      rw [one,split,decide_eq_true first]; rfl
    simp [dependentPlan,dependentPart,inner,plan,used,priorRows,outside,oneRows,h,es,outer,child,x,y,a,b,part,root,
      Example.whole,LifecycleStart.row,LifecycleStart.Example.single,start]
    norm_num
    decide
  · intro v hv
    change v ∈ one.saved.mission.wantOf "A" at hv
    rw [oneRows.2.1] at hv
    fin_cases v <;> simp_all [dependentPlan,dependentPart,inner,plan,x,y,part]
  · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [dependentPlan,inner,plan,child,Filled,a,part]) ?_ ?_ oneRows.2.1
    · change ¬ one.saved.mission.wantOf "A" ⊆ _
      rw [oneRows.2.1]
      intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ ({0,1} : Finset F) by simp))
      simp [priorRows,outside,child,Filled,a,b,part] at h
      rw [one,split,if_pos first] at h
      simp [install,start,fresh] at h
    · intro v hv
      fin_cases v <;> simp_all [dependentPlan,dependentPart,inner,plan,x,y,part]
  · simp [dependentPlan,dependentPart,x,y,part,BuiltOK]
  · simp [dependentPlan,dependentPart,x,y,part]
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

theorem installedRows : installed.mission.rows = [xRow,yRow,bRow] ∧
    yRow.needs = some ["X"] ∧ bRow.needs = some ["X","Y"] := by
  rw [installed,split,if_pos dependentOK]
  simp [install,replace,priorRows,dependentPlan,inner,plan,xRow,yRow,bRow,route,outside,
    child,outer,root,Example.whole,LifecycleStart.row,x,y,a,b,part,dependentPart]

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
    · split <;> rfl
  have goals : afterY.mission.wantOf = installed.mission.wantOf := by
    rw [afterY,fillGoals,afterX,fillGoals]
  have covered : canRejoin afterY dependentPlan := by
    rw [canRejoin,goals,installed,split,if_pos dependentOK]
    have ga : (install priorRows.saved dependentPlan).mission.wantOf dependentPlan.parent.hole.id = {0,1} :=
      (unchanged dependentOK.1 _ dependentOK.1.available.1).trans oneRows.2.1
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
  have rows' := installedRows.1
  have goalX : installed.mission.wantOf "X" = {0} := by
    rw [installed,split,if_pos dependentOK]
    exact listed dependentOK.1 x (by simp [dependentPlan])
  have goalY : installed.mission.wantOf "Y" = {1} := by
    rw [installed,split,if_pos dependentOK]
    exact listed dependentOK.1 dependentPart (by simp [dependentPlan])
  have goalB : installed.mission.wantOf "B" = {2} := by
    rw [installed,split,if_pos dependentOK]
    exact (unchanged dependentOK.1 outside (by simp [priorRows])).trans oneRows.2.2
  have facts : installed.mission.stated.holds = ∅ := by
    rw [installed,split,if_pos dependentOK]
    rw [show (install priorRows.saved dependentPlan).mission.stated.holds = one.saved.mission.stated.holds from rfl,one,split,if_pos first]
    rfl
  have trail : installed.trail = [] := by
    rw [installed,split,if_pos dependentOK]
    rw [show (install priorRows.saved dependentPlan).trail = one.saved.trail from rfl,one,split,if_pos first]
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
  have highX : wins (9/10 * (3/4) / (9/10 * (3/4) + (1 - 9/10) * (1 - 3/4))) :=
    monotoneWin (by norm_num) winsHalf
  have highY : wins (9/10 * (2/3) / (9/10 * (2/3) + (1 - 9/10) * (1 - 2/3))) :=
    monotoneWin (by norm_num) winsHalf
  simp [actions,menu,settled,canFill,Available,waitingNeed,assumed,beats,met,highX,highY,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    held,Filled,Finset.subset_iff,offer,fitsInHand,needsWrite,LifecycleHoleWork.CanWork,
    beforeX,afterX,afterY,waitingY,releasedY,finish,apply,writeFill,pass,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,
    rows',goalX,goalY,goalB,trail,facts,untypedX,xRow,yRow,bRow,route,outside,dependentPlan,dependentPart,
    inner,outer,plan,root,Example.whole,LifecycleStart.row,child,x,y,a,b,part,Part.posterior,
    Example.reading,update,provisional,LifecycleTurn.Examples.instrument,belief,prior,List.find?_cons]
  norm_num
  simp only [or_and_right,exists_or]
  simp [Filled,goalY,goalB,Finset.pair_comm]
  refine ⟨by decide,by decide,credit,neg,by decide,?_,?_⟩
  all_goals ext v
  all_goals simp [held, Filled, facts, goalX, goalY, goalB, or_and_right, exists_or]
  · exact fun e _ => neg e
  · exact ⟨fun h => h.elim Or.inr fun e => .inl e.2,
      fun h => h.elim (fun e => .inr ⟨credit,e⟩) Or.inl⟩

abbrev Four := Fin 4
def c4 : Row :=
  {root with hole := {root.hole with id := "C", typing := .typed "C"},needs := some [], belief := some (1/10)}
def start4 : Ledger Four :=
  let s := fresh LifecycleStart.Example.single (0 : Four)
  ⟨{s with mission := {s.mission with rows := [root,c4], wantOf := fun i => if i = "C" then {2,3} else {0,1}}}, []⟩
def a4 : Part Four := ⟨"A","A",.agent "agent",{0,1,2},1/10,
  some (Example.ballot "A" "A"),Example.reading "A",none,[]⟩
def b4 : Part Four := ⟨"B","B",.agent "agent",{3},1/10,
  some (Example.ballot "B" "B"),Example.reading "B",none,[]⟩
def outer4 : Proposal Four :=
  ⟨root,"author","Combine the facts",some (Example.reviewed root (0:Four) Finset.univ "Combine the facts"),
    [a4,b4],"Both",some (Example.pattern root (0:Four) Finset.univ,.fits)⟩
def view4 : ViewOn Four := ⟨"","",[]⟩
def pass4 (t : Part Four) : VerdictOn Four := .fill t.statement {evidence .passingWitness with holeId := t.id, artifactRevision := "fill"}
def filled4 (p : Proposal Four) (t : Part Four) (v : ℚ) : Row := {fill (child p t) with belief := some v}

theorem allowed4 : accepts start4 outer4 := by
  refine ⟨⟨⟨by simp [start4,outer4],rfl⟩,rfl,?_,by decide,by decide,by simp [start4,c4,root,Example.whole,LifecycleStart.row],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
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
  · refine ⟨_,_,rfl,rfl,⟨rfl,by simp [outer4,root,Example.whole,Filled],
      ⟨rfl,rfl,?_,by simp [Example.pattern],by simp [Example.pattern],by simp [Example.pattern]⟩,
      rfl,?_,⟨⟨0,by simp [Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩,?_,?_⟩
    · intro _ _
      simp [outer4,Example.pattern]; decide
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:Four) ∈ start4.saved.mission.wantOf outer4.parent.hole.id by simp [start4,outer4,root,Example.whole,LifecycleStart.row]))
      simp [start4,root,c4,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [outer4,a4,b4,root,Example.whole,LifecycleStart.row]
    · simp [Example.pattern]
  · simp [outer4,a4,b4,BuiltOK]
  · simp [outer4,root,Example.whole,LifecycleStart.row]
  · simp [outer4,a4,b4]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer4,voteOK,observedBy,a4,b4,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer4,a4,b4,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
@[local simp] theorem rootFree : root.needs = some [] := rfl
@[local simp] theorem rowFree : (LifecycleStart.row LifecycleStart.Example.single).needs = some [] := rfl
def parts := (split start4 outer4).saved
def once := apply view4 parts (.attemptFill a4.id) (pass4 a4)
def routedC := route outer4 c4
theorem liveRows : parts.mission.rows = [child outer4 a4,child outer4 b4,routedC] := by
  rw [parts,split,if_pos allowed4]
  simp [install,replace,start4,outer4,c4,root,Example.whole,LifecycleStart.row,routedC]

@[local simp] theorem cFree : routedC.needs = some [] := rfl

theorem afterFill : once.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4,routedC] := by
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  decide

theorem goalsAfter : once.mission.wantOf root.hole.id = {0,1} ∧ once.mission.wantOf "A" = {0,1,2} ∧
    once.mission.wantOf "B" = {3} ∧ once.mission.stated.holds = ∅ ∧ once.mission.wantOf "C" = {2,3} := by
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  rw [parts,split,if_pos allowed4]
  simp [install,goals,start4,outer4,a4,b4,root,Example.whole,LifecycleStart.row,fresh]

def both := apply view4 once (.attemptFill b4.id) (pass4 b4)
def written := restored both outer4

theorem doneRows : both.mission.rows =
    [filled4 outer4 a4 (9/10),filled4 outer4 b4 (9/10),routedC] := by
  simp [both,apply,writeFill,pass4,afterFill,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  decide

theorem sameGoals : both.mission.wantOf = once.mission.wantOf ∧ both.mission.stated = once.mission.stated := by
  simp [both,apply,writeFill,pass4,afterFill,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

theorem allFilled : complete both outer4 := by
  simp [complete,doneRows,outer4,settled,filled4,child,fill,Filled,a4,b4]

theorem missingParent : absent both outer4 := by
  simp [absent,doneRows,outer4,root,Example.whole,LifecycleStart.row,filled4,fill,child,a4,b4,routedC,route,c4]

theorem fourRows : written.mission.rows =
    [parentNow both outer4, filled4 outer4 a4 (9/10), filled4 outer4 b4 (9/10),routedC] := by
  rw [written,restored,if_pos ⟨allFilled,missingParent⟩]
  simp [doneRows,outer4,filled4,child,fill,a4,b4,routedC,route,c4,root,Example.whole,LifecycleStart.row,joined]

theorem result : delivered both = true ∧ delivered written = true ∧
    finish both = Finset.univ ∧ finish written = Finset.univ ∧
    settled written routedC ∧ .attemptFill "C" ∉ actions view4 written := by
  have g := goalsAfter
  have get : once.mission.wantOf "initial" = {0,1} := g.1
  have w : written.mission.wantOf = once.mission.wantOf ∧ written.mission.stated = once.mission.stated := by
    rw [written,restored,if_pos ⟨allFilled,missingParent⟩]
    exact sameGoals
  have filledParent : parentNow both outer4 = {fill root with belief := some (belief both outer4)} := by
    rw [parentNow,if_pos allFilled]; rfl
  have finalRows := fourRows.trans (congrArg (fun r => [r, filled4 outer4 a4 (9/10), filled4 outer4 b4 (9/10),routedC]) filledParent)
  simp [delivered,finish,settled,actions,menu,doneRows,finalRows,w,sameGoals,g,get,outer4,
    root,Example.whole,LifecycleStart.row,a4,b4,child,filled4,fill,routedC,route,c4,
    LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
    Finset.eq_univ_iff_forall]
  constructor <;> intro i <;> fin_cases i <;> simp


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
    rw [parts,split,if_pos allowed4]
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

theorem rowsB : firstB.mission.rows =
    [child outer4 a4,filled4 outer4 b4 (9/10),routedC] := by
  simp [firstB,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  decide

theorem goalsB : firstB.mission.wantOf = once.mission.wantOf ∧ firstB.mission.stated = once.mission.stated := by
  simp [firstB,once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]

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
  simp [other,both,firstB,once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,canFill,Available,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,routedC,route,c4]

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
    let afterSave := restored endSave outer4
    finish afterSave = Finset.univ ∧ delivered afterSave = true ∧
      settled afterSave routedC ∧ .attemptFill "C" ∉ actions view4 afterSave := by
  dsimp only
  have same (s : SavedOn Four) (eq : s.mission = both.mission) :
      (restored s outer4).mission = written.mission := by
    have comp : complete s outer4 := by simpa [complete,settled,eq] using allFilled
    have absent' : absent s outer4 := by simpa [absent,eq] using missingParent
    rw [written,restored,if_pos ⟨comp,absent'⟩,restored,if_pos ⟨allFilled,missingParent⟩]
    simp [parentNow,comp,allFilled,belief,prior,joined,canRejoin,eq]
  have fields := same _ eitherOrder
  have all : ∀ r ∈ written.mission.rows, settled written r := by
    have goals := goalsAfter
    have get : once.mission.wantOf "initial" = {0,1} := goals.1
    have w : written.mission.wantOf = once.mission.wantOf ∧ written.mission.stated = once.mission.stated := by
      rw [written,restored,if_pos ⟨allFilled,missingParent⟩]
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
