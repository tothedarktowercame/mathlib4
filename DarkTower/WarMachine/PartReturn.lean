import DarkTower.WarMachine.PartRouting
import DarkTower.WarMachine.LifecyclePartRefuted

/-! A judged list, three accepted divisions, one impossible part and two ordinary
passes. The saved copy of B predates the withdrawal of U. -/
namespace DarkTower.WarMachine.LifecycleSplit.ReturnedName
open LifecycleHole LifecycleHoleRows LifecycleClick LifecycleHoleContext LifecyclePlanBoundary
open LifecycleTurn
open NameCase (F part plan)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

def input := LifecycleStart.Example.single
def list : JudgedList F := ⟨input.text.contentHash,"lister","judge","record",
  [⟨"1",⟨0,1⟩,false,0⟩,⟨"2",⟨1,2⟩,false,1⟩,⟨"3",⟨2,3⟩,false,2⟩,
   ⟨"4",⟨3,4⟩,false,3⟩,⟨"5",⟨4,5⟩,false,4⟩]⟩
def start : Ledger F := ⟨resumeOn input 0 none (some list)⟩
def initial := LifecycleStart.row input
def root := fromList initial list
def a := part "A" {0,1} (3/4) [] false
def b := part "B" {2,3,4} (2/3) ["A"] false
def outer := plan root [a,b] Finset.univ
def t := part "T" {0,1,4} (55/56) [] true
def u := part "U" {2,4} (54/55) [] false
def inner := plan (child outer a) [t,u] {0,1}
def routed := route inner (child outer b)
def x := part "X" {2} (37/38) [] false
def y := part "Y" {3,4} (36/37) [] false
def other := plan routed [x,y] {2,3,4}
def one := split start outer
def two := split one inner
def three := split two other
def log : List (EntryOn F) := [.conditions list]

theorem startOK : start.saved = {freshFor input Finset.univ with trail := log} ∧
    availableParent start.saved root := by
  have ok : list.issue input.text.contentHash = none := by simp [list,JudgedList.issue,JudgedList.goals]
  have goals : list.goals = Finset.univ := by decide +kernel
  have atStart : start.saved = {freshFor input Finset.univ with trail := log} := by
    simp [start,resumeOn,ok,goals,log]
  refine ⟨atStart,?_⟩
  rw [atStart]
  refine ⟨⟨initial,⟨by simp [LifecycleStart.start,initial],rfl⟩,.inr
    ⟨rfl,list,?_,ok,goals,initial.hole.place.reading,rfl,rfl⟩⟩,?_⟩
  · simp [parentStatement,initial,LifecycleStart.row,log,list,input]
  · simp [namesPresent,LifecycleStart.start,LifecycleStart.row]

theorem unequalShares (b : ℚ) (d k : ℕ) (h : k^2 < d) (h' : d < (k+1)^2)
    (denom : b.den = d) (nonneg : 0 ≤ b) :
    shares b 2 = ratios b 2 2 := by
  have no : ¬ ∃ q : ℚ, 0 ≤ q ∧ q ^ 2 = b := by
    rintro ⟨q,_,eq⟩
    have den := congrArg Rat.den eq
    rw [Rat.den_pow,denom] at den
    have : q.den ≤ k ∨ k+1 ≤ q.den := by omega
    rcases this with le|le
    · exact (h.not_ge (den ▸ Nat.pow_le_pow_left le 2))
    · exact (h'.not_ge (den ▸ Nat.pow_le_pow_left le 2))
  rw [shares,if_neg (by decide),dif_neg no,if_neg (not_lt.mpr nonneg)]

theorem missingFact (s : SavedOn F) (v : F) (empty : s.mission.stated.holds = ∅)
    (miss : ∀ r ∈ s.mission.rows, Filled r → v ∉ s.mission.wantOf r.hole.id) :
    v ∉ (LifecycleFirstFit.facts s.mission).holds := by
  intro h
  rcases LifecycleFirstFit.factsHeld.mp h with st|⟨r,hr,c,g⟩
  · simp [empty] at st
  · exact miss r hr (creditFilled _ _ c) g

theorem unfinished (s : SavedOn F) (p : Proposal F) (part : Part F) (hp : part ∈ p.parts)
    (v : F) (hv : v ∈ s.mission.wantOf part.id) (h : v ∉ (LifecycleFirstFit.facts s.mission).holds)
    (openRow : ∀ r ∈ s.mission.rows, r.hole.id = part.id → ¬ Filled r) : ¬complete s p := by
  intro done
  obtain ⟨r,hr,id,_,ok⟩ := done part hp
  rcases ok with c|⟨_,sub⟩
  · exact openRow r hr id (creditFilled _ _ c)
  · exact h (sub (id.symm ▸ hv))

theorem absentPart (s : SavedOn F) (p : Proposal F) (part : Part F) (hp : part ∈ p.parts)
    (absent : ∀ r ∈ s.mission.rows, r.hole.id ≠ part.id) : ¬complete s p := by
  intro done
  obtain ⟨r,hr,id,_⟩ := done part hp
  exact absent r hr id

theorem oneOK : accepts start outer := by
  refine ⟨⟨startOK.2,rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [outer,plan,before,root,fromList,initial,LifecycleStart.row,provisional,a,b,part]
  · simp [startOK.1,LifecycleStart.start,LifecycleStart.row]
  · simp [outer,plan,startOK.1,LifecycleStart.start,LifecycleStart.row,used,log,list,root,fromList,initial,LifecycleStart.row,input,a,b,part]
    norm_num
    decide
  · intro v hv
    fin_cases v <;> simp [outer,plan,a,b,part]
  · rw [show before outer = 1/2 by norm_num [before,outer,plan,a,b,part],
        show outer.parts.length = 2 from rfl,Example.halfShares]
    rfl
  · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [outer,plan,root,fromList,Filled]) ?_ ?_ ?_ (ok := by rw [startOK.1];rfl)
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ start.saved.mission.wantOf outer.parent.hole.id by simp [startOK.1,LifecycleStart.start,LifecycleStart.row,outer,plan,root,fromList,initial,LifecycleStart.row]))
      simp [startOK.1,LifecycleStart.start,LifecycleStart.row,LifecycleStart.row,Filled] at h
    · intro v _
      fin_cases v <;> simp [outer,plan,a,b,part]
    · simp [startOK.1,LifecycleStart.start,LifecycleStart.row,outer,plan,root,fromList,initial,LifecycleStart.row]
  · simp [outer,plan,a,b,part,BuiltOK]
  · simp [outer,plan,root,fromList,initial,LifecycleStart.row]
  · simp [outer,plan,a,b,part]
  · apply noSpare
    · simp [reservedNames,startOK.1,LifecycleStart.start,LifecycleStart.row]
    · simp [rowFacts,startOK.1,LifecycleStart.start,LifecycleStart.row,outer,plan,a,b,part]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer,plan,voteOK,observedBy,a,b,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer,plan,a,b,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]

def first : Entry F := ⟨{start.saved with current := none},outer,true,[a.posterior,b.posterior],false⟩
def second : Entry F := ⟨{one.saved with current := none},inner,true,[t.posterior,u.posterior],false⟩
def third : Entry F := ⟨{two.saved with current := none},other,true,[x.posterior,y.posterior],false⟩

theorem oneEntries : one.saved.splits = [first] := by
  rw [one,show (split start outer).saved.splits = _ from splitEntries start outer,decide_eq_true oneOK]
  simp [Ledger.splits,startOK.1,LifecycleStart.start,LifecycleStart.row,first,outer,plan]
theorem oneLog : one.saved.trail = log := by rw [one,split,if_pos oneOK,restoreTrail,startOK.1];rfl
theorem oneMission : one.saved.mission = (install start.saved outer).mission := by
  apply splitOpen _ _ oneOK _ (by simp [Ledger.splits,startOK.1,LifecycleStart.start,LifecycleStart.row])
  have miss := missingFact (install start.saved outer) 0 (by simp [install,startOK.1,LifecycleStart.start,LifecycleStart.row])
    (by simp [install,replace,startOK.1,LifecycleStart.start,LifecycleStart.row,root,fromList,initial,outer,plan,child,a,b,part,Filled])
  apply unfinished _ _ a (by simp [outer,plan]) 0 _ miss
  · simp [install,replace,startOK.1,LifecycleStart.start,LifecycleStart.row,root,fromList,initial,outer,plan,child,a,b,part,Filled]
  · simp [install,goals,outer,plan,a,b,part]

theorem oneRows : one.saved.mission.rows = [child outer a,child outer b] := by
  rw [oneMission]
  simp [install,replace,startOK.1,LifecycleStart.start,LifecycleStart.row,outer,plan,root,fromList,initial,LifecycleStart.row]
theorem oneGoals : one.saved.mission.wantOf "A" = {0,1} ∧ one.saved.mission.wantOf "B" = {2,3,4} := by
  rw [oneMission]
  simp [install,goals,outer,plan,a,b,part]
theorem oneEmpty : one.saved.mission.stated.holds = ∅ := by rw [oneMission];simp [install,startOK.1,LifecycleStart.start,LifecycleStart.row]

theorem twoOK : accepts one inner := by
  refine ⟨⟨typedParent _ _ ⟨by simp [oneRows,inner,plan],rfl⟩
    (by simp [namesPresent,oneRows,child,outer,plan,a,b,part,root,fromList,initial,LifecycleStart.row]),
    rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [inner,plan,child,before,a,t,u,part,Part.posterior,Example.reading,evidence,
      LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
  · rw [oneRows]; decide
  · simp [inner,plan,used,oneRows,oneLog,mentioned,oneEntries,first,outer,child,t,u,a,b,part,root,fromList,initial,
      LifecycleStart.row,input,log,list,oneGoals.1,oneGoals.2]
    norm_num
    rw [startOK.1]
    simp [LifecycleStart.row]
    repeat' first | apply And.intro | decide | intro h
  · intro v hv
    change v ∈ one.saved.mission.wantOf "A" at hv
    rw [oneGoals.1] at hv
    fin_cases v <;> simp [inner,plan,t,u,part] at hv ⊢
  · rw [show before inner = 27/28 by norm_num [before,inner,plan,t,u,part],
      show inner.parts.length = 2 from rfl,unequalShares (27/28) 28 5 (by decide) (by decide) (by simpa using congrArg Int.toNat (Rat.den_div_eq_of_coprime (a := 27) (b := 28) (by decide) (by decide))) (by norm_num)]
    change [55/56,54/55] = ratios (27/28) 2 2
    norm_num [ratios,cut]
  · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [inner,plan,child,Filled,a,part]) ?_ ?_ oneGoals.1 (ok := by rw [oneLog];rfl)
    · intro sub
      exact missingFact _ 0 oneEmpty (by simp [oneRows,child,outer,plan,a,b,part,Filled])
        (sub (show (0:F) ∈ one.saved.mission.wantOf "A" by simp [oneGoals.1]))
    · intro v hv
      fin_cases v <;> simp [inner,plan,t,u,part] at hv ⊢
  · simp [inner,plan,t,u,part,BuiltOK,evidence,JudgeIndependent,Example.reading,LifecycleTurn.Examples.obs,provisional]
  · simp [inner,plan,child,outer,root,fromList,initial,LifecycleStart.row,a,part]
  · simp [inner,plan,t,u,part]
  · apply noSpare
    · simp [reservedNames,oneEntries,first,startOK.1,LifecycleStart.start,LifecycleStart.row,rowFacts]
    · simp [rowFacts,oneRows,child,outer,plan,part,a,b,oneGoals.1,oneGoals.2,inner,t,u,oneEmpty]
      decide
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,inner,plan,voteOK,observedBy,t,u,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,inner,plan,t,u,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
theorem twoEntries : two.saved.splits = [first,second] := by
  rw [two,show (split one inner).saved.splits = _ from splitEntries one inner,decide_eq_true twoOK]
  simp [Ledger.splits,oneEntries,second,inner,plan]
theorem twoLog : two.saved.trail = log := by rw [two,split,if_pos twoOK,restoreTrail]; exact oneLog
@[local simp] theorem rootFree : root.needs = some [] := rfl
def T := child inner t
def U := child inner u
def X := child other x
def Y := child other y

theorem twoMission : two.saved.mission = (install one.saved inner).mission := by
  apply splitOpen _ _ twoOK
  · have miss := missingFact (install one.saved inner) 2 (by simp [install,oneEmpty])
      (by simp [install,replace,oneRows,inner,plan,outer,child,route,goals,a,b,t,u,part,Filled])
    apply unfinished _ _ u (by simp [inner,plan]) 2 _ miss
    · simp [install,replace,oneRows,inner,plan,outer,child,route,a,b,t,u,part,Filled]
    · simp [install,goals,inner,plan,t,u,part]
  · intro e he _
    rw [show one.splits = _ from oneEntries] at he
    simp at he
    subst e
    apply absentPart _ _ a (by simp [first,outer,plan])
    simp [install,replace,oneRows,inner,plan,outer,child,route,a,b,t,u,part]

theorem twoRows : two.saved.mission.rows = [T,U,routed] := by
  rw [twoMission]
  simp [install,replace,oneRows,inner,plan,outer,child,route,a,b,t,u,part,T,U,routed]
theorem twoGoals : two.saved.mission.wantOf "T" = {0,1,4} ∧
    two.saved.mission.wantOf "U" = {2,4} ∧ two.saved.mission.wantOf "B" = {2,3,4} ∧
    two.saved.mission.wantOf "A" = {0,1} := by
  rw [twoMission]
  simp [install,goals,inner,plan,t,u,part,oneGoals.1,oneGoals.2]
theorem twoEmpty : two.saved.mission.stated.holds = ∅ := by rw [twoMission];simp [install,oneEmpty]
theorem twoMiss : 2 ∉ (LifecycleFirstFit.facts two.saved.mission).holds := by
  apply missingFact _ _ twoEmpty
  simp [twoRows,child,outer,plan,part,a,b,t,u,T,U,routed,inner,route,Filled,twoGoals.1]

theorem threeOK : accepts two other := by
  refine ⟨⟨typedParent _ _ ⟨by simp [twoRows,other,plan],rfl⟩
    (by simp [namesPresent,twoRows,child,outer,plan,a,b,t,u,part,root,fromList,initial,LifecycleStart.row,
      T,U,routed,inner,route]),
    rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [other,plan,child,before,b,x,y,part,Part.posterior,Example.reading,evidence,
      LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,routed,route]
  · rw [twoRows]; decide
  · simp [other,plan,used,twoRows,twoLog,mentioned,twoEntries,first,second,outer,child,x,y,a,b,t,u,part,root,fromList,
      initial,LifecycleStart.row,input,log,list,inner,routed,route,T,U,twoGoals.1,twoGoals.2.1,twoGoals.2.2.1]
    norm_num
    rw [startOK.1,oneGoals.1]
    simp [LifecycleStart.row]
    repeat' first | apply And.intro | decide | intro h
  · intro v hv
    change v ∈ two.saved.mission.wantOf "B" at hv
    rw [twoGoals.2.2.1] at hv
    fin_cases v <;> simp [other,plan,x,y,part] at hv ⊢
  · rw [show before other = 18/19 by norm_num [before,other,plan,x,y,part],
      show other.parts.length = 2 from rfl,unequalShares (18/19) 19 4 (by decide) (by decide) (by simpa using congrArg Int.toNat (Rat.den_div_eq_of_coprime (a := 18) (b := 19) (by decide) (by decide))) (by norm_num)]
    change [37/38,36/37] = ratios (18/19) 2 2
    norm_num [ratios,cut]
  · refine Example.exampleFit _ _ 0 {2,3,4} rfl rfl rfl rfl (by simp [other,plan,routed,route,child,Filled,b,part]) ?_ ?_ twoGoals.2.2.1 (ok := by rw [twoLog];rfl)
    · intro sub
      exact twoMiss (sub (show (2:F) ∈ two.saved.mission.wantOf "B" by simp [twoGoals.2.2.1]))
    · intro v hv
      fin_cases v <;> simp [other,plan,x,y,part] at hv ⊢
  · simp [other,plan,x,y,part,BuiltOK,evidence,JudgeIndependent,Example.reading,LifecycleTurn.Examples.obs,provisional]
  · simp [other,plan,child,outer,root,fromList,initial,LifecycleStart.row,b,part,routed,route,inner,t,u,a]
  · simp [other,plan,x,y,part]
  · apply noSpare
    · simp [reservedNames,twoEntries,first,second,startOK.1,LifecycleStart.start,LifecycleStart.row,rowFacts,oneEmpty,oneRows,child,outer,plan,part,a,b,
        oneGoals.1,oneGoals.2,inner,t,u,oneEmpty]
      simp [partFactsOf]
    · simp [rowFacts,twoRows,T,U,routed,route,child,inner,outer,plan,part,a,b,t,u,
        twoGoals.1,twoGoals.2.1,twoGoals.2.2.1,other,x,y,twoEmpty]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,other,plan,voteOK,observedBy,x,y,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,other,plan,x,y,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
theorem threeEntries : three.saved.splits = [first,second,third] := by
  rw [three,show (split two other).saved.splits = _ from splitEntries two other,decide_eq_true threeOK]
  simp [Ledger.splits,twoEntries,third,other,plan]
theorem threeLog : three.saved.trail = log := by rw [three,split,if_pos threeOK,restoreTrail]; exact twoLog
theorem threeMission : three.saved.mission = (install two.saved other).mission := by
  apply splitOpen _ _ threeOK
  · have miss := missingFact (install two.saved other) 2 (by simp [install,twoEmpty])
      (by simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,goals,x,y,T,U,inner,t,u,part,Filled,twoGoals.1,fill])
    apply unfinished _ _ x (by simp [other,plan]) 2 _ miss
    · simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,x,y,T,U,inner,t,u,part,Filled,fill]
    · simp [install,goals,other,plan,x,y,part]
  · intro e he _
    rw [show two.splits = _ from twoEntries] at he
    simp at he
    rcases he with rfl|rfl
    · apply absentPart _ _ a (by simp [first,outer,plan])
      simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,x,y,T,U,inner,t,u,part,routed,route,outer,a,b]
    · have miss := missingFact (install two.saved other) 2 (by simp [install,twoEmpty])
        (by simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,goals,x,y,T,U,inner,t,u,part,Filled,twoGoals.1,fill])
      apply unfinished _ _ u (by simp [second,inner,plan]) 2 _ miss
      · simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,x,y,T,U,inner,t,u,part,Filled,fill]
      · simp [install,goals,other,plan,x,y,u,part,twoGoals.2.1]

theorem threeRows : three.saved.mission.rows = [T,U,X,Y] := by
  rw [threeMission]
  simp [install,replace,twoRows,other,plan,child,route,routed,outer,a,b,inner,t,u,part,T,U,X,Y]
theorem threeGoals : three.saved.mission.wantOf "T" = {0,1,4} ∧
    three.saved.mission.wantOf "U" = {2,4} ∧ three.saved.mission.wantOf "B" = {2,3,4} ∧
    three.saved.mission.wantOf "A" = {0,1} ∧ three.saved.mission.wantOf "X" = {2} ∧
    three.saved.mission.wantOf "Y" = {3,4} := by
  rw [threeMission]
  simp [install,goals,other,plan,x,y,part,twoGoals.1,twoGoals.2.1,twoGoals.2.2.1,twoGoals.2.2.2]
theorem threeEmpty : three.saved.mission.stated.holds = ∅ := by rw [threeMission];simp [install,twoEmpty]
theorem threeMiss : 2 ∉ (LifecycleFirstFit.facts three.saved.mission).holds := by
  apply missingFact _ _ threeEmpty
  simp [threeRows,child,plan,part,t,u,T,U,inner,X,Y,other,x,y,Filled,threeGoals.1,fill]

open Refuted
def diagnosis := Cases.impossible "U"
theorem judgment : Refuted.refusal three.saved second diagnosis = none := by
  have openU : ¬settled three.saved U := by
    rintro (hit|⟨_,sub⟩)
    · have f := creditFilled _ _ hit
      simp [U,child,u,part,Filled] at f
    · exact threeMiss (sub (show (2:F) ∈ three.saved.mission.wantOf U.hole.id by
        simp [show U.hole.id = "U" from rfl,threeGoals.2.1]))
  have ok : openPart three.saved second "U" :=
    ⟨u,by simp [second,inner,plan],rfl,U,by rw [threeRows];simp,rfl,rfl,openU⟩
  unfold Refuted.refusal
  simp only [show diagnosis.holeId = "U" from rfl,ok,not_true_eq_false,if_false]
  simp [standing,threeRows,threeEntries,second,first,third,absent,outer,inner,other,plan,
    X,Y,T,U,child,a,b,t,u,x,y,part,routed,route,root,fromList,initial,LifecycleStart.row,
    diagnosis,Cases.impossible,JudgeIndependent,usedReading,repeatedRevision,threeLog,log,evidence,
    Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional,SplitEntry.active]

def afterWrite := (retire three.saved second diagnosis).1
def A := parentBack three.saved inner
def X' := redirect three.saved inner X
def Y' := redirect three.saved inner Y
theorem low : lower three.saved inner = [] := by
  apply flat
  simp [threeEntries,first,second,third,outer,inner,other,plan,child,a,b,routed,route,t,u,part,
    root,fromList,initial,LifecycleStart.row]
theorem lost : gone three.saved inner "U" ∧ ¬gone three.saved inner "T" := by
  have leaf (i : String) : gone three.saved inner i ↔ leaves three.saved inner i := by
    apply Cases.leafOnly
    simp [depends,threeRows,T,U,X,Y,child,t,u,x,y,part,Filled,relied,basis,current,previousNeeds,
      threeEntries,threeLog,log,first,second,third,outer,inner,other,plan,root,fromList,initial,
      LifecycleStart.row,a,b,routed,route,beforeSplit,lastPass]
  rw [leaf,leaf]
  simp [leaves,lostNeed,division,threeRows,outer,
    inner,other,plan,child,t,u,x,y,part,T,U,X,Y,routed,route,a,b,Filled,fill]

theorem afterRows : afterWrite.mission.rows = [A,T,X',Y'] ∧
    afterWrite.splits = [first,{second with ended := true},third] ∧
    afterWrite.trail = log ∧ afterWrite.mission.wantOf = three.saved.mission.wantOf ∧
    afterWrite.mission.stated = three.saved.mission.stated := by
  have kept := Cases.freeRevise three.saved inner T lost.2 rfl
  have outside : ¬gone three.saved inner "X" ∧ ¬gone three.saved inner "Y" := by
    have leaf (i : String) : gone three.saved inner i ↔ leaves three.saved inner i := by
      apply Cases.leafOnly
      simp [depends,threeRows,T,U,X,Y,child,t,u,x,y,part,Filled,relied,basis,current,previousNeeds,
        threeEntries,threeLog,log,first,second,third,outer,inner,other,plan,root,fromList,initial,
        LifecycleStart.row,a,b,routed,route,beforeSplit,lastPass,fill]
    rw [leaf,leaf]
    simp [leaves,lostNeed,division,low,threeLog,log,show inner.parts.map Part.id = ["T","U"] from rfl,previousNeeds]
  have rows : (returned three.saved inner).mission.rows = [A,T,X',Y'] := by
    simp [returned,threeRows,retained,division,low,lost,kept,
      show inner.parts.map Part.id = ["T","U"] from rfl,show T.hole.id = "T" from rfl,
      show U.hole.id = "U" from rfl,show X.hole.id = "X" from rfl,show Y.hole.id = "Y" from rfl,
      show revise three.saved inner X = X' by simp [revise,show X.hole.id = "X" from rfl,outside.1,show ¬Filled X by simp [X,child,x,part,Filled],X'],
      show revise three.saved inner Y = Y' by simp [revise,show Y.hole.id = "Y" from rfl,outside.2,show ¬Filled Y by simp [Y,child,y,part,Filled],Y'],
      A]
  simp only [afterWrite,retire,write,judgment,mark,show second.proposal = inner from rfl,low]
  refine ⟨rows,?_,threeLog,rfl,rfl⟩
  change (three.saved.splits.map fun e => if e ∈ [second] then {e with ended := true} else e) = _
  simp [threeEntries,second,first,third,outer,inner,other,plan,child,root,fromList,initial,LifecycleStart.row,routed,route,a,b,part]
theorem initialNames : namesPresent start.saved := startOK.2.2
@[local simp] theorem xNeed : X'.needs = some ["A"] := by
  simp [X',redirect,redirectNames,division,low,show X.needs = some ["T","U"] from rfl,show inner.parts.map Part.id = ["T","U"] from rfl,show inner.parent.hole.id = "A" from rfl]
  rfl
@[local simp] theorem yNeed : Y'.needs = some ["A"] := by
  simp [Y',redirect,redirectNames,division,low,show Y.needs = some ["T","U"] from rfl,show inner.parts.map Part.id = ["T","U"] from rfl,show inner.parent.hole.id = "A" from rfl]
  rfl
@[local simp] theorem xOpen : ¬ Filled X' := by
  unfold X' redirect redirectNames
  split <;> simp [X,child,x,part,Filled]
@[local simp] theorem yOpen : ¬ Filled Y' := by
  unfold Y' redirect redirectNames
  split <;> simp [Y,child,y,part,Filled]
@[local simp] theorem xScope : X'.scope = .inScope := by
  unfold X' redirect redirectNames
  split <;> rfl
@[local simp] theorem yScope : Y'.scope = .inScope := by
  unfold Y' redirect redirectNames
  split <;> rfl
theorem afterNames : namesPresent afterWrite := by
  simp [namesPresent,afterRows.1,show A.needs = some [] from rfl,show T.needs = some [] from rfl,
    xNeed,
    yNeed,
    show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part]]

theorem writesNames {V : Type} [Fintype V] [DecidableEq V] (s : SavedOn V) (e : EntryOn V) (r t : Row)
    (old : namesPresent s) (id : r.hole.id = t.hole.id) (needs : r.needs = t.needs)
    (mem : t ∈ s.mission.rows) (unique : UniqueIds s.mission.rows) :
    namesPresent (writeFill s r e) := by
  intro u hu i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have n : i ∈ v.needs.getD [] := by
    split at hi
    · rename_i h
      have eq := List.inj_on_of_nodup_map unique hv mem (h.trans id)
      rw [eq,← needs]
      exact hi
    · exact hi
  obtain ⟨w,hw,eq⟩ := old v hv i n
  refine ⟨_,List.mem_map_of_mem hw,?_⟩
  split
  · rename_i h
    exact h.symm.trans eq
  · exact eq

theorem filledNames {V : Type} [Fintype V] [DecidableEq V] (s : SavedOn V) (e : EntryOn V) (r t : Row)
    (old : namesPresent s) (id : r.hole.id = t.hole.id) (needs : r.needs = t.needs)
    (mem : t ∈ s.mission.rows) (unique : UniqueIds s.mission.rows)
    (along : namesAlong (writeFill s r e) s.splits) :
    namesPresent (restoreCompleted (writeFill s r e)) :=
  namesFold _ _ (writesNames s e r t old id needs mem unique) along

def view : ViewOn F := ⟨"","",[]⟩
def obs (i : String) := {evidence .passingWitness with holeId := i,artifactRevision := "fill"}
def result (r : Row) (q : String) :=
  {r with hole := {r.hole with typing := .filled q}, belief := some (update (r.belief.getD provisional.adequacy) .passingWitness)}
def entry (r : Row) (q : String) : EntryOn F :=
  .fill q (obs r.hole.id) (r.belief.getD provisional.adequacy)
    (update (r.belief.getD provisional.adequacy) .passingWitness) []
def pass (s : SavedOn F) (i : String) := apply view s (.attemptFill i) (.fill i (obs i))

theorem ordinary (s : SavedOn F) (r : Row) (i : String)
    (id : r.hole.id = i) (typed : r.hole.typing = .typed i)
    (found : s.mission.rows.find? (fun v => v.hole.id == i) = some r)
    (ok : canFill s r i) (empty : assumed s r = [])
    (fresh : ¬repeatedRevision s i (obs i) ∧ ¬seenFill s i i (obs i).artifactRevision)
    (plain : chanceReading s = none) :
    pass s i = restoreCompleted (writeFill s (result r i) (entry r i)) := by
  simp only [pass,apply,ordinaryVerdict,ordinaryAudit,and_true]
  rw [if_neg (fun h => (h.2.elim fresh.1 fresh.2)),found]
  dsimp only
  rw [if_pos (by simp [ok,typed,obs,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,empty,provisional])]
  rw [priorWithoutReading s i plain,storedPrior,found]
  simp [obs,result,entry,id,evidence,LifecycleTurn.Examples.obs]

private theorem afterWriteCurrent : afterWrite.current = none := by
  have old : three.saved.current = none := by
    rw [three,splitReadout,two,splitReadout,one,splitReadout]
    rfl
  simp only [afterWrite,retire,mark,write]
  split <;> exact old

def firstPass := pass afterWrite "X"
def next := writeFill afterWrite (result X' "X") (entry X' "X")
def last := writeFill firstPass (result Y' "Y") (entry Y' "Y")
def final := pass firstPass "Y"
def DX := result X' "X"
def DY := result Y' "Y"
theorem readyA : met afterWrite "A" := by
    refine ⟨A,by rw [afterRows.1];simp,by simp [A,parentBack,inner,plan,child,a,part],.inr ⟨?_,?_⟩⟩
    · simp [afterRows.2.2.2.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],threeGoals.2.2.2.1]
    · intro v hv
      apply LifecycleFirstFit.factsHeld.mpr
      refine .inr ⟨T,by rw [afterRows.1];simp,(freeCredit _ T rfl).mpr ⟨rfl,"T",rfl⟩,?_⟩
      simp [afterRows.2.2.2.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
        threeGoals.2.2.2.1] at hv
      simp [afterRows.2.2.2.1,show T.hole.id = "T" from rfl,threeGoals.1]; tauto
theorem firstWork : firstPass = restoreCompleted next := by
  apply ordinary _ X' "X" rfl rfl (by rw [afterRows.1];rfl)
  · exact ⟨⟨by rw [afterRows.1];simp,rfl⟩,by unfold X' redirect redirectNames;split <;> simp [X,child,x,part],rfl,⟨"X",rfl⟩,by simp [waitingNeed,readyA]⟩
  · simp [assumed,readyA]
  · simp [repeatedRevision,seenFill,afterRows.2.1,afterRows.2.2.1,first,second,third,outer,inner,other,
      plan,part,a,b,t,u,x,y,log,obs,Example.reading,evidence,LifecycleTurn.Examples.obs]
  · simp [chanceReading,afterWriteCurrent]
theorem nextRows : next.mission.rows = [A,T,DX,Y'] ∧ next.splits = afterWrite.splits ∧
    next.mission.wantOf = three.saved.mission.wantOf ∧ next.mission.stated = three.saved.mission.stated := by
  simp [next,writeFill,afterRows.1,afterRows.2.2.2.1,afterRows.2.2.2.2,DX,
    show (result X' "X").hole.id = "X" from rfl,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
    show T.hole.id = "T" from rfl,show X'.hole.id = "X" from rfl,show Y'.hole.id = "Y" from rfl]

theorem firstRows : firstPass = next := by
  rw [firstWork,restoreCompleted,nextRows.2.1,afterRows.2.1]
  have no : ¬complete next other := by
    have miss := missingFact next 3 (by rw [nextRows.2.2.2,threeEmpty]) (by
      simp [nextRows.1,nextRows.2.2.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
        show ¬Filled A by simp [A,parentBack,Filled],show T.hole.id = "T" from rfl,
        show DX.hole.id = "X" from rfl, yOpen,
        threeGoals.1,threeGoals.2.2.2.2.1])
    apply unfinished _ _ y (by simp [other,plan]) 3 _ miss
    · simp [nextRows.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
        show T.hole.id = "T" from rfl,show DX.hole.id = "X" from rfl,show Y'.hole.id = "Y" from rfl,
        yOpen,y,part]
    · simp [nextRows.2.2.1,y,part,threeGoals.2.2.2.2.2]
  have noOuter : ¬complete next outer := by
    apply absentPart _ _ b (by simp [outer,plan])
    simp [nextRows.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
      show T.hole.id = "T" from rfl,show DX.hole.id = "X" from rfl,show Y'.hole.id = "Y" from rfl,b,part]
  simp [first,second,third,SplitEntry.active,restoreRows,no,noOuter]

theorem lastWork : final = restoreCompleted last := by
  have holds : met firstPass "A" := by
    let r := A
    have id : r.hole.id = "A" := by simp [r,A,parentBack,inner,plan,child,a,part]
    rw [firstRows]
    refine ⟨r,?_,id,?_⟩
    · rw [nextRows.1];simp [r]
    · refine .inr ⟨?_,?_⟩
      · simp [nextRows.2.2.1,id,threeGoals.2.2.2.1]
      · intro v hv
        apply LifecycleFirstFit.factsHeld.mpr
        refine .inr ⟨T,by rw [nextRows.1];simp,(freeCredit _ T rfl).mpr ⟨rfl,"T",rfl⟩,?_⟩
        simp [nextRows.2.2.1,id,threeGoals.2.2.2.1] at hv
        simp [nextRows.2.2.1,show T.hole.id = "T" from rfl,threeGoals.1]; tauto
  apply ordinary _ Y' "Y" rfl rfl (by rw [firstRows,nextRows.1];rfl)
  · exact ⟨⟨by rw [firstRows,nextRows.1];simp,rfl⟩,by unfold Y' redirect redirectNames;split <;> simp [Y,child,y,part],rfl,⟨"Y",rfl⟩,by simp [waitingNeed,holds]⟩
  · simp [assumed,holds]
  · simp [repeatedRevision,seenFill,firstRows,afterRows.2.1,next,writeFill,
      afterRows.2.2.1,entry,show X'.hole.id = "X" from rfl,first,second,third,outer,inner,other,
      plan,part,a,b,t,u,x,y,log,obs,Example.reading,evidence,LifecycleTurn.Examples.obs]
  · rw [firstRows]
    simp [chanceReading,next,writeFill,afterWriteCurrent]

theorem lastRows : last.mission.rows = [A,T,DX,DY] ∧
    last.splits = [first,{second with ended := true},third] ∧
    last.mission.wantOf = three.saved.mission.wantOf ∧ last.mission.stated = three.saved.mission.stated := by
  simp [last,firstRows,writeFill,nextRows.1,nextRows.2.1,afterRows.2.1,nextRows.2.2.1,
    nextRows.2.2.2,DY,show (result Y' "Y").hole.id = "Y" from rfl,show A.hole.id = "A" by
      simp [A,parentBack,inner,plan,child,a,part],show T.hole.id = "T" from rfl,
    show DX.hole.id = "X" from rfl,show Y'.hole.id = "Y" from rfl]

theorem lastReady : met last "A" := by
  refine ⟨A,by rw [lastRows.1];simp,by simp [A,parentBack,inner,plan,child,a,part],.inr ⟨?_,?_⟩⟩
  · simp [lastRows.2.2.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],threeGoals.2.2.2.1]
  · intro v hv
    apply LifecycleFirstFit.factsHeld.mpr
    refine .inr ⟨T,by rw [lastRows.1];simp,(freeCredit _ T rfl).mpr ⟨rfl,"T",rfl⟩,?_⟩
    simp [lastRows.2.2.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
      threeGoals.2.2.2.1] at hv
    simp [lastRows.2.2.1,show T.hole.id = "T" from rfl,threeGoals.1]; tauto

theorem allParts : complete last other ∧ absent last other := by
  constructor
  · intro p hp
    simp [other,plan] at hp
    rcases hp with rfl|rfl
    · refine ⟨DX,by rw [lastRows.1];simp,rfl,?_,filledDone _ _ ?_ ?_⟩
      · exact rfl
      · simp [Filled,DX,result]
      · simp [show DX.needs = some ["A"] from xNeed,lastReady]
    · refine ⟨DY,by rw [lastRows.1];simp,rfl,?_,filledDone _ _ ?_ ?_⟩
      · exact rfl
      · simp [Filled,DY,result]
      · simp [show DY.needs = some ["A"] from yNeed,lastReady]
  · simp [absent,lastRows.1,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
      show T.hole.id = "T" from rfl,show DX.hole.id = "X" from rfl,show DY.hole.id = "Y" from rfl,
      show other.parent.hole.id = "B" from rfl]

/-- Every part has its installed goal. The parent cannot be the first
supplier of a fact it owes: it is still absent at this point. -/
theorem heldBefore : last.mission.wantOf "B" ⊆ finish last := by
  rw [lastRows.2.2.1,threeGoals.2.2.1,← twoGoals.2.2.1]
  exact heldFacts threeOK.1 last allParts.1 (by
    intro p hp
    simp [other,plan] at hp
    rcases hp with rfl|rfl <;> simp [lastRows.2.2.1,x,y,part,threeGoals.2.2.2.2.1,threeGoals.2.2.2.2.2])

def B := parentNow last other
def middle := restoreRows last other
theorem savedNeed : other.parent.needs = some ["T","U"] := rfl
theorem restoredNeed : B.needs = some ["T","A"] := by
  rw [B,parentNow,if_pos allParts.1]
  simp [returnNeeds,turnBack,redirectNames,lastRows.1,lastRows.2.1,first,second,third,
    show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
    show T.hole.id = "T" from rfl,show DX.hole.id = "X" from rfl,show DY.hole.id = "Y" from rfl,
    show outer.parent.hole.id = "initial" from rfl,show inner.parent.hole.id = "A" from rfl,
    show other.parent.hole.id = "B" from rfl,show inner.parts.map Part.id = ["T","U"] from rfl,
    show other.parts.map Part.id = ["X","Y"] from rfl,show outer.parts.map Part.id = ["A","B"] from rfl,
    show (fill other.parent).needs = some ["T","U"] from rfl,SplitEntry.active,absent,route]
  rfl

theorem middleRows : middle.mission.rows = [B,A,T,DX,DY] := by
  rw [middle,restoreRows,if_pos allParts]
  simp [lastRows.1,joined,show DX.hole.id = "X" from rfl,show DY.hole.id = "Y" from rfl,show other.parts.map Part.id = ["X","Y"] from rfl,
    show A.needs = some [] from rfl,show T.needs = some [] from rfl,
    show DX.needs = some ["A"] from xNeed,
    show DY.needs = some ["A"] from yNeed,B]

theorem finished : final = restoreRows middle outer := by
  rw [lastWork,restoreCompleted,lastRows.2.1]
  simp [first,second,third,SplitEntry.active,middle]

theorem completeOuter : complete middle outer ∧ absent middle outer := by
  have id : B.hole.id = "B" := by simp [B,parentId,show other.parent.hole.id = "B" from rfl]
  have aid : A.hole.id = "A" := by simp [A,parentBack,inner,plan,child,a,part]
  constructor
  · intro p hp
    simp [outer,plan] at hp
    rcases hp with rfl|rfl
    · have goals : middle.mission.wantOf = last.mission.wantOf := (restoredFields last other).1
      refine ⟨A,by rw [middleRows];simp,aid,rfl,.inr ⟨?_,?_⟩⟩
      · simp [aid,goals,lastRows.2.2.1,threeGoals.2.2.2.1]
      · intro v hv
        apply LifecycleFirstFit.factsHeld.mpr
        refine .inr ⟨T,by rw [middleRows];simp,(freeCredit _ T rfl).mpr ⟨rfl,"T",rfl⟩,?_⟩
        simp [aid,goals,lastRows.2.2.1,threeGoals.2.2.2.1] at hv
        simp [goals,lastRows.2.2.1,show T.hole.id = "T" from rfl,threeGoals.1]; tauto
    · exact ⟨B,by rw [middleRows];simp,id,by rw [B,parentNow,if_pos allParts.1,returnScope];rfl,
        restoredParent threeOK.1 last (by
          intro p hp
          simp [other,plan] at hp
          rcases hp with rfl|rfl <;> simp [lastRows.2.2.1,x,y,part,threeGoals.2.2.2.2.1,threeGoals.2.2.2.2.2])
          (by simp [lastRows.2.2.1,show other.parent.hole.id = "B" from rfl,threeGoals.2.2.1,twoGoals.2.2.1])
          allParts.1⟩
  · simp [absent,middleRows,id,aid,show T.hole.id = "T" from rfl,show DX.hole.id = "X" from rfl,
      show DY.hole.id = "Y" from rfl,show outer.parent.hole.id = "initial" from rfl]

theorem creditedB : credited middle.mission B := by
  apply creditRule
  · rw [B,parentNow,if_pos allParts.1]
    simp [Filled,fill,other,plan,routed,route,child,b,part]
  · suffices ∀ i ∈ B.needs.getD [], met middle i by
      intro i hi
      obtain ⟨r,hr,id,ok⟩ := this i hi
      refine ⟨r,hr,id,?_⟩
      rcases ok with c|⟨ne,sub⟩
      · exact .inl c
      · rw [id] at ne sub
        exact .inr ⟨ne,fun v hv => LifecycleFirstFit.factsHeld.mp (sub hv)⟩
    rw [restoredNeed]
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact ⟨T,by rw [middleRows];simp,rfl,.inl ((freeCredit _ T rfl).mpr ⟨rfl,"T",rfl⟩)⟩
    · obtain ⟨r,hr,id,_,ok⟩ := completeOuter.1 a (by simp [outer,plan])
      exact ⟨r,hr,id,ok⟩

theorem finalNames : namesPresent final := by
  rw [finished]
  apply routedNames
  · simp [namesPresent,middleRows,restoredNeed,show A.needs = some [] from rfl,show T.needs = some [] from rfl,
      show DX.needs = some ["A"] from xNeed,
      show DY.needs = some ["A"] from yNeed,
      show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
      show T.hole.id = "T" from rfl]
  · rw [parentNow,if_pos completeOuter.1]
    simp [returnNeeds,outer,plan,root,fromList,initial,LifecycleStart.row,fill]

theorem splitNames : namesPresent one.saved ∧ namesPresent two.saved ∧ namesPresent three.saved := by
  have n₁ : namesPresent one.saved := by
    unfold namesPresent
    rw [oneMission]
    exact namesInstalled oneOK initialNames
  have n₂ : namesPresent two.saved := by
    unfold namesPresent
    rw [twoMission]
    exact namesInstalled twoOK n₁
  refine ⟨n₁,n₂,?_⟩
  unfold namesPresent
  rw [threeMission]
  exact namesInstalled threeOK n₂

theorem firstNames : namesPresent firstPass := by
  rw [firstRows]
  exact writesNames _ _ _ X' afterNames rfl rfl (by rw [afterRows.1];simp)
    (by rw [afterRows.1]; simp [UniqueIds,show A.hole.id = "A" by simp [A,parentBack,inner,plan,child,a,part],
        show T.hole.id = "T" from rfl,show X'.hole.id = "X" from rfl,show Y'.hole.id = "Y" from rfl])

theorem afterBoth :
    ∃ r ∈ final.mission.rows, r.hole.id = "B" ∧ r.needs = some ["T","A"] ∧
      credited final.mission r ∧ availableParent final r := by
  have mem := restoreMember middle outer B (by rw [middleRows];simp) completeOuter
  have credit := restoredCredit middle outer completeOuter B creditedB
  have id : B.hole.id = "B" := by simp [B,parentId,show other.parent.hole.id = "B" from rfl]
  have same : joined middle outer B = B := by
    rw [joined,if_neg]
    simp [id,show outer.parts.map Part.id = ["A","B"] from rfl]
  rw [same,← finished] at mem credit
  exact ⟨B,mem,id,restoredNeed,credit,typedParent _ _ ⟨mem,by rw [B,parentNow,if_pos allParts.1,returnScope];rfl⟩ finalNames⟩


/-- The order matters: a departed name must reach its old parent before
the current division can provide new names. These are supplied histories. -/
def again : Entry F := {second with proposal := {inner with parts := [{t with id := "Z"},{u with id := "W"}]}}
def renewed : SavedOn F :=
  {last with
    mission := {last.mission with rows := [T,{U with hole := {U.hole with id := "Z"}},{U with hole := {U.hole with id := "W"}}]}
    splits := [{second with ended := true},again]}
theorem newParts : (returnNeeds renewed routed).needs = some ["T","Z","W"] := by
  simp [renewed,again,second,inner,plan,routed,route,outer,child,a,b,t,u,part,
    T,U,returnNeeds,turnBack,redirectNames,SplitEntry.active,absent,root,fromList,initial,LifecycleStart.row]
  rfl

def endedOuter : SavedOn F :=
  {last with
    mission := {last.mission with rows := [initial,T]}
    splits := [{first with ended := true},{second with ended := true}]}
theorem twoEnds : (returnNeeds endedOuter routed).needs = some ["T","initial"] := by
  simp [endedOuter,first,second,inner,plan,routed,route,outer,child,a,b,t,u,part,
    T,initial,LifecycleStart.row,root,fromList,returnNeeds,turnBack,redirectNames,SplitEntry.active]
  rfl

/-- A returning row adds no cycle if its new needs have no path back to
it. This is a condition on the live table, not a consequence of name presence. -/
theorem noCycle (edges : String → String → Prop) (id : String) (needs : List String)
    (earlier : ∀ i ∈ needs, i ≠ id ∧ ¬Relation.TransGen edges i id)
    (acyclic : ∀ i, ¬Relation.TransGen edges i i) :
    ¬Relation.TransGen (fun i j => edges i j ∨ i = id ∧ j ∈ needs) id id := by
  intro path
  have inv : ∀ j, Relation.TransGen (fun i j => edges i j ∨ i = id ∧ j ∈ needs) id j →
      j ≠ id ∧ (Relation.TransGen edges id j ∨ ∃ i ∈ needs, i = j ∨ Relation.TransGen edges i j) := by
    intro j h
    induction h with
    | single e =>
      rcases e with e|⟨_,m⟩
      · have p := Relation.TransGen.single e
        exact ⟨fun eq => acyclic id (eq ▸ p),.inl p⟩
      · exact ⟨(earlier _ m).1,.inr ⟨_,m,.inl rfl⟩⟩
    | tail _ e ih =>
      rcases e with e|⟨eq,_⟩
      · rcases ih.2 with h|⟨i,m,h⟩
        · have p := h.tail e
          exact ⟨fun eq => acyclic id (eq ▸ p),.inl p⟩
        · have p := h.elim (fun eq => Relation.TransGen.single (eq ▸ e)) (fun p => p.tail e)
          exact ⟨fun eq => (earlier i m).2 (eq ▸ p),.inr ⟨i,m,.inr p⟩⟩
      · exact (ih.1 eq).elim
  exact (inv _ path).1 rfl

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every name after one backward substitution is either a still present
name or the returning parent. This is the one-step premise for a fold
over a history in which more than one division has ended. -/
theorem turnedNames (s : SavedOn V) (e : Entry V) (r : Row)
    (ended : e.accepted = true ∧ e.ended = true)
    (old : ∀ i ∈ r.needs.getD [], (∃ t ∈ s.mission.rows, t.hole.id = i) ∨
      i ∈ e.proposal.parts.map Part.id)
    (parent : ∃ t ∈ s.mission.rows, t.hole.id = e.proposal.parent.hole.id) :
    ∀ i ∈ (turnBack s e r).needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i := by
  let gone := (e.proposal.parts.map Part.id).filter fun i => !s.mission.rows.any (fun t => t.hole.id == i)
  have hidden (i : String) (hi : i ∈ r.needs.getD []) (hn : i ∉ gone) :
      ∃ t ∈ s.mission.rows, t.hole.id = i := by
    rcases old i hi with h|h
    · exact h
    · by_contra absent
      apply hn
      simp [gone,h]
      exact fun t ht id => absent ⟨t,ht,id⟩
  rw [turnBack,if_pos (by simp [ended.1,ended.2])]
  change ∀ i ∈ (redirectNames _ gone r).needs.getD [], _
  unfold redirectNames
  split
  · intro i hi
    cases t : r.needs with
    | none => simp [t] at hi
    | some ns =>
      simp only [t,Option.map_some,Option.getD_some,List.mem_eraseDups] at hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      split
      · exact parent
      · exact hidden j (by simp [t,hj]) (by assumption)
  · rename_i h
    exact fun i hi => hidden i hi fun h' => h ⟨i,hi,h'⟩

end
end
end DarkTower.WarMachine.LifecycleSplit.ReturnedName
