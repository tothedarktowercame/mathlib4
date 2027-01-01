import DarkTower.WarMachine.LifecycleNestedSplit

/-! A restored row needs the parts of an earlier absent row. Three actual
accepted split operations on the supplied start of V-LEAN-139, section 5. -/
namespace DarkTower.WarMachine.LifecycleSplit.NameCase
open LifecycleHole LifecycleHoleRows LifecycleClick LifecycleHoleContext LifecyclePlanBoundary
open LifecycleTurn
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

abbrev F := Fin 5
def root : Row := {Example.whole with belief := some (1/1000)}
def start : Ledger F :=
  let s := fresh LifecycleStart.Example.single (0:F)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => Finset.univ}}⟩
def part (i : String) (g : Finset F) (share : ℚ) (ns : List String) (done : Bool) : Part F :=
  ⟨i,i,.agent "agent",g,share,some (Example.ballot i i),Example.reading i,
    if done then some (i,{evidence .passingWitness with holeId := i,artifactRevision := "work"}) else none,ns⟩
def plan (r : Row) (ps : List (Part F)) (g : Finset F) : Proposal F :=
  ⟨r,"author","Combine",some (Example.reviewed r (0:F) g "Combine"),ps,
    "Both",some (Example.pattern r (0:F) g,.fits),fun _ => .mission,"",[],""⟩
def a := part "A" {0,1} (1/10) [] false
def b := part "B" {2,3} (1/10) ["A"] false
def c := part "C" {4} (1/10) [] false
def x := part "X" {2} (3/4) [] true
def y := part "Y" {3} (2/3) [] true
def z := part "Z" {0,1,2,3} (3/4) [] true
def w := part "W" {4,0} (2/3) [] false
def outer := plan root [a,b,c] Finset.univ
def second := plan (child outer b) [x,y] {2,3}
def third := plan (child outer a) [z,w] {0,1}
def one := split start outer
def two := split one second
def three := split two third

theorem ok : accepts start outer := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start,outer,plan],rfl⟩
    (by simp [namesPresent,start,root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start],
    by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [outer,plan,before,root,a,b,c,part]
  · simp [outer,plan,start,used,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      fresh,a,b,c,part]
    norm_num
    decide
  · intro v _
    fin_cases v <;> simp [outer,plan,a,b,c,part]
  · rw [show before outer = (1/10:ℚ)^3 by norm_num [before,outer,plan,a,b,c,part],
      show outer.parts.length = 3 from rfl,shares_equal (1/10) (by norm_num) 3 (by decide)]
    rfl
  · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [outer,plan,root,Example.whole,Filled]) ?_ ?_ rfl
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ Finset.univ by simp))
      simp [start,root,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [outer,plan,a,b,c,part]
  · simp [outer,plan,a,b,c,part,BuiltOK]
  · simp [outer,plan,root,Example.whole,LifecycleStart.row]
  · simp [outer,plan,a,b,c,part]
  · apply noSpare
    · simp [reservedNames,start,fresh]
    · simp [rowFacts,start,outer,plan,a,b,c,part,fresh]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer,plan,voteOK,observedBy,a,b,c,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer,plan,a,b,c,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]

theorem oneMission : one.saved.mission = (install start.saved outer).mission := by
  apply splitOpen _ _ ok _ (by simp [Ledger.splits,start,fresh])
  intro h
  obtain ⟨r,hr,eq,_,ready⟩ := h a (by simp [outer,plan])
  simp [install,replace,start,outer,plan] at hr
  rcases hr with rfl|rfl|rfl
  · have rows : (install start.saved outer).mission.rows =
        [child outer a,child outer b,child outer c] := by simp [install,replace,start,outer,plan]
    have none (u : Row) (hu : u ∈ (install start.saved outer).mission.rows) (hc : credited (install start.saved outer).mission u) : False := by
      have f := creditFilled _ _ hc
      rw [rows] at hu
      simp at hu
      rcases hu with rfl|rfl|rfl <;> simp [Filled,child,a,b,c,part] at f
    rcases ready with hit|⟨_,sub⟩
    · exact none _ (by rw [rows];exact List.mem_cons_self) hit
    · have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ (install start.saved outer).mission.wantOf (child outer a).hole.id by
        simp [install,goals,child,a,outer,plan,part]))
      rcases h with st|⟨u,hu,hit,_⟩
      · simp [install,start,fresh] at st
      · exact none u hu hit
  · contradiction
  · contradiction

theorem oneRows : one.saved.mission.rows = [child outer a,child outer b,child outer c] ∧
    one.saved.mission.wantOf "A" = {0,1} ∧ one.saved.mission.wantOf "B" = {2,3} ∧
    one.saved.mission.wantOf "C" = {4} := by
  rw [oneMission]
  refine ⟨?_,listed ok.1 a (by simp [outer,plan]),listed ok.1 b (by simp [outer,plan]),
    listed ok.1 c (by simp [outer,plan])⟩
  simp [install,replace,start,outer,plan]

def firstEntry : Entry F := ⟨start.saved,outer,true,[a.posterior,b.posterior,c.posterior],false⟩
theorem oneEntries : one.saved.splits = [firstEntry] := by
  rw [one,show (split start outer).saved.splits = _ from splitEntries start outer,decide_eq_true ok];rfl
theorem oneLog : one.saved.trail = [] := by rw [one,split,if_pos ok,restoreTrail];rfl
theorem secondOK : accepts one second := by
  refine ⟨⟨typedParent _ _ ⟨by simp [oneRows.1,second,plan],rfl⟩
      (by simp [namesPresent,oneRows.1,child,outer,plan,a,b,c,part,root,Example.whole,LifecycleStart.row]),
      rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [second,plan,child,before,b,x,y,part,Part.posterior,Example.reading,evidence,
      LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
  · rw [oneRows.1]; decide
  · simp [second,plan,used,oneRows,oneLog,oneEntries,firstEntry,outer,child,x,y,a,b,c,part,root,Example.whole,
      LifecycleStart.row,LifecycleStart.Example.single,start,fresh]
    norm_num
    decide
  · intro v hv
    change v ∈ one.saved.mission.wantOf "B" at hv
    rw [oneRows.2.2.1] at hv
    fin_cases v <;> simp_all [second,plan,x,y,part]
  · rw [show before second = 1/2 by norm_num [before,second,plan,x,y,part],
      show second.parts.length = 2 from rfl,Example.halfShares]
    rfl
  · refine Example.exampleFit _ _ 0 {2,3} rfl rfl rfl rfl (by simp [second,plan,child,Filled,b,part]) ?_ ?_ oneRows.2.2.1 (ok := by rw [oneLog];rfl)
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (2:F) ∈ one.saved.mission.wantOf "B" by simp [oneRows.2.2.1]))
      simp [oneRows.1,child,outer,plan,a,b,c,part] at h
      rw [oneMission] at h
      simp [install,start,fresh] at h
      rcases h with ⟨hit,_⟩|⟨hit,_⟩|⟨hit,_⟩ <;> have f := creditFilled _ _ hit <;> simp [Filled] at f
    · intro v hv
      fin_cases v <;> simp_all [second,plan,x,y,part]
  · simp [second,plan,x,y,part,BuiltOK,evidence,JudgeIndependent,Example.reading,LifecycleTurn.Examples.obs,provisional]
  · simp [second,plan,child,outer,root,Example.whole,LifecycleStart.row,b,part]
  · simp [second,plan,x,y,part]
  · apply noSpare
    · simp [reservedNames,oneEntries,firstEntry,start,rowFacts,fresh]
    · simp [rowFacts,oneRows.1,child,outer,plan,part,a,b,c,oneRows.2.1,oneRows.2.2.1,oneRows.2.2.2,second,x,y]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,second,plan,voteOK,observedBy,x,y,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,second,plan,x,y,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]

def secondEntry : Entry F := ⟨{one.saved with current := none},second,true,[x.posterior,y.posterior],false⟩
theorem twoEntries : two.saved.splits = [firstEntry,secondEntry] := by
  rw [two,show (split one second).saved.splits = _ from splitEntries one second,decide_eq_true secondOK,show one.splits = _ from oneEntries];rfl
theorem twoLog : two.saved.trail = [] := by rw [two,split,if_pos secondOK,restoreTrail]; exact oneLog

def X := child second x
def Y := child second y
def A := child outer a
def C := child outer c
theorem twoRows : two.saved.mission.rows = [A,X,Y,C] := by
  have rs : (install one.saved second).mission.rows = [A,X,Y,C] := by
    simp [install,oneRows.1,replace,second,plan,outer,child,part,a,b,c,x,y,A,X,Y,C,route,root,Example.whole,LifecycleStart.row]
  have no : ¬ complete (install one.saved second) second := by
    intro h
    obtain ⟨t,ht,id,_,ready⟩ := h x (by simp [second,plan])
    rw [rs] at ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl
    · contradiction
    · have blocked (u : Row) (hu : u ∈ (install one.saved second).mission.rows)
          (c : credited (install one.saved second).mission u) : False := by
        let m := (install one.saved second).mission
        apply c (fun t => t ∈ m.rows → False) _ hu
        intro t f h ht
        rw [show m.rows = _ from rs] at ht
        simp at ht
        rcases ht with rfl|rfl|rfl|rfl
        · simp [Filled,A,child,a,part] at f
        · obtain ⟨v,hv,_,hit|⟨_,all⟩⟩ := h "A" (by simp [X,child,second,plan,outer,b,x,part,root,Example.whole,LifecycleStart.row])
          · exact hit hv
          · rcases all 0 (by simp [install,goals,second,plan,x,y,part,oneRows.2.1]) with st|⟨v,hv,k,_⟩
            · change (0:F) ∈ one.saved.mission.stated.holds at st
              rw [oneMission] at st; simp [install,start,fresh] at st
            · exact k hv
        · obtain ⟨v,hv,_,hit|⟨_,all⟩⟩ := h "A" (by simp [Y,child,second,plan,outer,b,y,part,root,Example.whole,LifecycleStart.row])
          · exact hit hv
          · rcases all 0 (by simp [install,goals,second,plan,x,y,part,oneRows.2.1]) with st|⟨v,hv,k,_⟩
            · change (0:F) ∈ one.saved.mission.stated.holds at st
              rw [oneMission] at st
              simp [install,start,fresh] at st
            · exact k hv
        · simp [Filled,C,child,NameCase.c,part,outer,plan,root,Example.whole,LifecycleStart.row] at f
      rcases ready with hit|⟨_,sub⟩
      · exact blocked _ (by rw [rs];simp) hit
      · have hv := sub (show (2:F) ∈ (install one.saved second).mission.wantOf X.hole.id by
          simp [install,goals,X,child,second,plan,x,y,part])
        rcases LifecycleFirstFit.factsHeld.mp hv with st|⟨u,hu,hit,_⟩
        · change (2:F) ∈ one.saved.mission.stated.holds at st
          rw [oneMission] at st
          simp [install,start,fresh] at st
        · exact blocked _ hu hit
    · contradiction
    · contradiction
  rw [two,splitOpen _ _ secondOK no]
  · exact rs
  · intro e he _
    rw [show one.splits = [firstEntry] from oneEntries] at he
    simp at he
    subst e
    intro h
    obtain ⟨r,hr,id,_⟩ := h b (by simp [firstEntry,outer,plan])
    rw [rs] at hr
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl <;> contradiction
theorem twoGoals : two.saved.mission.wantOf "A" = {0,1} ∧ two.saved.mission.wantOf "C" = {4} ∧
    two.saved.mission.wantOf "X" = {2} ∧ two.saved.mission.wantOf "Y" = {3} := by
  rw [two,split,if_pos secondOK,restoreGoals]
  simp [install,goals,second,plan,x,y,part,oneRows.2.1,oneRows.2.2.2]

theorem thirdOK : accepts two third := by
  refine ⟨⟨typedParent _ _ ⟨by simp [twoRows,third,plan,A],rfl⟩
      (by simp [namesPresent,twoRows,child,second,outer,plan,a,b,c,x,y,part,A,X,Y,C,root,Example.whole,LifecycleStart.row]),
      rfl,?_,by decide,by decide,?_,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [third,plan,child,before,a,z,w,part,Part.posterior,Example.reading,evidence,
      LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
  · rw [twoRows]; decide
  · simp [third,plan,used,twoRows,twoLog,twoEntries,firstEntry,secondEntry,outer,second,child,x,y,a,b,c,z,w,part,
      A,X,Y,C,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,start,fresh,
      show two.saved.mission.wantOf "A" = {0,1} from twoGoals.1,
      show two.saved.mission.wantOf "X" = {2} from twoGoals.2.2.1,
      show two.saved.mission.wantOf "Y" = {3} from twoGoals.2.2.2,
      show two.saved.mission.wantOf "C" = {4} from twoGoals.2.1]
    norm_num
    rw [oneRows.2.2.1]
    exact ⟨⟨by decide,fun _ => by decide,fun _ => by decide⟩,by decide,fun _ => by decide,fun _ => by decide⟩
  · intro v hv
    change v ∈ two.saved.mission.wantOf "A" at hv
    rw [twoGoals.1] at hv
    fin_cases v <;> simp_all [third,plan,z,w,part]
  · rw [show before third = 1/2 by norm_num [before,third,plan,z,w,part],
      show third.parts.length = 2 from rfl,Example.halfShares]
    rfl
  · refine Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl (by simp [third,plan,child,Filled,a,part]) ?_ ?_ twoGoals.1 (ok := by rw [twoLog];rfl)
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ two.saved.mission.wantOf "A" by simp [twoGoals.1]))
      rcases h with st|⟨r,hr,hit,goal⟩
      · have empty : two.saved.mission.stated.holds = ∅ := by
          rw [two,split,if_pos secondOK]
          have keep (es : List (Entry F)) (t : SavedOn F) :
              (es.foldr (fun e u => if e.active then restoreRows u e.proposal else u) t).mission.stated = t.mission.stated := by
            induction es with
            | nil => rfl
            | cons e es ih =>
              rw [List.foldr_cons]
              split
              · unfold restoreRows
                split <;> exact ih
              · exact ih
          rw [restoreCompleted,keep]
          change one.saved.mission.stated.holds = ∅
          rw [oneMission];rfl
        simp [empty] at st
      · have f := creditFilled _ _ hit
        rw [twoRows] at hr
        simp at hr
        rcases hr with rfl|rfl|rfl|rfl
        · simp [A,child,a,part,Filled] at f
        · simp [show X.hole.id = "X" from rfl,twoGoals.2.2.1] at goal
        · simp [show Y.hole.id = "Y" from rfl,twoGoals.2.2.2] at goal
        · simp [C,child,c,part,Filled] at f
    · intro v hv
      fin_cases v <;> simp_all [third,plan,z,w,part]
  · simp [third,plan,z,w,part,BuiltOK,evidence,JudgeIndependent,Example.reading,LifecycleTurn.Examples.obs,provisional]
  · simp [third,plan,child,outer,root,Example.whole,LifecycleStart.row,a,part]
  · simp [third,plan,z,w,part]
  · apply noSpare
    · simp [reservedNames,twoEntries,firstEntry,secondEntry,oneMission,start,rowFacts,fresh,outer,plan,second,x,y,a,b,c,goals,part,partFactsOf,install,replace,child,root,Example.whole,LifecycleStart.row]
    · simp [rowFacts,twoRows,child,outer,plan,third,second,part,a,b,c,x,y,z,w,A,X,Y,C,twoGoals.1,twoGoals.2.1,twoGoals.2.2.1,twoGoals.2.2.2]
      exact ⟨Finset.Subset.trans (by decide : ({0,1,2,3} : Finset F) ⊆ {3,2,0,1,4}) (by simp),Finset.Subset.trans (by decide : ({4,0} : Finset F) ⊆ {3,2,0,1,4}) (by simp)⟩
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,third,plan,voteOK,observedBy,z,w,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,third,plan,z,w,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
def thirdEntry : Entry F := ⟨{two.saved with current := none},third,true,[z.posterior,w.posterior],false⟩
def installed := {install two.saved third with splits := [firstEntry,secondEntry,thirdEntry]}
def Z := child third z
def W := child third w
def XR := route third X
def YR := route third Y

theorem installedRows : installed.mission.rows = [Z,W,XR,YR,C] := by
  simp [installed,install,replace,twoRows,A,X,Y,C,Z,W,XR,YR,third,second,outer,plan,child,part,a,b,c,x,y,z,w,route,root,Example.whole,LifecycleStart.row]

theorem facts : installed.mission.wantOf "Z" = {0,1,2,3} ∧ installed.mission.wantOf "W" = {4,0} ∧
    installed.mission.wantOf "X" = {2} ∧ installed.mission.wantOf "Y" = {3} ∧ installed.mission.wantOf "C" = {4} := by
  simp [installed,install,goals,third,plan,z,w,part,twoGoals.2.1,twoGoals.2.2.1,twoGoals.2.2.2]

theorem release : complete installed second := by
  have source : credited installed.mission Z := (freeCredit _ _ rfl).mpr ⟨rfl,"Z",rfl⟩
  have held (v : F) (hv : v ∈ installed.mission.wantOf "Z") : v ∈ finish installed :=
    LifecycleFirstFit.factsHeld.mpr (.inr ⟨Z,by simp [installedRows],source,hv⟩)
  intro k hk
  simp [second,plan] at hk
  rcases hk with rfl|rfl
  · exact ⟨XR,by simp [installedRows],rfl,rfl,.inr ⟨by simp [show XR.hole.id = "X" from rfl,facts.2.2.1],
      fun v hv => held v (by simp [facts.1]; exact .inr (.inr (.inl (by simpa [show XR.hole.id = "X" from rfl,facts.2.2.1] using hv))))⟩⟩
  · exact ⟨YR,by simp [installedRows],rfl,rfl,.inr ⟨by simp [show YR.hole.id = "Y" from rfl,facts.2.2.2.1],
      fun v hv => held v (by simp [facts.1]; exact .inr (.inr (.inr (by simpa [show YR.hole.id = "Y" from rfl,facts.2.2.2.1] using hv))))⟩⟩

theorem restoreStated (s : SavedOn F) :
    (restoreCompleted s).mission.stated = s.mission.stated := by
  have keep (es : List (Entry F)) :
      (es.foldr (fun e u => if e.active then restoreRows u e.proposal else u) s).mission.stated = s.mission.stated := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldr_cons]
      split
      · unfold restoreRows
        split <;> exact ih
      · exact ih
  exact keep _

theorem openW : ¬ complete installed third := by
  intro h
  obtain ⟨t,ht,id,_,ready⟩ := h w (by simp [third,plan])
  rw [installedRows] at ht
  simp at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · contradiction
  · rcases ready with hit|⟨_,sub⟩
    · have f := creditFilled _ _ hit
      simp [Filled,W,child,w,part] at f
    · rcases LifecycleFirstFit.factsHeld.mp (sub (show (4:F) ∈ installed.mission.wantOf W.hole.id by
        simp [show W.hole.id = "W" from rfl,facts.2.1])) with st|⟨u,hu,hit,goal⟩
      · change (4:F) ∈ two.saved.mission.stated.holds at st
        have empty : two.saved.mission.stated.holds = ∅ := by
          rw [two,split,if_pos secondOK,restoreStated]
          change one.saved.mission.stated.holds = ∅
          rw [oneMission];rfl
        simp [empty] at st
      · rw [installedRows] at hu
        simp at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl
        · simp [show Z.hole.id = "Z" from rfl,facts.1] at goal
        · have f := creditFilled _ _ hit; simp [Filled,W,child,w,part] at f
        · simp [show XR.hole.id = "X" from rfl,facts.2.2.1] at goal
        · simp [show YR.hole.id = "Y" from rfl,facts.2.2.2.1] at goal
        · have f := creditFilled _ _ hit; simp [Filled,C,child,NameCase.c,part,outer,plan,root,Example.whole,LifecycleStart.row] at f
  · contradiction
  · contradiction
  · contradiction

def B := parentNow installed second
theorem routedB : B.needs = some ["Z","W"] := by
  rw [B,parentNow,if_pos release]
  simp [returnNeeds,turnBack,installedRows,show installed.splits = [firstEntry,secondEntry,thirdEntry] from rfl,
    firstEntry,secondEntry,thirdEntry,absent,route,third,second,outer,plan,child,part,a,b,c,x,y,z,w,Z,W,XR,YR,X,Y,C,root,Example.whole,LifecycleStart.row,fill]

theorem result : three.saved.mission.rows = [B,Z,W,XR,YR,C] ∧
    namesPresent three.saved ∧ ¬ credited three.saved.mission B := by
  have missing : absent installed second := by
    simp [absent,installedRows,second,plan,child,part,b,show Z.hole.id = "Z" from rfl,
      show W.hole.id = "W" from rfl,show XR.hole.id = "X" from rfl,show YR.hole.id = "Y" from rfl,
      show C.hole.id = "C" from rfl]
  have no : ¬complete (restoreRows installed second) outer := by
    intro h
    obtain ⟨t,ht,id,_⟩ := h a (by simp [outer,plan])
    rw [restoreRows,if_pos ⟨release,missing⟩,installedRows] at ht
    simp at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [parentId] at id; contradiction
    all_goals rw [(joinedFields _ _ _).1] at id; contradiction
  have table : three.saved = restoreRows installed second := by
    rw [three,split,if_pos thirdOK]
    dsimp only
    rw [decide_eq_true thirdOK,show two.splits = _ from twoEntries]
    change restoreRows (restoreRows (restoreRows installed third) second) outer = _
    rw [show restoreRows installed third = installed by simp [restoreRows,openW],
        show restoreRows (restoreRows installed second) outer = restoreRows installed second by
          rw [restoreRows,if_neg (not_and_of_not_left _ no)]]
  rw [table]
  have rs : (restoreRows installed second).mission.rows = [B,Z,W,XR,YR,C] := by
    rw [restoreRows,if_pos ⟨release,missing⟩,installedRows]
    simp [B,joined,second,plan,x,y,part,show Z.needs = some [] from rfl,show W.needs = some [] from rfl,
      show XR.needs = some ["Z","W"] from rfl,show YR.needs = some ["Z","W"] from rfl,show C.needs = some [] from rfl]
  refine ⟨rs,?_,?_⟩
  · intro r hr i hi
    rw [rs] at hr
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [routedB,show Z.needs = some [] from rfl,show W.needs = some [] from rfl,
        show XR.needs = some ["Z","W"] from rfl,show YR.needs = some ["Z","W"] from rfl,show C.needs = some [] from rfl] at hi
    all_goals rcases hi with rfl|rfl
    all_goals first | exact ⟨Z,by simp [rs],rfl⟩ | exact ⟨W,by simp [rs],rfl⟩
  · intro hit
    let m := (restoreRows installed second).mission
    have empty : m.stated.holds = ∅ := by
      unfold m
      rw [restoreRows,if_pos ⟨release,missing⟩]
      change two.saved.mission.stated.holds = ∅
      rw [two,split,if_pos secondOK,restoreStated]
      change one.saved.mission.stated.holds = ∅
      rw [oneMission];rfl
    unfold m at empty
    have bad : Filled B ∧ B ≠ B := hit (fun t => Filled t ∧ t ≠ B) (by
      intro t f h
      refine ⟨f,fun eq => ?_⟩
      subst t
      obtain ⟨u,hu,id,ok|⟨_,all⟩⟩ := h "W" (by simp [routedB])
      · rw [rs] at hu
        simp at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
        · exact ok.2 rfl
        · have f := ok.1
          simp [Filled,W,child,w,part] at f
      · rcases all 4 (by rw [show m.wantOf = _ from (restoredFields _ _).1,facts.2.1];simp) with st|⟨v,hv,⟨pass,ne⟩,goal⟩
        · simp [empty] at st
        · rw [rs] at hv
          simp at hv
          rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
          · exact ne rfl
          · rw [(restoredFields _ _).1] at goal
            simp [show Z.hole.id = "Z" from rfl,facts.1] at goal
          · simp [Filled,W,child,w,part] at pass
          · rw [(restoredFields _ _).1] at goal
            simp [show XR.hole.id = "X" from rfl,facts.2.2.1] at goal
          · rw [(restoredFields _ _).1] at goal
            simp [show YR.hole.id = "Y" from rfl,facts.2.2.2.1] at goal
          · simp [Filled,C,child,c,part] at pass)
    exact bad.2 rfl

/-- A supplied old need names U, a departed part, rather than its parent.
The ended entry sends U back to A before any forward substitution. -/
def oldNeed : Row := {root with needs := some ["U"]}
def retiredA : Entry F := ⟨two.saved,{third with parts := [{z with id := "T"},{w with id := "U"}]},true,[z.posterior,w.posterior],true⟩
def missingU : SavedOn F := {two.saved with mission := {two.saved.mission with rows := [A]}, splits := [retiredA]}

theorem missingName :
    (returnNeeds missingU oldNeed).needs = some ["A"] ∧
    ¬ ∃ t ∈ missingU.mission.rows, t.hole.id = "U" := by
  simp [returnNeeds,turnBack,redirectNames,missingU,oldNeed,retiredA,SplitEntry.active,A,child,a,part,third,plan,z,w,outer,root,Example.whole,LifecycleStart.row]
  rfl

end
end DarkTower.WarMachine.LifecycleSplit.NameCase
