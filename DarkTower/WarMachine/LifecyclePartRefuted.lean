import DarkTower.WarMachine.LifecycleNestedSplit

/-! A later judgment on a part, separate from a failed fill. This write uses
the split entry, current rows and saved evidence. The click has yet to offer
it or append its record. As with credit, the facts are read from this mission.
A built part has no fill entry, so its needs stand for its assumptions. -/
namespace DarkTower.WarMachine.LifecycleSplit.Refuted
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleClick LifecycleHoleContext
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def standing (s : SavedOn V) (e : Entry V) :=
  e ∈ s.splits ∧ e.accepted = true ∧ absent s e.proposal

def openPart (s : SavedOn V) (e : Entry V) (i : String) :=
  ∃ a ∈ e.proposal.parts, a.id = i ∧ ∃ r ∈ s.mission.rows,
    r.hole.id = i ∧ r.hole.typing = .typed a.statement ∧ ¬ settled s r

def usedReading (s : SavedOn V) (o : HoleObservation) :=
  repeatedRevision s o.holeId o ∨
  (∃ e ∈ s.splits, ∃ a ∈ e.proposal.parts, a.id = o.holeId ∧
    ((∃ t, a.vote = some t ∧ t.evidence.artifactRevision = o.artifactRevision) ∨
     (∃ f, a.feasibility = some f ∧ f.artifactRevision = o.artifactRevision))) ∨
  ∃ q b n ids audit f, EntryOn.fill q f b n ids audit ∈ s.trail ∧ f.holeId = o.holeId ∧
    f.artifactRevision = o.artifactRevision

inductive Refusal where
  | noStandingSplit | notOpen | notIndependent | notMismatch | usedRevision
  deriving DecidableEq

def refusal (s : SavedOn V) (e : Entry V) (o : HoleObservation) : Option Refusal :=
  if ¬ standing s e then some .noStandingSplit
  else if ¬ openPart s e o.holeId then some .notOpen
  else if ¬ JudgeIndependent o ∨ o.judge = "" ∨ o.instrument ≠ provisional.instrument then some .notIndependent
  else if o.value ≠ .recordedMismatch then some .notMismatch
  else if o.artifactRevision = "" ∨ usedReading s o then some .usedRevision
  else none

/-- Only the latest successful fill supplies assumptions and the old belief.
An already built part starts from its feasibility posterior. -/
def lastPass (s : SavedOn V) (r : Row) :=
  s.trail.reverse.findSome? fun
    | .fill q o b _ ids _ =>
      if o.holeId = r.hole.id ∧ r.hole.typing = .filled q ∧ o.value = .passingWitness
      then some (b,ids) else none
    | _ => none

def basis (s : SavedOn V) (r : Row) : Option ℚ × List String :=
  match lastPass s r with
  | some (b,ids) => (some b,ids)
  | none =>
    let built := s.splits.reverse.findSome? fun e =>
      if e.accepted then e.proposal.parts.findSome? fun a =>
        if a.id = r.hole.id ∧ a.built.isSome then some a.posterior else none
      else none
    (built.orElse fun _ => r.belief, r.needs.getD [])

def missingFrom (s : SavedOn V) (r : Row) (i : String) :=
  let others := {s.mission with rows := s.mission.rows.filter fun t => t.hole.id != r.hole.id}
  s.mission.wantOf i \ (LifecycleFirstFit.facts others).holds

def depends (s : SavedOn V) (i j : String) :=
  ∃ r ∈ s.mission.rows, r.hole.id = j ∧ Filled r ∧
    i ∈ (basis s r).2 ∧ (missingFrom s r i).Nonempty

def leaves (s : SavedOn V) (p : Proposal V) (i : String) :=
  i ∈ p.parts.map Part.id ∧ ¬ ∃ r ∈ s.mission.rows, r.hole.id = i ∧ Filled r

/-- The least closure from the open parts. Each new name removes one
remaining fill. The path description has no choice of traversal order. -/
def gone (s : SavedOn V) (p : Proposal V) (i : String) :=
  ∃ j, leaves s p j ∧ Relation.ReflTransGen (depends s) j i

theorem propagates (s : SavedOn V) (p : Proposal V) {i j}
    (lost : gone s p i) (edge : depends s i j) : gone s p j := by
  obtain ⟨k,h,path⟩ := lost
  exact ⟨k,h,path.tail edge⟩

theorem threeSteps (s : SavedOn V) (p : Proposal V) (a b c : String)
    (openPart : leaves s p a) (one : depends s a b) (two : depends s b c) :
    gone s p c :=
  propagates s p (propagates s p ⟨a,openPart,.refl⟩ one) two

theorem least (s : SavedOn V) (p : Proposal V) (f : String → Prop)
    (start : ∀ i, leaves s p i → f i) (next : ∀ i j, f i → depends s i j → f j)
    (i : String) (h : gone s p i) : f i := by
  obtain ⟨k,hk,path⟩ := h
  induction path with
  | refl => exact start _ hk
  | tail _ edge ih => exact next _ _ ih edge

def causes (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ((basis s r).2.filter fun i => decide (gone s p i ∧ (missingFrom s r i).Nonempty)).map
    fun i => (i,missingFrom s r i)

def parentBack (s : SavedOn V) (p : Proposal V) : Row :=
  {p.parent with hole := {p.parent.hole with typing := .untyped}, belief := some (belief s p)}

def retained (s : SavedOn V) (p : Proposal V) (r : Row) :=
  r.hole.id ∉ p.parts.map Part.id ∨ ¬ gone s p r.hole.id

def revise (s : SavedOn V) (p : Proposal V) (r : Row) : Row :=
  if r.hole.id ∈ p.parts.map Part.id then r
  else if gone s p r.hole.id then
    {back p r with hole := {r.hole with typing := .typed ((claim r).getD "")}, belief := (basis s r).1}
  else back p r

def returned (s : SavedOn V) (p : Proposal V) : SavedOn V :=
  {s with mission := {s.mission with rows := parentBack s p ::
    (s.mission.rows.filter fun r => decide (retained s p r)).map (revise s p)}}

structure Record (V : Type) [Fintype V] [DecidableEq V] where
  reading : HoleObservation
  reason : Option Refusal
  stayed : List String
  removed : List String
  withdrawn : List (Row × List (String × Finset V))

def write (s : SavedOn V) (e : Entry V) (o : HoleObservation) : SavedOn V × Record V :=
  let p := e.proposal
  match refusal s e o with
  | some why => (s,⟨o,some why,[],[],[]⟩)
  | none =>
    let ids := p.parts.map Part.id
    (returned s p,⟨o,none,ids.filter fun i => decide (¬ gone s p i),
      ids.filter fun i => decide (gone s p i),
      (s.mission.rows.filter fun r => decide (Filled r ∧ gone s p r.hole.id)).map
        fun r => (r,causes s p r)⟩)

theorem noSplit (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (empty : ∀ a ∈ s.splits, a.accepted ≠ true) :
    write s e o = (s,⟨o,some .noStandingSplit,[],[],[]⟩) := by
  have no : ¬ standing s e := fun h => empty e h.1 h.2.1
  simp [write,refusal,no]

theorem refused (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (h : refusal s e o ≠ none) : (write s e o).1 = s ∧ (write s e o).2.reason = refusal s e o := by
  cases a : refusal s e o <;> simp [write,a] at h ⊢

theorem independentReading (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) :
    standing s e ∧ openPart s e o.holeId ∧ JudgeIndependent o ∧ o.value = .recordedMismatch ∧
    ¬ usedReading s o := by
  unfold refusal at ok
  split_ifs at ok with h a b c d; try contradiction
  exact ⟨h,a,not_not.mp (not_or.mp b).1,not_not.mp c,(not_or.mp d).2⟩

theorem sameId (s : SavedOn V) (p : Proposal V) (r : Row) :
    (revise s p r).hole.id = r.hole.id := by
  unfold revise
  split_ifs <;> rfl

theorem unique (s : SavedOn V) (p : Proposal V) (old : UniqueIds s.mission.rows)
    (abs : absent s p) : UniqueIds (returned s p).mission.rows := by
  unfold UniqueIds
  change (List.map (fun r : Row => r.hole.id) (parentBack s p :: (s.mission.rows.filter fun r => decide (retained s p r)).map (revise s p))).Nodup
  rw [List.map_cons,List.map_map]
  simp only [Function.comp_def,sameId]
  refine List.nodup_cons.mpr ⟨?_,?_⟩
  · intro h
    obtain ⟨r,hr,id⟩ := List.mem_map.mp h
    exact abs r (List.mem_filter.mp hr).1 id
  · exact List.pairwise_map.mpr ((List.pairwise_map.mp old).filter _)

theorem unchanged (s : SavedOn V) (p : Proposal V) (r : Row) (h : ¬ gone s p r.hole.id) :
    (revise s p r).hole.typing = r.hole.typing ∧ (revise s p r).belief = r.belief := by
  unfold revise
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem kept (s : SavedOn V) (p : Proposal V) (r : Row) (hr : r ∈ s.mission.rows) (uniqueIds : UniqueIds s.mission.rows)
    (h : ∀ i ∈ (basis s r).2, ¬ gone s p i) (f : Filled r) :
    revise s p r ∈ (returned s p).mission.rows ∧
    (revise s p r).hole.typing = r.hole.typing ∧ (revise s p r).belief = r.belief := by
  have stay : ¬ gone s p r.hole.id := by
    rintro ⟨j,o,path⟩
    cases path with
    | refl => exact o.2 ⟨r,hr,rfl,f⟩
    | tail path edge =>
      obtain ⟨t,ht,id,_,need,_⟩ := edge
      rw [List.inj_on_of_nodup_map uniqueIds ht hr id] at need
      exact h _ need ⟨j,o,path⟩
  exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨hr,decide_eq_true (.inr stay)⟩,rfl⟩),unchanged _ _ _ stay⟩

theorem sourcesAfter (s : SavedOn V) (p : Proposal V) (v : V)
    (h : v ∈ finish (returned s p)) :
    v ∈ s.mission.stated.holds ∨ ∃ r ∈ s.mission.rows, Filled r ∧ ¬ gone s p r.hole.id ∧
      v ∈ s.mission.wantOf r.hole.id := by
  rcases LifecycleFirstFit.factsHeld.mp h with st|⟨t,ht,credit,goal⟩
  · exact .inl st
  have f := LifecyclePlanBoundary.creditFilled _ _ credit
  change t ∈ parentBack s p :: (s.mission.rows.filter fun r => decide (retained s p r)).map (revise s p) at ht
  rcases List.mem_cons.mp ht with eq|m
  · subst t; simp [parentBack,Filled] at f
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  have keep := of_decide_eq_true (List.mem_filter.mp hr).2
  have stay : ¬ gone s p r.hole.id := by
    intro g
    simp [revise,keep.resolve_right (not_not.mpr g),g,Filled] at f
  have scope : (revise s p r).scope = r.scope := by unfold revise; split_ifs <;> rfl
  exact .inr ⟨r,(List.mem_filter.mp hr).1,by simpa only [Filled,scope,(unchanged _ _ _ stay).1] using f,
    stay,by rw [sameId] at goal; exact goal⟩

theorem priorBack (s : SavedOn V) (p : Proposal V) :
    prior (returned s p) (.attemptFill p.parent.hole.id) = belief s p := by
  simp [prior,returned,parentBack]

theorem noSecond (s : SavedOn V) (p : Proposal V) :
    restored (returned s p) p = returned s p := by
  have present : ¬ absent (returned s p) p :=
    fun h => h _ List.mem_cons_self rfl
  simp [restored,present]


theorem independent (s : SavedOn V) (p : Proposal V) (f : String → Prop)
    (start : ∀ i, leaves s p i → f i) (next : ∀ i j, f i → depends s i j → f j)
    (justified : ∀ i, f i → leaves s p i ∨ ∃ j, f j ∧ depends s j i)
    (finite : WellFounded (depends s)) (i : String) : f i ↔ gone s p i := by
  refine ⟨?_,least s p f start next i⟩
  induction i using finite.induction with
  | h i ih =>
    intro h
    rcases justified i h with root|⟨j,hj,step⟩
    · exact ⟨i,root,.refl⟩
    · exact propagates _ _ (ih _ step hj) step

theorem reasonFor (s : SavedOn V) (p : Proposal V) (r : Row)
    (uniqueIds : UniqueIds s.mission.rows) (hr : r ∈ s.mission.rows) (f : Filled r)
    (h : gone s p r.hole.id) : ∃ t, t ∈ causes s p r := by
  obtain ⟨j,root,path⟩ := h
  cases path with
  | refl => exact (root.2 ⟨r,hr,rfl,f⟩).elim
  | tail path edge =>
    obtain ⟨t,ht,id,_,need,miss⟩ := edge
    rw [List.inj_on_of_nodup_map uniqueIds ht hr id] at need miss
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨need,decide_eq_true ⟨⟨j,root,path⟩,miss⟩⟩,rfl⟩⟩

theorem supplied (s : SavedOn V) (p : Proposal V) (r : Row)
    (hr : r ∈ s.mission.rows) (uniqueIds : UniqueIds s.mission.rows) (f : Filled r)
    (support : ∀ i ∈ (basis s r).2, gone s p i → missingFrom s r i = ∅) :
    ¬ gone s p r.hole.id := by
  rintro ⟨j,o,path⟩
  cases path with
  | refl => exact o.2 ⟨r,hr,rfl,f⟩
  | tail path edge =>
    obtain ⟨t,ht,id,_,need,miss⟩ := edge
    rw [List.inj_on_of_nodup_map uniqueIds ht hr id] at need miss
    exact Finset.not_nonempty_iff_eq_empty.mpr (support _ need ⟨j,o,path⟩) miss

theorem creditSource (s : SavedOn V) (r : Row) (i : String)
    (elsewhere : s.mission.wantOf i ⊆
      (LifecycleFirstFit.facts {s.mission with rows := s.mission.rows.filter fun t => t.hole.id != r.hole.id}).holds) :
    missingFrom s r i = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr elsewhere

theorem noReuse (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (old : usedReading s o) : (write s e o).1 = s := by
  refine (refused s e o ?_).1
  intro ok
  exact (independentReading s e o ok).2.2.2.2 old

theorem applied (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) (old : UniqueIds s.mission.rows) :
    UniqueIds (write s e o).1.mission.rows ∧
    (write s e o).1.mission.wantOf = s.mission.wantOf ∧
    (write s e o).1.trail = s.trail ∧ (write s e o).1.splits = s.splits ∧
    (write s e o).1.mission.rows.head? = some (parentBack s e.proposal) := by
  have stands : standing s e := by
    by_contra h
    simp [refusal,h] at ok
  rw [write,ok]
  exact ⟨unique _ _ old stands.2.2,rfl,rfl,rfl,rfl⟩

theorem restoredAgain (s : SavedOn V) (e : Entry V) (earlier : List (Entry V))
    (h : s.splits = earlier ++ [e]) :
    restoreCompleted (returned s e.proposal) =
      earlier.foldr (fun a t => if a.accepted then restored t a.proposal else t) (returned s e.proposal) := by
  rw [restoreCompleted,show (returned s e.proposal).splits = _ from h,List.foldr_append]
  simp [noSecond]


/-- The order-independent calculation is also the least closed set of
names. In a finite table each strict enlargement consumes a distinct id. -/
theorem decreases (all xs ys : Finset String) (h : xs ⊂ ys) (inside : ys ⊆ all) :
    all.card - ys.card < all.card - xs.card := by
  have cap := Finset.card_le_card inside
  have lt := Finset.card_lt_card h
  omega

theorem oneLeft (s : SavedOn V) (p : Proposal V) (c : ViewOn V)
    (ids : UniqueIds s.mission.rows) (fresh : absent s p)
    (openRow : ¬ settled (returned s p) (parentBack s p))
    (seat : p.parent.hole.resolver ≠ .operator) (scope : p.parent.scope = .inScope)
    (canAsk : ¬ LifecycleClick.closed (returned s p) p.parent.hole.id c.textHash .write)
    (ready : needsWrite p.parent.hole.id c.textHash (returned s p).trail.reverse = false) :
    (Action.fitRow p.parent.hole.id ∈ actions c (returned s p) ∨
      ∃ k, Action.typeHole p.parent.hole.id k ∈ actions c (returned s p)) ∧
    Action.attemptFill p.parent.hole.id ∉ actions c (returned s p) := by
  let t := returned s p
  let r := parentBack s p
  have work : LifecycleHoleWork.CanWork t.mission.rows r (.typeHole r.hole.id "") :=
    ⟨⟨List.mem_cons_self,scope⟩,seat,rfl,rfl⟩
  have uniqueIds := unique s p ids fresh
  have menu := offers c t r work openRow uniqueIds
  constructor
  · by_cases full : fullInHand c t r
    · have someKey : typingKeys c t r ≠ [] := fun h => (typingKeysEmpty _ _ _).mp h full
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ someKey
      exact .inr ⟨k,(menu.1 _).mpr hk⟩
    · exact .inl (menu.2.2.mpr ⟨full,ready,canAsk⟩)
  · intro h
    have same (u : Row) (hu : u ∈ t.mission.rows) (eq : u.hole.id = r.hole.id) :=
      List.inj_on_of_nodup_map uniqueIds hu work.1.1 eq
    change Action.attemptFill r.hole.id ∈ actions c t at h
    simp [actions,LifecycleClick.menu] at h
    grind [canFill,parentBack]

namespace Cases
open Nested hiding parts written start

def impossible (i : String) : HoleObservation :=
  {evidence .recordedMismatch with holeId := i,artifactRevision := "later"}

/-- With no incoming dependencies only an open part can leave. -/
theorem leafOnly (s : SavedOn V) (p : Proposal V) (i : String)
    (noneIn : ∀ j, ¬ depends s j i) : gone s p i ↔ leaves s p i := by
  refine ⟨?_,fun h => ⟨_,h,.refl⟩⟩
  rintro ⟨j,h,path⟩
  cases path with
  | refl => exact h
  | tail _ edge => exact (noneIn _ edge).elim

namespace DeliveryOnly
def start4 : Ledger Four :=
  let s := fresh LifecycleStart.Example.single (0 : Four)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => {0,1}, stated := ⟨{2},fun _ _ => "given"⟩}}⟩
def record4 : Entry Four := ⟨start4.saved,outer4,true,outer4.parts.map Part.posterior⟩
theorem allowed : accepts start4 outer4 := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start4,outer4],rfl⟩ (by simp [namesPresent,start4,root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start4,root,Example.whole,LifecycleStart.row],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [outer4,before,root,Example.whole,a4,b4]
  · simp [outer4,start4,used,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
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
        simp [start4,root,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [outer4,a4,b4,root,Example.whole,LifecycleStart.row]
    · simp [Example.pattern]
  · simp [outer4,a4,b4,BuiltOK]
  · simp [outer4,root,Example.whole,LifecycleStart.row]
  · simp [outer4,a4,b4]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,start4,outer4,root,Example.whole,
      a4,b4,LifecycleStart.row,fresh,spareNames]
    decide +kernel
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer4,voteOK,observedBy,a4,b4,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer4,a4,b4,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
def save := (split start4 outer4).saved
def once := apply view4 save (.attemptFill a4.id) (pass4 a4)
theorem before4 (allowed : accepts start4 outer4) : once.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4] ∧
    once.mission.wantOf "initial" = {0,1} ∧ once.mission.wantOf "A" = {0,1,2} ∧
    once.mission.wantOf "B" = {3} ∧ once.mission.stated.holds = {2} ∧
    once.splits = [record4] ∧ once.trail = [.fill a4.statement
    {evidence .passingWitness with holeId := a4.id,artifactRevision := "fill"} (1/2) (9/10)] := by
  have splitRows : save.mission = (install start4.saved outer4).mission := by
    apply splitOpen _ _ allowed _ (by simp [Ledger.splits,start4,fresh])
    intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h b4 (by simp [outer4])
    simp [install,replace,start4,outer4,root,Example.whole,LifecycleStart.row] at hr
    rcases hr with rfl|rfl
    · contradiction
    · simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,install,
        replace,start4,fresh,outer4,goals,child,a4,b4,root,Example.whole,LifecycleStart.row] at ready
  have es : save.splits = [record4] := by
    rw [save,← show (split start4 outer4).splits = (split start4 outer4).saved.splits from rfl,splitEntries,decide_eq_true allowed]
    rfl
  have log : save.trail = [] := by rw [save,split,if_pos allowed,restoreTrail]; rfl
  have table : save.mission.rows = [child outer4 a4,child outer4 b4] := by rw [splitRows]; rfl
  have ab : save.mission.wantOf "A" = {0,1,2} ∧ save.mission.wantOf "B" = {3} ∧
      save.mission.wantOf "initial" = {0,1} ∧ save.mission.stated.holds = {2} := by
    rw [splitRows]; exact ⟨rfl,rfl,rfl,rfl⟩
  have freshPass : ¬ repeatedRevision save "A" {evidence .passingWitness with holeId := "A",artifactRevision := "fill"} := by
    simp [repeatedRevision,es,record4,outer4,a4,b4,Example.reading,evidence,LifecycleTurn.Examples.obs]
  have ok : canFill save (child outer4 a4) a4.id := by
    simp [canFill,Available,waitingNeed,table,child,outer4,a4,b4,root,Example.whole,LifecycleStart.row]
  have row : save.mission.rows.find? (fun r => r.hole.id == a4.id) = some (child outer4 a4) := by rw [table];rfl
  let passEntry := EntryOn.fill (V := Four) a4.statement {evidence .passingWitness with holeId := a4.id,artifactRevision := "fill"} (1/2) (9/10)
  have w : once = restoreCompleted (writeFill save (filled4 outer4 a4 (9/10)) passEntry) := by
    simp only [once,apply,pass4,ordinaryVerdict,ordinaryAudit,and_true]
    rw [if_neg (fun h => freshPass (h.2.resolve_right (by simp [log]))),row]
    dsimp only
    rw [if_pos (by simp [ok,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,assumedEmpty _ (child outer4 a4) rfl]; exact ⟨rfl,rfl⟩)]
    simp [passEntry,filled4,child,outer4,a4,b4,fill,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
    norm_num
  have openRow : ¬ complete (writeFill save (filled4 outer4 a4 (9/10)) passEntry) outer4 := by
    intro h
    obtain ⟨r,hr,eq,_,ready⟩ := h b4 (by simp [outer4])
    simp [writeFill,table,outer4,a4,b4,child,filled4,fill] at hr
    rcases hr with rfl|rfl
    · contradiction
    · simp [settled,writeFill,table,ab,child,outer4,a4,b4,filled4,fill,
        LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff] at ready
      rcases ready with h | ⟨other,inside,hf,found⟩
      · have f := LifecyclePlanBoundary.creditFilled _ _ h
        simp [Filled] at f
      · rcases inside.1 with rfl | rfl
        · simp [ab] at found
        · simp at hf
  rw [w,restoreCompleted,show (writeFill save (filled4 outer4 a4 (9/10)) passEntry).splits = _ from es]
  simp only [List.foldr_cons,List.foldr_nil,show record4.accepted = true from rfl,show record4.proposal = outer4 from rfl,if_true,restored,if_neg (not_and_of_not_left _ openRow)]
  exact ⟨by rw [writeFill,table];rfl,ab.2.2.1,ab.1,ab.2.1,ab.2.2.2,es,by rw [writeFill,log];rfl⟩

theorem deliveryOnly :
    delivered (write once record4 (impossible "B")).1 = true ∧
    prior (write once record4 (impossible "B")).1 (.attemptFill "initial") = 9/20 := by
  have shape := before4 allowed
  have openB : ¬settled once (child outer4 b4) := by
    simp [settled,shape.1,shape.2.2.1,shape.2.2.2.1,shape.2.2.2.2.1,child,outer4,root,Example.whole,LifecycleStart.row,a4,b4,filled4,fill,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
  have active : openPart once record4 "B" := ⟨b4,by simp [record4,outer4],rfl,_,by rw [shape.1];simp,rfl,rfl,openB⟩
  have ok : refusal once record4 (impossible "B") = none := by
    simp only [refusal,show (impossible "B").holeId = "B" from rfl,active,not_true_eq_false,if_false]
    simp [standing,shape.1,shape.2.2.2.2.2.1,shape.2.2.2.2.2.2,record4,absent,outer4,root,Example.whole,LifecycleStart.row,a4,b4,filled4,fill,child,
      impossible,JudgeIndependent,usedReading,repeatedRevision,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  have leaf (i : String) : gone once outer4 i ↔ leaves once outer4 i := by
    apply leafOnly
    intro j
    simp [depends,shape.1,shape.2.2.2.2.2.2,filled4,fill,child,a4,b4,Filled,basis,lastPass,evidence,LifecycleTurn.Examples.obs]
  have both : gone once outer4 "B" ∧ ¬gone once outer4 "A" := by
    rw [leaf,leaf]
    simp [leaves,shape.1,outer4,a4,b4,child,filled4,fill,Filled]
  rw [write,ok]
  have table : (returned once outer4).mission.rows = [parentBack once outer4,filled4 outer4 a4 (9/10)] := by
    simp [returned,shape.1,retained,revise,both,show outer4.parts.map Part.id = ["A","B"] from rfl,
      show (filled4 outer4 a4 (9/10)).hole.id = "A" from rfl,show (child outer4 b4).hole.id = "B" from rfl]
  change delivered (returned once outer4) = true ∧ prior (returned once outer4) _ = _
  have done : settled (returned once outer4) (filled4 outer4 a4 (9/10)) :=
    filledDone _ _ (by simp [filled4,fill,Filled,child,a4]) (by simp [filled4,fill,child,outer4,a4,root,Example.whole,LifecycleStart.row])
  have parent : settled (returned once outer4) (parentBack once outer4) := by
    apply Or.inr
    change (once.mission.wantOf "initial").Nonempty ∧ once.mission.wantOf "initial" ⊆ _
    rw [shape.2.1]
    refine ⟨by simp,fun v hv => LifecycleFirstFit.factsHeld.mpr (.inr ⟨filled4 outer4 a4 (9/10),by rw [table];simp,
      (LifecyclePlanBoundary.freeCredit _ _ rfl).mpr (by simp [filled4,fill,Filled,child,a4]),?_⟩)⟩
    change v ∈ once.mission.wantOf "A"
    rw [shape.2.2.1]
    simp at hv ⊢
    tauto
  constructor
  · simp [delivered,table,done,parent]
  · rw [show "initial" = outer4.parent.hole.id from rfl,priorBack]
    norm_num [belief,outer4,prior,shape.1,show ("A" == "B") = false from rfl,filled4,fill,child,a4,b4,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
end DeliveryOnly

namespace Counterexample
@[local simp] theorem rootFree : root.needs = some [] := rfl
@[local simp] theorem rowFree : (LifecycleStart.row LifecycleStart.Example.single).needs = some [] := rfl

def c4 : Row := {root with hole := {root.hole with id := "C", typing := .typed "C"},needs := some ["initial"], belief := some (1/2)}
def start4 : Ledger Four :=
  let s := fresh LifecycleStart.Example.single (0 : Four)
  ⟨{s with mission := {s.mission with rows := [root,c4], wantOf := fun i => if i = "C" then {0,3} else {0,1}}}⟩
theorem allowed4 : accepts start4 outer4 := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start4,outer4],rfl⟩ (by simp [namesPresent,start4,c4,root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start4,c4,root,Example.whole,LifecycleStart.row],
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
        exact (by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [Filled] at f)
    · intro v _
      fin_cases v <;> simp [outer4,a4,b4,root,Example.whole,LifecycleStart.row]
    · simp [Example.pattern]
  · simp [outer4,a4,b4,BuiltOK]
  · simp [outer4,root,Example.whole,LifecycleStart.row]
  · simp [outer4,a4,b4]
  · simp [namesOK,reservedNames,newNames,partFactsOf,rowFacts,start4,outer4,root,Example.whole,
      a4,b4,c4,LifecycleStart.row,fresh,spareNames]
    decide +kernel
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer4,voteOK,observedBy,a4,b4,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer4,a4,b4,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
def parts := (split start4 outer4).saved
def once := apply view4 parts (.attemptFill a4.id) (pass4 a4)
def routedC := route outer4 c4

@[local simp] theorem partsEntries : parts.splits =
    [⟨start4.saved,outer4,true,outer4.parts.map Part.posterior⟩] := by
  rw [parts,← show (split start4 outer4).splits = (split start4 outer4).saved.splits from rfl,splitEntries,decide_eq_true allowed4]
  rfl

@[local simp] theorem clean4 (s : SavedOn Four) (i : String) (o : HoleObservation)
    (fresh : o.artifactRevision = "fill") (known : s.splits = parts.splits) :
    ¬ repeatedRevision s i o := by
  simp [repeatedRevision,known,outer4,a4,b4,Example.reading,evidence,LifecycleTurn.Examples.obs,fresh]

@[local simp] theorem onceEntries : once.splits = parts.splits := applySplits _ _ (.attemptFill "A") _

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

theorem goals4 : parts.mission.wantOf root.hole.id = {0,1} ∧ parts.mission.wantOf "A" = {0,1,2} ∧
    parts.mission.wantOf "B" = {3} ∧ parts.mission.stated.holds = ∅ ∧ parts.mission.wantOf "C" = {0,3} := by
  rw [fourMission]
  simp [install,goals,start4,outer4,a4,b4,root,Example.whole,LifecycleStart.row,fresh]

theorem afterFill : once.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4,routedC] := by
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,restoreCompleted,restored,complete,settled,goals4,
    JudgeIndependent,evidence,LifecycleTurn.Examples.obs,Part.posterior,Example.reading,update,provisional,LifecycleTurn.Examples.instrument]
  norm_num [routedC,route,c4]
  simp [absent,goals4,root,Example.whole,LifecycleStart.row,Filled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Finset.subset_iff]

theorem goalsAfter : once.mission.wantOf root.hole.id = {0,1} ∧ once.mission.wantOf "A" = {0,1,2} ∧
    once.mission.wantOf "B" = {3} ∧ once.mission.stated.holds = ∅ ∧ once.mission.wantOf "C" = {0,3} := by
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


def afterC := apply view4 once (.attemptFill "C")
  (.fill "C" {evidence .passingWitness with holeId := "C",artifactRevision := "fill"} ["B"])
def keptC := {routedC with hole := {routedC.hole with typing := .filled "C"},belief := some (9/10)}
def record : Entry Four := ⟨start4.saved,outer4,true,outer4.parts.map Part.posterior⟩

theorem assumedB : assumed once routedC = ["B"] := by
  have g := goalsAfter
  simp [assumed,met,settled,afterFill,routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,
    a4,b4,child,filled4,fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,g]
  norm_num [beats,prior,afterFill,List.find?_cons,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,filled4,fill,child,outer4,a4,b4,Part.posterior,Example.reading,evidence,
    update,provisional,LifecycleTurn.Examples.instrument]

theorem noC (t : SavedOn Four) (rows : t.mission.rows =
    [filled4 outer4 a4 (9/10),child outer4 b4,keptC]) (ag : t.mission.wantOf "A" = {0,1,2})
    (bg : t.mission.wantOf "B" = {3}) (st : t.mission.stated.holds = ∅) :
    ¬ settled t (child outer4 b4) := by
  have blocked : ¬ LifecyclePlanBoundary.credited t.mission keptC := by
    intro credit
    refine (credit (fun r => r ≠ keptC ∧ r ≠ child outer4 b4) ?_).1 rfl
    intro r f need
    by_cases eq : r = keptC
    · subst r
      have h := need "B" (by simp [keptC,routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,a4,b4])
      simp [rows,keptC,filled4,fill,child,outer4,a4,b4,routedC,route,c4,root,Example.whole,
        LifecycleStart.row,ag,bg,st] at h
    · exact ⟨eq,fun same => by subst r; simp [Filled,child,b4] at f⟩
  rintro (credit|⟨_,sub⟩)
  · have f := LifecyclePlanBoundary.creditFilled _ _ credit
    simp [Filled,child,b4] at f
  · have h := LifecycleFirstFit.factsHeld.mp (sub (show (3:Four) ∈ t.mission.wantOf "B" by simp [bg]))
    rcases h with stated|⟨r,hr,c,w⟩
    · simp [st] at stated
    rw [rows] at hr
    simp at hr
    rcases hr with rfl|rfl|rfl
    · change (3:Four) ∈ t.mission.wantOf "A" at w
      simp [ag] at w
    · have f := LifecyclePlanBoundary.creditFilled _ _ c
      simp [Filled,child,b4] at f
    · exact blocked c

theorem outsideFill : afterC.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4,keptC] ∧
    afterC.trail = once.trail ++ [.fill "C" {evidence .passingWitness with holeId := "C",artifactRevision := "fill"}
      (1/2) (9/10) ["B"]] ∧ afterC.splits = [record] ∧ afterC.mission.wantOf = once.mission.wantOf ∧
    afterC.mission.stated.holds = ∅ := by
  have ok : canFill once routedC "C" := by
    refine ⟨⟨by simp [afterFill],rfl⟩,by decide,rfl,⟨"C",rfl⟩,?_⟩
    rintro ⟨i,hi,fail,na⟩
    rw [assumedB] at na
    simp [routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,a4,b4] at hi
    rcases hi with rfl|rfl
    · refine fail ⟨filled4 outer4 a4 (9/10),by simp [afterFill],rfl,filledDone _ _ ⟨rfl,"A",rfl⟩ ?_⟩
      simp [filled4,child,outer4,root,Example.whole,LifecycleStart.row,a4,fill]
    · exact na (by simp)
  have f : once.mission.rows.find? (fun r => r.hole.id == "C") = some routedC := by rw [afterFill];rfl
  have result : afterC = restoreCompleted (writeFill once keptC
      (.fill "C" {evidence .passingWitness with holeId := "C",artifactRevision := "fill"} (1/2) (9/10) ["B"])) := by
    simp only [afterC,apply,f,ok,assumedB,ordinaryVerdict,ordinaryAudit,and_true]
    simp [JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,
      routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,a4,b4,keptC,update,LifecycleTurn.Examples.instrument]
    norm_num
  have no : ¬ complete (writeFill once keptC
      (.fill "C" {evidence .passingWitness with holeId := "C",artifactRevision := "fill"} (1/2) (9/10) ["B"])) outer4 := by
    intro h
    let t := writeFill once keptC
      (.fill "C" {evidence .passingWitness with holeId := "C",artifactRevision := "fill"} (1/2) (9/10) ["B"])
    have tr : t.mission.rows = [filled4 outer4 a4 (9/10),child outer4 b4,keptC] := by
      unfold t
      rw [writeFill,afterFill];rfl
    obtain ⟨r,hr,id,_,ready⟩ := h b4 (by simp [outer4])
    change r ∈ t.mission.rows at hr
    rw [tr] at hr
    simp at hr
    rcases hr with rfl|rfl|rfl
    · contradiction
    · exact noC t tr goalsAfter.2.1 goalsAfter.2.2.1 goalsAfter.2.2.2.1 ready
    · contradiction
  rw [result,restoreCompleted,show (writeFill once keptC _).splits = _ from onceEntries.trans partsEntries]
  simp only [List.foldr_cons,List.foldr_nil,if_true,restored,if_neg (not_and_of_not_left _ no)]
  exact ⟨by rw [writeFill,afterFill]; rfl,rfl,onceEntries.trans partsEntries,rfl,goalsAfter.2.2.2.1⟩


theorem withdrawn : let w := write afterC record (impossible "B")
    w.2.reason = none ∧ w.2.stayed = ["A"] ∧ w.2.removed = ["B"] ∧
    w.2.withdrawn = [(keptC,[("B",{3})])] ∧
    w.1.mission.rows = [parentBack afterC outer4,filled4 outer4 a4 (9/10),c4] ∧
    prior w.1 (.attemptFill "initial") = 9/20 ∧ ¬ LifecyclePlanBoundary.credited w.1.mission c4 := by
  have g : afterC.mission.wantOf "B" = {3} := by rw [outsideFill.2.2.2.1]; exact goalsAfter.2.2.1
  have miss : missingFrom afterC keptC "B" = {3} := by
    simp [missingFrom,outsideFill.1,outsideFill.2.2.2.2,g,outsideFill.2.2.2.1,goalsAfter.2.1,
      keptC,routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,filled4,fill,child,
      a4,b4,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled]
  have source : basis afterC keptC = (some (1/2),["B"]) := by
    simp [basis,lastPass,outsideFill.2.1,keptC,routedC,route,c4,evidence,LifecycleTurn.Examples.obs]
  have bad : gone afterC outer4 "B" :=
    ⟨"B",by simp [leaves,outsideFill.1,outer4,a4,b4,child,filled4,fill,keptC,routedC,route,c4,Filled],.refl⟩
  have drop : gone afterC outer4 "C" :=
    propagates _ _ bad ⟨keptC,by rw [outsideFill.1]; simp,rfl,⟨rfl,"C",rfl⟩,by simp [source],by simp [miss]⟩
  have keep : ¬ gone afterC outer4 "A" := by
    rintro ⟨j,h,path⟩
    cases path with
    | refl => exact h.2 ⟨filled4 outer4 a4 (9/10),by rw [outsideFill.1]; simp,rfl,⟨rfl,"A",rfl⟩⟩
    | tail _ edge =>
      simp [depends,outsideFill.1,filled4,fill,child,a4,b4,keptC,routedC,route,c4,Filled,
        basis,lastPass,outsideFill.2.1,onceHistory,evidence,LifecycleTurn.Examples.obs] at edge
  have ok : refusal afterC record (impossible "B") = none := by
    have openB : ¬ settled afterC (child outer4 b4) :=
      noC afterC outsideFill.1 (by rw [outsideFill.2.2.2.1];exact goalsAfter.2.1) g outsideFill.2.2.2.2
    have part : openPart afterC record "B" :=
      ⟨b4,by simp [record,outer4],rfl,_,by rw [outsideFill.1]; simp,rfl,rfl,openB⟩
    unfold refusal
    simp only [show (impossible "B").holeId = "B" from rfl,part,not_true_eq_false,if_false]
    simp [standing,outsideFill.2.2.1,record,absent,outsideFill.1,outer4,root,Example.whole,
      LifecycleStart.row,a4,b4,filled4,fill,child,keptC,routedC,route,c4,impossible,JudgeIndependent,
      usedReading,repeatedRevision,outsideFill.2.1,onceHistory,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
    rintro _ _ _ _ _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp
  have results : (returned afterC outer4).mission.rows =
      [parentBack afterC outer4,filled4 outer4 a4 (9/10),c4] := by
    simp only [returned,outsideFill.1,retained,List.filter_cons,List.filter_nil]
    simp [show (filled4 outer4 a4 (9/10)).hole.id = "A" from rfl,show (child outer4 b4).hole.id = "B" from rfl,
      show keptC.hole.id = "C" from rfl,bad,keep,drop,show outer4.parts.map Part.id = ["A","B"] from rfl,revise,source]
    norm_num [back,keptC,routedC,route,c4,outer4,a4,b4,claim,root,Example.whole,LifecycleStart.row]
    decide
  rw [write,ok]
  refine ⟨rfl,?_,?_,?_,results,?_,fun h => ?_⟩
  · simp [show record.proposal = outer4 from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,keep,bad]
  · simp [show record.proposal = outer4 from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,keep,bad]
  · simp [show record.proposal = outer4 from rfl,outsideFill.1,causes,source,miss,keep,bad,
      show (filled4 outer4 a4 (9/10)).hole.id = "A" from rfl]
    simp [Filled,child,b4,keptC,routedC,route,c4,drop,root,Example.whole,LifecycleStart.row]
  · change prior (returned afterC outer4) _ = _
    rw [prior,results]
    norm_num [parentBack,belief,prior,outsideFill.1,List.find?_cons,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,outer4,a4,b4,child,filled4,fill,root,Example.whole,
      LifecycleStart.row,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · have f := LifecyclePlanBoundary.creditFilled _ _ h
    simp [Filled,c4] at f

end Counterexample


def innerEntry : Entry F := ⟨one.saved,Nested.inner,true,[x.posterior,y.posterior]⟩
def outerEntry : Entry F := ⟨Nested.start.saved,outer,true,[a.posterior,b.posterior]⟩
def innerBack := (write two.saved innerEntry (impossible "Y")).1

theorem nested : (write two.saved innerEntry (impossible "Y")).2.reason = none ∧
    innerBack.mission.rows = [parentBack two.saved Nested.inner,child outer b] ∧
    ¬ settled innerBack (parentBack two.saved Nested.inner) ∧ ¬ complete innerBack outer ∧
    prior innerBack (.attemptFill "A") = 243/266 ∧ restoreCompleted innerBack = innerBack := by
  have ok : refusal two.saved innerEntry (impossible "Y") = none := by
    have openY : ¬ settled two.saved (child Nested.inner y) := by
      simp [settled,rows,child,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    have active : openPart two.saved innerEntry "Y" :=
      ⟨y,by simp [innerEntry,Nested.inner,plan],rfl,_,by rw [rows.1]; simp,rfl,rfl,openY⟩
    unfold refusal
    simp only [show (impossible "Y").holeId = "Y" from rfl,active,not_true_eq_false,if_false]
    simp [standing,entries,innerEntry,absent,rows,Nested.inner,outer,plan,x,y,a,b,part,child,
      impossible,JudgeIndependent,usedReading,repeatedRevision,twoHistory,evidence,
      Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  have miss (i : String) : gone two.saved Nested.inner i ↔ leaves two.saved Nested.inner i := by
    apply leafOnly
    intro j
    simp [depends,rows,child,Nested.inner,outer,plan,x,y,a,b,part,Filled]
  have both : gone two.saved Nested.inner "X" ∧ gone two.saved Nested.inner "Y" ∧ ¬gone two.saved Nested.inner "B" := by
    rw [miss,miss,miss]
    simp [leaves,rows,child,Nested.inner,outer,plan,x,y,a,b,part,Filled]
  have table : innerBack.mission.rows = [parentBack two.saved Nested.inner,child outer b] := by
    rw [innerBack,write,ok]
    simp [returned,show innerEntry.proposal = Nested.inner from rfl,rows.1,retained,revise,both,
      show Nested.inner.parts.map Part.id = ["X","Y"] from rfl,show (child Nested.inner x).hole.id = "X" from rfl,
      show (child Nested.inner y).hole.id = "Y" from rfl,show (child outer b).hole.id = "B" from rfl]
    rfl
  have idle : ¬ settled innerBack (parentBack two.saved Nested.inner) := by
    have goal : innerBack.mission.wantOf "A" = {0,1} := by rw [innerBack,write,ok]; exact extraGoals.1
    have st : innerBack.mission.stated.holds = ∅ := by rw [innerBack,write,ok]; exact rows.2.2.2.2
    simp [settled,table,goal,st,parentBack,Nested.inner,outer,plan,child,a,b,part,root,Example.whole,LifecycleStart.row,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    exact ⟨1,by decide⟩
  have undone : ¬ complete innerBack outer := by
    intro h
    obtain ⟨r,hr,id,_,ready⟩ := h a (by simp [outer,plan])
    rw [table] at hr
    simp at hr
    rcases hr with rfl|rfl
    · exact idle ready
    · contradiction
  refine ⟨by rw [write,ok],table,idle,undone,?_,?_⟩
  · rw [prior,table]
    norm_num [parentBack,belief,prior,rows,List.find?_cons,show ("X" == "Y") = false from rfl,show ("Y" == "Y") = true from rfl,Nested.inner,outer,plan,child,x,y,a,b,part,Part.posterior,
      Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · have eq : innerBack = returned two.saved Nested.inner := by rw [innerBack,write,ok]; rfl
    rw [eq]
    change restoreCompleted (returned two.saved innerEntry.proposal) = _
    rw [restoredAgain two.saved innerEntry [outerEntry] entries]
    simp [show outerEntry.proposal = outer from rfl,show outerEntry.accepted = true from rfl,show innerEntry.proposal = Nested.inner from rfl,restored,← eq,undone]


namespace Lemma
open Example.LemmaStep

def entry : Entry Bool := ⟨Example.LemmaStep.start.saved,Example.LemmaStep.proposal,true,[Example.b.posterior,final.posterior]⟩
def firstDone := apply Example.library Example.LemmaStep.parts (.attemptFill "B") (Example.pass Example.b)

theorem initialTable : Example.LemmaStep.parts.trail = [] ∧ firstDone.mission.rows = [filledLemma,stepRow] ∧
    firstDone.splits = [entry] ∧ firstDone.trail = [.fill Example.b.statement
      {evidence .passingWitness with holeId := Example.b.id, artifactRevision := "fill"} (1/2) (9/10)] ∧
    firstDone.mission.wantOf = Example.LemmaStep.parts.mission.wantOf ∧ firstDone.mission.stated.holds = ∅ := by
  have log : Example.LemmaStep.parts.trail = [] := by rw [Example.LemmaStep.parts,split,if_pos valid,restoreTrail]; rfl
  have fresh : ¬ repeatedRevision Example.LemmaStep.parts "B" {evidence .passingWitness with holeId := "B",artifactRevision := "fill"} := by
    simp [repeatedRevision,table.2.2.2.2,Example.LemmaStep.proposal,final,Example.a,Example.b,Example.reading,evidence,LifecycleTurn.Examples.obs]
  have ok : canFill Example.LemmaStep.parts lemmaRow "B" := by
    simp [canFill,Available,waitingNeed,table.1,lemmaRow,child,Example.LemmaStep.proposal,Example.b,Example.whole,LifecycleStart.row]
  have row : Example.LemmaStep.parts.mission.rows.find? (fun r => r.hole.id == "B") = some lemmaRow := by rw [table.1]; rfl
  have work : firstDone = restoreCompleted (writeFill Example.LemmaStep.parts filledLemma
      (.fill Example.b.statement {evidence .passingWitness with holeId := Example.b.id,artifactRevision := "fill"} (1/2) (9/10))) := by
    simp only [firstDone,apply,Example.pass,ordinaryVerdict,ordinaryAudit,and_true]
    rw [if_neg (fun h => fresh (h.2.resolve_right (by simp [log]))),row]
    dsimp only
    rw [if_pos (by simp [ok,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,assumedEmpty _ lemmaRow rfl]; exact ⟨rfl,rfl,rfl⟩)]
    simp [filledLemma,lemmaRow,child,Example.LemmaStep.proposal,Example.b,fill,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
    norm_num
  have openStep : ¬ complete (writeFill Example.LemmaStep.parts filledLemma
      (.fill Example.b.statement {evidence .passingWitness with holeId := Example.b.id,artifactRevision := "fill"} (1/2) (9/10))) Example.LemmaStep.proposal := by
    simp [complete,writeFill,table.1,table.2.1,table.2.2.1,table.2.2.2.1,child,Example.LemmaStep.proposal,final,Example.a,Example.b,filledLemma,
      lemmaRow,fill,settled,Example.whole,LifecycleStart.row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [Filled] at f
  rw [work,restoreCompleted,show (writeFill Example.LemmaStep.parts filledLemma _).splits = _ from table.2.2.2.2]
  simp only [List.foldr_cons,List.foldr_nil,if_true,restored,if_neg (not_and_of_not_left _ openStep)]
  exact ⟨log,by rw [writeFill,table.1]; rfl,table.2.2.2.2,by rw [writeFill,log]; rfl,rfl,table.2.2.2.1⟩

theorem lemmaRefuted : let w := write Example.LemmaStep.parts entry (impossible "B")
    w.2.reason = none ∧ w.2.removed = ["B","A"] ∧ w.2.withdrawn = [] ∧
    w.1.mission.rows = [parentBack Example.LemmaStep.parts Example.LemmaStep.proposal] ∧ finish w.1 = ∅ := by
  have no : ¬ settled Example.LemmaStep.parts lemmaRow := by
    simp [settled,table.1,table.2.1,table.2.2.1,table.2.2.2.1,lemmaRow,child,Example.LemmaStep.proposal,final,Example.a,Example.b,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,Example.whole,LifecycleStart.row]
  have active : openPart Example.LemmaStep.parts entry "B" := ⟨Example.b,by simp [entry,Example.LemmaStep.proposal],rfl,lemmaRow,by rw [table.1];simp [lemmaRow],rfl,rfl,no⟩
  have ok : refusal Example.LemmaStep.parts entry (impossible "B") = none := by
    unfold refusal
    simp only [show (impossible "B").holeId = "B" from rfl,active,not_true_eq_false,if_false]
    simp [standing,table.2.2.2.2,entry,absent,table.1,Example.LemmaStep.proposal,final,Example.a,Example.b,child,impossible,
      JudgeIndependent,usedReading,repeatedRevision,initialTable.1,evidence,Example.ballot,Example.reading,
      LifecycleTurn.Examples.obs,provisional,Example.whole,LifecycleStart.row]
  have leave (i : String) : gone Example.LemmaStep.parts Example.LemmaStep.proposal i ↔ leaves Example.LemmaStep.parts Example.LemmaStep.proposal i := by
    apply leafOnly
    intro j
    simp [depends,table.1,child,Example.LemmaStep.proposal,final,Example.a,Example.b,Filled]
  have both : gone Example.LemmaStep.parts Example.LemmaStep.proposal "A" ∧ gone Example.LemmaStep.parts Example.LemmaStep.proposal "B" := by
    rw [leave,leave]
    simp [leaves,table.1,Example.LemmaStep.proposal,child,final,Example.a,Example.b,Filled]
  rw [write,ok]
  simp [show entry.proposal = Example.LemmaStep.proposal from rfl,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,returned,table.1,retained,both,child,final,Example.a,Example.b,Filled,
    finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,parentBack]
  ext v
  simp [held,Filled,table.2.2.2.1]

theorem assumedRefuted : let w := write early entry (impossible "B")
    w.2.reason = none ∧ w.2.removed = ["B","A"] ∧ w.2.withdrawn = [(filledStep,[("B",{false})])] ∧
    w.1.mission.rows = [parentBack early Example.LemmaStep.proposal] ∧ finish w.1 = ∅ := by
  have rs : early.mission.rows = [lemmaRow,filledStep] := waiting.1 ▸ pendingRows.1
  have log : early.splits = [entry] := by rw [waiting.1]; exact table.2.2.2.2
  have no : ¬ settled early lemmaRow := by
    rintro (credit|⟨_,sub⟩)
    · have f := LifecyclePlanBoundary.creditFilled _ _ credit
      simp [Filled,lemmaRow,child,Example.b] at f
    · change early.mission.wantOf "B" ⊆ finish early at sub
      rw [withAssumption.2.1,waiting.1,show Example.LemmaStep.written.mission.wantOf "B" = {false} from table.2.1] at sub
      simp at sub
  have active : openPart early entry "B" := ⟨Example.b,by simp [entry,Example.LemmaStep.proposal],rfl,_,by rw [rs];simp,rfl,rfl,no⟩
  have ok : refusal early entry (impossible "B") = none := by
    unfold refusal
    simp only [show (impossible "B").holeId = "B" from rfl,active,not_true_eq_false,if_false]
    simp [standing,log,entry,absent,rs,Example.LemmaStep.proposal,final,Example.a,Example.b,child,impossible,JudgeIndependent,
      usedReading,repeatedRevision,withAssumption.1,initialTable.1,evidence,Example.ballot,Example.reading,
      LifecycleTurn.Examples.obs,provisional,Example.whole,LifecycleStart.row,lemmaRow,filledStep,stepRow,fill]
  have root : gone early Example.LemmaStep.proposal "B" :=
    ⟨"B",by simp [leaves,rs,Example.LemmaStep.proposal,final,Example.a,Example.b,lemmaRow,filledStep,stepRow,fill,child,Filled],.refl⟩
  have miss : missingFrom early filledStep "B" = {false} := by
    rw [waiting.1]
    simp [missingFrom,pendingRows.1,lemmaRow,filledStep,stepRow,child,final,Example.a,Example.b,fill,
      show Example.LemmaStep.written.mission.wantOf "B" = {false} from table.2.1,show Example.LemmaStep.written.mission.stated.holds = ∅ from table.2.2.2.1,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled]
  have basisA : basis early filledStep = (some (1/2),["B"]) := by
    simp [basis,lastPass,withAssumption.1,filledStep,stepRow,fill,child,final,Example.a,evidence,LifecycleTurn.Examples.obs]
  have goneA : gone early Example.LemmaStep.proposal "A" :=
    propagates _ _ root ⟨filledStep,by rw [rs]; simp,rfl,⟨rfl,_,rfl⟩,by simp [basisA],by simp [miss]⟩
  have st : early.mission.stated.holds = ∅ := by rw [waiting.1]; exact table.2.2.2.1
  rw [write,ok]
  simp [show entry.proposal = Example.LemmaStep.proposal from rfl,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,returned,rs,retained,root,goneA,
    show lemmaRow.hole.id = "B" from rfl,show filledStep.hole.id = "A" from rfl,
    show ¬Filled lemmaRow by simp [lemmaRow,child,Example.b,Filled],show Filled filledStep from ⟨rfl,_,rfl⟩,
    causes,basisA,miss,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,parentBack]
  ext v
  simp [held,Filled,st]

theorem stepRefuted : let w := write firstDone entry (impossible "A")
    w.2.reason = none ∧ w.2.stayed = ["B"] ∧ w.2.removed = ["A"] ∧
    w.1.mission.rows = [parentBack firstDone Example.LemmaStep.proposal,filledLemma] ∧ finish w.1 = {false} ∧
    Action.fitRow "initial" ∈ actions Example.library w.1 ∧ Action.attemptFill "initial" ∉ actions Example.library w.1 := by
  have rows := initialTable.2.1
  have st := initialTable.2.2.2.2.2
  have goal := initialTable.2.2.2.2.1
  have no : ¬ settled firstDone stepRow := by
    simp [settled,rows,goal,st,table.2.1,table.2.2.1,stepRow,filledLemma,lemmaRow,fill,child,Example.LemmaStep.proposal,
      final,Example.a,Example.b,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [Filled] at f
  have active : openPart firstDone entry "A" := ⟨final,by simp [entry,Example.LemmaStep.proposal],rfl,_,by rw [rows];simp,rfl,rfl,no⟩
  have ok : refusal firstDone entry (impossible "A") = none := by
    unfold refusal
    simp only [show (impossible "A").holeId = "A" from rfl,active,not_true_eq_false,if_false]
    simp [standing,initialTable.2.2.1,entry,absent,rows,Example.LemmaStep.proposal,final,Example.a,Example.b,child,impossible,
      JudgeIndependent,usedReading,repeatedRevision,initialTable.2.2.2.1,evidence,Example.ballot,Example.reading,
      LifecycleTurn.Examples.obs,provisional,Example.whole,LifecycleStart.row,lemmaRow,filledLemma,stepRow,fill]
  have leave (i : String) : gone firstDone Example.LemmaStep.proposal i ↔ leaves firstDone Example.LemmaStep.proposal i := by
    apply leafOnly
    intro j
    simp [depends,rows,child,Example.LemmaStep.proposal,final,Example.a,Example.b,Filled,filledLemma,lemmaRow,fill,stepRow,
      basis,lastPass,initialTable.2.2.2.1,evidence,LifecycleTurn.Examples.obs]
  have both : gone firstDone Example.LemmaStep.proposal "A" ∧ ¬gone firstDone Example.LemmaStep.proposal "B" := by
    rw [leave,leave]
    simp [leaves,rows,Example.LemmaStep.proposal,child,final,Example.a,Example.b,Filled,filledLemma,lemmaRow,fill,stepRow]
  have parentGoal : Example.LemmaStep.parts.mission.wantOf "initial" = {true} := by
    rw [Example.LemmaStep.parts,show (split Example.LemmaStep.start Example.LemmaStep.proposal).saved.mission.wantOf "initial" = _ from
      splitKeepsGoal valid "initial" (.inl (by simp [Example.LemmaStep.start,Example.whole,LifecycleStart.row]))]
    rfl
  have t : (returned firstDone Example.LemmaStep.proposal).mission.rows = [parentBack firstDone Example.LemmaStep.proposal,filledLemma] := by
    simp [returned,rows,retained,revise,both,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,
      show filledLemma.hole.id = "B" from rfl,show stepRow.hole.id = "A" from rfl]
  have facts : finish (returned firstDone Example.LemmaStep.proposal) = {false} := by
    ext v
    rw [finish,LifecycleFirstFit.factsHeld,t]
    rw [show (returned firstDone Example.LemmaStep.proposal).mission.stated.holds = ∅ from st,
      show (returned firstDone Example.LemmaStep.proposal).mission.wantOf = _ from goal]
    simp [parentBack,filledLemma,lemmaRow,fill,child,Example.LemmaStep.proposal,Example.b,Filled,table.2.1,Example.whole,LifecycleStart.row]
  have activeParent : ¬ settled (returned firstDone Example.LemmaStep.proposal) (parentBack firstDone Example.LemmaStep.proposal) := by
    rintro (credit|⟨_,sub⟩)
    · have h := LifecyclePlanBoundary.creditFilled _ _ credit
      simp [Filled,parentBack] at h
    · change firstDone.mission.wantOf "initial" ⊆ finish (returned firstDone Example.LemmaStep.proposal) at sub
      rw [facts,goal,parentGoal] at sub
      simp at sub
  let s := returned firstDone Example.LemmaStep.proposal
  let r := parentBack firstDone Example.LemmaStep.proposal
  have work : LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") :=
    ⟨⟨by rw [show s.mission.rows = _ from t]; exact List.mem_cons_self,rfl⟩,by simp [r,parentBack,Example.LemmaStep.proposal,Example.whole,LifecycleStart.row],rfl,rfl⟩
  have ids : UniqueIds s.mission.rows := by
    rw [show s.mission.rows = _ from t]
    simp [UniqueIds,parentBack,Example.LemmaStep.proposal,Example.whole,LifecycleStart.row,filledLemma,lemmaRow,child,Example.b,fill]
  have log : s.trail = firstDone.trail := rfl
  have can : Action.fitRow "initial" ∈ actions Example.library s := by
    apply ((offers Example.library s r work activeParent ids).2.2).mpr
    simp [fullInHand,log,initialTable.2.2.2.1,needsWrite]
  have noAttempt : Action.attemptFill "initial" ∉ actions Example.library s := by
    simp [actions,menu,show s.mission.rows = _ from t,canFill,parentBack,Example.LemmaStep.proposal,
      Example.whole,LifecycleStart.row,filledLemma,lemmaRow,child,Example.b,fill]
  rw [write,ok]
  simp only [show entry.proposal = Example.LemmaStep.proposal from rfl,facts,t]
  refine ⟨trivial,?_,?_,trivial,trivial,can,noAttempt⟩
  · simp [show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,both]
  · simp [show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,both]
end Lemma


namespace Again

def firstB := apply library one.saved (.attemptFill "B") (pass b)
def backA := (write firstB outerEntry (impossible "A")).1
def r := parentBack firstB outer
def keptB := filled outer b (9/10)
def newFit := Example.pattern r (0 : F) Finset.univ
def typed := {r with hole := {r.hole with typing := .typed "Combination"}}
def backTyped : Ledger F :=
  ⟨{backA with mission := {backA.mission with rows := [typed,keptB]}}⟩
def newX := part "X" {0} (29/40)
def newY := part "Y" {1,2} (18/29)
def next := plan typed [newX,newY] Finset.univ

theorem beforeB : firstB.mission.rows = [child outer a,keptB] ∧ firstB.splits = [outerEntry] ∧
    firstB.mission.wantOf = one.saved.mission.wantOf ∧ firstB.mission.stated.holds = ∅ ∧
    firstB.trail = [.fill b.statement {evidence .passingWitness with holeId := b.id,artifactRevision := "fill"}
      (1/2) (9/10)] := by
  have log : one.saved.trail = [] := by rw [one,split,if_pos first,restoreTrail]; rfl
  have es : one.saved.splits = [outerEntry] := by
    rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,splitEntries,decide_eq_true first]
    rfl
  have fresh : ¬ repeatedRevision one.saved "B" {evidence .passingWitness with holeId := "B",artifactRevision := "fill"} := by
    simp [repeatedRevision,es,outerEntry,outer,plan,a,b,part,Example.reading,evidence,LifecycleTurn.Examples.obs]
  have ok : canFill one.saved (child outer b) "B" := by
    simp [canFill,Available,waitingNeed,oneRows.1,child,outer,plan,a,b,part,root,Example.whole,LifecycleStart.row]
  have row : one.saved.mission.rows.find? (fun r => r.hole.id == "B") = some (child outer b) := by rw [oneRows.1];rfl
  have w : firstB = restoreCompleted (writeFill one.saved keptB
      (.fill b.statement {evidence .passingWitness with holeId := b.id,artifactRevision := "fill"} (1/2) (9/10))) := by
    simp only [firstB,apply,Nested.pass,ordinaryVerdict,ordinaryAudit,and_true]
    rw [if_neg (fun h => fresh (h.2.resolve_right (by simp [log]))),row]
    dsimp only
    rw [if_pos (by simp [ok,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,assumedEmpty _ (child outer b) rfl]; exact ⟨rfl,rfl,rfl⟩)]
    simp [keptB,filled,child,outer,plan,a,b,part,fill,Part.posterior,Example.reading,evidence,
      update,provisional,LifecycleTurn.Examples.instrument]
    norm_num
  have openRow : ¬ complete (writeFill one.saved keptB
      (.fill b.statement {evidence .passingWitness with holeId := b.id,artifactRevision := "fill"} (1/2) (9/10))) outer := by
    simp [complete,writeFill,oneRows.1,oneRows.2.1,oneRows.2.2,child,outer,plan,a,b,part,keptB,filled,fill,settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,
      show one.saved.mission.stated.holds = ∅ by rw [oneMission];rfl,root,Example.whole,LifecycleStart.row]
  rw [w,restoreCompleted,show (writeFill one.saved keptB _).splits = _ from es]
  simp only [List.foldr_cons,List.foldr_nil,show outerEntry.accepted = true from rfl,show outerEntry.proposal = outer from rfl,if_true,restored,if_neg (not_and_of_not_left _ openRow)]
  exact ⟨by rw [writeFill,oneRows.1];rfl,es,rfl,by change one.saved.mission.stated.holds = ∅; rw [oneMission];rfl,by rw [writeFill,log];rfl⟩

theorem reopens : backA.mission.rows = [r,keptB] ∧ backA.mission.wantOf "initial" = Finset.univ ∧
    backA.mission.wantOf "B" = {2} ∧ backA.mission.stated.holds = ∅ ∧
    backA.splits = [outerEntry] ∧ backA.trail = firstB.trail ∧ r.belief = some (9/20) ∧ finish backA = {2} := by
  have no : ¬ settled firstB (child outer a) := by
    simp [settled,beforeB.1,beforeB.2.2.1,beforeB.2.2.2.1,oneRows.2.1,oneRows.2.2,child,outer,plan,a,b,part,
      keptB,filled,fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [Filled] at f
  have active : openPart firstB outerEntry "A" := ⟨a,by simp [outerEntry,outer,plan],rfl,_,by rw [beforeB.1];simp,rfl,rfl,no⟩
  have ok : refusal firstB outerEntry (impossible "A") = none := by
    unfold refusal
    simp only [show (impossible "A").holeId = "A" from rfl,active,not_true_eq_false,if_false]
    simp [standing,beforeB.2.1,outerEntry,absent,beforeB.1,outer,plan,a,b,part,child,impossible,
      JudgeIndependent,usedReading,repeatedRevision,beforeB.2.2.2.2,evidence,Example.ballot,Example.reading,
      LifecycleTurn.Examples.obs,provisional,root,Example.whole,LifecycleStart.row,keptB,filled,fill]
  have leaf (i : String) : gone firstB outer i ↔ leaves firstB outer i := by
    apply leafOnly
    intro j
    simp [depends,beforeB.1,child,outer,plan,a,b,part,Filled,keptB,filled,fill,basis,lastPass,
      beforeB.2.2.2.2,evidence,LifecycleTurn.Examples.obs]
  have both : gone firstB outer "A" ∧ ¬gone firstB outer "B" := by
    rw [leaf,leaf]
    simp [leaves,beforeB.1,outer,plan,child,a,b,part,Filled,keptB,filled,fill]
  have table : backA.mission.rows = [r,keptB] := by
    rw [backA,write,ok]
    simp [returned,show outerEntry.proposal = outer from rfl,beforeB.1,retained,revise,both,
      show outer.parts.map Part.id = ["A","B"] from rfl,show (child outer a).hole.id = "A" from rfl,
      show keptB.hole.id = "B" from rfl]
    rfl
  have g : backA.mission.wantOf "initial" = Finset.univ := by
    rw [backA,write,ok]
    change firstB.mission.wantOf _ = _
    rw [beforeB.2.2.1,oneMission]
    rfl
  have bGoal : backA.mission.wantOf "B" = {2} := by rw [backA,write,ok]; exact beforeB.2.2.1 ▸ oneRows.2.2
  have st : backA.mission.stated.holds = ∅ := by rw [backA,write,ok]; exact beforeB.2.2.2.1
  refine ⟨table,g,bGoal,st,by rw [backA,write,ok]; exact beforeB.2.1,by rw [backA,write,ok];rfl,?_,?_⟩
  · norm_num [r,parentBack,belief,prior,beforeB.1,List.find?_cons,show ("A" == "B") = false from rfl,outer,plan,child,a,b,part,keptB,filled,fill,
      Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · ext v
    simp [finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,table,st,bGoal,
      r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,keptB,filled,child,b,part,fill]

theorem sharesAgain : shares (9/20) 2 = [29/40,18/29] := by
  have no : ¬ ∃ q : ℚ, 0 ≤ q ∧ q ^ 2 = 9/20 := by
    rintro ⟨q,h,e⟩
    apply irrational_sqrt_ofNat_iff.mpr (show ¬ IsSquare (5 : ℕ) by decide +kernel)
    refine ⟨10*q/3,?_⟩
    have eq : (q:ℝ)^2 = 9/20 := by simpa using congrArg (fun z : ℚ => (z:ℝ)) e
    push_cast
    rw [← Real.sqrt_sq (show 0 ≤ 10*(q:ℝ)/3 by positivity)]
    congr 1
    nlinarith
  rw [shares,if_neg (by decide),dif_neg no,if_neg (by norm_num)]
  norm_num [ratios,cut]

theorem typing : ∃ h : LifecycleFirstFit.EligibleIndex "Both" backA.mission
    (judgments backA.trail) (single newFit) (only newFit) r,
    (LifecycleFirstFit.write h (fun _ => "Combination") "new" .adequate).1 = backTyped.saved.mission := by
  have log : backA.trail = firstB.trail := reopens.2.2.2.2.2.1
  have held : (LifecycleFirstFit.facts backA.mission).holds = {2} := reopens.2.2.2.2.2.2.2
  have goal : backA.mission.wantOf "initial" = Finset.univ := reopens.2.1
  have h : LifecycleFirstFit.EligibleIndex "Both" backA.mission (judgments backA.trail)
      (single newFit) (only newFit) r := by
    refine ⟨by rw [reopens.1];simp,?_,rfl,?_,?_,?_,?_,?_⟩
    · intro t ht id
      rw [reopens.1] at ht
      simp at ht
      rcases ht with rfl|rfl
      · rfl
      · contradiction
    · refine ⟨rfl,by simp [r,parentBack,Filled],⟨rfl,rfl,?_,by decide,by decide,by decide⟩,
        rfl,?_,⟨⟨0,by simp [single,only,newFit,Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _; exact (by decide : 0 < 4 ∧ 4 ≤ "Both".utf8ByteSize)
      · rw [held,show r.hole.id = "initial" from rfl,goal]
        decide +kernel
    · intro q
      exact ⟨⟨by rw [reopens.1]; simp,rfl⟩,by decide,rfl,rfl⟩
    · rw [held]
      exact (by decide +kernel : ¬ (Finset.univ : Finset F) ⊆ {2})
    · simp [LifecycleFirstFit.openQuestion,log,beforeB.2.2.2.2,judgments]
    · intro t ht _ id
      rw [reopens.1] at ht
      simp at ht
      rcases ht with rfl|rfl
      · contradiction
      · rw [show keptB.hole.id = "B" from rfl,reopens.2.2.1]
        exact (by decide +kernel : (Finset.univ : Finset F) ≠ {2})
  refine ⟨h,?_⟩
  have same : Function.update backA.mission.wantOf "initial" Finset.univ = backA.mission.wantOf := by
    rw [← goal,Function.update_eq_self]
  simp only [LifecycleFirstFit.write,backTyped,reopens.1]
  change {backA.mission with rows := [typed,keptB],wantOf := Function.update backA.mission.wantOf "initial" Finset.univ} = _
  rw [same]

theorem secondSplit : accepts backTyped next := by
  have goals : backTyped.saved.mission.wantOf "initial" = Finset.univ := reopens.2.1
  have other : backTyped.saved.mission.wantOf "B" = {2} := reopens.2.2.1
  have log : backTyped.saved.trail = firstB.trail := reopens.2.2.2.2.2.1
  have es : backTyped.saved.splits = [outerEntry] := reopens.2.2.2.2.1
  have old : typed.belief = some (9/20) := reopens.2.2.2.2.2.2.1
  have no : ∀ i, ¬ ancestor backTyped i "initial" := by
    intro i h
    cases h with
    | single e => simp [es,Ledger.splits,outerEntry,outer,plan,a,b,part] at e
    | tail _ e => simp [es,Ledger.splits,outerEntry,outer,plan,a,b,part] at e
  apply Nested.ready
  · refine ⟨typedParent _ _ ⟨by simp [backTyped,next,plan],rfl⟩ (by simp [namesPresent,backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,keptB,filled,fill,child,b,part]),
      rfl,?_,by decide,by decide,by simp [backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,keptB,filled,fill,child,b,part],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · norm_num [next,plan,before,newX,newY,part,old]
    · simp only [show next.parent.hole.id = "initial" from rfl,no]
      simp [next,plan,newX,newY,part,used,Ledger.splits,reopens.2.2.2.2.1,reopens.2.2.2.2.2.1,beforeB.2.2.2.2,outerEntry,outer,a,b,
        backTyped,typed,r,parentBack,keptB,filled,fill,child,root,Example.whole,LifecycleStart.row,mentioned]
      norm_num
      simp [show backA.mission.wantOf "initial" = Finset.univ from goals,show backA.mission.wantOf "B" = {2} from other]
      decide +kernel
    · intro v _
      fin_cases v <;> simp [next,plan,newX,newY,part]
    · rw [show before next = 9/20 by norm_num [before,next,plan,newX,newY,part],
        show next.parts.length = 2 from rfl,sharesAgain]
      rfl
    · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [next,plan,typed,Filled]) ?_ ?_ goals rfl ?_
      · intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ backTyped.saved.mission.wantOf "initial" by simp [goals]))
        simp [backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,
          keptB,filled,fill,child,b,part,Filled] at h
        simp [reopens.2.2.2.1,reopens.2.2.1] at h
      · intro v _
        fin_cases v <;> simp [next,plan,newX,newY,part]
      · simp [log,beforeB.2.2.2.2]
    · simp [next,plan,newX,newY,part,BuiltOK]
    · simp [next,plan,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row]
    · simp [next,plan,newX,newY,part]
    · apply noSpare
      · simp [reservedNames,es,outerEntry,outer,plan,a,b,part,rowFacts,Nested.start,fresh]
      · simp [rowFacts,backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,
          keptB,filled,fill,child,b,part,reopens.2.1,next,plan,newX,newY]
        exact Finset.Subset.trans (Finset.subset_univ _) (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,next,plan,voteOK,observedBy,
      newX,newY,part,Example.ballot,Example.reading,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,next,plan,newX,newY,part,Example.reading,evidence]
  all_goals norm_num [before,next,plan,newX,newY,part]
end Again
end Cases
end
end DarkTower.WarMachine.LifecycleSplit.Refuted
