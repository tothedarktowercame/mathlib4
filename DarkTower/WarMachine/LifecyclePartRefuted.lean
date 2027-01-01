import DarkTower.WarMachine.LifecycleNestedSplit

/-! A later judgment on a part, separate from a failed fill. This write uses
the split entry, current rows and saved evidence. The click has yet to offer
it or append its record. As with credit, the facts are read from this mission.
A built part has no fill entry, so its needs stand for its assumptions.
The closure takes the least withdrawals, not a traversal of old dependencies.
The row write is local. retire marks the ended entries in their original positions.
The credit-or-wait proof requires present names and well-founded needs.
Cases.Small.cycle gives the obstruction on a supplied table. -/
namespace DarkTower.WarMachine.LifecycleSplit.Refuted
open LifecycleHole LifecycleHoleRows LifecycleTurn LifecycleClick LifecycleHoleContext
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def standing (s : SavedOn V) (e : Entry V) :=
  e ∈ s.splits ∧ e.active = true ∧ absent s e.proposal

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
      if e.active then e.proposal.parts.findSome? fun a =>
        if a.id = r.hole.id ∧ a.built.isSome then some a.posterior else none
      else none
    (built.orElse fun _ => r.belief, r.needs.getD [])

/-- Standing splits below this division. Follow only accepted entries with an
absent parent. The old entries themselves are kept for the next unit. -/
def below (s : SavedOn V) (p : Proposal V) (i : String) :=
  ∀ f : String → Prop, (∀ j ∈ p.parts.map Part.id, f j) →
    (∀ e, standing s e → f e.proposal.parent.hole.id → ∀ j ∈ e.proposal.parts.map Part.id, f j) → f i

def lower (s : SavedOn V) (p : Proposal V) :=
  s.splits.filter fun e => decide (standing s e ∧ below s p e.proposal.parent.hole.id)

def division (s : SavedOn V) (p : Proposal V) :=
  p.parts.map Part.id ++ (lower s p).flatMap fun e => e.proposal.parts.map Part.id

theorem lowerClosed (s : SavedOn V) (p : Proposal V) (e : Entry V)
    (standingEntry : standing s e) (parent : e.proposal.parent.hole.id ∈ division s p) :
    e ∈ lower s p := by
  refine List.mem_filter.mpr ⟨standingEntry.1,decide_eq_true ⟨standingEntry,?_⟩⟩
  intro f direct next
  rcases List.mem_append.mp parent with a|a
  · exact direct _ a
  obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp a
  have info := of_decide_eq_true (List.mem_filter.mp ht).2
  exact next t info.1 (info.2 f direct next) _ child

theorem lowerLeast (s : SavedOn V) (p : Proposal V) (f : String → Prop)
    (direct : ∀ i ∈ p.parts.map Part.id, f i)
    (next : ∀ e, standing s e → f e.proposal.parent.hole.id →
      ∀ j ∈ e.proposal.parts.map Part.id, f j) (i : String) (h : i ∈ division s p) : f i := by
  rcases List.mem_append.mp h with a|a
  · exact direct _ a
  obtain ⟨e,he,child⟩ := List.mem_flatMap.mp a
  have info := of_decide_eq_true (List.mem_filter.mp he).2
  exact next e info.1 (info.2 f direct next) _ child

theorem flat (s : SavedOn V) (p : Proposal V)
    (h : ∀ e ∈ s.splits, e.proposal.parent.hole.id ∉ p.parts.map Part.id) :
    lower s p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨mem,ok⟩ := List.mem_filter.mp he
  exact h e mem ((of_decide_eq_true ok).2 (· ∈ p.parts.map Part.id) (fun _ x => x)
    (fun t ht x => (h t ht.1 x).elim))

def leaves (s : SavedOn V) (p : Proposal V) (i : String) :=
  i ∈ division s p ∧ ¬ ∃ r ∈ s.mission.rows, r.hole.id = i ∧ Filled r

/-- Only a pass that assumed this parent has its routed needs read back.
An earlier built part with no saved pass is read by its present needs. -/
def beforeSplit (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ∃ b ids, lastPass s r = some (b,ids) ∧ p.parent.hole.id ∈ ids

def redirect (s : SavedOn V) (p : Proposal V) (r : Row) : Row :=
  if ∃ i ∈ r.needs.getD [], i ∈ division s p then
    {r with needs := r.needs.map fun ids =>
      (ids.map fun i => if i ∈ division s p then p.parent.hole.id else i).eraseDups}
  else r

def current (s : SavedOn V) (p : Proposal V) (r : Row) :=
  if beforeSplit s p r then (redirect s p r).needs.getD [] else r.needs.getD []

def relied (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ((basis s r).2 ++ current s p r).eraseDups

/-- The same least credit rule as supports. A removed name can be met by
its whole goal even in the absence of its row. The parent is back, untyped.
Only the suppliers shrink as the excluded set grows. -/
def supplies (s : SavedOn V) (f : Row → Prop) (v : V) :=
  v ∈ s.mission.stated.holds ∨ ∃ u ∈ s.mission.rows, f u ∧ v ∈ s.mission.wantOf u.hole.id

def supports (s : SavedOn V) (p : Proposal V) (f : Row → Prop) (r : Row) :=
  ∀ i ∈ current s p r,
    (∃ t ∈ s.mission.rows, t.hole.id = i ∧ f t) ∨
    ((i ∈ division s p ∨ i = p.parent.hole.id ∨ ∃ t ∈ s.mission.rows, t.hole.id = i) ∧
      (s.mission.wantOf i).Nonempty ∧ ∀ v ∈ s.mission.wantOf i, supplies s f v)

def credit (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row) :=
  ∀ f : Row → Prop, (∀ t, Filled t → ¬g t.hole.id → supports s p f t → f t) → f r

theorem liftSupport (s : SavedOn V) (p : Proposal V) {f k : Row → Prop}
    (h : ∀ u, f u → k u) {r : Row} (a : supports s p f r) : supports s p k r := by
  intro i hi
  rcases a i hi with ⟨t,ht,id,c⟩|⟨present,ne,all⟩
  · exact .inl ⟨t,ht,id,h _ c⟩
  · refine .inr ⟨present,ne,fun v hv => ?_⟩
    rcases all v hv with st|⟨u,hu,c,w⟩
    · exact .inl st
    · exact .inr ⟨u,hu,h _ c,w⟩

theorem earns (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row)
    (f : Filled r) (alive : ¬g r.hole.id) (h : supports s p (credit s p g) r) :
    credit s p g r :=
  fun k step => step r f alive (liftSupport s p (fun _ c => c k step) h)

def missingFrom (s : SavedOn V) (p : Proposal V) (g : String → Prop) (r : Row) (i : String) :=
  (s.mission.wantOf i).filter fun v => ¬ supplies s (credit s p (fun j => g j ∨ j = r.hole.id)) v

def depends (s : SavedOn V) (p : Proposal V) (g : String → Prop) (i j : String) :=
  ∃ r ∈ s.mission.rows, r.hole.id = j ∧ Filled r ∧
    i ∈ relied s p r ∧ (missingFrom s p g r i).Nonempty

theorem monotone (s : SavedOn V) (p : Proposal V) {g k : String → Prop}
    (sub : ∀ i, g i → k i) {i j} (h : depends s p g i j) : depends s p k i j := by
  obtain ⟨r,hr,id,f,need,v,hv⟩ := h
  obtain ⟨want,no⟩ := Finset.mem_filter.mp hv
  refine ⟨r,hr,id,f,need,v,Finset.mem_filter.mpr ⟨want,fun a => no ?_⟩⟩
  rcases a with st|⟨t,ht,c,w⟩
  · exact .inl st
  · exact .inr ⟨t,ht,fun q step => c q (fun u b alive => step u b
      (fun h => alive (h.imp (sub _) (fun x => x)))),w⟩

def gone (s : SavedOn V) (p : Proposal V) (i : String) :=
  ∀ g : String → Prop, (∀ j, leaves s p j → g j) →
    (∀ a b, g a → depends s p g a b → g b) → g i

theorem least (s : SavedOn V) (p : Proposal V) (g : String → Prop)
    (start : ∀ i, leaves s p i → g i) (next : ∀ i j, g i → depends s p g i j → g j)
    (i : String) (h : gone s p i) : g i := h g start next

theorem seed (s : SavedOn V) (p : Proposal V) {i} (h : leaves s p i) : gone s p i :=
  fun _ start _ => start i h

theorem propagates (s : SavedOn V) (p : Proposal V) {i j}
    (lost : gone s p i) (edge : depends s p (gone s p) i j) : gone s p j :=
  fun g start next => next i j (lost g start next) (monotone s p
    (fun _ h => h g start next) edge)

theorem independent (s : SavedOn V) (p : Proposal V) (g : String → Prop)
    (start : ∀ i, leaves s p i → g i) (next : ∀ i j, g i → depends s p g i j → g j)
    (minimal : ∀ k : String → Prop, (∀ i, leaves s p i → k i) →
      (∀ i j, k i → depends s p k i j → k j) → ∀ i, g i → k i)
    (i : String) : g i ↔ gone s p i :=
  ⟨minimal _ (fun _ => seed s p) (fun _ _ => propagates s p) i, least s p g start next i⟩

theorem reason (s : SavedOn V) (p : Proposal V) {i} (h : gone s p i) :
    leaves s p i ∨ ∃ j, gone s p j ∧ depends s p (gone s p) j i := by
  let g := fun i => leaves s p i ∨ ∃ j, gone s p j ∧ depends s p (gone s p) j i
  have sub : ∀ i, g i → gone s p i := by
    rintro a (x|⟨_,x,y⟩)
    · exact seed s p x
    · exact propagates s p x y
  exact h g (fun _ x => .inl x) (fun j _ a b => .inr ⟨j,sub _ a,monotone s p sub b⟩)

def causes (s : SavedOn V) (p : Proposal V) (r : Row) :=
  ((relied s p r).filter fun i => decide (gone s p i ∧
    (missingFrom s p (gone s p) r i).Nonempty)).map fun i => (i,missingFrom s p (gone s p) r i)

def parentBack (s : SavedOn V) (p : Proposal V) : Row :=
  returnNeeds s {p.parent with hole := {p.parent.hole with typing := .untyped}, belief := some (belief ((lower s p).foldr roll s) p)}

def retained (s : SavedOn V) (p : Proposal V) (r : Row) :=
  r.hole.id ∉ division s p ∨ ¬ gone s p r.hole.id

def removedName (s : SavedOn V) (p : Proposal V) (i : String) :=
  i ∈ division s p ∧ gone s p i

def revise (s : SavedOn V) (p : Proposal V) (r : Row) : Row :=
  if gone s p r.hole.id then
    {redirect s p r with hole := {r.hole with typing := .typed ((claim r).getD "")}, belief := (basis s r).1}
  else if ¬Filled r then redirect s p r
  else if beforeSplit s p r then redirect s p r
  else {r with needs := r.needs.map fun ids => ids.filter fun i => decide (¬removedName s p i)}

def returned (s : SavedOn V) (p : Proposal V) : SavedOn V :=
  {s with mission := {s.mission with rows := parentBack s p ::
    (s.mission.rows.filter fun r => decide (retained s p r)).map (revise s p)}}

structure Record (V : Type) [Fintype V] [DecidableEq V] where
  reading : HoleObservation
  reason : Option Refusal
  stayed : List String
  removed : List String
  withdrawn : List (Row × List (String × Finset V))
  ended : List (Entry V)
  discharged : List (Row × String × Finset V)

def write (s : SavedOn V) (e : Entry V) (o : HoleObservation) : SavedOn V × Record V :=
  let p := e.proposal
  match refusal s e o with
  | some why => (s,⟨o,some why,[],[],[],[],[]⟩)
  | none =>
    let ids := division s p
    (returned s p,⟨o,none,ids.filter fun i => decide (¬ gone s p i),
      ids.filter fun i => decide (gone s p i),
      (s.mission.rows.filter fun r => decide (Filled r ∧ gone s p r.hole.id)).map
        fun r => (r,causes s p r), e :: lower s p,
      s.mission.rows.flatMap fun r =>
        if Filled r ∧ ¬gone s p r.hole.id ∧ ¬beforeSplit s p r then
          (r.needs.getD []).filterMap fun i =>
            if removedName s p i then some (r,i,s.mission.wantOf i) else none
        else []⟩)

/-- Mark the entries recorded by the write, preserving their positions,
original saves, acceptance and evidence. A refused write has an empty list. -/
def mark (s : SavedOn V) (record : Record V) :=
  {s with splits := s.splits.map fun e => if e ∈ record.ended then {e with ended := true} else e}

def retire (s : SavedOn V) (e : Entry V) (o : HoleObservation) :=
  let w := write s e o
  (mark w.1 w.2,w.2)

theorem markHistory (s : SavedOn V) (r : Record V) :
    (mark s r).splits.map (fun e => {e with ended := false}) =
      s.splits.map (fun e => {e with ended := false}) := by
  simp only [mark,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split <;> rfl

theorem markEnded (s : SavedOn V) (r : Record V) (e : Entry V)
    (mem : e ∈ s.splits) (endHere : e ∈ r.ended) :
    {e with ended := true} ∈ (mark s r).splits ∧
    ¬standing (mark s r) {e with ended := true} := by
  refine ⟨List.mem_map.mpr ⟨e,mem,if_pos endHere⟩,?_⟩
  simp [standing,SplitEntry.active]

theorem markRefused (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (bad : refusal s e o ≠ none) : (retire s e o).1 = s := by
  cases h : refusal s e o <;> simp [h] at bad
  simp [retire,write,h,mark]
  cases s; rfl

theorem noSplit (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (empty : ∀ a ∈ s.splits, a.accepted ≠ true) :
    write s e o = (s,⟨o,some .noStandingSplit,[],[],[],[],[]⟩) := by
  have no : ¬ standing s e := fun h => empty e h.1 (Bool.and_eq_true _ _ |>.mp h.2.1).1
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

theorem markApplied (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) (q : Entry V) (h : q ∈ (retire s e o).2.ended) :
    {q with ended := true} ∈ (retire s e o).1.splits ∧
      ¬standing (retire s e o).1 {q with ended := true} := by
  apply markEnded (write s e o).1 (write s e o).2 q _ h
  rw [retire,write,ok] at h
  change q ∈ e :: lower s e.proposal at h
  rcases List.mem_cons.mp h with rfl|b
  · rw [write,ok]
    exact (independentReading s q o ok).1.1
  · rw [write,ok]
    exact (List.mem_filter.mp b).1

theorem skipped (s : SavedOn V) (e : Entry V) (ended : e.ended = true) :
    roll e s = s ∧ (if e.active then restoreRows s e.proposal else s) = s := by
  simp [roll,SplitEntry.active,ended]

theorem sameId (s : SavedOn V) (p : Proposal V) (r : Row) :
    (revise s p r).hole.id = r.hole.id := by
  unfold revise redirect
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
    exact abs r (List.mem_filter.mp hr).1 (by simpa [parentBack] using id)
  · exact List.pairwise_map.mpr ((List.pairwise_map.mp old).filter _)

theorem unchanged (s : SavedOn V) (p : Proposal V) (r : Row) (h : ¬ gone s p r.hole.id) :
    (revise s p r).hole.typing = r.hole.typing ∧ (revise s p r).belief = r.belief := by
  unfold revise redirect
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem reasonFor (s : SavedOn V) (p : Proposal V) (r : Row)
    (ids : UniqueIds s.mission.rows) (hr : r ∈ s.mission.rows) (f : Filled r)
    (h : gone s p r.hole.id) : ∃ t, t ∈ causes s p r := by
  rcases reason s p h with root|⟨j,lost,t,ht,id,_,need,miss⟩
  · exact (root.2 ⟨r,hr,rfl,f⟩).elim
  rw [List.inj_on_of_nodup_map ids ht hr id] at need miss
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨need,decide_eq_true ⟨lost,miss⟩⟩,rfl⟩⟩

theorem supplied (s : SavedOn V) (p : Proposal V) (r : Row)
    (hr : r ∈ s.mission.rows) (ids : UniqueIds s.mission.rows) (f : Filled r)
    (support : ∀ i ∈ relied s p r, gone s p i → missingFrom s p (gone s p) r i = ∅) :
    ¬ gone s p r.hole.id := by
  intro h
  obtain ⟨_,hit⟩ := reasonFor s p r ids hr f h
  obtain ⟨i,hi,_⟩ := List.mem_map.mp hit
  obtain ⟨need,ok⟩ := List.mem_filter.mp hi
  exact Finset.not_nonempty_iff_eq_empty.mpr (support _ need (of_decide_eq_true ok).1)
    (of_decide_eq_true ok).2

theorem kept (s : SavedOn V) (p : Proposal V) (r : Row) (hr : r ∈ s.mission.rows)
    (ids : UniqueIds s.mission.rows) (h : ∀ i ∈ relied s p r, ¬ gone s p i) (f : Filled r) :
    revise s p r ∈ (returned s p).mission.rows ∧
    (revise s p r).hole.typing = r.hole.typing ∧ (revise s p r).belief = r.belief := by
  have stay := supplied s p r hr ids f (fun i a b => (h i a b).elim)
  exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨hr,decide_eq_true (.inr stay)⟩,rfl⟩),unchanged _ _ _ stay⟩

theorem unchangedNeeds (s : SavedOn V) (p : Proposal V) (r : Row)
    (stay : ¬gone s p r.hole.id) (f : Filled r)
    (plain : ¬beforeSplit s p r) (h : ∀ i ∈ r.needs.getD [], ¬removedName s p i) :
    revise s p r = r := by
  rw [revise,if_neg stay,if_neg (not_not.mpr f),if_neg plain]
  cases hn : r.needs with
  | none => cases r; simp_all
  | some xs =>
    have eq : xs.filter (fun i => decide (¬removedName s p i)) = xs :=
      List.filter_eq_self.mpr fun i hi => decide_eq_true (h i (by rw [hn]; exact hi))
    rw [Option.map_some,eq]
    cases r; simp_all

theorem stillFilled (s : SavedOn V) (p : Proposal V) (r : Row) :
    Filled (revise s p r) ↔ Filled r ∧ ¬gone s p r.hole.id := by
  unfold revise
  split_ifs with h a b
  · simp [Filled,h]
  · unfold redirect; split <;> simp [Filled,h]
  · simp [Filled,h]
  · unfold redirect; split <;> simp [Filled,h]

theorem stays (s : SavedOn V) (p : Proposal V) (r : Row)
    (hr : r ∈ s.mission.rows) (h : ¬gone s p r.hole.id) :
    revise s p r ∈ (returned s p).mission.rows :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr
    ⟨hr,decide_eq_true (.inr h)⟩,rfl⟩)

theorem namePresent (s : SavedOn V) (p : Proposal V) (i : String)
    (h : i = p.parent.hole.id ∨ (∃ t ∈ s.mission.rows, t.hole.id = i) ∧ ¬removedName s p i) :
    ∃ t ∈ (returned s p).mission.rows, t.hole.id = i := by
  rcases h with rfl|⟨⟨t,ht,rfl⟩,keep⟩
  · exact ⟨parentBack s p,List.mem_cons_self,by simp [parentBack]⟩
  · exact ⟨revise s p t,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,
      List.mem_filter.mpr ⟨ht,decide_eq_true (not_and_or.mp keep)⟩,rfl⟩),sameId _ _ _⟩

theorem needsAfter (s : SavedOn V) (p : Proposal V) (r : Row) (i : String)
    (h : i ∈ (revise s p r).needs.getD []) :
    i = p.parent.hole.id ∨ i ∈ r.needs.getD [] ∧ ¬removedName s p i := by
  have mapBack (xs : List String) (parts : List String)
      (no : ∀ j ∈ xs, j ∉ parts → ¬removedName s p j)
      (a : i ∈ (xs.map fun j => if j ∈ parts then p.parent.hole.id else j).eraseDups) :
      i = p.parent.hole.id ∨ i ∈ xs ∧ ¬removedName s p i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp a)
    split
    · exact .inl rfl
    · exact .inr ⟨hj,no j hj (by assumption)⟩
  have red (a : i ∈ (redirect s p r).needs.getD []) :
      i = p.parent.hole.id ∨ i ∈ r.needs.getD [] ∧ ¬removedName s p i := by
    unfold redirect at a
    split at a
    · cases e : r.needs <;> simp only [e,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,List.not_mem_nil] at a ⊢
      exact mapBack _ _ (fun _ _ no rem => no rem.1) a
    · exact .inr ⟨a,fun z => (by assumption : ¬∃ j ∈ r.needs.getD [], j ∈ division s p) ⟨i,a,z.1⟩⟩
  unfold revise at h
  split_ifs at h with lost f pre
  · exact red h
  · exact red h
  · cases e : r.needs <;> simp [e] at h ⊢
    exact .inr h
  · exact red h

theorem noDangling (s : SavedOn V) (p : Proposal V)
    (fresh : ∀ i ∈ (parentBack s p).needs.getD [], i ∉ division s p) (r : Row)
    (hr : r ∈ (returned s p).mission.rows) (i : String) (hi : i ∈ r.needs.getD []) :
    (∃ t ∈ (returned s p).mission.rows, t.hole.id = i) ∨
      (¬∃ t ∈ s.mission.rows, t.hole.id = i) ∧ i ∉ division s p ∧
        (i ∈ (parentBack s p).needs.getD [] ∨ ∃ u ∈ s.mission.rows, i ∈ u.needs.getD []) := by
  change r ∈ parentBack s p :: _ at hr
  rcases List.mem_cons.mp hr with rfl|h
  · have old := hi
    have rem : ¬removedName s p i := fun x => fresh i old x.1
    by_cases present : ∃ t ∈ s.mission.rows, t.hole.id = i
    · exact .inl (namePresent s p i (.inr ⟨present,rem⟩))
    · exact .inr ⟨present,fun x => rem ⟨x,seed s p ⟨x,fun ⟨t,ht,id,_⟩ => present ⟨t,ht,id⟩⟩⟩,.inl old⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  rcases needsAfter s p u i hi with root|⟨old,keep⟩
  · exact .inl (namePresent s p i (.inl root))
  by_cases present : ∃ t ∈ s.mission.rows, t.hole.id = i
  · exact .inl (namePresent s p i (.inr ⟨present,keep⟩))
  · exact .inr ⟨present,fun x => keep ⟨x,seed s p ⟨x,fun ⟨t,ht,id,_⟩ => present ⟨t,ht,id⟩⟩⟩,
      .inr ⟨u,(List.mem_filter.mp hu).1,old⟩⟩

theorem namesReturned (s : SavedOn V) (p : Proposal V) (old : namesPresent s)
    (fresh : ∀ i ∈ (parentBack s p).needs.getD [], i ∉ division s p)
    (present : ∀ i ∈ (parentBack s p).needs.getD [], ∃ t ∈ s.mission.rows, t.hole.id = i) :
    namesPresent (returned s p) := by
  intro r hr i hi
  rcases noDangling s p fresh r hr i hi with yes|⟨no,_,a|⟨u,hu,need⟩⟩
  · exact yes
  · exact (no (present _ a)).elim
  · exact (no (old u hu _ need)).elim

theorem absentPart (s : SavedOn V) (p : Proposal V) (i : String)
    (different : i ≠ p.parent.hole.id) (lost : removedName s p i) :
    ¬∃ r ∈ (returned s p).mission.rows, r.hole.id = i := by
  rintro ⟨r,hr,id⟩
  change r ∈ parentBack s p :: _ at hr
  rcases List.mem_cons.mp hr with rfl|h
  · exact different (by simpa [parentBack] using id.symm)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  rw [sameId] at id
  subst i
  exact (of_decide_eq_true (List.mem_filter.mp hu).2 : retained s p u).elim
    (fun no => no lost.1) (fun no => no lost.2)

theorem noRestore (s : SavedOn V) (p : Proposal V) (q : Proposal V) (a : Part V)
    (ha : a ∈ q.parts) (different : a.id ≠ p.parent.hole.id) (lost : removedName s p a.id) :
    restoreRows (returned s p) q = returned s p := by
  have no : ¬ complete (returned s p) q := by
    intro h
    obtain ⟨r,hr,id,_⟩ := h a ha
    exact absentPart s p a.id different lost ⟨r,hr,id⟩
  simp [restoreRows,no]

theorem originalFill (s : SavedOn V) (p : Proposal V) (u : Row)
    (hu : u ∈ (returned s p).mission.rows) (f : Filled u) :
    ∃ r ∈ s.mission.rows, revise s p r = u ∧ Filled r ∧ ¬gone s p r.hole.id := by
  change u ∈ parentBack s p :: _ at hu
  rcases List.mem_cons.mp hu with rfl|a
  · simp [Filled,parentBack] at f
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp a
  exact ⟨r,(List.mem_filter.mp hr).1,rfl,(stillFilled s p r).mp f⟩

theorem creditAfter (s : SavedOn V) (p : Proposal V) (r : Row)
    (hr : r ∈ s.mission.rows) (c : credit s p (gone s p) r) :
    LifecyclePlanBoundary.credited (returned s p).mission (revise s p r) := by
  let m := (returned s p).mission
  apply c (fun t => t ∈ s.mission.rows → LifecyclePlanBoundary.credited m (revise s p t)) _ hr
  intro t f alive h ht
  apply LifecyclePlanBoundary.creditRule _ _ ((stillFilled s p t).mpr ⟨f,alive⟩)
  intro i hi
  have required : i ∈ current s p t := by
    rw [revise,if_neg alive,if_neg (not_not.mpr f)] at hi
    unfold current
    split_ifs at hi ⊢
    · exact hi
    · cases e : t.needs <;> simp [e] at hi ⊢
      exact hi.1
  have present : ∃ u ∈ m.rows, u.hole.id = i := by
    apply namePresent
    rcases needsAfter s p t i hi with root|⟨_,keep⟩
    · exact .inl root
    · rcases h i required with ⟨u,hu,id,_⟩|⟨a,_⟩
      · exact .inr ⟨⟨u,hu,id⟩,keep⟩
      · rcases a with div|root|seen
        · exact .inr ⟨by
            by_contra no
            exact keep ⟨div,seed s p ⟨div,fun ⟨u,hu,id,_⟩ => no ⟨u,hu,id⟩⟩⟩,keep⟩
        · exact .inl root
        · exact .inr ⟨seen,keep⟩
  rcases h i required with ⟨u,hu,id,c⟩|⟨_,ne,all⟩
  · have ok := c hu
    have stay := (stillFilled s p u).mp (LifecyclePlanBoundary.creditFilled _ _ ok)
    exact ⟨_,stays s p u hu stay.2,(sameId _ _ _).trans id,.inl ok⟩
  obtain ⟨u,hu,id⟩ := present
  refine ⟨u,hu,id,.inr ⟨ne,fun v hv => ?_⟩⟩
  rcases all v hv with st|⟨z,hz,c,w⟩
  · exact .inl st
  have ok := c hz
  have stay := (stillFilled s p z).mp (LifecyclePlanBoundary.creditFilled _ _ ok)
  exact .inr ⟨_,stays s p z hz stay.2,ok,by rw [sameId]; exact w⟩

theorem dischargedFacts (s : SavedOn V) (p : Proposal V) (r : Row)
    (hr : r ∈ s.mission.rows) (f : Filled r)
    (stay : ¬gone s p r.hole.id) (i : String) (need : i ∈ relied s p r)
    (lost : gone s p i) : s.mission.wantOf i ⊆ finish (returned s p) := by
  intro v hv
  have yes : supplies s (credit s p (fun j => gone s p j ∨ j = r.hole.id)) v := by
    by_contra no
    exact stay (propagates s p lost ⟨r,hr,rfl,f,need,v,Finset.mem_filter.mpr ⟨hv,no⟩⟩)
  apply LifecycleFirstFit.factsHeld.mpr
  rcases yes with st|⟨t,ht,c,w⟩
  · exact .inl st
  have sub : credit s p (gone s p) t :=
    fun k step => c k (fun u b a => step u b (fun h => a (.inl h)))
  have ok := creditAfter s p t ht sub
  have alive := (stillFilled s p t).mp (LifecyclePlanBoundary.creditFilled _ _ ok)
  exact .inr ⟨_,stays s p t ht alive.2,ok,by rw [sameId]; exact w⟩

theorem creditBack (s : SavedOn V) (p : Proposal V)
    (goals : ∀ i ∈ division s p, (s.mission.wantOf i).Nonempty) (u : Row)
    (hu : u ∈ (returned s p).mission.rows)
    (c : LifecyclePlanBoundary.credited (returned s p).mission u) :
    ∃ r ∈ s.mission.rows, revise s p r = u ∧ credit s p (gone s p) r := by
  let m := (returned s p).mission
  apply c (fun t => t ∈ m.rows → ∃ r ∈ s.mission.rows, revise s p r = t ∧ credit s p (gone s p) r) _ hu
  intro t f h ht
  obtain ⟨r,hr,rfl,filled,alive⟩ := originalFill s p t ht f
  refine ⟨r,hr,rfl,earns s p _ r filled alive ?_⟩
  intro i hi
  by_cases present : i ∈ (revise s p r).needs.getD []
  · obtain ⟨z,hz,id,alt⟩ := h i present
    rcases alt with a|⟨ne,all⟩
    · obtain ⟨v,hv,rfl,b⟩ := a hz
      exact .inl ⟨v,hv,(sameId s p v).symm.trans id,b⟩
    refine .inr ⟨?_,ne,fun v hv => ?_⟩
    · change z ∈ parentBack s p :: _ at hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact .inr (.inl (by simpa [parentBack] using id.symm))
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a
      exact .inr (.inr ⟨w,(List.mem_filter.mp hw).1,(sameId s p w).symm.trans id⟩)
    rcases all v hv with st|⟨w,hw,a,b⟩
    · exact .inl st
    obtain ⟨x,hx,rfl,d⟩ := a hw
    rw [sameId] at b
    exact .inr ⟨x,hx,d,b⟩
  have rem : removedName s p i := by
    rw [revise,if_neg alive,if_neg (not_not.mpr filled)] at present
    unfold current at hi
    split_ifs at hi present
    · contradiction
    · cases e : r.needs <;> simp [e] at hi present
      exact present hi
  have asked : i ∈ relied s p r := by simp [relied,hi]
  refine .inr ⟨.inl rem.1,?_,fun v hv => ?_⟩
  · -- The nonempty goal is needed for the ordinary alternative only.
    exact goals i rem.1
  by_contra no
  have lost := propagates s p rem.2 ⟨r,hr,rfl,filled,asked,v,Finset.mem_filter.mpr
    ⟨hv,fun a => no (by
      rcases a with st|⟨w,hw,d,b⟩
      · exact .inl st
      · exact .inr ⟨w,hw,fun k step => d k (fun y z a => step y z (fun l => a (.inl l))),b⟩)⟩⟩
  exact alive lost

theorem missingAfter (s : SavedOn V) (p : Proposal V)
    (goals : ∀ i ∈ division s p, (s.mission.wantOf i).Nonempty) (r : Row)
    (lost : gone s p r.hole.id) (i : String) (v : V)
    (miss : v ∈ missingFrom s p (gone s p) r i) : v ∉ finish (returned s p) := by
  intro h
  apply (Finset.mem_filter.mp miss).2
  rcases LifecycleFirstFit.factsHeld.mp h with st|⟨t,ht,c,w⟩
  · exact .inl st
  obtain ⟨u,hu,rfl,a⟩ := creditBack s p goals t ht c
  rw [sameId] at w
  exact .inr ⟨u,hu,fun k step => a k (fun z f alive => step z f
    (fun h => alive (h.elim id (fun e => e.symm ▸ lost)))),w⟩

theorem recordedWithdrawal (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) (ids : UniqueIds s.mission.rows)
    (goals : ∀ i ∈ division s e.proposal, (s.mission.wantOf i).Nonempty)
    (r : Row) (hr : r ∈ s.mission.rows) (f : Filled r) (loss : gone s e.proposal r.hole.id) :
    (r,causes s e.proposal r) ∈ (write s e o).2.withdrawn ∧
    ∃ i fs, (i,fs) ∈ causes s e.proposal r ∧ fs.Nonempty ∧
      ∀ v ∈ fs, v ∈ s.mission.wantOf i ∧ v ∉ finish (write s e o).1 := by
  rw [write,ok]
  refine ⟨List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨f,loss⟩⟩,rfl⟩,?_⟩
  obtain ⟨_,hit⟩ := reasonFor s e.proposal r ids hr f loss
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
  exact ⟨i,_,List.mem_map.mpr ⟨i,hi,rfl⟩,(of_decide_eq_true (List.mem_filter.mp hi).2).2,
    fun v hv => ⟨(Finset.mem_filter.mp hv).1, missingAfter s e.proposal goals r loss i v hv⟩⟩

def waitsFor (s : SavedOn V) (r : Row) :=
  ∃ t ∈ s.mission.rows, ¬Filled t ∧ Relation.ReflTransGen
    (fun u v : Row => v ∈ s.mission.rows ∧ v.hole.id ∈ u.needs.getD []) r t

theorem creditOrWait (s : SavedOn V) (names : namesPresent s)
    (order : WellFounded (fun t r : Row => t ∈ s.mission.rows ∧ t.hole.id ∈ r.needs.getD []))
    (r : Row) (hr : r ∈ s.mission.rows) (f : Filled r) :
    LifecyclePlanBoundary.credited s.mission r ∨ waitsFor s r := by
  induction r using order.induction with
  | h r ih =>
    by_cases wait : waitsFor s r
    · exact .inr wait
    left
    apply LifecyclePlanBoundary.creditRule _ _ f
    intro i hi
    obtain ⟨t,ht,id⟩ := names r hr i hi
    have link : t ∈ s.mission.rows ∧ t.hole.id ∈ r.needs.getD [] := ⟨ht,id ▸ hi⟩
    have ft : Filled t := by
      by_contra no
      exact wait ⟨t,ht,no,.single link⟩
    rcases ih t link ht ft with c|⟨u,hu,no,path⟩
    · exact ⟨t,ht,id,.inl c⟩
    · exact (wait ⟨u,hu,no,path.head link⟩).elim

theorem freeOfLoss (s : SavedOn V) (p : Proposal V) (r : Row)
    (ids : UniqueIds s.mission.rows) (hr : r ∈ s.mission.rows) (f : Filled r)
    (plain : ¬beforeSplit s p r) (h : ∀ i ∈ relied s p r, ¬gone s p i) :
    r ∈ (returned s p).mission.rows ∧ revise s p r = r := by
  have stay := supplied s p r hr ids f (fun i a b => (h i a b).elim)
  have same := unchangedNeeds s p r stay f plain (fun i hi loss =>
    h i (by simp [relied,current,plain,hi]) loss.2)
  exact ⟨same ▸ stays s p r hr stay,same⟩

theorem recordedDischarge (s : SavedOn V) (e : Entry V) (o : HoleObservation)
    (ok : refusal s e o = none) (r : Row) (i : String) (fs : Finset V)
    (hit : (r,i,fs) ∈ (write s e o).2.discharged) :
    fs = s.mission.wantOf i ∧ fs ⊆ finish (write s e o).1 := by
  rw [write,ok] at hit ⊢
  obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hit
  split at mem
  · rename_i alive
    obtain ⟨j,hj,eq⟩ := List.mem_filterMap.mp mem
    split at eq
    · rename_i lost
      cases eq
      exact ⟨rfl,dischargedFacts s e.proposal r ht alive.1 alive.2.1 i
        (by simp [relied,current,alive.2.2,hj]) lost.2⟩
    · contradiction
  · simp at mem

theorem lowerParts (s : SavedOn V) (p : Proposal V) (e : Entry V)
    (he : e ∈ lower s p) (a : Part V) (ha : a ∈ e.proposal.parts)
    (different : a.id ≠ p.parent.hole.id)
    (openRow : ¬∃ r ∈ s.mission.rows, r.hole.id = a.id ∧ Filled r) :
    restoreRows (returned s p) e.proposal = returned s p := by
  have part : a.id ∈ division s p :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)
  exact noRestore s p e.proposal a ha different ⟨part,seed s p ⟨part,openRow⟩⟩

theorem flatProduct (s : SavedOn V) (p : Proposal V) (low : lower s p = []) :
    (parentBack s p).belief = some (belief s p) := by simp [parentBack,low]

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
  have stay := ((stillFilled s p r).mp f).2
  have scope : (revise s p r).scope = r.scope := by unfold revise redirect; split_ifs <;> rfl
  exact .inr ⟨r,(List.mem_filter.mp hr).1,by simpa only [Filled,scope,(unchanged _ _ _ stay).1] using f,
    stay,by rw [sameId] at goal; exact goal⟩

theorem priorBack (s : SavedOn V) (p : Proposal V) :
    prior (returned s p) (.attemptFill p.parent.hole.id) = belief ((lower s p).foldr roll s) p := by
  simp [prior,returned,parentBack]

theorem noSecond (s : SavedOn V) (p : Proposal V) :
    restoreRows (returned s p) p = returned s p := by
  have present : ¬ absent (returned s p) p :=
    fun h => h _ List.mem_cons_self (by simp [parentBack])
  simp [restoreRows,present]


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
      earlier.foldr (fun a t => if a.active then restoreRows t a.proposal else t) (returned s e.proposal) := by
  rw [restoreCompleted,show (returned s e.proposal).splits = _ from h,List.foldr_append]
  simp [noSecond]


/-- A strict enlargement inside a fixed finite set reduces its complement. -/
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
    ⟨⟨List.mem_cons_self,by simpa [r,parentBack] using scope⟩,by simpa [r,parentBack] using seat,rfl,by simp [r,parentBack]⟩
  have uniqueIds := unique s p ids fresh
  have menu := offers c t r work openRow uniqueIds
  have id : r.hole.id = p.parent.hole.id := by simp [r,parentBack]
  rw [← id] at canAsk ready ⊢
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
    have untyped : r.hole.typing = .untyped := by simp [r,parentBack]
    grind [canFill]


namespace Cases
open Nested hiding parts written start

def impossible (i : String) : HoleObservation :=
  {evidence .recordedMismatch with holeId := i,artifactRevision := "later"}

theorem freeRevise (s : SavedOn V) (p : Proposal V) (r : Row)
    (stay : ¬gone s p r.hole.id) (free : r.needs = some []) : revise s p r = r := by
  rw [revise,if_neg stay]
  have no : redirect s p r = r := by simp [redirect,free]
  split_ifs
  · exact no
  · rw [free]
    cases r
    simp_all
  · exact no

/-- With no incoming dependencies only a seed can leave. -/
theorem leafOnly (s : SavedOn V) (p : Proposal V) (i : String)
    (noneIn : ∀ j, ¬ depends s p (gone s p) j i) : gone s p i ↔ leaves s p i :=
  ⟨fun h => (reason s p h).resolve_right (fun a => noneIn _ a.choose_spec.2),seed s p⟩

namespace DeliveryOnly
def start4 : Ledger Four :=
  let s := fresh LifecycleStart.Example.single (0 : Four)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => {0,1}, stated := ⟨{2},fun _ _ => "given"⟩}}⟩
def record4 : Entry Four := ⟨start4.saved,outer4,true,outer4.parts.map Part.posterior,false⟩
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
  simp only [List.foldr_cons,List.foldr_nil,show record4.active = true from rfl,show record4.proposal = outer4 from rfl,if_true,restoreRows,if_neg (not_and_of_not_left _ openRow)]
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
  have low : lower once outer4 = [] := flat _ _ (by simp [shape.2.2.2.2.2.1,record4,outer4,root,Example.whole,LifecycleStart.row,a4,b4])
  have leaf (i : String) : gone once outer4 i ↔ leaves once outer4 i := by
    apply leafOnly
    intro j
    simp [depends,relied,current,beforeSplit,root,Example.whole,LifecycleStart.row,outer4,shape.1,shape.2.2.2.2.2.2,filled4,fill,child,a4,b4,Filled,basis,lastPass,evidence,LifecycleTurn.Examples.obs]
  have both : gone once outer4 "B" ∧ ¬gone once outer4 "A" := by
    rw [leaf,leaf]
    simp [leaves,division,shape.1,outer4,a4,b4,child,filled4,fill,Filled]
  rw [write,ok]
  have table : (returned once outer4).mission.rows = [parentBack once outer4,filled4 outer4 a4 (9/10)] := by
    have same := freeRevise once outer4 (filled4 outer4 a4 (9/10)) both.2 rfl
    simp [same,returned,shape.1,retained,division,low,both,show outer4.parts.map Part.id = ["A","B"] from rfl,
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
  · rw [show "initial" = outer4.parent.hole.id from rfl,priorBack,low]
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
    [⟨start4.saved,outer4,true,outer4.parts.map Part.posterior,false⟩] := by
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
  simp [once,apply,writeFill,pass4,liveRows,child,outer4,root,Example.whole,a4,b4,filled4,fill,canFill,Available,restoreCompleted,restoreRows,complete,settled,goals4,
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
def record : Entry Four := ⟨start4.saved,outer4,true,outer4.parts.map Part.posterior,false⟩

theorem assumedB : assumed once routedC = ["B"] := by
  have g := goalsAfter
  simp [assumed,met,settled,afterFill,routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,
    a4,b4,child,filled4,fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff,g]
  norm_num [beats,prior,afterFill,List.find?_cons,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,filled4,fill,child,outer4,a4,b4,Part.posterior,Example.reading,evidence,
    update,provisional,LifecycleTurn.Examples.instrument]
  exact liveHalf _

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
  simp only [List.foldr_cons,List.foldr_nil,restoreRows,if_neg (not_and_of_not_left _ no)]
  exact ⟨by rw [writeFill,afterFill]; rfl,rfl,onceEntries.trans partsEntries,rfl,goalsAfter.2.2.2.1⟩


theorem withdrawn : let w := write afterC record (impossible "B")
    w.2.reason = none ∧ w.2.stayed = ["A"] ∧ w.2.removed = ["B"] ∧
    w.2.withdrawn = [(keptC,[("B",{3})])] ∧
    w.1.mission.rows = [parentBack afterC outer4,filled4 outer4 a4 (9/10),c4] ∧
    prior w.1 (.attemptFill "initial") = 9/20 ∧ ¬ LifecyclePlanBoundary.credited w.1.mission c4 := by
  have low : lower afterC outer4 = [] := flat _ _ (by simp [outsideFill.2.2.1,record,outer4,root,Example.whole,LifecycleStart.row,a4,b4])
  have g : afterC.mission.wantOf "B" = {3} := by rw [outsideFill.2.2.2.1]; exact goalsAfter.2.2.1
  have miss : missingFrom afterC outer4 (gone afterC outer4) keptC "B" = {3} := by
    have no : ¬ supplies afterC (credit afterC outer4 (fun j => gone afterC outer4 j ∨ j = keptC.hole.id)) 3 := by
      rintro (st|⟨t,ht,c,w⟩)
      · simp [outsideFill.2.2.2.2] at st
      rw [outsideFill.1] at ht
      simp at ht
      rcases ht with rfl|rfl|rfl
      · change (3:Four) ∈ afterC.mission.wantOf "A" at w
        rw [outsideFill.2.2.2.1,goalsAfter.2.1] at w
        simp at w
      · have f := c Filled (fun _ f _ _ => f)
        simp [Filled,child,b4] at f
      · exact (c (fun u => u.hole.id ≠ keptC.hole.id) (fun _ _ alive _ id => alive (.inr id))) rfl
    simp [missingFrom,g,no]
  have source : basis afterC keptC = (some (1/2),["B"]) := by
    simp [basis,lastPass,outsideFill.2.1,keptC,routedC,route,c4,evidence,LifecycleTurn.Examples.obs]
  have relies : relied afterC outer4 keptC = ["B","A"] := by
    rw [relied,source]
    simp [current,beforeSplit,lastPass,outsideFill.2.1,keptC,routedC,route,c4,outer4,root,Example.whole,LifecycleStart.row,a4,b4,evidence,LifecycleTurn.Examples.obs]
    decide
  have bad : gone afterC outer4 "B" :=
    seed _ _ (by simp [leaves,division,outsideFill.1,outer4,a4,b4,child,filled4,fill,keptC,routedC,route,c4,Filled])
  have drop : gone afterC outer4 "C" :=
    propagates _ _ bad ⟨keptC,by rw [outsideFill.1]; simp,rfl,⟨rfl,"C",rfl⟩,by simp [relied,source],by simp [miss]⟩
  have keep : ¬ gone afterC outer4 "A" := by
    intro h
    rcases reason _ _ h with leaf|⟨_,_,u,hu,id,_,need,_⟩
    · exact leaf.2 ⟨filled4 outer4 a4 (9/10),by rw [outsideFill.1]; simp,rfl,⟨rfl,"A",rfl⟩⟩
    · rw [outsideFill.1] at hu
      simp at hu
      rcases hu with rfl|rfl|rfl
      · simp [relied,current,beforeSplit,basis,lastPass,outsideFill.2.1,onceHistory,evidence,LifecycleTurn.Examples.obs,filled4,fill,child,outer4,a4,b4] at need
      · contradiction
      · contradiction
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
    have same := freeRevise afterC outer4 (filled4 outer4 a4 (9/10)) keep rfl
    simp only [returned,outsideFill.1,retained,List.filter_cons,List.filter_nil]
    have revised : revise afterC outer4 keptC = c4 := by
        rw [revise,if_pos (show gone afterC outer4 keptC.hole.id from drop)]
        rw [source]
        simp [redirect,division,keptC,routedC,route,c4,outer4,a4,b4,claim,root,Example.whole,LifecycleStart.row]; decide
    simp [show (filled4 outer4 a4 (9/10)).hole.id = "A" from rfl,show (child outer4 b4).hole.id = "B" from rfl,
      show keptC.hole.id = "C" from rfl,bad,keep,drop,show outer4.parts.map Part.id = ["A","B"] from rfl,division,low,same,revised]

  rw [write,ok]
  refine ⟨rfl,?_,?_,?_,results,?_,fun h => ?_⟩
  · simp [division,low,show record.proposal = outer4 from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,keep,bad]
  · simp [division,low,show record.proposal = outer4 from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,keep,bad]
  · simp [show record.proposal = outer4 from rfl,outsideFill.1,causes,relies,miss,keep,bad,
      show (filled4 outer4 a4 (9/10)).hole.id = "A" from rfl]
    simp [Filled,child,b4,keptC,routedC,route,c4,drop,root,Example.whole,LifecycleStart.row]
  · change prior (returned afterC outer4) _ = _
    rw [prior,results]
    rw [parentBack,low]
    norm_num [belief,prior,outsideFill.1,List.find?_cons,show ("A" == "B") = false from rfl,show ("B" == "B") = true from rfl,outer4,a4,b4,child,filled4,fill,root,Example.whole,
      LifecycleStart.row,Part.posterior,Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · have f := LifecyclePlanBoundary.creditFilled _ _ h
    simp [Filled,c4] at f

end Counterexample


def innerEntry : Entry F := ⟨{one.saved with current := none},Nested.inner,true,[x.posterior,y.posterior],false⟩
def outerEntry : Entry F := ⟨Nested.start.saved,outer,true,[a.posterior,b.posterior],false⟩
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
  have low : lower two.saved Nested.inner = [] := flat _ _ (by simp [entries,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,child])
  have miss (i : String) : gone two.saved Nested.inner i ↔ leaves two.saved Nested.inner i := by
    apply leafOnly
    intro j
    simp [depends,relied,current,beforeSplit,redirect,root,Example.whole,LifecycleStart.row,rows,child,Nested.inner,outer,plan,x,y,a,b,part,Filled]
  have both : gone two.saved Nested.inner "X" ∧ gone two.saved Nested.inner "Y" ∧ ¬gone two.saved Nested.inner "B" := by
    rw [miss,miss,miss]
    simp only [leaves,division,low,List.flatMap_nil,List.append_nil]
    simp [rows,child,Nested.inner,outer,plan,x,y,a,b,part,Filled]
  have table : innerBack.mission.rows = [parentBack two.saved Nested.inner,child outer b] := by
    rw [innerBack,write,ok]
    have same := freeRevise two.saved Nested.inner (child outer b) both.2.2 rfl
    simp [same,returned,show innerEntry.proposal = Nested.inner from rfl,rows.1,retained,division,low,both,
      show Nested.inner.parts.map Part.id = ["X","Y"] from rfl,show (child Nested.inner x).hole.id = "X" from rfl,
      show (child Nested.inner y).hole.id = "Y" from rfl,show (child outer b).hole.id = "B" from rfl]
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
    rw [parentBack,low]
    norm_num [belief,prior,rows,List.find?_cons,show ("X" == "Y") = false from rfl,show ("Y" == "Y") = true from rfl,Nested.inner,outer,plan,child,x,y,a,b,part,Part.posterior,
      Example.reading,evidence,update,provisional,LifecycleTurn.Examples.instrument]
  · have eq : innerBack = returned two.saved Nested.inner := by rw [innerBack,write,ok]; rfl
    rw [eq]
    change restoreCompleted (returned two.saved innerEntry.proposal) = _
    rw [restoredAgain two.saved innerEntry [outerEntry] entries]
    simp [show outerEntry.proposal = outer from rfl,show outerEntry.active = true from rfl,show innerEntry.proposal = Nested.inner from rfl,restoreRows,← eq,undone]


namespace Lemma
open Example.LemmaStep

def entry : Entry Bool := ⟨Example.LemmaStep.start.saved,Example.LemmaStep.proposal,true,[Example.b.posterior,final.posterior],false⟩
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
  simp only [List.foldr_cons,List.foldr_nil,restoreRows,if_neg (not_and_of_not_left _ openStep)]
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
  have low : lower Example.LemmaStep.parts Example.LemmaStep.proposal = [] := flat _ _ (by simp [table.2.2.2.2,Example.LemmaStep.proposal,Example.b,final,Example.a,Example.whole,LifecycleStart.row])
  have leave (i : String) : gone Example.LemmaStep.parts Example.LemmaStep.proposal i ↔ leaves Example.LemmaStep.parts Example.LemmaStep.proposal i := by
    apply leafOnly
    intro j
    simp [depends,relied,current,beforeSplit,redirect,Example.whole,LifecycleStart.row,table.1,child,Example.LemmaStep.proposal,final,Example.a,Example.b,Filled]
  have both : gone Example.LemmaStep.parts Example.LemmaStep.proposal "A" ∧ gone Example.LemmaStep.parts Example.LemmaStep.proposal "B" := by
    rw [leave,leave]
    simp [leaves,division,table.1,Example.LemmaStep.proposal,child,final,Example.a,Example.b,Filled]
  rw [write,ok]
  simp [division,show entry.proposal = Example.LemmaStep.proposal from rfl,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,returned,table.1,retained,division,low,both,child,final,Example.a,Example.b,Filled,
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
  have low : lower early Example.LemmaStep.proposal = [] := flat _ _ (by simp [log,entry,Example.LemmaStep.proposal,Example.b,final,Example.a,Example.whole,LifecycleStart.row])
  have root : gone early Example.LemmaStep.proposal "B" :=
    seed _ _ (by simp [leaves,division,rs,Example.LemmaStep.proposal,final,Example.a,Example.b,lemmaRow,filledStep,stepRow,fill,child,Filled])
  have miss : missingFrom early Example.LemmaStep.proposal (gone early Example.LemmaStep.proposal) filledStep "B" = {false} := by
    rw [waiting.1]
    have no : ¬ supplies Example.LemmaStep.written
        (credit Example.LemmaStep.written Example.LemmaStep.proposal (fun j => gone Example.LemmaStep.written Example.LemmaStep.proposal j ∨ j = filledStep.hole.id)) false := by
      rintro (st|⟨t,ht,c,_⟩)
      · simp [show Example.LemmaStep.written.mission.stated.holds = ∅ from table.2.2.2.1] at st
      rw [pendingRows.1] at ht
      simp at ht
      rcases ht with rfl|rfl
      · have f := c Filled (fun _ f _ _ => f)
        simp [Filled,lemmaRow,child,Example.b] at f
      · exact (c (fun u => u.hole.id ≠ filledStep.hole.id) (fun _ _ alive _ id => alive (.inr id))) rfl
    simp [missingFrom,show Example.LemmaStep.written.mission.wantOf "B" = {false} from table.2.1,no]
  have basisA : basis early filledStep = (some (1/2),["B"]) := by
    simp [basis,lastPass,withAssumption.1,filledStep,stepRow,fill,child,final,Example.a,evidence,LifecycleTurn.Examples.obs]
  have relies : relied early Example.LemmaStep.proposal filledStep = ["B"] := by
    rw [relied,basisA]
    simp [current,beforeSplit,lastPass,withAssumption.1,filledStep,stepRow,fill,child,final,Example.a,Example.LemmaStep.proposal,Example.whole,LifecycleStart.row,evidence,LifecycleTurn.Examples.obs]
    decide
  have goneA : gone early Example.LemmaStep.proposal "A" :=
    propagates _ _ root ⟨filledStep,by rw [rs]; simp,rfl,⟨rfl,_,rfl⟩,by simp [relied,basisA],by simp [miss]⟩
  have st : early.mission.stated.holds = ∅ := by rw [waiting.1]; exact table.2.2.2.1
  rw [write,ok]
  simp [division,show entry.proposal = Example.LemmaStep.proposal from rfl,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,returned,rs,retained,division,low,root,goneA,
    show lemmaRow.hole.id = "B" from rfl,show filledStep.hole.id = "A" from rfl,
    show ¬Filled lemmaRow by simp [lemmaRow,child,Example.b,Filled],show Filled filledStep from ⟨rfl,_,rfl⟩,
    causes,relies,miss,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,parentBack]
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
  have low : lower firstDone Example.LemmaStep.proposal = [] := flat _ _ (by simp [initialTable.2.2.1,entry,Example.LemmaStep.proposal,Example.b,final,Example.a,Example.whole,LifecycleStart.row])
  have leave (i : String) : gone firstDone Example.LemmaStep.proposal i ↔ leaves firstDone Example.LemmaStep.proposal i := by
    apply leafOnly
    intro j
    simp [depends,relied,current,beforeSplit,Example.whole,LifecycleStart.row,rows,child,Example.LemmaStep.proposal,final,Example.a,Example.b,Filled,filledLemma,lemmaRow,fill,stepRow,
      basis,lastPass,initialTable.2.2.2.1,evidence,LifecycleTurn.Examples.obs]
  have both : gone firstDone Example.LemmaStep.proposal "A" ∧ ¬gone firstDone Example.LemmaStep.proposal "B" := by
    rw [leave,leave]
    simp [leaves,division,rows,Example.LemmaStep.proposal,child,final,Example.a,Example.b,Filled,filledLemma,lemmaRow,fill,stepRow]
  have parentGoal : Example.LemmaStep.parts.mission.wantOf "initial" = {true} := by
    rw [Example.LemmaStep.parts,show (split Example.LemmaStep.start Example.LemmaStep.proposal).saved.mission.wantOf "initial" = _ from
      splitKeepsGoal valid "initial" (.inl (by simp [Example.LemmaStep.start,Example.whole,LifecycleStart.row]))]
    rfl
  have t : (returned firstDone Example.LemmaStep.proposal).mission.rows = [parentBack firstDone Example.LemmaStep.proposal,filledLemma] := by
    have same := freeRevise firstDone Example.LemmaStep.proposal filledLemma both.2 rfl
    simp [same,returned,rows,retained,division,low,both,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,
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
  · simp [division,low,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,both]
  · simp [division,low,show Example.LemmaStep.proposal.parts.map Part.id = ["B","A"] from rfl,both]
end Lemma


namespace Again

def firstB := apply library one.saved (.attemptFill "B") (pass b)
def backA := (write firstB outerEntry (impossible "A")).1
def r := parentBack firstB outer
def keptB := filled outer b (9/10)
def newFit := Example.pattern r (0 : F) Finset.univ
def typed := {r with hole := {r.hole with typing := .typed "Combination"}}
def backTyped : Ledger F :=
  ⟨{backA with mission := {backA.mission with rows := [typed,keptB]}, splits := (retire firstB outerEntry (impossible "A")).1.splits}⟩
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
  simp only [List.foldr_cons,List.foldr_nil,show outerEntry.active = true from rfl,show outerEntry.proposal = outer from rfl,if_true,restoreRows,if_neg (not_and_of_not_left _ openRow)]
  exact ⟨by rw [writeFill,oneRows.1];rfl,es,rfl,by change one.saved.mission.stated.holds = ∅; rw [oneMission];rfl,by rw [writeFill,log];rfl⟩

theorem readingOK : refusal firstB outerEntry (impossible "A") = none := by
  have no : ¬ settled firstB (child outer a) := by
    simp [settled,beforeB.1,beforeB.2.2.1,beforeB.2.2.2.1,oneRows.2.1,oneRows.2.2,child,outer,plan,a,b,part,
      keptB,filled,fill,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    exact fun h => by have f := LifecyclePlanBoundary.creditFilled _ _ h; simp [Filled] at f
  have active : openPart firstB outerEntry "A" := ⟨a,by simp [outerEntry,outer,plan],rfl,_,by rw [beforeB.1];simp,rfl,rfl,no⟩
  exact (by
    unfold refusal
    simp only [show (impossible "A").holeId = "A" from rfl,active,not_true_eq_false,if_false]
    simp [standing,beforeB.2.1,outerEntry,absent,beforeB.1,outer,plan,a,b,part,child,impossible,
      JudgeIndependent,usedReading,repeatedRevision,beforeB.2.2.2.2,evidence,Example.ballot,Example.reading,
      LifecycleTurn.Examples.obs,provisional,root,Example.whole,LifecycleStart.row,keptB,filled,fill])

theorem reopens : backA.mission.rows = [r,keptB] ∧ backA.mission.wantOf "initial" = Finset.univ ∧
    backA.mission.wantOf "B" = {2} ∧ backA.mission.stated.holds = ∅ ∧
    backA.splits = [outerEntry] ∧ backA.trail = firstB.trail ∧ r.belief = some (9/20) ∧ finish backA = {2} := by
  have ok := readingOK
  have low : lower firstB outer = [] := flat _ _ (by simp [beforeB.2.1,outerEntry,outer,plan,root,Example.whole,LifecycleStart.row,a,b,part])
  have leaf (i : String) : gone firstB outer i ↔ leaves firstB outer i := by
    apply leafOnly
    intro j
    simp [depends,relied,current,beforeSplit,root,Example.whole,LifecycleStart.row,beforeB.1,child,outer,plan,a,b,part,Filled,keptB,filled,fill,basis,lastPass,
      beforeB.2.2.2.2,evidence,LifecycleTurn.Examples.obs]
  have both : gone firstB outer "A" ∧ ¬gone firstB outer "B" := by
    rw [leaf,leaf]
    simp [leaves,division,beforeB.1,outer,plan,child,a,b,part,Filled,keptB,filled,fill]
  have table : backA.mission.rows = [r,keptB] := by
    rw [backA,write,ok]
    have same := freeRevise firstB outer keptB both.2 rfl
    simp [same,returned,show outerEntry.proposal = outer from rfl,beforeB.1,retained,division,low,both,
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
  · rw [r,parentBack,low]
    norm_num [belief,prior,beforeB.1,List.find?_cons,show ("A" == "B") = false from rfl,outer,plan,child,a,b,part,keptB,filled,fill,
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
  have es : (retire firstB outerEntry (impossible "A")).1.splits = [{outerEntry with ended := true}] := by
    rw [retire,write,readingOK]
    simp [mark,returned,beforeB.2.1]
  have old : typed.belief = some (9/20) := reopens.2.2.2.2.2.2.1
  have no : ∀ i, ¬ ancestor backTyped i "initial" := by
    intro i h
    cases h with
    | single e | tail _ e =>
      obtain ⟨entry,mem,active,_⟩ := e
      rw [show backTyped.splits = _ from es] at mem
      rw [List.mem_singleton.mp mem] at active
      simp [SplitEntry.active] at active
  apply Nested.ready
  · refine ⟨typedParent _ _ ⟨by simp [backTyped,next,plan],rfl⟩ (by simp [namesPresent,backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,keptB,filled,fill,child,b,part]),
      rfl,?_,by decide,by decide,by simp [backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,keptB,filled,fill,child,b,part],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · norm_num [next,plan,before,newX,newY,part,old]
    · simp only [show next.parent.hole.id = "initial" from rfl,no]
      unfold used
      rw [show backTyped.splits = _ from es]
      simp [next,plan,newX,newY,part,reopens.2.2.2.2.2.1,beforeB.2.2.2.2,outerEntry,outer,a,b,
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
      · unfold reservedNames
        rw [show backTyped.saved.splits = _ from es]
        simp [outerEntry,outer,plan,a,b,part,rowFacts,Nested.start,fresh]
      · simp [rowFacts,backTyped,typed,r,parentBack,outer,plan,root,Example.whole,LifecycleStart.row,
          keptB,filled,fill,child,b,part,reopens.2.1,next,plan,newX,newY]
        exact Finset.Subset.trans (Finset.subset_univ _) (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,next,plan,voteOK,observedBy,
      newX,newY,part,Example.ballot,Example.reading,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional]
  · simp [readings,next,plan,newX,newY,part,Example.reading,evidence]
  all_goals norm_num [before,next,plan,newX,newY,part]
theorem secondTable :
    let s := (split backTyped next).saved
    {outerEntry with ended := true} ∈ s.splits ∧
    ¬standing s {outerEntry with ended := true} ∧ ¬standing s outerEntry := by
  dsimp only
  have old : backTyped.saved.splits = [{outerEntry with ended := true}] := by
    change (retire firstB outerEntry (impossible "A")).1.splits = _
    rw [retire,write,readingOK]
    simp [mark,returned,beforeB.2.1]
  have mem : (split backTyped next).saved.splits =
      [{outerEntry with ended := true},⟨{backTyped.saved with current := none},next,true,[newX.posterior,newY.posterior],false⟩] := by
    rw [show (split backTyped next).saved.splits = _ from splitEntries backTyped next,
      show backTyped.splits = _ from old,decide_eq_true secondSplit]
    rfl
  refine ⟨by rw [mem];simp,by simp [standing,SplitEntry.active],fun h => ?_⟩
  have found := h.1
  rw [mem] at found
  rcases List.mem_cons.mp found with h|h
  · exact Bool.false_ne_true (congrArg (fun e : Entry F => e.ended) h)
  · have eq := congrArg (fun e : Entry F => e.proposal.parts.map Part.id) (List.mem_singleton.mp h)
    simp [outerEntry,outer,plan,a,b,part,next,newX,newY] at eq
end Again

namespace Inquiry
open LifecyclePlanBoundary
abbrev VF := Fin 5
def root : Row := {Example.whole with belief := some ((1/2)^7)}
def start : Ledger VF :=
  let s := fresh LifecycleStart.Example.single (0 : VF)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => Finset.univ, stated := ⟨{1},fun _ _ => "given"⟩}}⟩
def part (i : String) (g : Finset VF) (ns : List String) (done : Bool) : Part VF :=
  ⟨i,i,.agent "agent",g,1/2,some (Example.ballot i i),Example.reading i,
    if done then some (i,{evidence .passingWitness with holeId := i,artifactRevision := "work"}) else none,ns⟩
def a := part "A" {1} [] false
def x := part "X" {2} [] false
def u := part "U" {0,1} ["A"] true
def k := part "K" {0} ["X"] true
def b := part "B" {2,1} ["K"] true
def e := part "E" {3} ["K"] true
def f := part "F" {4} [] false
def p : Proposal VF :=
  ⟨root,"author","Combine",some (Example.reviewed root (0:VF) Finset.univ "Combine"),[a,x,u,k,b,e,f],
    "Both",some (Example.pattern root (0:VF) Finset.univ,.fits),fun _ => .mission,"",[],""⟩
theorem ok : accepts start p := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start,p],rfl⟩ (by simp [namesPresent,start,root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [p,before,root,a,x,u,k,b,e,f,part]
  · simp [p,start,used,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      fresh,a,x,u,k,b,e,f,part]
    norm_num
    decide
  · intro v _
    fin_cases v <;> simp [p,a,x,u,k,b,e,f,part]
  · rw [show before p = (1/2:ℚ)^7 by norm_num [before,p,a,x,u,k,b,e,f,part],
      show p.parts.length = 7 from rfl,shares_equal (1/2) (by norm_num) 7 (by decide)]
    rfl
  · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [p,root,Example.whole,Filled]) ?_ ?_ rfl
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:VF) ∈ Finset.univ by simp))
      simp [start,root,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [p,a,x,u,k,b,e,f,part]
  · simp [p,a,x,u,k,b,e,f,part,BuiltOK,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,Example.reading]
  · simp [p,root,Example.whole,LifecycleStart.row]
  · simp [p,a,x,u,k,b,e,f,part]
  · apply noSpare
    · simp [reservedNames,start,fresh]
    · simp [rowFacts,start,p,a,x,u,k,b,e,f,part,fresh]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,p,voteOK,observedBy,a,x,u,k,b,e,f,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,p,a,x,u,k,b,e,f,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
def s := (split start p).saved
def t := install start.saved p
def record : Entry VF := ⟨start.saved,p,true,p.parts.map Part.posterior,false⟩
def o := Cases.impossible "F"
def m := t.mission
def K := child p k
def U := child p u
def B := child p b
def E := child p e
def F := child p f
theorem facts : m.rows = [child p a,child p x,U,K,B,E,F] ∧ m.stated.holds = {1} ∧
  m.wantOf "A" = {1} ∧ m.wantOf "U" = {0,1} ∧ m.wantOf "X" = {2} ∧ m.wantOf "K" = {0} ∧
  m.wantOf "B" = {2,1} ∧ m.wantOf "E" = {3} ∧ m.wantOf "F" = {4} := by
  simp [m,t,install,replace,goals,start,p,a,x,u,k,b,e,f,part,root,Example.whole,LifecycleStart.row,U,K,B,E,F]
theorem noF : ¬ settled t F := by
  rintro (c|⟨_,sub⟩)
  · have ff := creditFilled _ _ c
    simp [Filled,F,child,p,f,part] at ff
  · have h := LifecycleFirstFit.factsHeld.mp (sub (show (4:VF) ∈ t.mission.wantOf F.hole.id from by
      change (4:VF) ∈ m.wantOf "F"
      simp [facts.2.2.2.2.2.2.2.2]))
    change (4:VF) ∈ m.stated.holds ∨ ∃ r ∈ m.rows, credited m r ∧ (4:VF) ∈ m.wantOf r.hole.id at h
    rcases h with st|⟨r,hr,c,g⟩
    · simp [facts.2.1] at st
    have ff := creditFilled _ _ c
    simp [facts.1] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [Filled,child,p,a,part] at ff
    · simp [Filled,child,p,x,part] at ff
    · simp [show U.hole.id = "U" from rfl,facts.2.2.2.1] at g
    · simp [show K.hole.id = "K" from rfl,facts.2.2.2.2.2.1] at g
    · simp [show B.hole.id = "B" from rfl,facts.2.2.2.2.2.2.1] at g
    · simp [show E.hole.id = "E" from rfl,facts.2.2.2.2.2.2.2.1] at g
    · simp [Filled,F,child,p,f,part] at ff
theorem shape : s.mission = m ∧ s.trail = [] ∧ s.splits = [record] := by
  have no : ¬ complete t p := by
    intro h
    obtain ⟨r,hr,id,_,done⟩ := h f (by simp [p])
    have same := List.inj_on_of_nodup_map (install_unique ok.1) hr
      (show F ∈ t.mission.rows by change F ∈ m.rows; rw [facts.1]; simp) (show r.hole.id = F.hole.id from id)
    exact noF (same ▸ done)
  refine ⟨splitOpen _ _ ok no (by simp [Ledger.splits,start,fresh]),?_,?_⟩
  · rw [s,split,if_pos ok,restoreTrail]; rfl
  · rw [s,← show (split start p).splits = (split start p).saved.splits from rfl,splitEntries,decide_eq_true ok]; rfl
theorem valid : refusal s record o = none := by
  have openF : openPart s record "F" := ⟨f,by simp [record,p],rfl,F,by rw [shape.1,facts.1]; simp,rfl,rfl,by rw [settled,shape.1]; exact noF⟩
  simp only [refusal,show o.holeId = "F" from rfl,openF,not_true_eq_false,if_false]
  simp [standing,shape.1,shape.2.1,shape.2.2,facts.1,record,absent,p,a,x,u,k,b,e,f,part,child,U,K,B,E,F,root,Example.whole,LifecycleStart.row,o,Cases.impossible,JudgeIndependent,usedReading,repeatedRevision,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]

theorem low : lower s p = [] := flat _ _ (by simp [shape.2.2,record,p,root,Example.whole,LifecycleStart.row,a,x,u,k,b,e,f,part])
theorem rows : s.mission.rows = [child p a,child p x,U,K,B,E,F] := by rw [shape.1,facts.1]
theorem ids : UniqueIds s.mission.rows := by simp [UniqueIds,rows,U,K,B,E,F,child,p,a,x,u,k,b,e,f,part]
theorem sources : relied s p U = ["A"] ∧ relied s p K = ["X"] ∧
    relied s p B = ["K"] ∧ relied s p E = ["K"] := by
  simp [relied,current,beforeSplit,basis,lastPass,shape.2.1,shape.2.2,record,U,K,B,E,child,p,u,k,b,e,part,root,Example.whole,LifecycleStart.row]
  decide
theorem first (g : String → Prop) (alive : ¬g "U") : credit s p g U := by
  refine earns _ _ _ _ ⟨rfl,"U",rfl⟩ alive ?_
  intro i hi
  have eq : i = "A" := by simpa [current,beforeSplit,lastPass,shape.2.1,U,child,p,u,part,root,Example.whole,LifecycleStart.row] using hi
  subst i
  exact .inr ⟨.inl (by simp [division,p,a,x,u,k,b,e,f,part]),by simp [shape.1,facts.2.2.1],by simp [supplies,shape.1,facts.2.2.1,facts.2.1]⟩
theorem second (g : String → Prop) (alive : ¬g "B") (up : credit s p g U) : credit s p g B := by
  refine earns _ _ _ _ ⟨rfl,"B",rfl⟩ alive ?_
  intro i hi
  have eq : i = "K" := by simpa [current,beforeSplit,lastPass,shape.2.1,B,child,p,b,part,root,Example.whole,LifecycleStart.row] using hi
  subst i
  refine .inr ⟨.inl (by simp [division,p,a,x,u,k,b,e,f,part]),by simp [shape.1,facts.2.2.2.2.2.1],fun v hv => .inr ⟨U,by simp [rows],up,?_⟩⟩
  simp [shape.1,show U.hole.id = "U" from rfl,facts.2.2.2.1]
  exact .inl (by simpa [shape.1,facts.2.2.2.2.2.1] using hv)

theorem staysAll : ¬gone s p "U" ∧ ¬gone s p "K" ∧ ¬gone s p "B" ∧ ¬gone s p "E" := by
  have up : ¬gone s p "U" := by
    refine supplied s p U (by simp [rows]) ids ⟨rfl,"U",rfl⟩ ?_
    intro i hi _
    rw [sources.1] at hi
    have eq : i = "A" := by simpa using hi
    subst i
    simp [missingFrom,shape.1,facts.2.2.1,supplies,facts.2.1]
  have bp : ¬gone s p "B" := by
    refine supplied s p B (by simp [rows]) ids ⟨rfl,"B",rfl⟩ ?_
    intro i hi _
    rw [sources.2.2.1] at hi
    have eq : i = "K" := by simpa using hi
    subst i
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    apply (Finset.mem_filter.mp hv).2
    exact .inr ⟨U,by simp [rows],first _ (by simp [up,show B.hole.id = "B" from rfl]),by
      simp [shape.1,show U.hole.id = "U" from rfl,facts.2.2.2.1]
      exact .inl (by simpa [shape.1,facts.2.2.2.2.2.1] using (Finset.mem_filter.mp hv).1)⟩
  have kp : ¬gone s p "K" := by
    refine supplied s p K (by simp [rows]) ids ⟨rfl,"K",rfl⟩ ?_
    intro i hi _
    rw [sources.2.1] at hi
    have eq : i = "X" := by simpa using hi
    subst i
    let g := fun j => gone s p j ∨ j = K.hole.id
    have u' := first g (by simp [g,up,show K.hole.id = "K" from rfl])
    have b' := second g (by simp [g,bp,show K.hole.id = "K" from rfl]) u'
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    apply (Finset.mem_filter.mp hv).2
    exact .inr ⟨B,by simp [rows],b',by
      simp [shape.1,show B.hole.id = "B" from rfl,facts.2.2.2.2.2.2.1]
      exact .inl (by simpa [shape.1,facts.2.2.2.2.1] using (Finset.mem_filter.mp hv).1)⟩
  exact ⟨up,kp,bp,
    supplied s p E (by simp [rows]) ids ⟨rfl,"E",rfl⟩ (by simp [sources.2.2.2,kp])⟩
theorem counter : let w := write s record o
    w.2.reason = none ∧ w.2.stayed = ["U","K","B","E"] ∧ w.2.withdrawn = [] ∧
    (∀ r ∈ [U,K,B,E], revise s p r ∈ w.1.mission.rows ∧
      credited w.1.mission (revise s p r)) ∧ finish w.1 = {0,1,2,3} := by
  rw [write,valid,show record.proposal = p from rfl]
  have ok := staysAll
  let g := gone s p
  have up := first g ok.1
  have bp := second g ok.2.2.1 up
  have kp : credit s p g K := by
    refine earns _ _ _ _ ⟨rfl,"K",rfl⟩ ok.2.1 ?_
    intro i hi
    have eq : i = "X" := by simpa [current,beforeSplit,lastPass,shape.2.1,K,child,p,k,part,root,Example.whole,LifecycleStart.row] using hi
    subst i
    refine .inr ⟨.inl (by simp [division,p,a,x,u,k,b,e,f,part]),by simp [shape.1,facts.2.2.2.2.1],fun v hv => .inr ⟨B,by simp [rows],bp,?_⟩⟩
    simp [shape.1,show B.hole.id = "B" from rfl,facts.2.2.2.2.2.2.1]
    exact .inl (by simpa [shape.1,facts.2.2.2.2.1] using hv)
  have ep : credit s p g E := by
    refine earns _ _ _ _ ⟨rfl,"E",rfl⟩ ok.2.2.2 ?_
    intro i hi
    have eq : i = "K" := by simpa [current,beforeSplit,lastPass,shape.2.1,E,child,p,e,part,root,Example.whole,LifecycleStart.row] using hi
    exact .inl ⟨K,by simp [rows],eq.symm,kp⟩
  have all : ∀ r ∈ [U,K,B,E], revise s p r ∈ (returned s p).mission.rows ∧
      credited (returned s p).mission (revise s p r) := by
    intro r hr
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact ⟨stays s p U (by simp [rows]) ok.1,creditAfter s p U (by simp [rows]) up⟩
    · exact ⟨stays s p K (by simp [rows]) ok.2.1,creditAfter s p K (by simp [rows]) kp⟩
    · exact ⟨stays s p B (by simp [rows]) ok.2.2.1,creditAfter s p B (by simp [rows]) bp⟩
    · exact ⟨stays s p E (by simp [rows]) ok.2.2.2,creditAfter s p E (by simp [rows]) ep⟩
  have lost : gone s p "A" ∧ gone s p "X" ∧ gone s p "F" := by
    refine ⟨seed _ _ ?_,seed _ _ ?_,seed _ _ ?_⟩ <;>
      simp [leaves,division,rows,U,K,B,E,F,child,p,a,x,u,k,b,e,f,part,Filled]
  refine ⟨rfl,?_,?_,all,?_⟩
  · simp [division,low,show p.parts.map Part.id = ["A","X","U","K","B","E","F"] from rfl,ok,lost]
  · simp [rows,show U.hole.id = "U" from rfl,show K.hole.id = "K" from rfl,show B.hole.id = "B" from rfl,
      show E.hole.id = "E" from rfl,ok,show ¬Filled (child p a) by simp [Filled,child,a,part],
      show ¬Filled (child p x) by simp [Filled,child,x,part],show ¬Filled F by simp [Filled,F,child,f,part]]
  have hit (r : Row) (hr : r ∈ [U,K,B,E]) (v : VF) (hv : v ∈ s.mission.wantOf r.hole.id) :
      v ∈ finish (returned s p) :=
    LifecycleFirstFit.factsHeld.mpr (.inr ⟨_,(all r hr).1,(all r hr).2,by rw [sameId]; exact hv⟩)
  ext v
  constructor
  · intro h
    rcases sourcesAfter s p v h with st|⟨r,hr,filled,_,goal⟩
    · simp [shape.1,facts.2.1] at st
      simp [st]
    simp [rows] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [shape.1,facts,U,K,B,E,F,child,p,a,x,u,k,b,e,f,part,Filled] at goal filled ⊢
    all_goals grind
  · intro h
    fin_cases v
    · exact hit U (by simp) _ (by simp [shape.1,show U.hole.id = "U" from rfl,facts.2.2.2.1])
    · exact hit U (by simp) _ (by simp [shape.1,show U.hole.id = "U" from rfl,facts.2.2.2.1])
    · exact hit B (by simp) _ (by simp [shape.1,show B.hole.id = "B" from rfl,facts.2.2.2.2.2.2.1])
    · exact hit E (by simp) _ (by simp [shape.1,show E.hole.id = "E" from rfl,facts.2.2.2.2.2.2.2.1])
    · simp at h

end Inquiry

namespace Dangling
open LifecyclePlanBoundary
abbrev VF := Fin 3
def root : Row := {Example.whole with belief := some ((1/2)^3)}
def start : Ledger VF :=
  let s := fresh LifecycleStart.Example.single (0 : VF)
  ⟨{s with mission := {s.mission with rows := [root], wantOf := fun _ => Finset.univ, stated := ⟨{1},fun _ _ => "given"⟩}}⟩
def part (i : String) (g : Finset VF) (ns : List String) (done : Bool) : Part VF :=
  ⟨i,i,.agent "agent",g,1/2,some (Example.ballot i i),Example.reading i,
    if done then some (i,{evidence .passingWitness with holeId := i,artifactRevision := "work"}) else none,ns⟩
def a := part "A" {1} [] false
def u := part "U" {0,1} ["A"] true
def f := part "F" {2} [] false
def p : Proposal VF :=
  ⟨root,"author","Combine",some (Example.reviewed root (0:VF) Finset.univ "Combine"),[a,u,f],
    "Both",some (Example.pattern root (0:VF) Finset.univ,.fits),fun _ => .mission,"",[],""⟩
theorem ok : accepts start p := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start,p],rfl⟩ (by simp [namesPresent,start,root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [p,before,root,a,u,f,part]
  · simp [p,start,used,root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      fresh,a,u,f,part]
    norm_num
    decide
  · intro v _
    fin_cases v <;> simp [p,a,u,f,part]
  · rw [show before p = (1/2:ℚ)^3 by norm_num [before,p,a,u,f,part],
      show p.parts.length = 3 from rfl,shares_equal (1/2) (by norm_num) 3 (by decide)]
    rfl
  · refine Example.exampleFit _ _ 0 Finset.univ rfl rfl rfl rfl (by simp [p,root,Example.whole,Filled]) ?_ ?_ rfl
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:VF) ∈ Finset.univ by simp))
      simp [start,root,Example.whole,LifecycleStart.row,Filled,fresh] at h
    · intro v _
      fin_cases v <;> simp [p,a,u,f,part]
  · simp [p,a,u,f,part,BuiltOK,JudgeIndependent,evidence,LifecycleTurn.Examples.obs,provisional,Example.reading]
  · simp [p,root,Example.whole,LifecycleStart.row]
  · simp [p,a,u,f,part]
  · apply noSpare
    · simp [reservedNames,start,fresh]
    · simp [rowFacts,start,p,a,u,f,part,fresh]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,p,voteOK,observedBy,a,u,f,part,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,p,a,u,f,part,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
def s := (split start p).saved
def t := install start.saved p
def record : Entry VF := ⟨start.saved,p,true,p.parts.map Part.posterior,false⟩
def o := Cases.impossible "F"
def m := t.mission
def U := child p u
def F := child p f
theorem facts : m.rows = [child p a,U,F] ∧ m.stated.holds = {1} ∧
  m.wantOf "A" = {1} ∧ m.wantOf "U" = {0,1} ∧ m.wantOf "F" = {2} := by
  simp [m,t,install,replace,goals,start,p,a,u,f,part,root,Example.whole,LifecycleStart.row,U,F]
theorem noF : ¬ settled t F := by
  rintro (c|⟨_,sub⟩)
  · have ff := creditFilled _ _ c
    simp [Filled,F,child,p,f,part] at ff
  · have h := LifecycleFirstFit.factsHeld.mp (sub (show (2:VF) ∈ t.mission.wantOf F.hole.id from by
      change (2:VF) ∈ m.wantOf "F"
      simp [facts.2.2.2.2]))
    change (2:VF) ∈ m.stated.holds ∨ ∃ r ∈ m.rows, credited m r ∧ (2:VF) ∈ m.wantOf r.hole.id at h
    rcases h with st|⟨r,hr,c,g⟩
    · simp [facts.2.1] at st
    have ff := creditFilled _ _ c
    simp [facts.1] at hr
    rcases hr with rfl|rfl|rfl
    · simp [Filled,child,p,a,part] at ff
    · simp [show U.hole.id = "U" from rfl,facts.2.2.2.1] at g
    · simp [Filled,F,child,p,f,part] at ff
theorem shape : s.mission = m ∧ s.trail = [] ∧ s.splits = [record] := by
  have no : ¬ complete t p := by
    intro h
    obtain ⟨r,hr,id,_,done⟩ := h f (by simp [p])
    have same := List.inj_on_of_nodup_map (install_unique ok.1) hr
      (show F ∈ t.mission.rows by change F ∈ m.rows; rw [facts.1]; simp) (show r.hole.id = F.hole.id from id)
    exact noF (same ▸ done)
  refine ⟨splitOpen _ _ ok no (by simp [Ledger.splits,start,fresh]),?_,?_⟩
  · rw [s,split,if_pos ok,restoreTrail]; rfl
  · rw [s,← show (split start p).splits = (split start p).saved.splits from rfl,splitEntries,decide_eq_true ok]; rfl
theorem valid : refusal s record o = none := by
  have openF : openPart s record "F" := ⟨f,by simp [record,p],rfl,F,by rw [shape.1,facts.1]; simp,rfl,rfl,by rw [settled,shape.1]; exact noF⟩
  simp only [refusal,show o.holeId = "F" from rfl,openF,not_true_eq_false,if_false]
  simp [standing,shape.1,shape.2.1,shape.2.2,facts.1,record,absent,p,a,u,f,part,child,U,F,root,Example.whole,LifecycleStart.row,o,Cases.impossible,JudgeIndependent,usedReading,repeatedRevision,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]

theorem dangling : let w := write s record o
    w.2.reason = none ∧ w.2.removed = ["A","F"] ∧
    w.2.discharged = [(U,"A",{1})] ∧
    (revise s p U).needs = some [] ∧ credited w.1.mission (revise s p U) ∧
    (0:VF) ∈ finish w.1 := by
  have low : lower s p = [] := flat _ _ (by simp [shape.2.2,record,p,root,Example.whole,LifecycleStart.row,a,u,f,part])
  have rs : s.mission.rows = [child p a,U,F] := by rw [shape.1,facts.1]
  have lost : gone s p "A" ∧ gone s p "F" := by
    refine ⟨seed _ _ ?_,seed _ _ ?_⟩ <;> simp [leaves,division,rs,U,F,child,p,a,u,f,part,Filled]
  have stay : ¬gone s p "U" := by
    refine supplied s p U (by simp [rs]) (by simp [UniqueIds,rs,U,F,child,p,a,u,f,part]) ⟨rfl,"U",rfl⟩ ?_
    intro i hi _
    have eq : i = "A" := by simpa [relied,current,beforeSplit,basis,lastPass,shape.2.1,shape.2.2,record,U,child,p,u,part,root,Example.whole,LifecycleStart.row] using hi
    subst i
    simp [missingFrom,shape.1,facts.2.2.1,supplies,facts.2.1]
  rw [write,valid,show record.proposal = p from rfl]
  have new : (revise s p U).needs = some [] := by
    rw [revise,if_neg (show ¬gone s p U.hole.id from stay),if_neg (not_not.mpr (show Filled U from ⟨rfl,"U",rfl⟩))]
    have pre : ¬beforeSplit s p U := by simp [beforeSplit,lastPass,shape.2.1]
    rw [if_neg pre]
    simp [show U.needs = some ["A"] from rfl,removedName,division,low,show p.parts.map Part.id = ["A","U","F"] from rfl,lost]
  have c := (freeCredit (returned s p).mission (revise s p U) (by rw [new];rfl)).mpr
    ((stillFilled s p U).mpr ⟨⟨rfl,"U",rfl⟩,stay⟩)
  refine ⟨rfl,?_,?_,new,c,LifecycleFirstFit.factsHeld.mpr (.inr ⟨_,stays s p U (by simp [rs]) stay,c,?_⟩)⟩
  · simp [division,low,show p.parts.map Part.id = ["A","U","F"] from rfl,stay,lost]
  · have pre : ¬beforeSplit s p U := by simp [beforeSplit,lastPass,shape.2.1]
    have active : Filled U ∧ ¬gone s p U.hole.id ∧ ¬beforeSplit s p U := ⟨⟨rfl,"U",rfl⟩,stay,pre⟩
    have aNo : ¬Filled (child p a) := by simp [Filled,child,a,part]
    have fNo : ¬Filled F := by simp [Filled,F,child,f,part]
    simp only [rs,List.flatMap_cons,List.flatMap_nil,if_pos active,if_neg (not_and_of_not_left _ aNo),
      if_neg (not_and_of_not_left _ fNo),List.nil_append,List.append_nil]
    simp [show U.needs = some ["A"] from rfl,removedName,division,low,lost,shape.1,facts.2.2.1,show p.parts.map Part.id = ["A","U","F"] from rfl]
  · change (0:VF) ∈ s.mission.wantOf (revise s p U).hole.id
    rw [sameId,show U.hole.id = "U" from rfl]; simp [shape.1,facts.2.2.2.1]

end Dangling

namespace Small
open LifecyclePlanBoundary
open Nested (F outer one a b root)

def A := child outer a
def B := {fill (child outer b) with belief := some (9/10)}
def E := {B with hole := {B.hole with id := "E",typing := .filled "E"},needs := some ["B"]}
def pass (i : String) := {evidence .passingWitness with holeId := i,artifactRevision := "work"}
def table (ids : List String) : SavedOn F := {one.saved with
  mission := {one.saved.mission with rows := [A,B,E], wantOf := fun i =>
    if i = "A" then {0,1} else if i = "B" then {2} else if i = "E" then {1} else Finset.univ}
  trail := [.fill "B" (pass "B") (1/2) (9/10) ids, .fill "E" (pass "E") (1/2) (9/10) ["B"]]}
def s := table ["A"]
def t := table []
def o := impossible "A"
theorem creditB (ids : List String) : credited (table ids).mission B :=
  (freeCredit _ _ rfl).mpr ⟨rfl,"B",rfl⟩
theorem creditE (ids : List String) : credited (table ids).mission E := by
  refine creditRule _ _ ⟨rfl,"E",rfl⟩ ?_
  intro i hi
  have eq : i = "B" := by simpa [E] using hi
  subst i
  exact ⟨B,by simp [table],rfl,.inl (creditB ids)⟩
theorem ok (ids : List String) : refusal (table ids) outerEntry o = none := by
  have active : openPart (table ids) outerEntry "A" := by
    refine ⟨a,by simp [outerEntry,outer,Nested.plan],rfl,A,by simp [table],rfl,rfl,?_⟩
    rintro (c|⟨_,sub⟩)
    · have h := creditFilled _ _ c
      simp [Filled,A,child,outer,Nested.plan,a,Nested.part] at h
    · have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ (table ids).mission.wantOf A.hole.id by
        simp [table,A,child,outer,Nested.plan,a,Nested.part]))
      have empty : (table ids).mission.stated.holds = ∅ := by
        change one.saved.mission.stated.holds = ∅
        rw [Nested.oneMission]; rfl
      rcases h with st|⟨r,hr,c,g⟩
      · simp [empty] at st
      simp [table] at hr
      rcases hr with rfl|rfl|rfl
      · have h := creditFilled _ _ c
        simp [Filled,A,child,outer,Nested.plan,a,Nested.part] at h
      · simp [table,show B.hole.id = "B" from rfl] at g
      · simp [table,show E.hole.id = "E" from rfl] at g
  have entries : one.saved.splits = [outerEntry] := by
    rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
      splitEntries,decide_eq_true Nested.first];rfl
  unfold refusal
  simp only [show o.holeId = "A" from rfl,active,not_true_eq_false,if_false]
  simp [standing,table,entries,outerEntry,absent,outer,Nested.plan,root,Example.whole,LifecycleStart.row,
    A,B,E,a,b,Nested.part,child,fill,o,impossible,JudgeIndependent,usedReading,repeatedRevision,
    pass,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  rintro _ _ _ _ _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp
theorem source (ids : List String) : (basis (table ids) B).2 = ids ∧ (basis (table ids) E).2 = ["B"] := by
  simp [basis,lastPass,table,pass,evidence,LifecycleTurn.Examples.obs,show B.hole.id = "B" from rfl,
    show E.hole.id = "E" from rfl,show B.hole.typing = .filled "B" from rfl,show E.hole.typing = .filled "E" from rfl]
theorem low (ls : List String) : lower (table ls) outer = [] :=
  flat _ _ (by
    have entries : one.saved.splits = [outerEntry] := by
      rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
        splitEntries,decide_eq_true Nested.first];rfl
    simp [table,entries,outerEntry,outer,Nested.plan,root,Example.whole,LifecycleStart.row,a,b,Nested.part])
theorem uniqueTable (ls : List String) : UniqueIds (table ls).mission.rows := by
  simp [UniqueIds,table,show A.hole.id = "A" from rfl,show B.hole.id = "B" from rfl,show E.hole.id = "E" from rfl]
theorem lost (ls : List String) : gone (table ls) outer "A" :=
  seed _ _ (by simp [leaves,division,table,outer,Nested.plan,A,B,E,child,fill,a,b,Nested.part,Filled])
theorem small : let w := write s outerEntry o
    w.2.reason = none ∧ w.2.removed = ["A","B"] ∧
    w.2.withdrawn = [(B,[("A",{0,1})]),(E,[("B",{2})])] ∧
    (revise s outer E).needs = some ["initial"] ∧ ¬Filled (revise s outer E) := by
  have aLost : gone s outer "A" := lost _
  have eb : relied s outer B = ["A"] ∧ relied s outer E = ["B"] := by
    rw [relied,relied,show s = table ["A"] from rfl,(source _).1,(source _).2]
    simp [current,beforeSplit,lastPass,table,B,E,fill,child,outer,Nested.plan,a,b,Nested.part,pass,evidence,LifecycleTurn.Examples.obs,root,Example.whole,LifecycleStart.row]
    decide
  have no (g : String → Prop) (h : g "B") (z : Row) (c : credit s outer g z)
      (hz : z ∈ s.mission.rows) : False := by
    apply c (fun t => t ∈ s.mission.rows → False) _ hz
    intro t f alive hs ht
    simp [s,table] at ht
    rcases ht with rfl|rfl|rfl
    · simp [Filled,A,child,Nested.a,Nested.part] at f
    · exact alive h
    · have need : "B" ∈ current s outer E := by
        simp [current,beforeSplit,lastPass,s,table,E,B,fill,child,outer,Nested.plan,Nested.b,Nested.part,pass,evidence,LifecycleTurn.Examples.obs,root,Example.whole,LifecycleStart.row]
      rcases hs "B" need with ⟨u,hu,_,c⟩|⟨_,_,all⟩
      · exact c hu
      · rcases all 2 (by simp [s,table]) with st|⟨u,hu,c,_⟩
        · change (2:F) ∈ one.saved.mission.stated.holds at st
          rw [Nested.oneMission] at st
          exact Finset.notMem_empty 2 st
        · exact c hu
  have noneB : missingFrom s outer (gone s outer) B "A" = {0,1} := by
    have empty : s.mission.stated.holds = ∅ := by change one.saved.mission.stated.holds = ∅; rw [Nested.oneMission];rfl
    ext v
    rw [missingFrom,Finset.mem_filter]
    constructor
    · exact fun h => by simpa [s,table] using h.1
    · intro hv
      refine ⟨by simpa [s,table] using hv,?_⟩
      rintro (st|⟨z,hz,c,w⟩)
      · simp [empty] at st
      · exact no _ (.inr rfl) z c hz
  have bLost : gone s outer "B" := propagates s outer aLost ⟨B,by simp [s,table],rfl,⟨rfl,"B",rfl⟩,by simp [eb],by rw [noneB];simp⟩
  have noneE : missingFrom s outer (gone s outer) E "B" = {2} := by
    have empty : s.mission.stated.holds = ∅ := by change one.saved.mission.stated.holds = ∅; rw [Nested.oneMission];rfl
    ext v
    rw [missingFrom,Finset.mem_filter]
    constructor
    · exact fun h => by simpa [s,table] using h.1
    · intro hv
      refine ⟨by simpa [s,table] using hv,?_⟩
      rintro (st|⟨z,hz,c,w⟩)
      · simp [empty] at st
      · exact no _ (.inl bLost) z c hz
  have eLost : gone s outer "E" := propagates s outer bLost ⟨E,by simp [s,table],rfl,⟨rfl,"E",rfl⟩,by simp [eb],by rw [noneE];simp⟩
  rw [write,show refusal s outerEntry o = none from ok _,show outerEntry.proposal = outer from rfl]
  have rB : B.hole.id = "B" := rfl
  have rE : E.hole.id = "E" := rfl
  have a : ¬Filled A := by simp [Filled,A,child,Nested.a,Nested.part]
  have fB : Filled B := ⟨rfl,"B",rfl⟩
  have fE : Filled E := ⟨rfl,"E",rfl⟩
  have goneE : gone s outer E.hole.id := eLost
  simp only [division,show lower s outer = [] from low _,show outer.parts.map Part.id = ["A","B"] from rfl,
    show s.mission.rows = [A,B,E] from rfl,revise,if_pos goneE,List.filter_cons,List.filter_nil,
    decide_eq_true (show Filled B ∧ gone s outer B.hole.id from ⟨fB,bLost⟩),
    decide_eq_true (show Filled E ∧ gone s outer E.hole.id from ⟨fE,eLost⟩),decide_eq_false (not_and_of_not_left _ a)]
  simp [aLost,bLost,causes,eb,noneB,noneE,
    redirect,show E.needs = some ["B"] from rfl,show outer.parent.hole.id = "initial" from rfl,
    show outer.parts.map Part.id = ["A","B"] from rfl,division,show lower s outer = [] from low _,Filled]
  decide
theorem outside : let w := write t outerEntry o
    w.2.reason = none ∧ w.2.withdrawn = [] ∧ revise t outer E = E ∧
    credited w.1.mission E := by
  have eb : relied t outer B = [] ∧ relied t outer E = ["B"] := by
    rw [relied,relied,show t = table [] from rfl,(source _).1,(source _).2]
    simp [current,beforeSplit,lastPass,table,B,E,fill,child,outer,Nested.plan,a,b,Nested.part,pass,evidence,LifecycleTurn.Examples.obs,root,Example.whole,LifecycleStart.row]
    decide
  have keep : ¬gone t outer "B" := supplied t outer B (by simp [t,table]) (uniqueTable _) ⟨rfl,"B",rfl⟩ (by simp [eb])
  have stay : ¬gone t outer "E" := supplied t outer E (by simp [t,table]) (uniqueTable _) ⟨rfl,"E",rfl⟩ (by simp [eb,keep])
  have new : revise t outer E = E := unchangedNeeds _ _ _ stay ⟨rfl,"E",rfl⟩
    (by simp [beforeSplit,lastPass,t,table,pass,evidence,LifecycleTurn.Examples.obs,E,B,fill,child,outer,Nested.plan,a,b,Nested.part,root,Example.whole,LifecycleStart.row])
    (by simp [show E.needs = some ["B"] from rfl,removedName,keep])
  rw [write,show refusal t outerEntry o = none from ok _,show outerEntry.proposal = outer from rfl]
  refine ⟨rfl,?_,new,?_⟩
  · simp [show t.mission.rows = [A,B,E] from rfl,show B.hole.id = "B" from rfl,show E.hole.id = "E" from rfl,
      keep,stay,show ¬Filled A by simp [Filled,A,child,Nested.a,Nested.part]]
  · rw [← new]
    apply creditAfter _ _ _ (by simp [t,table])
    apply earns _ _ _ _ ⟨rfl,"E",rfl⟩ stay
    intro i hi
    have eq : i = "B" := by simpa [current,beforeSplit,lastPass,t,table,pass,evidence,LifecycleTurn.Examples.obs,E,B,fill,child,outer,Nested.plan,a,b,Nested.part,root,Example.whole,LifecycleStart.row] using hi
    exact .inl ⟨B,by simp [t,table],eq.symm,earns _ _ _ _ ⟨rfl,"B",rfl⟩ keep (by simp [supports,current,beforeSplit,lastPass,t,table,pass,evidence,LifecycleTurn.Examples.obs,B,fill,child,outer,Nested.plan,a,b,Nested.part,root,Example.whole,LifecycleStart.row])⟩

/-- Supplied variant: a prior pass names the parent but the present needs
list only B. This is not the whole list route would have installed. -/
def earlier : SavedOn F := {t with trail :=
  [.fill "B" (pass "B") (1/2) (9/10) [], .fill "E" (pass "E") (1/2) (9/10) ["initial"]]}

theorem waitsAfter : let w := write earlier outerEntry o
    w.2.reason = none ∧ credited earlier.mission E ∧
    revise earlier outer E ∈ w.1.mission.rows ∧
    ¬credited w.1.mission (revise earlier outer E) ∧ waitsFor w.1 (revise earlier outer E) := by
  have yes : refusal earlier outerEntry o = none := by
    have old := ok []
    unfold refusal at old ⊢
    have oldStanding : standing earlier outerEntry = standing (table []) outerEntry := rfl
    have oldOpen : openPart earlier outerEntry o.holeId = openPart (table []) outerEntry o.holeId := rfl
    rw [oldStanding,oldOpen]
    have used : ¬usedReading earlier o := by
      have es : one.saved.splits = [outerEntry] := by
        rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
          splitEntries,decide_eq_true Nested.first];rfl
      simp [usedReading,repeatedRevision,earlier,t,table,es,outerEntry,outer,Nested.plan,a,b,Nested.part,
        pass,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,o,impossible]
      rintro _ _ _ _ _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp
    split_ifs at old ⊢ <;> first | contradiction | rfl | simp_all
  have hd : lower earlier outer = [] := by
    apply flat
    exact fun e h => (by
      have es : one.saved.splits = [outerEntry] := by
        rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
          splitEntries,decide_eq_true Nested.first];rfl
      simp [earlier,t,table,es] at h
      subst e
      simp [outerEntry,outer,Nested.plan,root,Example.whole,LifecycleStart.row,Nested.a,Nested.b,Nested.part])
  have pre : beforeSplit earlier outer E := by
    simp [beforeSplit,lastPass,earlier,pass,evidence,LifecycleTurn.Examples.obs,show E.hole.id = "E" from rfl,show E.hole.typing = .filled "E" from rfl,show outer.parent.hole.id = "initial" from rfl]
  have needs : relied earlier outer E = ["initial"] := by
    rw [relied,current,if_pos pre]
    simp [basis,lastPass,earlier,pass,evidence,LifecycleTurn.Examples.obs,show E.hole.id = "E" from rfl,
      show E.hole.typing = .filled "E" from rfl,redirect,show E.needs = some ["B"] from rfl,
      division,show outer.parts.map Part.id = ["A","B"] from rfl,show outer.parent.hole.id = "initial" from rfl]
    decide
  have stay : ¬gone earlier outer "E" := by
    intro h
    refine (least earlier outer (fun i => i ≠ "initial" ∧ i ≠ "E") ?_ ?_ "E" h).2 rfl
    · intro i hi
      simp only [leaves,division,hd,List.flatMap_nil,List.append_nil] at hi
      simp [outer,Nested.plan,a,b,Nested.part] at hi
      rcases hi.1 with rfl|rfl <;> decide
    · intro i j hi step
      obtain ⟨v,hv,rfl,_,mem,_⟩ := step
      simp [earlier,t,table] at hv
      rcases hv with rfl|rfl|rfl
      · decide
      · decide
      · rw [needs] at mem
        exact (hi.1 (by simpa using mem)).elim
  have after : (revise earlier outer E).needs = some ["initial"] := by
    rw [revise,if_neg (show ¬gone earlier outer E.hole.id from stay),if_neg (not_not.mpr (show Filled E from ⟨rfl,"E",rfl⟩)),if_pos pre]
    simp [redirect,show E.needs = some ["B"] from rfl,division,hd,show outer.parts.map Part.id = ["A","B"] from rfl,show outer.parent.hole.id = "initial" from rfl]
    decide
  rw [write,yes,show outerEntry.proposal = outer from rfl]
  refine ⟨rfl,creditE [],stays earlier outer E (by simp [earlier,t,table]) stay,?_,
    ⟨parentBack earlier outer,List.mem_cons_self,by simp [parentBack,Filled],.single ⟨List.mem_cons_self,by rw [after];exact List.mem_singleton.mpr rfl⟩⟩⟩
  intro c
  let m := (returned earlier outer).mission
  have miss : (0:F) ∉ finish (returned earlier outer) := by
    intro h
    rcases sourcesAfter _ _ _ h with st|⟨r,hr,f,_,w⟩
    · change (0:F) ∈ one.saved.mission.stated.holds at st
      rw [Nested.oneMission] at st
      exact Finset.notMem_empty 0 st
    · simp [earlier,t,table] at hr
      rcases hr with rfl|rfl|rfl
      · simp [Filled,A,child,a,Nested.part] at f
      · simp [earlier,t,table,show B.hole.id = "B" from rfl] at w
      · simp [earlier,t,table,show E.hole.id = "E" from rfl] at w
  have sup := c (fun r => Filled r ∧ LifecyclePlanBoundary.supports m (credited m) r) (fun r f h =>
    ⟨f,by
      intro i hi
      obtain ⟨t,ht,id,d⟩ := h i hi
      refine ⟨t,ht,id,?_⟩
      rcases d with d|⟨ne,all⟩
      · exact .inl (creditRule _ _ d.1 d.2)
      · refine .inr ⟨ne,fun v hv => ?_⟩
        rcases all v hv with st|⟨u,hu,d,w⟩
        · exact .inl st
        · exact .inr ⟨u,hu,creditRule _ _ d.1 d.2,w⟩⟩)
  obtain ⟨z,hz,id,alt⟩ := sup.2 "initial" (by simp [after])
  rcases alt with a|⟨_,all⟩
  · have f := creditFilled _ _ a
    obtain ⟨u,hu,rfl,_,_⟩ := originalFill earlier outer z hz f
    rw [sameId] at id
    simp [earlier,t,table] at hu
    rcases hu with rfl|rfl|rfl <;> contradiction
  · exact miss (LifecycleFirstFit.factsHeld.mpr (all 0 (by change (0:F) ∈ t.mission.wantOf "initial";simp [t,table])))

/-- Supplied table only. The already inconsistent pass in Small assumes A
despite having no need. Give E its own name as a need, and B's goal. -/
def loopRow : Row := {E with needs := some ["E"]}
def loopTable : SavedOn F := {s with mission := {s.mission with rows := [A,B,loopRow], wantOf := fun i => if i = "E" then {2} else s.mission.wantOf i}, trail := [.fill "B" (pass "B") (1/2) (9/10) ["A"], .fill "E" (pass "E") (1/2) (9/10) []]}

theorem cycle :
    let w := write loopTable outerEntry o
    w.2.reason = none ∧ credited loopTable.mission loopRow ∧
    loopRow ∈ w.1.mission.rows ∧ ¬credited w.1.mission loopRow ∧ ¬waitsFor w.1 loopRow := by
  have yes : refusal loopTable outerEntry o = none := by
    have active : openPart loopTable outerEntry "A" := by
      refine ⟨a,by simp [outerEntry,outer,Nested.plan],rfl,A,by simp [loopTable],rfl,rfl,?_⟩
      rintro (c|⟨_,sub⟩)
      · have h := creditFilled _ _ c
        simp [Filled,A,child,outer,Nested.plan,a,Nested.part] at h
      · have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ loopTable.mission.wantOf A.hole.id by
          simp [loopTable,s,table,A,child,outer,Nested.plan,a,Nested.part]))
        rcases h with st|⟨r,hr,c,g⟩
        · change (0:F) ∈ one.saved.mission.stated.holds at st
          rw [Nested.oneMission] at st
          exact Finset.notMem_empty 0 st
        · simp [loopTable] at hr
          rcases hr with rfl|rfl|rfl
          · have h := creditFilled _ _ c
            simp [Filled,A,child,outer,Nested.plan,a,Nested.part] at h
          · simp [loopTable,s,table,show B.hole.id = "B" from rfl] at g
          · simp [loopTable,show loopRow.hole.id = "E" from rfl] at g
    have entries : one.saved.splits = [outerEntry] := by
      rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
        splitEntries,decide_eq_true Nested.first];rfl
    unfold refusal
    simp only [show o.holeId = "A" from rfl,active,not_true_eq_false,if_false]
    simp [standing,loopTable,s,table,entries,outerEntry,absent,outer,Nested.plan,root,Example.whole,LifecycleStart.row,
      A,B,E,loopRow,a,b,Nested.part,child,fill,o,impossible,JudgeIndependent,usedReading,repeatedRevision,
      pass,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
    rintro _ _ _ _ _ _ (⟨_,rfl,_⟩|⟨_,rfl,_⟩) <;> simp
  have parent : lower loopTable outer = [] :=
    flat _ _ (by
      have entries : one.saved.splits = [outerEntry] := by
        rw [one,← show (split Nested.start outer).splits = (split Nested.start outer).saved.splits from rfl,
          splitEntries,decide_eq_true Nested.first];rfl
      simp [loopTable,s,table,entries,outerEntry,outer,Nested.plan,root,Example.whole,LifecycleStart.row,a,b,Nested.part])
  have hi : gone loopTable outer "A" :=
    seed _ _ (by simp [leaves,division,loopTable,outer,Nested.plan,A,B,loopRow,E,child,fill,a,b,Nested.part,Filled])
  have goneB : gone loopTable outer "B" := by
    refine propagates _ _ hi ⟨B,by simp [loopTable],rfl,⟨rfl,"B",rfl⟩,?_,0,Finset.mem_filter.mpr ⟨by simp [loopTable,s,table],?_⟩⟩
    · simp [relied,basis,lastPass,loopTable,s,table,pass,evidence,LifecycleTurn.Examples.obs,show B.hole.id = "B" from rfl,show B.hole.typing = .filled "B" from rfl]
    · rintro (st|⟨r,hr,c,g⟩)
      · change (0:F) ∈ one.saved.mission.stated.holds at st
        rw [Nested.oneMission] at st
        exact Finset.notMem_empty 0 st
      · simp [loopTable] at hr
        rcases hr with rfl|rfl|rfl
        · have f := c Filled (fun _ f _ _ => f)
          simp [Filled,A,child,a,Nested.part] at f
        · exact (c (fun u => u.hole.id ≠ "B") (fun _ _ alive _ id => alive (.inr id))) rfl
        · simp [loopTable,show loopRow.hole.id = "E" from rfl] at g
  have stay : ¬gone loopTable outer "E" := by
    intro h
    refine least _ _ (fun j => j ≠ "E") ?_ ?_ _ h rfl
    · intro i hi
      simp only [leaves,division,parent,List.flatMap_nil,List.append_nil] at hi
      simp [outer,Nested.plan,a,b,Nested.part] at hi
      rcases hi.1 with rfl|rfl <;> decide
    · intro i j alive step
      obtain ⟨r,hr,rfl,_,need,_⟩ := step
      simp [loopTable] at hr
      rcases hr with rfl|rfl|rfl
      · decide
      · decide
      · apply (alive ?_).elim
        simp [relied,basis,lastPass,current,beforeSplit,loopTable,s,table,pass,evidence,LifecycleTurn.Examples.obs,
          show loopRow.hole.id = "E" from rfl,show loopRow.hole.typing = .filled "E" from rfl,show loopRow.needs = some ["E"] from rfl,
          outer,Nested.plan,root,Example.whole,LifecycleStart.row] at need
        exact need
  have f : Filled loopRow := ⟨rfl,"E",rfl⟩
  have new : revise loopTable outer loopRow = loopRow := unchangedNeeds _ _ _ stay f
    (by simp [beforeSplit,lastPass,loopTable,s,table,pass,evidence,LifecycleTurn.Examples.obs,show loopRow.hole.id = "E" from rfl,show loopRow.hole.typing = .filled "E" from rfl,outer,Nested.plan,root,Example.whole,LifecycleStart.row])
    (by simp [show loopRow.needs = some ["E"] from rfl,removedName,stay])
  have rows : (returned loopTable outer).mission.rows = [parentBack loopTable outer,loopRow] := by
    simp only [returned,show loopTable.mission.rows = [A,B,loopRow] from rfl,retained,division,parent,List.flatMap_nil,List.append_nil]
    simp [show outer.parts.map Part.id = ["A","B"] from rfl,
      show A.hole.id = "A" from rfl,show B.hole.id = "B" from rfl,show loopRow.hole.id = "E" from rfl,hi,goneB,stay,new]
  rw [write,yes,show outerEntry.proposal = outer from rfl]
  refine ⟨rfl,?_,by rw [rows];simp,?_,?_⟩
  · apply creditRule _ _ f
    intro i hi
    have eq : i = "E" := by simpa [show loopRow.needs = some ["E"] from rfl] using hi
    subst i
    refine ⟨loopRow,by simp [loopTable],rfl,.inr ⟨by simp [loopTable],fun v hv => .inr ⟨B,by simp [loopTable],
      (freeCredit _ _ rfl).mpr ⟨rfl,"B",rfl⟩,?_⟩⟩⟩
    simpa [loopTable,s,table,show B.hole.id = "B" from rfl] using hv
  · intro c
    let m := (returned loopTable outer).mission
    apply c (fun t => t ∈ m.rows → False) _ (by rw [show m.rows = _ from rows];simp)
    intro t ft hs ht
    rw [show m.rows = _ from rows] at ht
    simp at ht
    rcases ht with rfl|rfl
    · simp [Filled,parentBack] at ft
    · obtain ⟨u,hu,_,a|⟨_,all⟩⟩ := hs "E" (by simp [show loopRow.needs = some ["E"] from rfl])
      · exact a hu
      · rcases all 2 (by change (2:F) ∈ loopTable.mission.wantOf "E";simp [loopTable]) with st|⟨u,hu,c,_⟩
        · change (2:F) ∈ one.saved.mission.stated.holds at st
          rw [Nested.oneMission] at st
          exact Finset.notMem_empty 2 st
        · exact c hu
  · rintro ⟨t,ht,no,path⟩
    have eq : t = loopRow := by
      clear no ht
      induction path with
      | refl => rfl
      | tail _ step ih =>
        rw [ih,rows] at step
        simp [show loopRow.needs = some ["E"] from rfl] at step
        rcases step.1 with h|h
        · rw [h] at step
          exact ((by decide : "initial" ≠ "E") step.2).elim
        · exact h
    exact no (eq ▸ f)

end Small

namespace Inquiry2
open LifecyclePlanBoundary
open Nested (Four view4)

def root := {Nested.root with belief := some (1/2)}
def a4 := {Nested.a4 with share := 3/4}
def b4 := {Nested.b4 with share := 2/3}
def outer4 := {Nested.outer4 with parent := root, parts := [a4,b4]}
def c4 := Cases.Counterexample.c4
def priorStart : SavedOn Four := {Cases.Counterexample.start4.saved with mission :=
  {Cases.Counterexample.start4.saved.mission with rows := [root,c4]}}
def ev := {evidence .passingWitness with holeId := "C",artifactRevision := "fill"}
def passed := apply view4 priorStart (.attemptFill "C") (.fill "C" ev ["initial"])
def cDone := {c4 with hole := {c4.hole with typing := .filled "C"},belief := some (9/10)}
def start4 : Ledger Four := ⟨passed⟩
theorem initial : passed.mission.rows = [root,cDone] ∧ passed.trail = [.fill "C" ev (1/2) (9/10) ["initial"]] ∧ passed.splits = [] ∧ passed.mission.stated.holds = ∅ ∧ passed.mission.wantOf = priorStart.mission.wantOf := by
  have asn : assumed priorStart c4 = ["initial"] := by
    simp [assumed,met,priorStart,Cases.Counterexample.start4,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row,settled,Filled,LifecycleFirstFit.facts,creditedRows,held,Finset.subset_iff,beats,prior, fresh]
    exact ⟨1,fun _ => rfl⟩
  have ok : canFill priorStart c4 "C" := by
    refine ⟨⟨by simp [priorStart],rfl⟩,by decide,rfl,⟨"C",rfl⟩,?_⟩
    rw [waitingNeed,asn]
    simp [c4,Cases.Counterexample.c4]
  have pre : priorStart.mission.rows.find? (fun r => r.hole.id == "C") = some c4 := rfl
  have no : ¬ repeatedRevision priorStart "C" ev := by simp [repeatedRevision,priorStart,Cases.Counterexample.start4,fresh]
  rw [passed,apply,if_neg (by simp [seenFill,priorStart,Cases.Counterexample.start4,fresh])]
  dsimp only
  rw [pre]
  dsimp only
  rw [if_pos (by simp [ok,asn,ev,JudgeIndependent,evidence,LifecycleTurn.Examples.obs]; exact ⟨rfl,rfl⟩)]
  simp [writeFill,restoreCompleted,priorStart,Cases.Counterexample.start4,fresh,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row,ev,evidence,LifecycleTurn.Examples.obs,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
  norm_num
theorem allowed4 : accepts start4 outer4 := by
  refine ⟨⟨typedParent _ _ ⟨by simp [start4,initial.1,outer4],rfl⟩ (by simp [namesPresent,start4,initial.1,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row]),rfl,?_,by decide,by decide,by simp [start4,initial.1,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row],
      by decide,by decide,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · norm_num [outer4,Nested.outer4,before,root,Nested.root,Example.whole,a4,b4]
  · simp [outer4,Nested.outer4,start4,Ledger.splits,initial.1,initial.2.1,initial.2.2.1,mentioned,ev,evidence,LifecycleTurn.Examples.obs,initial.2.2.2.2,priorStart,Cases.Counterexample.start4,used,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row,LifecycleStart.Example.single,
      fresh,a4,b4,Nested.a4,Nested.b4]
    norm_num
    decide
  · intro v _
    fin_cases v <;> simp [outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row]
  · rw [show before outer4 = (1/2:ℚ) by norm_num [before,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4],
      show outer4.parts.length = 2 from rfl,Example.halfShares]
    rfl
  · refine ⟨_,_,rfl,rfl,⟨by simp [Example.pattern],?_,by simp [start4,initial.2.1,writtenBy]⟩,?_,?_⟩
    · intro i hi
      refine ⟨"Both",rfl,rfl,by simp [outer4,Nested.outer4,root,Nested.root,Example.whole,Filled],
        ⟨rfl,rfl,?_,by simp [Example.pattern],by simp [Example.pattern],by simp [Example.pattern]⟩,
        rfl,?_,⟨⟨0,by simp [Example.pattern]⟩,⟨rfl,rfl⟩,rfl,rfl⟩⟩
      · intro _ _
        simp [Example.pattern]; decide
      · intro sub
        have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:Four) ∈ start4.saved.mission.wantOf outer4.parent.hole.id by simp [start4,initial.2.2.2.2,priorStart,Cases.Counterexample.start4,outer4,Nested.outer4,root,Nested.root,Example.whole,LifecycleStart.row]))
        change (0:Four) ∈ passed.mission.stated.holds ∨ ∃ r ∈ passed.mission.rows, credited passed.mission r ∧ (0:Four) ∈ passed.mission.wantOf r.hole.id at h
        rcases h with st|⟨r,hr,c,g⟩
        · simp [initial.2.2.2.1] at st
        rw [initial.1] at hr
        simp at hr
        rcases hr with rfl|rfl
        · have f := creditFilled _ _ c; simp [root,Nested.root,Nested.root,Example.whole,Filled] at f
        · have empty := initial.2.2.2.1
          have nobody : ¬ credited passed.mission cDone := by
            intro cc
            apply cc (fun t => t ∈ passed.mission.rows → False) _ (by rw [initial.1];simp)
            intro t ft h ht
            rw [initial.1] at ht
            simp at ht
            rcases ht with rfl|rfl
            · simp [root,Nested.root,Example.whole,Filled] at ft
            · obtain ⟨z,hz,id,alt⟩ := h "initial" (by simp [cDone,c4,Cases.Counterexample.c4])
              rcases alt with a|⟨ne,all⟩
              · exact a hz
              · obtain ⟨v,hv⟩ := ne
                rcases all v hv with st|⟨u,hu,cert,_⟩
                · simp [empty] at st
                · exact cert hu
          exact nobody c
    · intro v _
      fin_cases v <;> simp [outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row]
    · simp [Example.pattern]
  · simp [outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,BuiltOK]
  · simp [outer4,Nested.outer4,root,Nested.root,Example.whole,LifecycleStart.row]
  · simp [outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4]
  · have no : reservedNames passed = ∅ := by simp [reservedNames,initial.2.2.1]
    have freshNames : newNames passed outer4 = {2} := by
      ext i
      fin_cases i <;> simp [newNames,partFactsOf,rowFacts,initial.1,initial.2.2.1,initial.2.2.2.1,
        initial.2.2.2.2,priorStart,Cases.Counterexample.start4,outer4,Nested.outer4,root,Nested.root,
        Example.whole,LifecycleStart.row,cDone,c4,Cases.Counterexample.c4,a4,b4,Nested.a4,Nested.b4,fresh]
    rw [namesOK,show start4.saved = passed from rfl,inheritedNames,no,freshNames]
    simp [spareNames,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4]
  · simp [approved,Example.reviewed,Example.pattern,patternName,LifecycleFirstFit.proposal,outer4,voteOK,observedBy,Nested.outer4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row,a4,b4,Example.ballot,Example.reading,JudgeIndependent,
      evidence,LifecycleTurn.Examples.obs,provisional]
  · norm_num [after,before,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument]
def state := (split start4 outer4).saved
def t := install passed outer4
def cR := route outer4 cDone
def r := child outer4 b4
def z := child outer4 a4
def e : Entry Four := ⟨{passed with current := none},outer4,true,outer4.parts.map Part.posterior,false⟩
theorem rows : t.mission.rows = [z,r,cR] := by
  simp [t,install,replace,initial.1,outer4,Nested.outer4,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row,z,r,cR]
theorem noC : ¬ credited t.mission cR := by
  intro c
  apply c (fun y => y ∈ t.mission.rows → False) _ (by rw [rows]; simp)
  intro y f h hy
  rw [rows] at hy
  simp at hy
  rcases hy with rfl|rfl|rfl
  · simp [Filled,z,child,outer4,Nested.outer4,a4,Nested.a4] at f
  · simp [Filled,r,child,outer4,Nested.outer4,b4,Nested.b4] at f
  obtain ⟨q,hq,id,d⟩ := h "B" (by simp [cR,route,outer4,Nested.outer4,cDone,c4,Cases.Counterexample.c4,root,Nested.root,Example.whole,LifecycleStart.row,a4,b4,Nested.a4,Nested.b4])
  rcases d with d|⟨ne,all⟩
  · exact d hq
  · obtain ⟨v,hv⟩ := ne
    rcases all v hv with st|⟨u,hu,cert,_⟩
    · simp [t,install,initial.2.2.2.1] at st
    · exact cert hu
theorem empty : finish t = ∅ := by
  ext v
  simp only [finish,LifecycleFirstFit.factsHeld,Finset.notMem_empty,iff_false]
  rintro (st|⟨u,hu,cr,_⟩)
  · simp [t,install,initial.2.2.2.1] at st
  rw [rows] at hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · have f := creditFilled _ _ cr
    simp [Filled,z,child,outer4,Nested.outer4,a4,Nested.a4] at f
  · have f := creditFilled _ _ cr
    simp [Filled,r,child,outer4,Nested.outer4,b4,Nested.b4] at f
  · exact noC cr
theorem openB : ¬ settled t r := by
  rintro (c|⟨ne,sub⟩)
  · have f := creditFilled _ _ c
    simp [Filled,r,child,outer4,Nested.outer4,b4,Nested.b4] at f
  · change t.mission.wantOf r.hole.id ⊆ finish t at sub
    rw [empty] at sub
    obtain ⟨v,hv⟩ := ne
    exact Finset.notMem_empty v (sub hv)
theorem shape : state.mission = t.mission ∧ state.trail = passed.trail ∧ state.splits = [e] := by
  have no : ¬ complete t outer4 := by
    intro h
    obtain ⟨w,hw,id,_,done⟩ := h b4 (by simp [outer4,Nested.outer4])
    have same := List.inj_on_of_nodup_map (install_unique allowed4.1) hw
      (show r ∈ t.mission.rows by rw [rows]; simp) (show w.hole.id = r.hole.id from id)
    exact openB (same ▸ done)
  refine ⟨splitOpen _ _ allowed4 no (by simp [Ledger.splits,start4,initial.2.2.1]),?_,?_⟩
  · rw [state,split,if_pos allowed4,restoreTrail]; rfl
  · rw [state,← show (split start4 outer4).splits = (split start4 outer4).saved.splits from rfl,splitEntries,decide_eq_true allowed4]
    simp [Ledger.splits,start4,initial.2.2.1,e,outer4,Nested.outer4]
theorem result : let w := write state e (impossible "B")
    w.2.reason = none ∧ (basis state cR).2 = ["initial"] ∧ cR.needs = some ["A","B"] ∧
    cDone ∈ w.1.mission.rows ∧ w.2.withdrawn = [] := by
  have on : openPart state e "B" := ⟨b4,by simp [e,outer4,Nested.outer4],rfl,r,
    by rw [shape.1,rows]; simp,rfl,rfl,by rw [settled,shape.1]; exact openB⟩
  have ok : refusal state e (impossible "B") = none := by
    simp only [refusal,show (impossible "B").holeId = "B" from rfl,on,not_true_eq_false,if_false]
    simp [standing,shape.1,shape.2.1,shape.2.2,initial.2.1,rows,e,absent,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row,cR,cDone,c4,Cases.Counterexample.c4,ev,z,r,child,route,impossible,JudgeIndependent,usedReading,repeatedRevision,evidence,Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  have source : (basis state cR).2 = ["initial"] := by
    simp [basis,lastPass,shape.2.1,initial.2.1,ev,evidence,LifecycleTurn.Examples.obs,cR,route,cDone,c4,Cases.Counterexample.c4]
  have low : lower state outer4 = [] := flat _ _ (by simp [shape.2.2,e,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row])
  have pre : beforeSplit state outer4 cR := by
    simp [beforeSplit,lastPass,shape.2.1,initial.2.1,ev,evidence,LifecycleTurn.Examples.obs,cR,route,cDone,c4,Cases.Counterexample.c4,outer4,root,Nested.root,Example.whole,LifecycleStart.row]
  have stay : ¬gone state outer4 "C" := by
    intro h
    refine (least state outer4 (fun i => i ≠ "initial" ∧ i ≠ "C") ?_ ?_ "C" h).2 rfl
    · intro i hi
      simp only [leaves,division,low,List.flatMap_nil,List.append_nil] at hi
      simp [outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4] at hi
      rcases hi.1 with rfl|rfl <;> decide
    · intro i j hi step
      obtain ⟨v,hv,rfl,filled,mem,_⟩ := step
      rw [shape.1,rows] at hv
      simp at hv
      rcases hv with rfl|rfl|rfl
      · simp [Filled,z,child,outer4,Nested.outer4,a4,Nested.a4] at filled
      · simp [Filled,r,child,outer4,Nested.outer4,b4,Nested.b4] at filled
      · simp [relied,source,current,pre,redirect,division,low,show cR.needs = some ["A","B"] from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,show outer4.parent.hole.id = "initial" from rfl] at mem
        exact (hi.1 mem).elim
  rw [write,ok,show e.proposal = outer4 from rfl]
  refine ⟨rfl,source,rfl,?_,?_⟩
  · have c := stays state outer4 cR (by rw [shape.1,rows];simp) stay
    rw [revise,if_neg (show ¬gone state outer4 cR.hole.id from stay),if_neg (not_not.mpr (show Filled cR from ⟨rfl,"C",rfl⟩)),if_pos pre] at c
    simp [redirect,division,low,show cR.needs = some ["A","B"] from rfl,show outer4.parts.map Part.id = ["A","B"] from rfl,show outer4.parent.hole.id = "initial" from rfl] at c
    exact c
  · simp [shape.1,rows,show cR.hole.id = "C" from rfl,z,r,child,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,Filled]
    exact fun _ _ _ => stay
theorem oldClaim : let w := write state e (impossible "B")
    w.1.mission.wantOf "initial" = {0,1} ∧ (basis state cR).1 = some (1/2) ∧
    cDone.needs = some ["initial"] ∧ Filled cDone ∧
    ¬ credited w.1.mission cDone ∧ ¬ settled w.1 (parentBack state outer4) := by
  dsimp only
  have yes : refusal state e (impossible "B") = none := by
    cases h : refusal state e (impossible "B") with
    | none => rfl
    | some why => have z := result.1; rw [write,h] at z; contradiction
  rw [write,yes,show e.proposal = outer4 from rfl]
  have source : (basis state cR).1 = some (1/2) := by
    simp [basis,lastPass,shape.2.1,initial.2.1,ev,evidence,LifecycleTurn.Examples.obs,cR,route,cDone,c4,Cases.Counterexample.c4]
  have goal : state.mission.wantOf "initial" = {0,1} := by
    rw [shape.1]
    simp [t,install,goals,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,initial.2.2.2.2,priorStart,Cases.Counterexample.start4,fresh]
  have low : lower state outer4 = [] := flat _ _ (by simp [shape.2.2,e,outer4,Nested.outer4,a4,b4,Nested.a4,Nested.b4,root,Nested.root,Example.whole,LifecycleStart.row])
  have old : (returned state outer4).mission.rows = [parentBack state outer4,cDone] := by
    have remain : cDone ∈ (returned state outer4).mission.rows := by
      have z := result.2.2.2.1
      rw [write,yes] at z
      exact z
    have leavesA : gone state outer4 "A" :=
      seed _ _ (by simp [leaves,division,shape.1,rows,outer4,Nested.outer4,z,r,child,a4,b4,Nested.a4,Nested.b4,Filled,cR,route,cDone,c4,Cases.Counterexample.c4])
    have leavesB : gone state outer4 "B" :=
      seed _ _ (by simp [leaves,division,shape.1,rows,outer4,Nested.outer4,z,r,child,a4,b4,Nested.a4,Nested.b4,Filled,cR,route,cDone,c4,Cases.Counterexample.c4])
    simp [returned,shape.1,rows,retained,division,low,show outer4.parts.map Part.id = ["A","B"] from rfl,
      show z.hole.id = "A" from rfl,show r.hole.id = "B" from rfl,show cR.hole.id = "C" from rfl,leavesA,leavesB] at remain ⊢
    rcases remain with same|same
    · have h := congrArg (fun r : Row => r.hole.id) same
      exact ((by decide : "C" ≠ "initial") h).elim
    · exact same.symm
  have none : ¬credited (returned state outer4).mission cDone := by
    intro h
    let m := (returned state outer4).mission
    apply h (fun r => r ∈ m.rows → False) _ (by rw [show m.rows = _ from old];simp)
    intro r f a hr
    rw [show m.rows = _ from old] at hr
    simp at hr
    rcases hr with rfl|rfl
    · simp [Filled,parentBack] at f
    · obtain ⟨v,hv,_,alt⟩ := a "initial" (by simp [cDone,c4,Cases.Counterexample.c4])
      rcases alt with c|⟨ne,all⟩
      · exact c hv
      · obtain ⟨u,hu⟩ := ne
        rcases all u hu with st|⟨i,hi,c,_⟩
        · change u ∈ state.mission.stated.holds at st
          rw [shape.1] at st
          simp [t,install,initial.2.2.2.1] at st
        · exact c hi
  refine ⟨goal,source,rfl,⟨rfl,"C",rfl⟩,none,?_⟩
  rintro (c|⟨_,sub⟩)
  · have f := creditFilled _ _ c
    simp [Filled,parentBack] at f
  · have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:Four) ∈ state.mission.wantOf "initial" by simp [goal]))
    rcases h with st|⟨v,hv,c,_⟩
    · change (0:Four) ∈ state.mission.stated.holds at st
      rw [shape.1] at st
      simp [t,install,initial.2.2.2.1] at st
    rw [old] at hv
    simp at hv
    rcases hv with rfl|rfl
    · have f := creditFilled _ _ c
      simp [Filled,parentBack] at f
    · exact none c
end Inquiry2

open Nested hiding parts written start
theorem lowerOuter (t : SavedOn F) (es : t.splits = [outerEntry,innerEntry])
    (abs : absent t Nested.inner) : lower t outer = [innerEntry] := by
  have no : ¬ below t outer outerEntry.proposal.parent.hole.id := by
    intro h
    apply h (fun i => i ≠ "initial")
    · simp [outer,plan,a,b,part]
    · intro e he _ j hj
      have m := he.1
      rw [es] at m
      simp at m
      rcases m with rfl|rfl <;> simp [outerEntry,innerEntry,Nested.inner,outer,plan,a,b,x,y,part] at hj
      all_goals rcases hj with rfl|rfl <;> decide
    · rfl
  have yes : below t outer innerEntry.proposal.parent.hole.id :=
    fun _ initial _ => initial _ (by simp [innerEntry,Nested.inner,outer,plan,child,a,b,part])
  have stands : standing t innerEntry := ⟨by rw [es]; simp,rfl,abs⟩
  simp [lower,es,no,yes,stands]

def out := (write two.saved outerEntry (impossible "B")).1
theorem outerLoss : (write two.saved outerEntry (impossible "B")).2.reason = none ∧
    out.mission.rows = [parentBack two.saved outer] ∧
    prior out (.attemptFill "initial") = 243/532 ∧
    (write two.saved outerEntry (impossible "B")).2.ended = [outerEntry,innerEntry] := by
  have ok : refusal two.saved outerEntry (impossible "B") = none := by
    have openB : ¬ settled two.saved (child outer b) := by
      simp [settled,rows,child,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff]
    have active : openPart two.saved outerEntry "B" :=
      ⟨b,by simp [outerEntry,outer,plan],rfl,_,by rw [rows.1]; simp,rfl,rfl,openB⟩
    unfold refusal
    simp only [show (impossible "B").holeId = "B" from rfl,active,not_true_eq_false,if_false]
    simp [standing,entries,outerEntry,absent,rows,root,Example.whole,LifecycleStart.row,Nested.inner,outer,plan,x,y,a,b,part,child,
      impossible,JudgeIndependent,usedReading,repeatedRevision,twoHistory,evidence,
      Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  have low := lowerOuter two.saved entries (by simp [absent,rows,Nested.inner,outer,plan,x,y,a,b,part,child])
  have lost : gone two.saved outer "X" ∧ gone two.saved outer "Y" ∧ gone two.saved outer "B" := by
    refine ⟨seed _ _ ?_,seed _ _ ?_,seed _ _ ?_⟩ <;>
      simp only [leaves,division,low]
    all_goals simp [rows,innerEntry,child,Nested.inner,outer,plan,x,y,a,b,part,Filled]
  have table : out.mission.rows = [parentBack two.saved outer] := by
    rw [out,write,ok]
    simp [returned,show outerEntry.proposal = outer from rfl,rows.1,retained,division,low,lost,
      show outer.parts.map Part.id = ["A","B"] from rfl,show innerEntry.proposal.parts.map Part.id = ["X","Y"] from rfl,
      show (child Nested.inner x).hole.id = "X" from rfl,
      show (child Nested.inner y).hole.id = "Y" from rfl,show (child outer b).hole.id = "B" from rfl]
  refine ⟨by rw [write,ok],table,?_,by rw [write,ok];simp [show outerEntry.proposal = outer from rfl,low]⟩
  rw [prior,table]
  rw [parentBack,low]
  have abs : absent two.saved Nested.inner := by simp [absent,rows,Nested.inner,outer,plan,x,y,a,b,part,child]
  have no : ¬complete two.saved Nested.inner := by
    intro h
    obtain ⟨z,hz,id,_,settledX⟩ := h x (by simp [Nested.inner,plan])
    rw [rows.1] at hz
    simp at hz
    rcases hz with rfl|rfl|rfl
    · simp [settled,rows,child,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,held,Filled,Finset.subset_iff] at settledX
    · contradiction
    · contradiction
  simp only [List.foldr_cons,List.foldr_nil,roll,show innerEntry.active = true from rfl,show innerEntry.proposal = Nested.inner from rfl,abs,no,if_true,if_false,and_self]
  norm_num [belief,prior,rows,child,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,different,show ("A" == "A") = true from rfl,show ("B" == "B") = true from rfl,show ("X" == "A") = false from rfl,show ("Y" == "A") = false from rfl,
    Part.posterior,Example.reading,evidence,LifecycleClick.update,provisional,LifecycleTurn.Examples.instrument,List.find?_cons]

theorem outerWithX : let w := write firstClick.saved outerEntry (impossible "B")
    w.2.reason = none ∧ w.2.ended = [outerEntry,innerEntry] ∧
    w.1.mission.rows = [parentBack firstClick.saved outer,filled Nested.inner x (243/244)] := by
  have rs := firstRows choices.1
  have es := firstRecord.trans entries
  have low := lowerOuter firstClick.saved es (by simp [absent,rs,Nested.inner,outer,plan,x,y,a,b,part,child,filled,fill])
  have openB : ¬settled firstClick.saved (child outer b) := by
    simp [settled,rs,fieldsX,rows,child,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,held,Filled,filled,fill,Finset.subset_iff]
  have active : openPart firstClick.saved outerEntry "B" :=
    ⟨b,by simp [outerEntry,outer,plan],rfl,_,by rw [rs];simp,rfl,rfl,openB⟩
  have ok : refusal firstClick.saved outerEntry (impossible "B") = none := by
    unfold refusal
    simp only [show (impossible "B").holeId = "B" from rfl,active,not_true_eq_false,if_false]
    simp [standing,es,outerEntry,absent,rs,root,Example.whole,LifecycleStart.row,Nested.inner,outer,plan,x,y,a,b,part,child,filled,fill,
      impossible,JudgeIndependent,usedReading,repeatedRevision,firstHistory choices.1,evidence,
      Example.ballot,Example.reading,LifecycleTurn.Examples.obs,provisional]
  have lost : gone firstClick.saved outer "Y" ∧ gone firstClick.saved outer "B" := by
    refine ⟨seed _ _ ?_,seed _ _ ?_⟩ <;>
      simp only [leaves,division,low]
    all_goals simp [rs,innerEntry,child,Nested.inner,outer,plan,x,y,a,b,part,filled,fill,Filled]
  have keep : ¬gone firstClick.saved outer "X" := by
    refine supplied _ _ (filled Nested.inner x (243/244)) (by simp [rs])
      (by simp [UniqueIds,rs,child,filled,fill,x,y,b,part]) ⟨rfl,"X",rfl⟩ ?_
    simp [relied,current,beforeSplit,basis,lastPass,firstHistory choices.1,child,filled,fill,Nested.inner,outer,plan,x,y,a,b,part,root,Example.whole,LifecycleStart.row,evidence,LifecycleTurn.Examples.obs]
  rw [write,ok]
  have same := freeRevise firstClick.saved outer (filled Nested.inner x (243/244)) keep rfl
  simp [show outerEntry.proposal = outer from rfl,low,returned,rs,retained,division,lost,keep,same,
    show outer.parts.map Part.id = ["A","B"] from rfl,show innerEntry.proposal.parts.map Part.id = ["X","Y"] from rfl,
    show (filled Nested.inner x (243/244)).hole.id = "X" from rfl,show (child Nested.inner y).hole.id = "Y" from rfl,
    show (child outer b).hole.id = "B" from rfl]

end Cases
end
end DarkTower.WarMachine.LifecycleSplit.Refuted
