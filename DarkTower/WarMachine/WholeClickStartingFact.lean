import DarkTower.WarMachine.LifecycleSplit
import DarkTower.WarMachine.WholeClick

/-!
The starting fact belongs to the selected mission's fresh state. Facts held
there are local to that mission. No condition of distinct facts is needed.
-/
namespace DarkTower.WarMachine.WholeClick.StartingFact

open SelectionRunRecord (run selected)
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i j : ClickInputOn V}

open LifecycleClick (JudgedList ListIssue)

theorem sameDecision (raw : i.raw = j.raw) (text : i.text = j.text)
    (saved : i.saved = j.saved) (view : i.view = j.view) (patterns : i.patterns = j.patterns)
    (fresh : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      i.saved row.id = none → ∀ x : LifecycleStart.StartInput, x.text = i.text row.id →
        LifecycleClick.resumeOn x (i.fact row.id) none (i.conditions row.id) =
        LifecycleClick.resumeOn x (j.fact row.id) none (j.conditions row.id)) :
    decide i = decide j := by
  unfold decide
  dsimp only
  rw [show j.fed = i.fed by rw [ClickInputOn.fed,ClickInputOn.fed,raw,saved]]
  cases chosen : selected (run i.fed) with
  | none => rfl
  | some t =>
    dsimp only
    rw [show lookup j t = lookup i t by rw [lookup, lookup, ClickInputOn.fed,ClickInputOn.fed, raw,saved]]
    cases found : lookup i t with
    | none => rfl
    | some row =>
      dsimp only
      have start (x : LifecycleStart.StartInput) (same : x.text = i.text row.id) :
          LifecycleClick.resumeOn x (i.fact row.id) (i.saved row.id) (i.conditions row.id) =
          LifecycleClick.resumeOn x (j.fact row.id) (j.saved row.id) (j.conditions row.id) := by
        rw [← saved]
        cases h : i.saved row.id with
        | none => exact fresh t row chosen found h x same
        | some _ => rfl
      rw [← text,← view,← patterns]
      by_cases empty : row.kind = .set []
      · simp [empty]
      · simp only [dif_neg empty,start (LifecycleStart.fromRow row (i.text row.id) empty) rfl]

theorem sameClick (saved : i.saved = j.saved) (decision : decide i = decide j)
    (issue : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      startIssue i row.id = startIssue j row.id) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  refine ⟨decision,fun reply => ?_⟩
  have eq : click i reply = click j reply := by
    unfold click
    rw [← decision]
    cases h : decide i with
    | noMission | error => rfl
    | work r t row x s c a ps =>
      have e := chosen_is_layer1 i h
      simp only [complete,issue t row (e.1 ▸ e.2.1) e.2.2.1]
  exact ⟨eq,by rw [store',store',eq,saved]⟩

theorem selectedFact (raw : i.raw = j.raw) (text : i.text = j.text)
    (saved : i.saved = j.saved) (view : i.view = j.view) (patterns : i.patterns = j.patterns)
    (fact : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      i.fact row.id = j.fact row.id ∧ i.conditions row.id = j.conditions row.id) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  apply sameClick saved (sameDecision raw text saved view patterns ?_)
  · intro t row h k
    simp only [startIssue,(fact t row h k).2,text,saved]
  · intro t row h k _ x _
    rw [(fact t row h k).1,(fact t row h k).2]

/-- A later list cannot change a saved mission. The record may report its arrival. -/
theorem resumedWith (i : ClickInputOn V) (f : MissionId → V) (ls : MissionId → Option (JudgedList V))
    (present : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      i.saved row.id ≠ none) :
    let j := {i with fact := f, conditions := ls}
    decide i = decide j ∧ ∀ reply, store' i reply = store' j reply := by
  let j := {i with fact := f, conditions := ls}
  have eq : decide i = decide j :=
    sameDecision rfl rfl rfl rfl rfl fun t row h k absent => (present t row h k absent).elim
  refine ⟨eq,fun reply => ?_⟩
  unfold store' click
  rw [← eq]
  cases decide i <;> rfl

theorem resumed (i : ClickInputOn V) (f : MissionId → V)
    (present : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      i.saved row.id ≠ none) :
    let j := {i with fact := f}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply :=
  sameClick rfl (resumedWith i f i.conditions present).1 (fun _ _ _ _ => rfl)

theorem shared (i : ClickInputOn V) {t row} (chosen : selected (run i.fed) = some t)
    (found : lookup i t = some row) :
    let j := {i with fact := fun _ => i.fact row.id, conditions := fun _ => i.conditions row.id}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  refine selectedFact (i := i) (j := {i with fact := fun _ => i.fact row.id, conditions := fun _ => i.conditions row.id}) rfl rfl rfl rfl rfl ?_
  intro u r h k
  cases chosen.symm.trans h
  cases found.symm.trans k
  exact ⟨rfl,rfl⟩

/-- Only the reason field distinguishes an unusable list from no list. -/
theorem fallback (i : ClickInputOn V)
    (bad : ∀ t row, selected (run i.fed) = some t → lookup i t = some row →
      i.saved row.id = none → ∀ l, i.conditions row.id = some l →
        l.issue (i.text row.id).contentHash ≠ none) :
    let j := {i with conditions := fun _ => none}
    decide i = decide j ∧ ∀ reply, store' i reply = store' j reply ∧
      click j reply = complete (decide i) reply ∧
      click i reply = complete (decide j) reply (startIssue i) := by
  let j := {i with conditions := fun _ => none}
  have eq : decide i = decide j := by
    refine sameDecision (i := i) (j := j) rfl rfl rfl rfl rfl ?_
    intro t row h k absent x reading
    cases e : i.conditions row.id with
    | none => rfl
    | some l =>
      have same := congrArg LifecycleTurn.MissionReading.contentHash reading
      simp [LifecycleClick.resumeOn,same,bad t row h k absent l e,j]
  refine ⟨eq, fun reply => ⟨?_,?_,by rw [click,eq]⟩⟩
  · unfold store' click
    rw [← eq]
    cases decide i <;> rfl
  · rw [click,← eq]
    rfl

open LifecycleClick (Action VerdictOn ViewOn writeFill typingRead fitKeeps settled sources QuotedCondition EntryOn SavedOn judgments typingBelief refused narrow needsWrite
  fresh freshFor resumeOn delivered finish apply goalStable)

theorem readList (x : LifecycleStart.StartInput) (v : V) (l : JudgedList V)
    (ok : l.issue x.text.contentHash = none) :
    let s := resumeOn x v none (some l)
    s.mission.wantOf "initial" = l.goals ∧ finish s = ∅ ∧ delivered s = false ∧
    s.trail = [.conditions l] := by
  dsimp only
  rw [show resumeOn x v none (some l) = {freshFor x l.goals with trail := [.conditions l]} by
    simp [resumeOn,ok]]
  refine ⟨rfl,?_,?_,rfl⟩
  · ext f
    simp [finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,LifecycleStart.row]
  · have e := LifecycleClick.resumeOpen x v (some l)
    simpa [resumeOn,ok] using e

/-- An old list cannot justify a split by quotation of the new untyped
parent. Its original goal stays in force. A typed parent retains its old
place and can still be read against the original list. -/
theorem oldList (x : LifecycleStart.StartInput) (v : V) (s : SavedOn V) (l : JudgedList V)
    (r : LifecycleHoleRows.Row) (untyped : r.hole.typing = .untyped)
    (changed : r.hole.place.reading.contentHash ≠ x.text.contentHash)
    (old : s.trail.head? = some (.conditions l)) (stale : x.text.contentHash ≠ l.textHash) :
    LifecycleSplit.parentStatement (resumeOn x v (some s)) (LifecycleClick.reanchor x r) = none ∧
    (resumeOn x v (some s) (some l)).mission.wantOf = s.mission.wantOf := by
  simp [LifecycleSplit.parentStatement,resumeOn,LifecycleClick.refresh,old,
    LifecycleClick.reanchorChanged _ _ untyped changed,LifecycleStart.row,stale]

theorem alreadySaved (i : ClickInputOn V) (id : MissionId) (s : SavedOn V) (l : JudgedList V)
    (saved : i.saved id = some s) (new : i.conditions id = some l) :
    startIssue i id = some .alreadySaved := by simp [startIssue,new,saved]

theorem readers (s : SavedOn V) (l : JudgedList V) (c : LifecycleClick.ViewOn V)
    (r : LifecycleHoleRows.Row) (i h : String) :
    let t := {s with trail := .conditions l :: s.trail}
    judgments t.trail = judgments s.trail ∧ typingBelief t i = typingBelief s i ∧
    refused i h t = refused i h s ∧ narrow c t r = narrow c s r ∧
    needsWrite i h t.trail.reverse = needsWrite i h s.trail.reverse ∧
    t.trail.flatMap LifecycleSplit.mentioned = s.trail.flatMap LifecycleSplit.mentioned := by
  have write (xs : List (EntryOn V)) :
      needsWrite i h (xs ++ [.conditions l]) = needsWrite i h xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [needsWrite,ih]
  dsimp only
  refine ⟨rfl,?_,rfl,?_,by rw [List.reverse_cons,write],rfl⟩
  · simp [typingBelief,List.findSome?_append]
  · simp only [narrow,List.reverse_cons,List.takeWhile_append]
    split
    · rename_i h
      rw [(List.takeWhile_prefix _).eq_of_length h]
      simp
    · rfl

/-- For the single starting row, a completed typing preserves this
obligation if its new goal includes every outstanding fact. -/
def coversOutstanding (m : MoveOn V) :=
  ∀ b omitted said found covered words, m.after.trail = m.before.trail ++ [.typing b omitted said found covered words] →
    b.observation.verdict = .adequate →
    m.before.mission.wantOf b.before.id \ finish m.before ⊆ m.after.mission.wantOf b.before.id

def oneRow (s : SavedOn V) :=
  ∃ r, s.mission.rows = [r] ∧ r.hole.id = "initial" ∧ r.scope = .inScope ∧
    s.mission.stated.holds = ∅

theorem rowHistory (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (closed : ∀ r, ¬ LifecycleSplit.canAsk c s r) :
    (apply c s a v).splits = s.splits := by
  by_cases h : LifecycleClick.reviewMove a v
  · cases a <;> cases v <;> try contradiction
    simp [apply,LifecycleSplit.reviewReply,closed]
  exact LifecycleClick.applySplits c s a v h

theorem rowStep (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (one : oneRow s) (fresh : s.splits = []) (closed : ∀ r, ¬ LifecycleSplit.canAsk c s r) :
    let t := apply c s a v
    oneRow t ∧ (∀ r ∈ t.mission.rows, r.hole.typing = .untyped →
      t.mission.wantOf r.hole.id = s.mission.wantOf r.hole.id ∧ r ∈ s.mission.rows) := by
  obtain ⟨r,rows,id,scope,empty⟩ := one
  have same : oneRow s ∧ (∀ u ∈ s.mission.rows, u.hole.typing = .untyped →
      s.mission.wantOf u.hole.id = s.mission.wantOf u.hole.id ∧ u ∈ s.mission.rows) :=
    ⟨⟨r,rows,id,scope,empty⟩,fun _ h _ => ⟨rfl,h⟩⟩
  cases a <;> cases v <;> dsimp only [apply] <;> try exact same
  · split
    · exact same
    · unfold oneRow
      rw [fitKeeps]
      exact same
  · split <;> exact same
  · split
    · rename_i keyId k p q receipt d omitted words h
      split
      · cases (typingRead d (omitted ∪ LifecycleClick.missing s keyId p)).1
        · have e := h.choose_spec.1.listed
          rw [rows] at e
          have eq := List.mem_singleton.mp e
          simp [oneRow,LifecycleFirstFit.write,rows,eq,LifecycleFirstFit.replaceRow,
            LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
            id,scope,empty]
        · exact same
      · exact same
    · split <;> exact same
  · split
    · exact same
    split
    · exact same
    · rename_i o _ _ _ t found
      split
      · rename_i ok
        have e := ok.1.1.1
        rw [rows] at e
        have eq := List.mem_singleton.mp e
        have typed := ok.2.1
        rw [eq] at typed
        cases o.value <;> simp [oneRow,writeFill,rows,eq,id,scope,empty,typed,fresh]
      · exact same
  · split
    · exact same
    · rename_i t found
      split
      · rename_i ok
        have e := ok.1.1.1
        rw [rows] at e
        have eq := List.mem_singleton.mp e
        have typed := ok.2.1
        rw [eq] at typed
        simp [oneRow,writeFill,rows,eq,id,scope,empty,typed]
      · exact same
  · split <;> exact same
  · simp [LifecycleSplit.reviewReply,closed]
    exact ⟨same.1,fun _ h _ => h⟩

theorem stillOwed (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (one : oneRow s) (fresh : s.splits = []) (closed : ∀ r, ¬ LifecycleSplit.canAsk c s r) (_openRow : delivered s = false) :
    s.mission.wantOf "initial" ⊆ (apply c s a v).mission.wantOf "initial" := by
  obtain ⟨r,rows,id,scope,base⟩ := one
  intro f hf
  have keep := LifecycleClick.preservesDue c s a v f (.inr ⟨r,by simp [rows],scope,id.symm ▸ hf⟩)
  obtain ⟨t,ts,tid,_,empty⟩ := (rowStep s c a v ⟨r,rows,id,scope,base⟩ fresh closed).1
  rw [LifecycleClick.dueIff,empty,ts] at keep
  rcases keep with h|⟨u,hu,_,w⟩
  · simp at h
  · rw [List.mem_singleton.mp hu,tid] at w
    exact w

theorem deliveredFrom (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (done : (drive reply n s c ps).ending = .delivered) (x : V)
    (owed : LifecycleClick.due s x) : x ∈ finish (drive reply n s c ps).last := by
  induction n generalizing s c ps with
  | zero => exact LifecycleClick.deliveredDue s ((bounded reply 0 s c ps).2.1.mp done) x owed
  | succ n ih =>
    rw [drive] at done ⊢
    cases e : plan s c ps with
    | heldAlready =>
      have d := (bounded reply (n+1) s c ps).2.1.mp (by rw [drive,e])
      rw [drive,e] at d
      exact LifecycleClick.deliveredDue s d x owed
    | missingPattern | returned => rw [e] at done; contradiction
    | act a p h =>
      rw [e] at done
      let v := reply s c a
      let m := step s c a v p h
      apply ih _ _ _ _ (LifecycleClick.preservesDue c s a v x owed)
      cases h' : (drive reply n m.after (SituatedMove.step c s a v).2 (extend ps s c a v)).ending <;>
        simp [m,v,h',Ending.advance] at done ⊢
      exact h'

theorem deliveryWithCoverage (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (one : oneRow s) (done : (drive reply n s c).ending = .delivered) :
    s.mission.wantOf "initial" ⊆ finish (drive reply n s c).last := by
  obtain ⟨r,rows,id,scope,_⟩ := one
  intro f hf
  exact deliveredFrom reply n s c [] done f (.inr ⟨r,by simp [rows],scope,id.symm ▸ hf⟩)

theorem singleStep (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (closed : ∀ r, ¬ LifecycleSplit.canAsk c s r)
    (i : String) (x : V) (old : LifecycleClick.singleHistory s i x)
    (one : ∀ r ∈ s.mission.rows, r.hole.id = i → r.hole.typing = .untyped →
      s.mission.wantOf i = {x}) :
    LifecycleClick.singleHistory (apply c s a v) i x := by
  intro b named said found covered words mem id
  have batch (r : String) (xs : List (LifecyclePatternInput.FittedPattern V × String × LifecycleClick.FitReply))
      (t : SavedOn V) (m : EntryOn.typing b named said found covered words ∈
        (xs.foldl (LifecycleClick.recordFit c r) t).trail) :
      EntryOn.typing b named said found covered words ∈ t.trail := by
    induction xs generalizing t with
    | nil => exact m
    | cons hd tl ih =>
      have h := ih _ m
      simp only [LifecycleClick.recordFit,List.mem_append,List.mem_singleton] at h
      exact h.resolve_right (by split_ifs <;> simp)
  have noTyping (row : String) (moves : List (LifecycleClick.MoveFor V)) :
      EntryOn.typing b named said found covered words ∉ LifecycleClick.supplyTrail c s row moves := by
    unfold LifecycleClick.supplyTrail
    dsimp only
    split_ifs <;> simp
  cases a <;> cases v <;> dsimp only [apply] at mem <;>
    try exact old _ _ _ _ _ _ mem id
  all_goals try
    rw [List.mem_append,or_iff_left (noTyping _ _)] at mem
    exact old _ _ _ _ _ _ mem id
  all_goals try split at mem
  all_goals try split at mem
  all_goals try exact old _ _ _ _ _ _ (batch _ _ _ mem) id
  all_goals try split at mem
  all_goals try split at mem
  all_goals try rw [LifecycleSplit.restoreTrail] at mem
  all_goals try
    simp only [writeFill,List.mem_append,List.mem_singleton] at mem
    have prev : EntryOn.typing b named said found covered words ∈ s.trail := by
      rcases mem with prev|new
      · exact prev
      · cases new
    exact old _ _ _ _ _ _ prev id
  · rename_i row k p q receipt d omitted words h valid
    simp only [LifecycleFirstFit.write,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at mem
    rcases mem with prev|new
    · exact old _ _ _ _ _ _ prev id
    · cases new
      have eq := h.choose_spec.2.1
      have same : row = i := eq.symm.trans id
      have goal := one _ h.choose_spec.1.listed id h.choose_spec.1.untyped
      rw [same,goal] at valid
      simp only [same,goal,LifecycleClick.missing,LifecycleClick.partFacts]
      refine ⟨Finset.union_subset valid (Finset.sdiff_subset.trans Finset.sdiff_subset),?_⟩
      split
      · exact Finset.empty_subset _
      · exact Finset.sdiff_subset.trans Finset.inter_subset_left
  · simp only [LifecycleSplit.askReply] at mem
    split at mem
    · exact old _ _ _ _ _ _ (by simpa using mem) id
    · exact old _ _ _ _ _ _ (by simpa using mem) id
  · simp [LifecycleSplit.reviewReply,closed] at mem
    exact old _ _ _ _ _ _ mem id

/-- A typed row can be split after a worker report. Neither a child
nor a restored parent can be an untyped row in a reached history. -/
def noUntyped (s : SavedOn V) :=
  (∀ r ∈ s.mission.rows, r.hole.typing ≠ .untyped) ∧
  ∀ e ∈ s.splits, e.accepted = true → e.proposal.parent.hole.fillClaim.isSome

theorem keepTyped (s : SavedOn V) (h : noUntyped s) :
    noUntyped (LifecycleSplit.restoreCompleted s) := by
  refine ⟨?_,by rw [LifecycleSplit.restoreSplits]; exact h.2⟩
  have parents := h.2
  have oldRows := h.1
  unfold LifecycleSplit.restoreCompleted
  generalize hs : s.splits = es at parents ⊢
  clear hs h
  induction es with
  | nil => exact oldRows
  | cons e es ih =>
    rw [List.foldr_cons]
    have old := ih (fun d hd => parents d (List.mem_cons_of_mem _ hd))
    split
    · rename_i yes
      unfold LifecycleSplit.restored
      split
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|mem
        · have typed := parents e (by simp) yes
          unfold LifecycleSplit.parentNow
          split <;> cases t : e.proposal.parent.hole.typing <;>
            simp [LifecycleHoleContext.fill,LifecycleHole.Hole.fillClaim,t] at typed ⊢
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
          rw [(LifecycleSplit.joinedFields _ _ _).1]
          exact old u hu
      · exact old
    · exact old

theorem typedStep (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (h : noUntyped s) : noUntyped (apply c s a v) := by
  have write (r : LifecycleHoleRows.Row) (e : EntryOn V) (t : r.hole.typing ≠ .untyped) :
      noUntyped (writeFill s r e) := by
    refine ⟨?_,h.2⟩
    intro u hu
    simp [writeFill] at hu
    obtain ⟨z,hz,rfl⟩ := hu
    split <;> first | exact t | exact h.1 z hz
  cases a <;> cases v <;> dsimp only [apply] <;> try exact h
  · rename_i id xs
    split
    · exact h
    · refine ⟨by rw [fitKeeps]; exact h.1,?_⟩
      have eq : (xs.foldl (LifecycleClick.recordFit c id) s).splits = s.splits := by
        rename_i nonempty
        clear h write nonempty
        induction xs generalizing s with
        | nil => rfl
        | cons a xs ih => rw [List.foldl_cons,ih]; rfl
      rw [eq]; exact h.2
  · split <;> exact h
  · split
    · rename_i ok
      exact (h.1 _ ok.choose_spec.1.listed ok.choose_spec.1.untyped).elim
    · split <;> exact h
  · split
    · exact h
    split
    · exact h
    · split
      · rename_i ok
        have t := ok.2.1
        split
        · apply keepTyped
          apply write
          simp
        · apply write; simp [t]
      · exact h
  · split
    · exact h
    · split
      · rename_i ok
        apply write; simp [ok.2.1]
      · exact h
  · split <;> exact h
  · unfold LifecycleSplit.reviewReply
    split
    · exact h
    split
    · exact h
    split
    · exact h
    dsimp only
    split
    · rename_i ok
      simp only [LifecycleSplit.split,if_pos ok]
      apply keepTyped
      constructor
      · intro r hr
        obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hr
        unfold LifecycleSplit.replace at mem
        split at mem
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
          simp [LifecycleSplit.child,LifecycleHoleContext.fill]; split <;> simp
        · rw [List.mem_singleton.mp mem]
          exact h.1 u hu
      · intro e he yes
        rcases List.mem_append.mp he with old|new
        · exact h.2 e old yes
        · rw [List.mem_singleton.mp new]
          exact ok.1.typed
    · rename_i bad
      simp only [LifecycleSplit.split,if_neg bad]
      refine ⟨h.1,?_⟩
      intro e he yes
      rcases List.mem_append.mp he with old|new
      · exact h.2 e old yes
      · simp [List.mem_singleton.mp new,bad] at yes

theorem noSplitWithoutList (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (one : oneRow s) (fresh : s.splits = []) (single : ∀ r ∈ s.mission.rows, r.hole.typing = .untyped →
      ∃ v, s.mission.wantOf r.hole.id = {v} ∧ LifecycleClick.singleHistory s r.hole.id v) :
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n s c).view (drive reply n s c).last r := by
  have none (t : SavedOn V) (w : ViewOn V) (single : ∀ r ∈ t.mission.rows, r.hole.typing = .untyped →
      ∃ v, t.mission.wantOf r.hole.id = {v} ∧ LifecycleClick.singleHistory t r.hole.id v) : ∀ r, ¬ LifecycleClick.maySplit w t r := by
    intro r h
    obtain ⟨v,_,hv⟩ := single r h.1 h.2.2.1
    exact h.2.2.2.2 (LifecycleClick.noSinglePart _ _ _ _ hv)
  have never (t : SavedOn V) (w : ViewOn V) (h : noUntyped t) : ∀ r, ¬ LifecycleClick.maySplit w t r :=
    fun r ok => h.1 r ok.1 ok.2.2.1
  suffices ∀ ps, ∀ r, ¬ LifecycleClick.maySplit (drive reply n s c ps).view (drive reply n s c ps).last r from this []
  induction n generalizing s c with
  | zero => intro ps; exact none s c single
  | succ n ih =>
    intro ps
    rw [drive]
    split <;> try exact none s c single
    rename_i a p h _
    let v := reply s c a
    by_cases has : ∃ r ∈ s.mission.rows, r.hole.typing = .untyped
    case neg =>
      have all : noUntyped s := ⟨fun r hr t => has ⟨r,hr,t⟩,by simp [fresh]⟩
      have rest (m : ℕ) (u : SavedOn V) (w : ViewOn V) (supply : Supply V) (h : noUntyped u) :
          noUntyped (drive reply m u w supply).last := by
        induction m generalizing u w supply with
        | zero => exact h
        | succ m ih =>
          rw [drive]
          split <;> try exact h
          exact ih _ _ _ (typedStep _ _ _ _ h)
      exact never _ _ (rest _ _ _ _ (typedStep _ _ _ _ all))
    obtain ⟨t,ht,untyped⟩ := has
    have closed : ∀ r, ¬ LifecycleSplit.canAsk c s r := by
      rintro r (ask|worker)
      · exact none s c single r ask.1
      · obtain ⟨u,rows,_⟩ := one
        rw [rows] at ht
        have hr := worker.1.1.1
        rw [rows] at hr
        obtain ⟨_,typed⟩ := worker.1.2.2.2.1
        rw [List.mem_singleton.mp hr,← List.mem_singleton.mp ht,untyped] at typed
        contradiction
    have step := rowStep s c a v one fresh closed
    refine ih _ _ step.1 ((rowHistory s c a v closed).trans fresh) ?_ _
    intro r hr untyped
    obtain ⟨eq,old⟩ := step.2 r hr untyped
    obtain ⟨f,goal,his⟩ := single r old untyped
    refine ⟨f,eq.trans goal,singleStep s c a v closed _ _ his ?_⟩
    exact fun _ _ _ _ => goal

theorem listedDelivery (x : LifecycleStart.StartInput) (v : V) (l : JudgedList V)
    (ok : l.issue x.text.contentHash = none) (reply : ReplyOn V) (n : ℕ) (c : LifecycleClick.ViewOn V)
    (done : (drive reply n (resumeOn x v none (some l)) c).ending = .delivered) :
    l.goals ⊆ finish (drive reply n (resumeOn x v none (some l)) c).last := by
  rw [← (readList x v l ok).1]
  apply deliveryWithCoverage _ _ _ _ _ done
  rw [show resumeOn x v none (some l) = {freshFor x l.goals with trail := [.conditions l]} by
    simp [resumeOn,ok]]
  exact ⟨LifecycleStart.row x,rfl,rfl,rfl,rfl⟩

theorem singleStart (x : LifecycleStart.StartInput) (v : V) (reply : ReplyOn V)
    (n : ℕ) (c : LifecycleClick.ViewOn V) :
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n (fresh x v) c).view (drive reply n (fresh x v) c).last r := by
  apply noSplitWithoutList _ _ _ _ ⟨LifecycleStart.row x,rfl,rfl,rfl,rfl⟩ rfl
  intro r hr _
  have eq : r = LifecycleStart.row x := List.mem_singleton.mp hr
  subst r
  exact ⟨v,(LifecycleClick.freshGoal x v).1,by simp [LifecycleClick.singleHistory,fresh]⟩

namespace Example

open WholeClick.Example (raw i₁ x result3)
open SelectionMissionField.Example (a b pin)

def other := LifecycleClick.fresh (LifecycleStart.fromRow b (i₁.text "b") (by decide)) (1 : Fin 3)

def distinct : ClickInputOn (Fin 3) :=
  ⟨raw, i₁.text, fun id => if id = "b" then some other else none,
    fun _ => ⟨"", x.text.contentHash, []⟩, fun id => if id = "a" then 0 else if id = "b" then 1 else 2,fun _ => none,fun _ => []⟩

def common := {distinct with fact := fun _ => 0}

theorem distinctFed : distinct.fed = raw := by
  have openRow := LifecycleClick.freshOpen (LifecycleStart.fromRow b (i₁.text "b") (by decide)) (1 : Fin 3)
  simp [ClickInputOn.fed,WholeClickDelivered.feedOn,WholeClickDelivered.markOn,distinct,raw,
    show a.id = "a" from rfl,show b.id = "b" from rfl,show SelectionMissionField.Example.e.id = "e" from rfl,
    show LifecycleClick.delivered other = false from openRow]
  constructor
  · funext id; by_cases eq : id = "b" <;> simp [eq,WholeClickDelivered.pending,other,LifecycleClick.fresh,
      LifecycleClick.freshFor,LifecycleClick.judgments,SelectionRunRecord.Example.one,SelectionRunRecord.Example.raw]
  · funext id; by_cases eq : id = "b" <;> simp [eq] <;> rfl

theorem distinctFound : lookup distinct 1 = some a := by
  rw [lookup,distinctFed,WholeClick.Example.disposed3]; rfl

theorem freshDecision :
    decide distinct = .work (run raw) 1 a x (LifecycleClick.fresh x 0) (distinct.view "a")
      (.act (.fitRow "initial") [] []) := by
  have choice := freshPlan x (0 : Fin 3) (distinct.view "a") []
  have found : lookup distinct 1 = some a := distinctFound
  unfold decide
  dsimp only
  simp only [distinctFed, result3.1.1, found]
  dsimp only [distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  simp only [dif_neg (not_false),if_true,if_false,show "a" ≠ "b" by decide]
  change (if ¬ (fresh x 0).mission.entry.id = "a" then _ else
    DecisionOn.work (run raw) 1 a x (fresh x 0) (distinct.view "a") (plan (fresh x 0) (distinct.view "a") []) []) = _
  rw [if_neg (not_not.mpr (show (fresh x (0 : Fin 3)).mission.entry.id = "a" from rfl)),choice]
  rfl

/-- The selected mission starts fresh. The other mission has a saved entry. -/
theorem runExample (reply : ReplyOn (Fin 3)) :
    click distinct reply = click common reply ∧ store' distinct reply = store' common reply ∧
    store' common reply "b" = distinct.saved "b" ∧ distinct.saved "b" = some other := by
  have eq : click distinct reply = click common reply ∧ store' distinct reply = store' common reply :=
    (shared distinct (by rw [distinctFed]; exact result3.1.1) (show lookup distinct 1 = some a from distinctFound)).2 reply
  refine ⟨eq.1, eq.2, ?_, rfl⟩
  rw [← eq.2]
  apply others_untouched
  intro act
  rw [click, freshDecision]
  intro h
  exact (by decide : "a" ≠ "b") (Case.work.inj h).1

namespace Conditions
open LifecycleClick (Action ViewOn VerdictOn patternOn note key evidence oneView heldFit single only
  actions applyTypingWith acceptedFit lastFit two oneEligible askable clickTyping)
open LifecycleStart (row)

/-- A singleton goal in a larger type can also be missed. -/
theorem singletonMismatch :
    let c := oneView x true
    let p := patternOn x true
    let s := LifecycleClick.click c (fresh x false) (.fit [(p,"Name",.fits)])
    let t := LifecycleClick.click c s (.typing p "Name" "review" .adequate)
    t.mission = (fresh x false).mission ∧ p.patternHash ∈ refused "initial" c.textHash t ∧
      narrow c t (row x) = [] := by
  let c := oneView x true
  let p := patternOn x true
  let s : SavedOn Bool := {fresh x false with trail := [.fitted (note p "Name") .fits]}
  have selected := (two c _ (.fitRow "initial") (LifecycleClick.freshOpen x false)
    ((LifecycleClick.freshMenu _ _ _).trans (Finset.pair_comm _ _)) rfl rfl).1
  have named : askable c (fresh x false) "initial" p := by
    simp [askable,LifecycleClick.listedPattern,c,p,oneView,LifecycleClick.keys,fresh,
      LifecycleClick.answered,refused,patternOn]
  have fit : LifecycleClick.click c (fresh x false) (.fit [(p,"Name",.fits)]) = s := by
    rw [LifecycleClick.click,selected]
    simp only [apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    exact acceptedFit c _ _ _ _ named ⟨rfl,rfl⟩
  have held : heldFit c s "initial" p "Name" :=
    ⟨named.1,⟨_,_,List.mem_singleton_self _,⟨rfl,rfl⟩,rfl⟩,by simp [s,refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex c.text s.mission (judgments s.trail) (single p) (only p) (row x) := by
    have e := oneEligible x true
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,e.fit.2.2.1,rfl,?_,e.fit.2.2.2.2.2⟩,
      e.work,?_,e.fresh,?_⟩
    · simp [s,fresh,LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
    · simp [s,fresh,LifecycleStart.start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,single,only,p,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have ask : LifecycleClick.offer c s (row x) = [.typeHole "initial" (key p)] := by
    rw [LifecycleClick.offer,lastFit c held ok [] rfl (by simp)]
    rfl
  have chosen : LifecycleClick.choose c s = .typeHole "initial" (key p) := by
    apply (two c s (.typeHole "initial" (key p)) (LifecycleClick.freshOpen x false) ?_ rfl rfl).1
    simp [actions,LifecycleClick.menu,settled,s,fresh,LifecycleStart.start,row,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      Finset.subset_iff,LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available]
    simp [s,fresh,LifecycleStart.start,row] at ask
    exact (congrArg (fun z => insert Action.stop z.toFinset) ask).trans (Finset.pair_comm _ _)
  dsimp only
  rw [fit,LifecycleClick.click,chosen,show "initial" = (row x).hole.id from rfl]
  have refusedAnswer := LifecycleClick.typingFacts c "Name" "review" .adequate ∅ held ok (Finset.empty_subset _)
  dsimp only at refusedAnswer
  have missing : LifecycleClick.missing s (row x).hole.id p = {false} := by
    rw [LifecycleClick.missing,show finish s = ∅ by
      ext z
      simp [finish,LifecycleFirstFit.factsHeld,s,fresh,LifecycleStart.start,row,LifecycleHoleContext.Filled]]
    exact (by decide : ({false} \ ∅) \ ({true} : Finset Bool) = {false})
  have result := refusedAnswer.2.2 (by rw [missing]; simp [typingRead])
  refine ⟨result.1,result.2,?_⟩
  have cover : LifecycleClick.partFacts s (row x).hole.id p ∅ = ∅ := by
    rw [LifecycleClick.partFacts,missing]
    exact (by decide : (if (∅ : Finset Bool) ∪ {false} = ∅ then ∅ else ({false} ∩ ({true} : Finset Bool)) \ ∅) = ∅)
  rw [narrow,refusedAnswer.1,missing,cover]
  simp [s,typingRead,LifecycleClick.leavesOut,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]

def list : JudgedList (Fin 3) :=
  ⟨x.text.contentHash,"lister","reviewer","list receipt",
    [⟨"Name required.",⟨0,14⟩,false,0⟩,⟨"Proof required.",⟨15,30⟩,false,1⟩,
      ⟨"[x] Date recorded.",⟨31,49⟩,true,2⟩]⟩
def p := patternOn x (0 : Fin 3)
def view : ViewOn (Fin 3) := ⟨"Name required. Proof required. [x] Date recorded.",x.text.contentHash,LifecycleClick.samples [key p]⟩
def input := {distinct with conditions := fun id => if id = "a" then some list else none, view := fun _ => view}
def plain := {input with conditions := fun _ => none}
def start := resumeOn x 0 none (some list)
def fit : VerdictOn (Fin 3) := .fit [(p,"Name",.fits)]
def fitted := apply view start (.fitRow "initial") fit
def typeAction := Action.typeHole "initial" (key p)
def refusal : VerdictOn (Fin 3) := .typing p "Name" "review" .inadequate {1}
def adequate : VerdictOn (Fin 3) := .typing p "Name" "review" .adequate
def pass : VerdictOn (Fin 3) := .fill "Name" (evidence .passingWitness)

theorem usable : list.issue x.text.contentHash = none ∧ list.goals = {0,1} := by
  simp [list,JudgedList.issue,JudgedList.goals]

theorem first : decide input = .work (run raw) 1 a x start view (.act (.fitRow "initial") [] []) := by
  have choice := askPlan start view [] "initial" (readList x 0 list usable.1).2.2.1
    (by
      simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.fitsInHand,
        LifecycleClick.needsWrite,LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,
        LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,row,
        start,resumeOn,usable.1,usable.2,Finset.subset_iff]
      exact Finset.pair_comm _ _)
    (SituatedNextMove.noExtra _ _ (by
      intro r hr
      simp [start,resumeOn,usable.1,LifecycleStart.start] at hr
      subst r
      simp [start,resumeOn,usable.1,LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.start,LifecycleStart.row,LifecycleClick.maySplit,LifecycleClick.narrow]))
  have found : lookup input 1 = some a := distinctFound
  unfold decide
  dsimp only
  simp only [show input.fed = raw from distinctFed, result3.1.1, found]
  dsimp only [input,distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false,
    if_true]
  simp only [dif_neg (not_false),if_false,show "a" ≠ "b" by decide]
  change (if ¬ (start).mission.entry.id = "a" then _ else
    DecisionOn.work (run raw) 1 a x start view (plan start view []) []) = _
  rw [if_neg (not_not.mpr (show (start).mission.entry.id = "a" from rfl)),choice]

theorem withoutList (reply : ReplyOn (Fin 3)) (n : ℕ) :
    decide plain = .work (run raw) 1 a x (fresh x 0) view (.act (.fitRow "initial") [] []) ∧
    (fresh x (0 : Fin 3)).mission.wantOf "initial" = {0} ∧
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n (fresh x 0) view).view
      (drive reply n (fresh x 0) view).last r := by
  refine ⟨?_,(LifecycleClick.freshGoal x 0).1,singleStart x 0 reply n view⟩
  have choice := freshPlan x (0 : Fin 3) view []
  unfold decide
  dsimp only
  simp only [show plain.fed = raw from distinctFed, result3.1.1, show lookup plain 1 = some a from distinctFound]
  dsimp only [plain,input,distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  simp only [dif_neg (not_false),if_true,if_false,show "a" ≠ "b" by decide]
  change (if ¬ (fresh x 0).mission.entry.id = "a" then _ else
    DecisionOn.work (run raw) 1 a x (fresh x 0) view (plan (fresh x 0) view []) []) = _
  rw [if_neg (not_not.mpr (show (fresh x (0 : Fin 3)).mission.entry.id = "a" from rfl)),choice]

theorem steps :
    fitted = {start with trail := [.conditions list,.fitted (note p "Name") .fits]} ∧
    plan fitted view [p] = .act typeAction [] [] ∧
    heldFit view fitted "initial" p "Name" ∧
    LifecycleFirstFit.EligibleIndex view.text fitted.mission (judgments fitted.trail)
      (single p) (only p) (row x) := by
  have named : askable view start "initial" p := by
    simp [askable,LifecycleClick.listedPattern,view,key,start,resumeOn,usable.1,
      LifecycleClick.answered,refused,p,patternOn]
  have eq : fitted = {start with trail := [.conditions list,.fitted (note p "Name") .fits]} := by
    rw [fitted]
    simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit view _ _ _ _ named ⟨rfl,rfl⟩,show start.trail = [.conditions list] from (readList x 0 list usable.1).2.2.2]
    rfl
  have held : heldFit view fitted "initial" p "Name" := by
    rw [eq]
    exact ⟨named.1,⟨p.judge,.fits,by simp,⟨rfl,rfl⟩,rfl⟩,by simp [refused]⟩
  have ok : LifecycleFirstFit.EligibleIndex view.text fitted.mission (judgments fitted.trail)
      (single p) (only p) (row x) := by
    rw [eq]
    have e := oneEligible x (0 : Fin 3)
    refine ⟨e.listed,e.unique,e.untyped,⟨e.fit.1,e.fit.2.1,⟨rfl,rfl,?_,by decide,by decide,by decide⟩,
      rfl,?_,e.fit.2.2.2.2.2⟩,e.work,?_,e.fresh,?_⟩
    · intro _ _
      change 0 < 14 ∧ 14 ≤ view.text.utf8ByteSize
      decide +kernel
    · simp [start,resumeOn,usable.1,usable.2,LifecycleStart.start,row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      exact ⟨0,by simp⟩
    · simp [start,resumeOn,usable.1,LifecycleStart.start,row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,
        single,only,p,patternOn]
    · intro t ht _ ne
      exact (ne (congrArg (·.hole.id) (List.mem_singleton.mp ht))).elim
  have ask : LifecycleClick.offer view fitted (row x) = [typeAction] := by
    rw [LifecycleClick.offer,lastFit view held ok [.conditions list] (congrArg SavedOn.trail eq) (by simp)]
    rfl
  refine ⟨eq,?_,held,ok⟩
  apply typePlan _ _ _ p ?_ ?_ (by simp) ⟨rfl,⟨_,held⟩,_,ok⟩ (by
    apply SituatedNextMove.noExtra
    intro r hr
    rw [eq] at hr ⊢
    simp [start,resumeOn,usable.1,LifecycleStart.start] at hr
    subst r
    simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.start,LifecycleStart.row,LifecycleClick.maySplit,LifecycleClick.narrow,start,resumeOn,usable.1])
  · rw [eq]
    exact (readList x 0 list usable.1).2.2.1
  · rw [eq] at ask ⊢
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      LifecycleStart.start,row,start,resumeOn,usable.1,usable.2,Finset.subset_iff] at ask ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) ask).trans (Finset.pair_comm _ _)

def refusedState := apply view fitted typeAction refusal

theorem compared :
    LifecycleClick.missing fitted (row x).hole.id p = {1} ∧
    LifecycleClick.partFacts fitted (row x).hole.id p ∅ = {0} ∧
    LifecycleClick.partFacts fitted (row x).hole.id p {1} = {0} := by
  have empty : finish fitted = ∅ := by rw [steps.1]; exact (readList x 0 list usable.1).2.1
  have goal : fitted.mission.wantOf (row x).hole.id = {0,1} := by
    rw [steps.1]
    exact (readList x 0 list usable.1).1.trans usable.2
  have m : LifecycleClick.missing fitted (row x).hole.id p = {1} := by
    rw [LifecycleClick.missing,goal,empty]
    decide
  refine ⟨m,?_,?_⟩ <;> rw [LifecycleClick.partFacts,m,goal] <;> decide

theorem refusedEq : refusedState = {fitted with trail := fitted.trail ++ [.typing
      (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .inadequate) {1} .inadequate {1} {0}]} := by
    rw [refusedState,refusal,typeAction]
    rw [show "initial" = (row x).hole.id from rfl,applyTypingWith view _ _ _ _ steps.2.2.1 steps.2.2.2]
    rw [if_pos (show ({1} : Finset (Fin 3)) ⊆ fitted.mission.wantOf (row x).hole.id by
      rw [steps.1]; simp [start,resumeOn,usable.1,usable.2])]
    simp only [compared.1,compared.2.2]
    simp [typingRead,LifecycleFirstFit.write,single,only]

theorem narrowPart :
    start.mission.wantOf "initial" = {0,1} ∧
    LifecycleSplit.parentQuote refusedState (row x) ⟨31,49⟩ = some ⟨"[x] Date recorded.",⟨31,49⟩,true,2⟩ ∧
    narrow view refusedState (row x) = [("Name",LifecycleClick.citation p,p.judge,{0})] ∧
    LifecycleClick.maySplit view refusedState (row x) := by
  rw [refusedEq,steps.1]
  simp only [start,resumeOn,usable.1,usable.2,if_true]
  simp [LifecycleSplit.parentQuote,LifecycleSplit.parentStatement,narrow,LifecycleClick.leavesOut,
    LifecycleClick.maySplit,LifecycleClick.settled,LifecycleFirstFit.facts,
    LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
    LifecycleStart.start,row,LifecycleFirstFit.breadcrumb,
    LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,view,p,patternOn,LifecycleClick.citation,
    list,Finset.subset_iff]
  exact ⟨0,by simp⟩

def answer (v : VerdictOn (Fin 3)) : ReplyOn (Fin 3) := fun _ _ a =>
  match a with
  | .fitRow _ => fit
  | .typeHole .. => v
  | _ => pass

theorem splitReady :
    let t := drive (answer refusal) 2 start view
    (t.moves.map MoveOn.action) = [.fitRow "initial",typeAction] ∧
    LifecycleClick.maySplit t.view t.last (row x) ∧
    ¬ LifecycleClick.maySplit view (fresh x (0 : Fin 3)) (row x) := by
  have chosen : plan start view [] = .act (.fitRow "initial") [] [] :=
    (WholeClick.chosen_is_layer1 input first).2.2.2.2.2.1.symm
  dsimp only
  simp only [drive,chosen,
    show answer refusal start view (.fitRow "initial") = fit from rfl,
    show (step start view (.fitRow "initial") fit).after = fitted from rfl,
    show (SituatedMove.step view start (.fitRow "initial") fit).2 = view from rfl,
    show extend [] start view (.fitRow "initial") fit = [p] from rfl,steps.2.1,
    show answer refusal fitted view typeAction = refusal from rfl,
    show (step fitted view typeAction refusal).after = refusedState from rfl]
  exact ⟨rfl,narrowPart.2.2.2,LifecycleClick.noSplitAtStart _ _ _ _⟩

def typed := apply view fitted typeAction adequate

/-- The same answer now records the comparison and leaves the list open. -/
theorem counterexample :
    let t := drive (answer adequate) plannedLength start view
    click input (answer adequate) = .work (run raw) "a" (.act (.fitRow "initial") [] []) {t with listIssue := none} ∧
    (t.moves.take 2).map MoveOn.action = [.fitRow "initial",typeAction] ∧
    typed.mission.wantOf "initial" = {0,1} ∧
    typed.trail = fitted.trail ++ [.typing
      (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .inadequate) ∅ .adequate {1} {0}] ∧
    delivered typed = false ∧ LifecycleClick.maySplit view typed (row x) ∧
    typingBelief typed "initial" = 1/10 ∧ t.ending ≠ .delivered := by
  have chosen : plan start view [] = .act (.fitRow "initial") [] [] :=
    (WholeClick.chosen_is_layer1 input first).2.2.2.2.2.1.symm
  have openRow : delivered fitted = false := by rw [steps.1]; exact (readList x 0 list usable.1).2.2.1
  have eq : typed = {fitted with trail := fitted.trail ++ [.typing
      (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .inadequate) ∅ .adequate {1} {0}]} := by
    rw [typed,adequate,typeAction]
    rw [show "initial" = (row x).hole.id from rfl,applyTypingWith view _ _ _ _ steps.2.2.1 steps.2.2.2]
    rw [if_pos (Finset.empty_subset _),compared.1,compared.2.1]
    simp [typingRead,LifecycleFirstFit.write,single,only]
  have same : typed.mission = refusedState.mission ∧
      narrow view typed (row x) = narrow view refusedState (row x) := by
    rw [eq,refusedEq,steps.1]
    simp [narrow,p,patternOn,row,LifecycleClick.leavesOut,view,LifecycleFirstFit.breadcrumb,
      LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have no : ¬ delivered typed = true := by rw [eq]; exact Bool.eq_false_iff.mp openRow
  have menu (t : SavedOn (Fin 3)) (same : t.mission = start.mission)
      (none : LifecycleClick.fitsInHand view t (row x) = [])
      (write : LifecycleClick.needsWrite "initial" view.textHash t.trail.reverse = false)
      (fresh : ¬ LifecycleClick.closed t "initial" view.textHash .write) :
      actions view t = {.fitRow "initial",.stop} := by
    have offer : LifecycleClick.offer view t (row x) = [.fitRow "initial"] := by
      rw [LifecycleClick.offer,none]
      simpa [row,write] using fresh
    have rows : t.mission.rows = [row x] := by rw [same]; rfl
    have openRow : ¬ settled t (row x) := by
      unfold settled
      rw [same]
      simp [start,resumeOn,usable.1,usable.2,LifecycleStart.start,row,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff]
      exact ⟨0,by simp⟩
    simp only [actions,LifecycleClick.menu,rows,List.flatMap_cons,List.flatMap_nil,if_neg openRow,offer]
    simp [LifecycleHoleWork.CanWork,LifecycleClick.canFill,LifecycleHoleRows.Available,row,rows]
    exact Finset.pair_comm Action.stop (.fitRow "initial")
  have deny : p.patternHash ∈ refused "initial" view.textHash typed := by
    rw [eq,steps.1]
    simp [refused,view,row,p,patternOn,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal]
  have none : LifecycleClick.fitsInHand view typed (row x) = [] := by
    have denied : p.patternHash ∈ refused (row x).hole.id view.textHash typed := deny
    unfold LifecycleClick.fitsInHand
    rw [show typed.trail = [.conditions list,.fitted (note p "Name") .fits,
        .typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .inadequate) ∅ .adequate {1} {0}] by
          rw [eq,steps.1]; rfl]
    simp only [List.filterMap_cons,List.filterMap_nil]
    rw [if_neg]
    rintro ⟨u,n,_,notRefused,_⟩
    have hash : u.patternHash = p.patternHash := congrArg (fun z => z.cited.hash) n
    exact notRefused (hash.symm ▸ denied)
  have advance (e : Ending) (h : e ≠ .delivered) : e.advance ≠ .delivered := by
    cases e <;> simp [Ending.advance] at h ⊢
  have noDelivery (n : ℕ) (u : SavedOn (Fin 3)) (ps : Supply (Fin 3))
      (same : u.mission = typed.mission) (blocked : LifecycleClick.fitsInHand view u (row x) = [])
      (clear : LifecycleClick.needsWrite "initial" view.textHash u.trail.reverse = false)
      (denied : p.patternHash ∈ refused "initial" view.textHash u)
      (fresh : ¬ LifecycleClick.closed u "initial" view.textHash .write) :
      (drive (answer adequate) n u view ps).ending ≠ .delivered := by
    have openU : delivered u = false := by
      have h : delivered u = delivered typed := by
        exact congrArg (fun m => delivered {u with mission := m}) same
      rw [h]
      exact Bool.eq_false_iff.mpr no
    induction n generalizing u ps with
    | zero => simp [drive,openU]
    | succ n ih =>
      rw [drive]
      cases h : plan u view ps with
      | heldAlready =>
        unfold plan SituatedMove.decideMove at h
        rw [if_neg (by simp [openU])] at h
        unfold SituatedMove.finish at h
        split at h
        · contradiction
        · unfold SituatedMove.move at h
          dsimp only at h
          split at h <;> contradiction
      | missingPattern | returned => simp
      | act a l b =>
        have offer := (plannedOffered _ _ _ _ _ _ h).2
        rw [SituatedNextMove.planMenu,Finset.mem_union,menu _ (same.trans (by rw [eq,steps.1])) blocked clear fresh] at offer
        have key : a = .fitRow "initial" ∨ ∃ i, a = .askSplit i ∨ ∃ k, a = .splitBy i k := by
          rcases offer with h'|h'
          · exact .inl ((by simpa using h' : a = .fitRow "initial" ∨ a = .stop).resolve_right (plannedOffered _ _ _ _ _ _ h).1)
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
          cases i <;> simp [SituatedNextMove.splitAction]
        have next : apply view u a (answer adequate u view a) =
            {u with trail := u.trail ++ [.rejected a .wrongAction (.fill "Name" (evidence .passingWitness) [])]} ∨
            a = .fitRow "initial" := by
          rcases key with h'|⟨i,rfl|⟨k,rfl⟩⟩
          · exact .inr h'
          · exact .inl rfl
          · exact .inl rfl
        have after : ∃ t, apply view u a (answer adequate u view a) = {u with trail := u.trail ++ [t]} ∧
            (t = .rejected a .wrongAction (.fill "Name" (evidence .passingWitness) []) ∨
            t = .rejected (.fitRow "initial") .refusedBefore (.unjudged (LifecycleClick.citation p) p.fitter)) := by
          rcases next with h'|rfl
          · exact ⟨_,h',.inl rfl⟩
          refine ⟨.rejected _ .refusedBefore (.unjudged (LifecycleClick.citation p) p.fitter),?_,.inr rfl⟩
          simp only [answer,apply,fit,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
          exact LifecycleClick.refusedFitAgain _ _ _ _ (List.mem_append_left _ denied) _ _
        obtain ⟨t,after,tail⟩ := after
        have nextNo := ih {u with trail := u.trail ++ [t]} (extend ps u view a (answer adequate u view a)) same
        have n' : (drive (answer adequate) n {u with trail := u.trail ++ [t]} view
            (extend ps u view a (answer adequate u view a))).ending ≠ .delivered := by
          apply nextNo
          · unfold LifecycleClick.fitsInHand at blocked ⊢
            have rr : refused (row x).hole.id view.textHash {u with trail := u.trail ++ [t]} =
                refused (row x).hole.id view.textHash u := by
              rcases tail with rfl|rfl <;> simp [refused,List.filterMap_append]
            dsimp only
            rw [List.filterMap_append]
            rw [show refused (row x).hole.id view.textHash {u with trail := u.trail ++ [t]} =
              refused (row x).hole.id view.textHash u from rr]
            have js : judgments (u.trail ++ [t]) = judgments u.trail := by
              rcases tail with rfl|rfl <;> simp [judgments,List.filterMap_append]
            rw [js]
            have author (hash judge : String) : LifecycleClick.mayJudge view {u with trail := u.trail ++ [t]} hash judge =
                LifecycleClick.mayJudge view u hash judge := by
              rcases tail with rfl|rfl <;> simp [LifecycleClick.mayJudge,LifecycleClick.writtenBy]
            simp only [author]
            rcases tail with rfl|rfl <;> rw [blocked] <;> rfl
          · rcases tail with rfl|rfl <;> simp [LifecycleClick.needsWrite,clear]
          · simp only [refused,List.filterMap_append,List.mem_append]
            exact .inl denied
          · rcases tail with rfl|rfl <;> simpa [LifecycleClick.closed] using fresh
          · exact openU
        have vw : (SituatedMove.step view u a (answer adequate u view a)).2 = view := by
          rcases key with rfl|⟨i,rfl|⟨k,rfl⟩⟩ <;> rfl
        simp only [step,vw,show (SituatedMove.step view u a (answer adequate u view a)).1 = _ from after]
        change (drive (answer adequate) n {u with trail := u.trail ++ [t]} _ _).ending.advance ≠ .delivered
        exact advance _ n'
  dsimp only
  refine ⟨?_,?_,?_,congrArg SavedOn.trail eq,Bool.eq_false_iff.mpr no,?_,?_,?_⟩
  · rw [click,first,complete]; rfl
  · simp only [plannedLength,drive,chosen,
      show answer adequate start view (.fitRow "initial") = fit from rfl,
      show (step start view (.fitRow "initial") fit).after = fitted from rfl,
      show (SituatedMove.step view start (.fitRow "initial") fit).2 = view from rfl,
      show extend [] start view (.fitRow "initial") fit = [p] from rfl,steps.2.1,
      show answer adequate fitted view typeAction = adequate from rfl,
      show (step fitted view typeAction adequate).after = typed from rfl,
      show (SituatedMove.step view fitted typeAction adequate).2 = view from rfl,
      show extend [p] fitted view typeAction adequate = [p] from rfl]
    rfl
  · rw [eq,steps.1]; exact narrowPart.1
  · have h := narrowPart.2.2.2
    exact ⟨by rw [same.1]; exact h.1,h.2.1,h.2.2.1,
      by unfold LifecycleClick.settled; rw [same.1]; exact h.2.2.2.1,
      by rw [same.2]; exact h.2.2.2.2⟩
  · rw [eq,steps.1]
    simp [start,resumeOn,usable.1,LifecycleStart.start,typingBelief,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.instrument,row,p,patternOn]
    norm_num
  · simp only [plannedLength,drive,chosen,
      show answer adequate start view (.fitRow "initial") = fit from rfl,
      show (step start view (.fitRow "initial") fit).after = fitted from rfl,
      show (SituatedMove.step view start (.fitRow "initial") fit).2 = view from rfl,
      show extend [] start view (.fitRow "initial") fit = [p] from rfl,steps.2.1,
      show answer adequate fitted view typeAction = adequate from rfl,
      show (step fitted view typeAction adequate).after = typed from rfl,
      show (SituatedMove.step view fitted typeAction adequate).2 = view from rfl,
      show extend [p] fitted view typeAction adequate = [p] from rfl]
    have rest := noDelivery 2 typed [p] rfl none (by rw [eq,steps.1]; rfl) deny (by rw [eq,steps.1]; simp)
    exact advance _ (advance _ rest)

end Conditions
end Example
end
end DarkTower.WarMachine.WholeClick.StartingFact
