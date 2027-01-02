import DarkTower.WarMachine.WholeClickRuntime

/-! The prefix, checkpoint and replay properties of learning inside a click. -/
namespace DarkTower.WarMachine.WholeClick
open SelectionRunRecord (RunRecord)
open SelectionMissionField (Row)
open LifecycleStart (StartInput)
open LifecycleClick (Action SavedOn ViewOn VerdictOn)
open LifecycleCostLearning (Table Receipt)
open LifecyclePreferenceTable (Book)
open R20Step (Target)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem firstLessonCons (m : MoveOn V)
    (tail : Option WholeClickTables.Tables → List (MoveOn V))
    (same : (tail (some WholeClickTables.initial)).take (beforeFirstLesson (tail none)) =
      (tail none).take (beforeFirstLesson (tail none))) :
    let limit := beforeFirstLesson (m :: tail none)
    (m :: tail (some (WholeClickTables.replayLive WholeClickTables.initial [m]))).take limit =
      (m :: tail none).take limit := by
  by_cases eq : WholeClickTables.replayLive WholeClickTables.initial [m] = WholeClickTables.initial
  · simp only [beforeFirstLesson,eq,if_true,List.take_succ_cons,same]
  · simp only [beforeFirstLesson,if_neg eq,List.take_succ_cons,List.take_zero]

/-- Compare the two real drives on the prefix determined from the old
record. The move that first earns a lesson is part of the prefix. -/
theorem driveFirstLesson (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ) :
    let old := drive reply n s c ps frame tab book fuel
    let live := drive reply n s c ps frame tab book fuel (some WholeClickTables.initial)
    live.moves.take (beforeFirstLesson old.moves) = old.moves.take (beforeFirstLesson old.moves) := by
  induction n generalizing s c ps tab book with
  | zero => rfl
  | succ n ih =>
    rw [driveStepDefault,drive]
    simp only [WholeClickTables.readingInitial,WholeClickTables.attachNone,
      WholeClickTables.fromCarrier,Option.bind_none,Option.map_none,Option.elim_none,WholeClickTables.nextTables]
    cases choice : plan s c ps fuel <;> try rfl
    rename_i a p b
    dsimp only
    let v := reply s c a
    let m := performed (step s c a v p b) c ps fuel
    let next := (SituatedMove.step c s a v).2
    let supply := extend ps s c a v
    cases frame with
    | none =>
      exact firstLessonCons m (fun tables => (drive reply n m.after next supply none tab book fuel tables).moves)
        (ih m.after next supply tab book)
    | some f =>
      dsimp only
      let recorded := {m with receipt := measure (some f) s c a}
      by_cases marked : recorded.receipt.any (fun r => r.level.isNone) = true
      · simp only [show (measure (some f) s c a).any (fun r => r.level.isNone) = true from marked,
          if_true]
      · simp only [show ¬ (measure (some f) s c a).any (fun r => r.level.isNone) = true from marked,
          Option.map_some]
        let costs := recorded.receipt.elim tab (LifecycleCostLearning.update tab)
        let learned := recorded.learn book
        let now := afterReceipt m.after costs learned
        exact firstLessonCons recorded
          (fun tables => (drive reply n now next supply (some f) costs learned fuel tables).moves)
          (ih now next supply costs learned)

/-- The saved bounded label and withdrawal send replay to the same writer. -/
theorem performedReplay (before : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (p : List (Option Action)) (b : List Action) (ps : Supply V) (fuel : Option ℕ)
    (read : Option LifecyclePreferenceTable.ChanceReadout) :
    let m := performed (step before c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
    resultOf m.before c m.action m.verdict m.withdrawal m.comparison.isSome (read.map LifecyclePreferenceTable.ChanceReadout.attempt) = m.after := by
  cases fuel <;> rfl

/-- The bounded route keeps its comparison record. Its attempt still
uses the ordinary writer with the same projected prior. -/
theorem performedAttempt (s : SavedOn V) (c : ViewOn V) (i : String) (v : VerdictOn V)
    (p : List (Option Action)) (h : List Action) (ps : Supply V) (fuel : Option ℕ)
    (read : Option LifecyclePreferenceTable.ChanceReadout) :
    (performed (step s c (.attemptFill i) v p h (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read).after =
      LifecycleClick.apply c s (.attemptFill i) v (read.map LifecyclePreferenceTable.ChanceReadout.attempt) := by
  cases fuel with
  | none => rfl
  | some fuel =>
    have ordinary : SituatedRetyping.withdrawal c s ps (.attemptFill i) = none :=
      List.find?_eq_none.mpr fun _ _ => by simp
    simp only [performed,step,resultOf,ordinary,if_true,SituatedRetyping.write,
      SituatedRetyping.remember,SituatedMove.step]

/-- Replay the readout used on each executed move. A cost receipt or a
learned reading only changes the transient field between two moves. -/
theorem replay_prefix_learning (reply : ReplyOn V) (id : MissionId) (n k : ℕ) (s : SavedOn V)
    (c : ViewOn V) (st : StoreOn V) (ps : Supply V) (frame : Option (Frame V)) (tab : Table)
    (book : Book) (fuel : Option ℕ) (tables : Option WholeClickTables.Tables) :
    let ms := (drive reply n s c ps frame tab book fuel tables).moves.take k
    (replay id (ms.map fun m => (m.action,m.verdict)) st s c
      (ms.map fun m => m.before.current) (ms.map TraceStep)
      (WholeClickTables.attemptReadings tables ms)).1 = saveMoves st id ms := by
  suffices ∀ (start : SavedOn V), {start with current := s.current} = s →
      let ms := (drive reply n s c ps frame tab book fuel tables).moves.take k
      (replay id (ms.map fun m => (m.action,m.verdict)) st start c
        (ms.map fun m => m.before.current) (ms.map TraceStep)
        (WholeClickTables.attemptReadings tables ms)).1 =
        saveMoves st id ms from this s (by cases s; rfl)
  induction n generalizing k s c st ps tab book tables with
  | zero => intro start _; simp [drive,replay,saveMoves,WholeClickTables.attemptReadings]
  | succ n ih =>
    intro start active
    cases k with
    | zero => simp [replay,saveMoves,WholeClickTables.attemptReadings]
    | succ k =>
      rw [drive]
      let read := WholeClickTables.reading s tables
      let before := WholeClickTables.attach s read
      have based : {start with current := before.current} = before := by
        cases h : read <;> simp only [before,h,WholeClickTables.attach]
        · exact active
        · rw [← active]
      simp only [WholeClickTables.fromAttach]
      cases h : plan before c ps fuel (read.map WholeClickTables.source) <;> try rfl
      rename_i a p b
      let v := reply before c a
      let m := performed (step before c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
      let next := (SituatedMove.step c before a v).2
      let supply := extend ps before c a v
      let after := read.elim m.after (fun _ => {m.after with current := s.current})
      have beforeEq : m.before = before := by cases fuel <;> rfl
      have actionEq : m.action = a := by cases fuel <;> rfl
      have verdictEq : m.verdict = v := by cases fuel <;> rfl
      have wrote :
          resultOf before c a v m.withdrawal m.comparison.isSome (read.map LifecyclePreferenceTable.ChanceReadout.attempt) = m.after := by
        have eq := performedReplay before c a v p b ps fuel read
        change resultOf m.before c m.action m.verdict m.withdrawal m.comparison.isSome
          (read.map LifecyclePreferenceTable.ChanceReadout.attempt) = m.after at eq
        rwa [beforeEq,actionEq,verdictEq] at eq
      have moveRead : WholeClickTables.reading before tables = read :=
        WholeClickTables.readingAttach s read tables
      have one (rest : List (MoveOn V)) (receipt : Option Receipt) :
          let marked := {m with receipt := receipt}
          (replay id ((marked :: rest).map fun m => (m.action,m.verdict)) st start c
            ((marked :: rest).map fun m => m.before.current) ((marked :: rest).map TraceStep)
            (WholeClickTables.attemptReadings tables (marked :: rest))).1 =
          (replay id (rest.map fun m => (m.action,m.verdict))
            (Function.update st id (some (persisted m.after))) m.after next
            (rest.map fun m => m.before.current) (rest.map TraceStep)
            (WholeClickTables.attemptReadings (WholeClickTables.nextTables tables {m with receipt := receipt}) rest)).1 := by
        simp only [List.map_cons,replay,List.tail_cons,List.head?_cons,Option.getD_some,
          WholeClickTables.attemptReadings,TraceStep]
        rw [beforeEq,actionEq,verdictEq,based,moveRead,wrote]
      have aligned (current : Option LifecyclePreferenceTable.Readout) :
          {m.after with current := current} = {after with current := current} := by
        unfold after
        cases read <;> rfl
      have eta (u : SavedOn V) : SavedOn.mk u.mission u.trail u.splits u.current = u := by
        cases u
        rfl
      cases frame with
      | none =>
        dsimp only
        rw [List.take_succ_cons,one _ m.receipt]
        exact ih k after next _ supply tab book _ m.after ((aligned after.current).trans (eta after))
      | some f =>
        dsimp only
        let used := {m with receipt := measure (some f) before c a}
        by_cases marked : (measure (some f) (WholeClickTables.attach s
            (WholeClickTables.reading s tables)) c a).any (fun r => r.level.isNone) = true
        · rw [if_pos marked]
          simp only [List.take_succ_cons,List.take_nil]
          exact one [] used.receipt
        · rw [if_neg marked]
          simp only [List.take_succ_cons]
          rw [one _ used.receipt]
          exact ih k _ next _ supply _ _ _ m.after (aligned _)

/-- The first comparison that can differ is the one after the first
changed table. The preceding moves include their full before and after
saves, ties, receipts and comparison records. -/
theorem clickFirstLesson (i : ClickInputOn V) (reply : ReplyOn V) :
    let old := click {i with tables := WholeClickTables.initial} reply
    let live := click {i with tables := WholeClickTables.initial} reply true
    live.moves.take (beforeFirstLesson old.moves) =
      old.moves.take (beforeFirstLesson old.moves) := by
  unfold click
  rw [decideAtSeed]
  cases decide {i with tables := WholeClickTables.initial} with
  | noMission | error => rfl
  | work r t row x s c a ps =>
    exact driveFirstLesson reply plannedLength s c ps i.frame i.costs i.preferences i.fuel

/-- The selected opening action is the first executed action. If a
measurement stops the click, that action is still in the record. -/
theorem firstLearningMove (i : ClickInputOn V) (reply : ReplyOn V)
    (r : RunRecord) (t : Target) (row : Row String) (x : StartInput)
    (s : SavedOn V) (c : ViewOn V) (ps : Supply V)
    (a : Action) (p : List (Option Action)) (h : List Action)
    (ready : decide i true = .work r t row x s c (openingPlan i s c ps true) ps)
    (chosen : openingPlan i s c ps true = .act a p h) :
    ((click i reply true).moves.head?).map MoveOn.action = some a := by
  rw [click,ready,complete]
  change ((drive reply plannedLength s c ps i.frame i.costs i.preferences i.fuel
    (i.activeTables true)).moves.head?).map MoveOn.action = some a
  rw [show plannedLength = 4 from rfl,drive]
  unfold openingPlan at chosen
  dsimp only at chosen ⊢
  rw [chosen]
  cases f : i.frame
  · cases e : i.fuel <;> rfl
  · dsimp only
    split <;> cases e : i.fuel <;> rfl

private theorem frameCons (t : WholeClickTables.Tables) (first m : MoveOn V)
    (rest : List (MoveOn V)) (k : ℕ)
    (atHead : ∃ base : SavedOn V, first.before = WholeClickTables.attach base
      (WholeClickTables.reading base (some t)))
    (later : ∀ j, rest[j]? = some m → ∃ base : SavedOn V, m.before = WholeClickTables.attach base
      (WholeClickTables.reading base
        (some (WholeClickTables.replayLive (WholeClickTables.replayLive t [first]) (rest.take j)))))
    (found : (first :: rest)[k]? = some m) :
    ∃ base : SavedOn V, m.before = WholeClickTables.attach base
      (WholeClickTables.reading base (some (WholeClickTables.replayLive t ((first :: rest).take k)))) := by
  cases k with
  | zero =>
    rw [List.getElem?_cons_zero,Option.some.injEq] at found
    subst m
    have unchanged : WholeClickTables.replayLive (V := V) t [] = t := by cases t; rfl
    simpa only [List.take_zero,unchanged] using atHead
  | succ k =>
    rw [List.getElem?_cons_succ] at found
    simpa only [List.take_succ_cons, ← WholeClickTables.replayLiveCut, List.singleton_append] using later k found

set_option maxHeartbeats 600000 in
theorem moveFrameAt (reply : ReplyOn V) (n k : ℕ) (s : SavedOn V) (c : ViewOn V)
    (ps : Supply V) (frame : Option (Frame V)) (tab : Table) (book : Book) (fuel : Option ℕ)
    (t : WholeClickTables.Tables) (m : MoveOn V)
    (found : (drive reply n s c ps frame tab book fuel (some t)).moves[k]? = some m) :
    let earlierMoves := (drive reply n s c ps frame tab book fuel (some t)).moves.take k
    ∃ base : SavedOn V, m.before = WholeClickTables.attach base
      (WholeClickTables.reading base (some (WholeClickTables.replayLive t earlierMoves))) := by
  induction n generalizing k s c ps tab book t with
  | zero => simp [driveZero] at found
  | succ n ih =>
    rw [drive] at found ⊢
    let read := WholeClickTables.reading s (some t)
    let before := WholeClickTables.attach s read
    simp only [WholeClickTables.fromAttach] at found ⊢
    cases action : plan before c ps fuel (read.map WholeClickTables.source) <;>
      simp only [read,before,action,WholeClickTables.nextTables,Option.map_some] at found ⊢
    all_goals try solve | simp at found
    rename_i a p b
    let v := reply before c a
    let used := performed (step before c a v p b (read.map LifecyclePreferenceTable.ChanceReadout.attempt)) c ps fuel read
    let next := (SituatedMove.step c before a v).2
    let supply := extend ps before c a v
    let after := read.elim used.after (fun _ => {used.after with current := s.current})
    have first : used.before = before := by cases fuel <;> rfl
    cases frame with
    | none =>
      exact frameCons t used m _ k ⟨s,first⟩
        (fun j => ih j after next supply tab book (WholeClickTables.replayLive t [used])) found
    | some f =>
      let marked : MoveOn V := {used with receipt := measure (some f) before c a}
      by_cases unknown : (measure (some f) (WholeClickTables.attach s
          (WholeClickTables.reading s (some t))) c a).any (fun r => r.level.isNone) = true
      · rw [if_pos unknown] at found ⊢
        exact frameCons t marked m [] k ⟨s,first⟩ (fun _ h => by simp at h) found
      · rw [if_neg unknown] at found ⊢
        let costs := marked.receipt.elim tab (LifecycleCostLearning.update tab)
        let learned := marked.learn book
        exact frameCons t marked m _ k ⟨s,first⟩
          (fun j => ih j (afterReceipt after costs learned) next supply costs learned
            (WholeClickTables.replayLive t [marked])) found

/-- The active move's carrier is the one read by the corresponding
machine checkpoint, through the actual mission chooser. -/
theorem learningAtMove (i : ClickInputOn V) (reply : ReplyOn V) (k : ℕ) (m : MoveOn V)
    (found : (click i reply true).moves[k]? = some m) :
    ∃ base : SavedOn V, m.before = WholeClickTables.attach base
      (WholeClickTables.reading base (some (liveTablesAt i (click i reply true) k true))) := by
  unfold click at found ⊢
  cases h : decide i true with
  | noMission | error => simp [h,complete,ClickRecordOn.moves] at found
  | work r t row x s c a ps =>
    simp only [h,complete,ClickRecordOn.moves,liveTablesAt,if_true] at found ⊢
    exact moveFrameAt reply plannedLength k s c ps i.frame i.costs i.preferences i.fuel i.tables m found

theorem checkpointLearning (i : (ClickInputOn V)) (v : (ReplyOn V)) {r t row x s c a ps}
    (h : decide i true = .work r t row x s c a ps) (k : ℕ) :
    let t := drive v plannedLength s c ps i.frame i.costs i.preferences i.fuel (i.activeTables true)
    let ms := t.moves.take k
    storeAt i.saved (click i v true) k = closeStore
      (replay row.id (ms.map fun m => (m.action,m.verdict)) i.saved s c (ms.map fun m => m.before.current) (ms.map TraceStep) (WholeClickTables.attemptReadings (i.activeTables true) ms)).1 row.id t k ∧
    ∀ other ≠ row.id, storeAt i.saved (click i v true) k other = i.saved other := by
  rw [click,h,complete,storeAt]
  dsimp only
  have eq := replay_prefix_learning v row.id plannedLength k s c i.saved ps i.frame i.costs i.preferences i.fuel (i.activeTables true)
  dsimp only at eq
  rw [eq]
  refine ⟨rfl,fun other ne => ?_⟩
  dsimp only [closeStore]
  split
  · cases (drive v plannedLength s c ps i.frame i.costs i.preferences i.fuel (i.activeTables true)).ending <;> first | exact untouched _ _ _ ne _ | exact (Function.update_of_ne ne _ _).trans (untouched _ _ _ ne _)
  · exact untouched _ _ _ ne _

end
end DarkTower.WarMachine.WholeClick
