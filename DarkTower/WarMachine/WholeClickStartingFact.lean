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
    (saved : i.saved = j.saved) (view : i.view = j.view)
    (fresh : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id = none → ∀ x : LifecycleStart.StartInput, x.text = i.text row.id →
        LifecycleClick.resumeOn x (i.fact row.id) none (i.conditions row.id) =
        LifecycleClick.resumeOn x (j.fact row.id) none (j.conditions row.id)) :
    decide i = decide j := by
  unfold decide
  dsimp only
  rw [← raw]
  cases chosen : selected (run i.raw) with
  | none => rfl
  | some t =>
    dsimp only
    rw [show lookup j t = lookup i t by rw [lookup, lookup, raw]]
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
      rw [← text,← view]
      by_cases empty : row.kind = .set []
      · simp [empty]
      · simp only [dif_neg empty,start (LifecycleStart.fromRow row (i.text row.id) empty) rfl]

theorem sameClick (saved : i.saved = j.saved) (decision : decide i = decide j)
    (issue : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      startIssue i row.id = startIssue j row.id) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  refine ⟨decision,fun reply => ?_⟩
  have eq : click i reply = click j reply := by
    unfold click
    rw [← decision]
    cases h : decide i with
    | noMission | error => rfl
    | work r t row x s c a =>
      have e := chosen_is_layer1 i h
      simp only [complete,issue t row (e.1 ▸ e.2.1) e.2.2.1]
  exact ⟨eq,by rw [store',store',eq,saved]⟩

theorem selectedFact (raw : i.raw = j.raw) (text : i.text = j.text)
    (saved : i.saved = j.saved) (view : i.view = j.view)
    (fact : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.fact row.id = j.fact row.id ∧ i.conditions row.id = j.conditions row.id) :
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  apply sameClick saved (sameDecision raw text saved view ?_)
  · intro t row h k
    simp only [startIssue,(fact t row h k).2,text,saved]
  · intro t row h k _ x _
    rw [(fact t row h k).1,(fact t row h k).2]

/-- A later list cannot change a saved mission. The record may report its arrival. -/
theorem resumedWith (i : ClickInputOn V) (f : MissionId → V) (ls : MissionId → Option (JudgedList V))
    (present : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id ≠ none) :
    let j := {i with fact := f, conditions := ls}
    decide i = decide j ∧ ∀ reply, store' i reply = store' j reply := by
  let j := {i with fact := f, conditions := ls}
  have eq : decide i = decide j :=
    sameDecision rfl rfl rfl rfl fun t row h k absent => (present t row h k absent).elim
  refine ⟨eq,fun reply => ?_⟩
  unfold store' click
  rw [← eq]
  cases decide i <;> rfl

theorem resumed (i : ClickInputOn V) (f : MissionId → V)
    (present : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id ≠ none) :
    let j := {i with fact := f}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply :=
  sameClick rfl (resumedWith i f i.conditions present).1 (fun _ _ _ _ => rfl)

theorem shared (i : ClickInputOn V) {t row} (chosen : selected (run i.raw) = some t)
    (found : lookup i t = some row) :
    let j := {i with fact := fun _ => i.fact row.id, conditions := fun _ => i.conditions row.id}
    decide i = decide j ∧ ∀ reply, click i reply = click j reply ∧ store' i reply = store' j reply := by
  refine selectedFact (i := i) (j := {i with fact := fun _ => i.fact row.id, conditions := fun _ => i.conditions row.id}) rfl rfl rfl rfl ?_
  intro u r h k
  cases chosen.symm.trans h
  cases found.symm.trans k
  exact ⟨rfl,rfl⟩

/-- Only the reason field distinguishes an unusable list from no list. -/
theorem fallback (i : ClickInputOn V)
    (bad : ∀ t row, selected (run i.raw) = some t → lookup i t = some row →
      i.saved row.id = none → ∀ l, i.conditions row.id = some l →
        l.issue (i.text row.id).contentHash ≠ none) :
    let j := {i with conditions := fun _ => none}
    decide i = decide j ∧ ∀ reply, store' i reply = store' j reply ∧
      click j reply = complete (decide i) reply ∧
      click i reply = complete (decide j) reply (startIssue i) := by
  let j := {i with conditions := fun _ => none}
  have eq : decide i = decide j := by
    refine sameDecision (i := i) (j := j) rfl rfl rfl rfl ?_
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
  ∀ b omitted said, m.after.trail = m.before.trail ++ [.typing b omitted said] →
    b.observation.verdict = .adequate →
    m.before.mission.wantOf b.before.id \ finish m.before ⊆ m.after.mission.wantOf b.before.id

def oneRow (s : SavedOn V) :=
  ∃ r, s.mission.rows = [r] ∧ r.hole.id = "initial" ∧ r.scope = .inScope ∧
    s.mission.stated.holds = ∅

theorem rowStep (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (one : oneRow s) :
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
    · rename_i d omitted h
      split
      · cases (typingRead d omitted).1
        · have e := h.choose_spec.1.listed
          rw [rows] at e
          have eq := List.mem_singleton.mp e
          simp [oneRow,LifecycleFirstFit.write,rows,eq,LifecycleFirstFit.replaceRow,
            LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
            id,scope,empty]
        · exact same
      · exact same
    · split <;> exact same
  · split <;> exact same
  · split
    · exact same
    · rename_i o _ _ t found
      split
      · rename_i ok
        have e := ok.1.1.1
        rw [rows] at e
        have eq := List.mem_singleton.mp e
        have typed := ok.2.1
        rw [eq] at typed
        cases o.value <;> simp [oneRow,writeFill,rows,eq,id,scope,empty,typed]
      · exact same

theorem stillOwed (s : SavedOn V) (c : ViewOn V) (a : Action) (v : VerdictOn V)
    (one : oneRow s) (openRow : delivered s = false)
    (covered : coversOutstanding (step s c a v)) :
    s.mission.wantOf "initial" ⊆ (apply c s a v).mission.wantOf "initial" := by
  by_cases h : ∃ b omitted said, (apply c s a v).trail = s.trail ++ [.typing b omitted said] ∧
      b.before.id = "initial" ∧ b.observation.verdict = .adequate
  · obtain ⟨b,omitted,said,trail,id,yes⟩ := h
    have keep := covered b omitted said trail yes
    change s.mission.wantOf b.before.id \ finish s ⊆ (apply c s a v).mission.wantOf b.before.id at keep
    rw [id] at keep
    obtain ⟨r,rows,_,_,empty⟩ := one
    intro f hf
    apply keep
    refine Finset.mem_sdiff.mpr ⟨hf,fun held => ?_⟩
    rcases LifecycleFirstFit.factsHeld.mp held with h|⟨u,hu,credit,_⟩
    · rw [empty] at h
      exact Finset.notMem_empty _ h
    · rw [rows] at hu
      have eq := List.mem_singleton.mp hu
      subst u
      simp [delivered,rows,settled,credit] at openRow
  · rw [goalStable c s a v "initial" h]

theorem deliveryWithCoverage (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (one : oneRow s) (covered : ∀ m ∈ (drive reply n s c).moves, coversOutstanding m)
    (done : (drive reply n s c).ending = .delivered) :
    s.mission.wantOf "initial" ⊆ finish (drive reply n s c).last := by
  have held (s : SavedOn V) (one : oneRow s) (e : delivered s = true) : s.mission.wantOf "initial" ⊆ finish s := by
    obtain ⟨r,rows,id,scope,_⟩ := one
    have listed : r ∈ s.mission.rows := by simp [rows]
    have settledRow : settled s r := by simpa [delivered,rows,scope] using e
    rw [← id]
    exact fun _ h => LifecycleFirstFit.factsHeld.mpr (sources s r listed settledRow h)
  induction n generalizing s c with
  | zero =>
    have e := (bounded reply 0 s c).2.1.mp done
    exact held s one e
  | succ n ih =>
    rw [drive] at done covered ⊢
    dsimp only at done covered ⊢
    by_cases e : delivered s = true
    · rw [if_pos e]
      exact held s one e
    · rw [if_neg e] at done covered ⊢
      by_cases stop : LifecycleClick.choose c s = .stop
      · rw [if_pos stop] at done
        contradiction
      · rw [if_neg stop] at done covered ⊢
        let a := LifecycleClick.choose c s
        let v := reply s c a
        let m := step s c a v
        have safe := covered m List.mem_cons_self
        have next := (rowStep s c a v one).1
        exact (stillOwed s c a v one (Bool.eq_false_iff.mpr e) safe).trans
          (ih _ _ next (fun u hu => covered u (List.mem_cons_of_mem _ hu)) (by
            cases h : (drive reply n m.after (LifecycleClick.next c s v)).ending <;>
              simp [m,v,a,h,Ending.advance] at done ⊢
            exact h))

theorem noSplitWithoutList (reply : ReplyOn V) (n : ℕ) (s : SavedOn V) (c : ViewOn V)
    (one : oneRow s) (single : ∀ r ∈ s.mission.rows, r.hole.typing = .untyped →
      ∃ v, s.mission.wantOf r.hole.id = {v}) :
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n s c).view (drive reply n s c).last r := by
  have none (t : SavedOn V) (w : ViewOn V) (single : ∀ r ∈ t.mission.rows, r.hole.typing = .untyped →
      ∃ v, t.mission.wantOf r.hole.id = {v}) : ∀ r, ¬ LifecycleClick.maySplit w t r := by
    intro r h
    obtain ⟨v,hv⟩ := single r h.1 h.2.2.1
    exact h.2.2.2.2 (LifecycleClick.noSinglePart _ _ _ _ hv)
  induction n generalizing s c with
  | zero => exact none s c single
  | succ n ih =>
    rw [drive]
    dsimp only
    split
    · exact none s c single
    split
    · exact none s c single
    let a := LifecycleClick.choose c s
    let v := reply s c a
    have step := rowStep s c a v one
    refine ih _ _ step.1 ?_
    intro r hr untyped
    obtain ⟨eq,old⟩ := step.2 r hr untyped
    change ∃ f, (apply c s a v).mission.wantOf r.hole.id = {f}
    rw [eq]
    exact single r old untyped

theorem listedDelivery (x : LifecycleStart.StartInput) (v : V) (l : JudgedList V)
    (ok : l.issue x.text.contentHash = none) (reply : ReplyOn V) (n : ℕ) (c : LifecycleClick.ViewOn V)
    (covered : ∀ m ∈ (drive reply n (resumeOn x v none (some l)) c).moves, coversOutstanding m)
    (done : (drive reply n (resumeOn x v none (some l)) c).ending = .delivered) :
    l.goals ⊆ finish (drive reply n (resumeOn x v none (some l)) c).last := by
  rw [← (readList x v l ok).1]
  apply deliveryWithCoverage _ _ _ _ _ covered done
  rw [show resumeOn x v none (some l) = {freshFor x l.goals with trail := [.conditions l]} by
    simp [resumeOn,ok]]
  exact ⟨LifecycleStart.row x,rfl,rfl,rfl,rfl⟩

theorem singleStart (x : LifecycleStart.StartInput) (v : V) (reply : ReplyOn V)
    (n : ℕ) (c : LifecycleClick.ViewOn V) :
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n (fresh x v) c).view (drive reply n (fresh x v) c).last r := by
  apply noSplitWithoutList _ _ _ _ ⟨LifecycleStart.row x,rfl,rfl,rfl,rfl⟩
  intro r hr _
  have eq : r = LifecycleStart.row x := List.mem_singleton.mp hr
  subst r
  exact ⟨v,(LifecycleClick.freshGoal x v).1⟩

namespace Example

open WholeClick.Example (raw i₁ x result3 found3)
open SelectionMissionField.Example (a b pin)

def other := LifecycleClick.fresh (LifecycleStart.fromRow b (i₁.text "b") (by decide)) (1 : Fin 3)

def distinct : ClickInputOn (Fin 3) :=
  ⟨raw, i₁.text, fun id => if id = "b" then some other else none,
    fun _ => ⟨"", x.text.contentHash, []⟩, fun id => if id = "a" then 0 else if id = "b" then 1 else 2,fun _ => none⟩

def common := {distinct with fact := fun _ => 0}

theorem freshDecision :
    decide distinct = .work (run raw) 1 a x (LifecycleClick.fresh x 0) (distinct.view "a")
      (.fitRow "initial") := by
  have choice := (LifecycleClick.two (distinct.view "a") (LifecycleClick.fresh x 0) (.fitRow "initial")
    (LifecycleClick.freshOpen x 0) ((LifecycleClick.freshMenu _ _ _).trans (Finset.pair_comm _ _)) rfl rfl).1
  have found : lookup distinct 1 = some a := found3 (fun _ => none)
  unfold decide
  dsimp only
  simp only [show distinct.raw = raw from rfl, result3.1.1, found]
  dsimp only [distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  rw [← choice]
  rfl

/-- The selected mission starts fresh. The other mission has a saved entry. -/
theorem runExample (reply : ReplyOn (Fin 3)) :
    click distinct reply = click common reply ∧ store' distinct reply = store' common reply ∧
    store' common reply "b" = distinct.saved "b" ∧ distinct.saved "b" = some other := by
  have eq : click distinct reply = click common reply ∧ store' distinct reply = store' common reply :=
    (shared distinct result3.1.1 (show lookup distinct 1 = some a from found3 (fun _ => none))).2 reply
  refine ⟨eq.1, eq.2, ?_, rfl⟩
  rw [← eq.2]
  apply others_untouched
  intro act
  rw [click, freshDecision]
  intro h
  exact (by decide : "a" ≠ "b") (Case.work.inj h).1

namespace Conditions
open LifecycleClick (Action ViewOn VerdictOn patternOn note key evidence oneView heldFit single only
  applyTypingWith acceptedFit lastFit two oneEligible askable clickTyping)
open LifecycleStart (row)

def list : JudgedList (Fin 3) :=
  ⟨x.text.contentHash,"lister","reviewer","list receipt",
    [⟨"Name required.",⟨0,14⟩,false,0⟩,⟨"Proof required.",⟨15,30⟩,false,1⟩,
      ⟨"[x] Date recorded.",⟨31,49⟩,true,2⟩]⟩
def p := patternOn x (0 : Fin 3)
def view : ViewOn (Fin 3) := ⟨"Name required. Proof required. [x] Date recorded.",x.text.contentHash,[key p]⟩
def input := {distinct with conditions := fun id => if id = "a" then some list else none, view := fun _ => view}
def plain := {input with conditions := fun _ => none}
def start := resumeOn x 0 none (some list)
def fit : VerdictOn (Fin 3) := .fit [(p,"Name",.fits)]
def fitted := LifecycleClick.click view start fit
def typeAction := Action.typeHole "initial" (key p)
def refusal : VerdictOn (Fin 3) := .typing p "Name" "review" .inadequate {1}
def adequate : VerdictOn (Fin 3) := .typing p "Name" "review" .adequate
def pass : VerdictOn (Fin 3) := .fill "Name" (evidence .passingWitness)

theorem usable : list.issue x.text.contentHash = none ∧ list.goals = {0,1} := by
  simp [list,JudgedList.issue,JudgedList.goals]

theorem first : decide input = .work (run raw) 1 a x start view (.fitRow "initial") := by
  have choice := (two view start (.fitRow "initial") (readList x 0 list usable.1).2.2.1
    (by
      simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.fitsInHand,
        LifecycleClick.needsWrite,LifecycleClick.settled,LifecycleClick.canFill,LifecycleHoleRows.Available,
        LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleStart.start,row,
        start,resumeOn,usable.1,usable.2,Finset.subset_iff]
      exact Finset.pair_comm _ _) rfl rfl).1
  have found : lookup input 1 = some a := found3 (fun _ => none)
  unfold decide
  dsimp only
  simp only [show input.raw = raw from rfl, result3.1.1, found]
  dsimp only [input,distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false,
    if_true]
  rw [← choice]
  rfl

theorem withoutList (reply : ReplyOn (Fin 3)) (n : ℕ) :
    decide plain = .work (run raw) 1 a x (fresh x 0) view (.fitRow "initial") ∧
    (fresh x (0 : Fin 3)).mission.wantOf "initial" = {0} ∧
    ∀ r, ¬ LifecycleClick.maySplit (drive reply n (fresh x 0) view).view
      (drive reply n (fresh x 0) view).last r := by
  refine ⟨?_,(LifecycleClick.freshGoal x 0).1,singleStart x 0 reply n view⟩
  have choice := (two view (fresh x 0) (.fitRow "initial")
    (LifecycleClick.freshOpen x 0) ((LifecycleClick.freshMenu _ _ _).trans (Finset.pair_comm _ _)) rfl rfl).1
  unfold decide
  dsimp only
  simp only [show plain.raw = raw from rfl, result3.1.1, show lookup plain 1 = some a from found3 (fun _ => none)]
  dsimp only [plain,input,distinct]
  simp only [show a.kind ≠ .set [] by decide, show a.pin = some pin from rfl,
    show a.id = "a" from rfl, show (i₁.text "a").source = pin from rfl,
    show (i₁.text "a").contentHash = pin.sha256 from rfl, ne_eq, not_true_eq_false, or_self, if_false]
  rw [← choice]
  rfl

theorem steps :
    fitted = {start with trail := [.conditions list,.fitted (note p "Name") .fits]} ∧
    LifecycleClick.choose view fitted = typeAction ∧
    heldFit view fitted "initial" p "Name" ∧
    LifecycleFirstFit.EligibleIndex view.text fitted.mission (judgments fitted.trail)
      (single p) (only p) (row x) := by
  have named : askable view start "initial" p := by
    simp [askable,LifecycleClick.listedPattern,view,key,start,resumeOn,usable.1,
      LifecycleClick.answered,refused,p,patternOn]
  have eq : fitted = {start with trail := [.conditions list,.fitted (note p "Name") .fits]} := by
    have chosen : LifecycleClick.choose view start = .fitRow "initial" := (WholeClick.chosen_is_layer1 input first).2.2.2.2.2.1.symm
    rw [fitted,LifecycleClick.click,chosen]
    simp only [fit,apply,List.isEmpty_cons,Bool.false_eq_true,if_false,List.foldl_cons,List.foldl_nil]
    rw [acceptedFit view _ _ _ _ named rfl,show start.trail = [.conditions list] from (readList x 0 list usable.1).2.2.2]
    rfl
  have held : heldFit view fitted "initial" p "Name" := by
    rw [eq]
    exact ⟨named.1,⟨p.judge,.fits,by simp,rfl,rfl⟩,by simp [refused]⟩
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
  apply (two view _ _ ?_ ?_ rfl rfl).1
  · rw [eq]
    exact (readList x 0 list usable.1).2.2.1
  · rw [eq] at ask ⊢
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleClick.canFill,
      LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
      LifecycleStart.start,row,start,resumeOn,usable.1,usable.2,Finset.subset_iff] at ask ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) ask).trans (Finset.pair_comm _ _)

def refusedState := LifecycleClick.click view fitted refusal

theorem narrowPart :
    start.mission.wantOf "initial" = {0,1} ∧
    LifecycleSplit.parentQuote refusedState (row x) ⟨31,49⟩ = some ⟨"[x] Date recorded.",⟨31,49⟩,true,2⟩ ∧
    narrow view refusedState (row x) = [("Name",LifecycleClick.citation p,p.judge,{0})] ∧
    LifecycleClick.maySplit view refusedState (row x) := by
  have eq : refusedState = {fitted with trail := fitted.trail ++ [.typing
      (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .inadequate) {1} .inadequate]} := by
    rw [refusedState,LifecycleClick.click,steps.2.1,refusal,typeAction]
    rw [show "initial" = (row x).hole.id from rfl,applyTypingWith view _ _ _ _ steps.2.2.1 steps.2.2.2]
    rw [if_pos (show ({1} : Finset (Fin 3)) ⊆ fitted.mission.wantOf (row x).hole.id by
      rw [steps.1]; simp [start,resumeOn,usable.1,usable.2])]
    rfl
  rw [eq,steps.1]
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
  have chosen : LifecycleClick.choose view start = .fitRow "initial" := (WholeClick.chosen_is_layer1 input first).2.2.2.2.2.1.symm
  have openRow : delivered fitted = false := by rw [steps.1]; exact (readList x 0 list usable.1).2.2.1
  have firstStep : step start view (.fitRow "initial") fit =
      ⟨.fitRow "initial",fit,start,fitted⟩ := by rw [fitted,LifecycleClick.click,chosen]; rfl
  have secondStep : step fitted view typeAction refusal =
      ⟨typeAction,refusal,fitted,refusedState⟩ := by rw [refusedState,LifecycleClick.click,steps.2.1]; rfl
  have openStart : delivered start = false := (readList x 0 list usable.1).2.2.1
  dsimp only
  simp only [drive,openStart,chosen,openRow,steps.2.1,
    show Action.fitRow "initial" ≠ .stop by decide,show typeAction ≠ .stop by decide,
    Bool.false_eq_true,if_false,show answer refusal start view (.fitRow "initial") = fit from rfl,
    show answer refusal fitted view typeAction = refusal from rfl,firstStep,secondStep,
    show LifecycleClick.next view start fit = view by simp [LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,chosen],
    show LifecycleClick.next view fitted refusal = view by simp [LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,steps.2.1,refusal]]
  exact ⟨rfl,narrowPart.2.2.2,LifecycleClick.noSplitAtStart _ _ _ _⟩

def typed := LifecycleClick.click view fitted adequate
def filled := LifecycleClick.click view typed pass

theorem counterexample :
    let t := drive (answer adequate) plannedLength start view
    click input (answer adequate) = .work (run raw) "a" (.fitRow "initial") {t with listIssue := none} ∧
    t.moves.map MoveOn.action = [.fitRow "initial",typeAction,.attemptFill "initial"] ∧
    t.ending = .delivered ∧ t.last.mission.wantOf "initial" = {0} ∧
    finish t.last = {0} ∧ 1 ∈ list.goals ∧ 1 ∉ finish t.last := by
  have chosen : LifecycleClick.choose view start = .fitRow "initial" := (WholeClick.chosen_is_layer1 input first).2.2.2.2.2.1.symm
  have openRow : delivered fitted = false := by rw [steps.1]; exact (readList x 0 list usable.1).2.2.1
  have typeEq : typed = ⟨{start.mission with
      rows := [{row x with hole := {(row x).hole with typing := .typed "Name"}}]
      wantOf := Function.update start.mission.wantOf "initial" {0}},fitted.trail ++
        [.typing (LifecycleFirstFit.breadcrumb (row x) p (fun _ => "Name") "review" .adequate)]⟩ := by
    rw [typed,adequate,clickTyping view _ _ _ steps.2.2.1 steps.2.2.2 steps.2.1]
    simp only [LifecycleFirstFit.write,steps.1,start,resumeOn,usable.1,if_true]
    rfl
  have openTyped : delivered typed = false := by
    rw [typeEq]
    simp [delivered,LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,start,resumeOn,usable.1,row,Finset.subset_iff]
  have attempt : LifecycleClick.choose view typed = .attemptFill "initial" := by
    apply (two view _ _ openTyped ?_ rfl ?_).1
    · rw [typeEq]
      simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.settled,LifecycleClick.canFill,
        LifecycleHoleRows.Available,LifecycleHoleWork.CanWork,LifecycleFirstFit.facts,
        LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,LifecycleHoleContext.Filled,
        row,start,resumeOn,usable.1,Finset.subset_iff]
      exact Finset.pair_comm _ _
    · rw [typeEq]
      rfl
  have result : delivered filled = true ∧ finish filled = {0} := by
    rw [filled,LifecycleClick.click,attempt,typeEq]
    simp [pass,apply,LifecycleClick.writeFill,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleTurn.JudgeIndependent,evidence,LifecycleTurn.Examples.obs,LifecycleFirstStep.Defaults.provisional,
      delivered,LifecycleClick.settled,finish,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,start,resumeOn,usable.1,row,Finset.subset_iff]
    ext v
    simp [LifecycleHoleContext.held,LifecycleHoleContext.Filled]
  dsimp only
  refine ⟨by rw [click,first,complete]; rfl,?_⟩
  have fitStep : (step start view (.fitRow "initial") fit).after = fitted := by
    rw [fitted,LifecycleClick.click,chosen]; rfl
  have typeStep : (step fitted view typeAction adequate).after = typed := by
    rw [typed,LifecycleClick.click,steps.2.1]; rfl
  have fillStep : (step typed view (.attemptFill "initial") pass).after = filled := by
    rw [filled,LifecycleClick.click,attempt]; rfl
  have openStart : delivered start = false := (readList x 0 list usable.1).2.2.1
  simp only [plannedLength,drive,openStart,chosen,openRow,steps.2.1,
    show Action.fitRow "initial" ≠ .stop by decide,show typeAction ≠ .stop by decide,
    show Action.attemptFill "initial" ≠ .stop by decide, Bool.false_eq_true,if_false,
    show answer adequate start view (.fitRow "initial") = fit from rfl,
    show answer adequate fitted view typeAction = adequate from rfl,
    show answer adequate typed view (.attemptFill "initial") = pass from rfl,
    show LifecycleClick.next view start fit = view by simp [LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,chosen],
    show LifecycleClick.next view fitted adequate = view by simp [LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,steps.2.1,adequate],
    show LifecycleClick.next view typed pass = view by simp [LifecycleClick.next,LifecycleClick.proposed,LifecycleClick.keys,attempt,pass],fitStep,typeStep,fillStep,
    openTyped,attempt,result.1,result.2,usable.2,if_true,Ending.advance]
  exact ⟨rfl,trivial,by
    rw [filled,LifecycleClick.click,attempt,typeEq]
    simp [pass,apply,writeFill,row,LifecycleClick.canFill,LifecycleHoleRows.Available,
      LifecycleTurn.JudgeIndependent,evidence,LifecycleTurn.Examples.obs,LifecycleFirstStep.Defaults.provisional],trivial,by simp,by decide⟩

end Conditions
end Example
end
end DarkTower.WarMachine.WholeClick.StartingFact
